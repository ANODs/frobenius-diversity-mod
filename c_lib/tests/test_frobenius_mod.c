#define _POSIX_C_SOURCE 200809L
/*
 * test_frobenius_mod.c — Comprehensive verification & throughput benchmark
 * for libfrobenius_mod (m = 3, 4, 5).
 *
 * Verifies:
 *   1. Algebraic invariants (GF(2^m) Frobenius conjugacy, bijectivity, P^m = id)
 *   2. Exact unit-circle roots accuracy (< 1e-6)
 *   3. All noiseless message x erasure-mask cases (64 + 256 + 256 + 1024 = 1600 cases)
 *   4. 100,000 noisy Rayleigh blocks per profile vs double-precision brute-force
 *      complex Euclidean ML decoder & independent Log-MAP / Max-Log-MAP LLR reference
 *   5. Throughput benchmark (ns/block and Mbps)
 *
 * Compile: cc -std=c99 -O3 -Wall -Wextra -Werror -I../include ../src/frobenius_mod.c test_frobenius_mod.c -lm -o test_frobenius_mod
 */
#include "frobenius_mod.h"

#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static uint64_t rng_s[4];
static int has_spare = 0;
static double spare_val = 0.0;

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(uint64_t seed) {
    for (int i = 0; i < 4; ++i) rng_s[i] = splitmix64(&seed);
    has_spare = 0;
}
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(void) {
    const uint64_t res = rotl64(rng_s[1] * 5, 7) * 9;
    const uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0]; rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2]; rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t; rng_s[3] = rotl64(rng_s[3], 45);
    return res;
}
static double rng_normal(void) {
    if (has_spare) { has_spare = 0; return spare_val; }
    double u1 = (double)((rng_next() >> 11) + 1ULL) * (1.0 / 9007199254740993.0);
    double u2 = (double)((rng_next() >> 11) + 1ULL) * (1.0 / 9007199254740993.0);
    double mag = sqrt(-2.0 * log(u1));
    double ang = 2.0 * M_PI * u2;
    spare_val = mag * sin(ang);
    has_spare = 1;
    return mag * cos(ang);
}
static fmod_cpx rng_cn(float scale) {
    float f = scale * 0.70710678118654752f;
    fmod_cpx z = { (float)rng_normal() * f, (float)rng_normal() * f };
    return z;
}

static unsigned gf_mul(unsigned a, unsigned b, unsigned m, unsigned poly) {
    unsigned res = 0;
    for (unsigned i = 0; i < m; ++i) if ((b >> i) & 1u) res ^= (a << i);
    for (int i = (int)(2 * m - 2); i >= (int)m; --i) {
        if ((res >> i) & 1u) res ^= (poly << (i - (int)m));
    }
    return res;
}

static void test_algebraic_and_noiseless(void) {
    const fmod_cpx gains[5] = {
        {  0.50f, -0.70f },
        { -1.00f,  0.10f },
        {  0.60f,  0.70f },
        { -0.40f, -0.90f },
        {  0.85f,  0.25f }
    };
    const fmod_profile_t profs[4] = {
        FMOD_PROFILE_F8, FMOD_PROFILE_F16_RES, FMOD_PROFILE_F16, FMOD_PROFILE_F32
    };

    for (int pi = 0; pi < 4; ++pi) {
        fmod_info_t info;
        assert(fmod_get_info(profs[pi], &info) == 0);
        unsigned m = info.m, M = info.M;

        /* Check bijectivity and exact order P^m = id */
        uint8_t seen[32] = {0};
        for (unsigned k = 0; k < M; ++k) {
            uint8_t p = info.perm[k];
            assert(p < M && !seen[p]);
            seen[p] = 1;
            uint8_t cur = (uint8_t)k;
            for (unsigned step = 0; step < m; ++step) cur = info.perm[cur];
            assert(cur == k);
            /* Verify roots table against double-precision cos/sin */
            fmod_cpx sym = fmod_phase_symbol(profs[pi], (uint8_t)k);
            double ang = 2.0 * M_PI * (double)k / (double)M;
            assert(fabs((double)sym.re - cos(ang)) < 1e-6);
            assert(fabs((double)sym.im - sin(ang)) < 1e-6);
        }

        /* Check GF(2^m) Frobenius conjugacy P(ell(x)) = ell(x^2) when Frobenius profile */
        if (info.ell != NULL) {
            uint8_t eseen[32] = {0};
            for (unsigned x = 0; x < M; ++x) {
                assert(info.ell[x] < M && !eseen[info.ell[x]]);
                eseen[info.ell[x]] = 1;
                unsigned sq = gf_mul(x, x, m, info.gf_poly);
                assert(info.perm[info.ell[x]] == info.ell[sq]);
            }
        }
        /* Check fast 2-XOR formula for F8 */
        if (profs[pi] == FMOD_PROFILE_F8) {
            for (uint8_t k = 0; k < 8; ++k) assert(fmod_f8_next_fast(k) == info.perm[k]);
        }

        /* Check all M * 2^m noiseless message x erasure-mask combinations */
        unsigned nmasks = 1u << m;
        for (unsigned msg = 0; msg < M; ++msg) {
            uint8_t idx[FMOD_MAX_DIM];
            fmod_cpx sym[FMOD_MAX_DIM];
            assert(fmod_encode(profs[pi], (uint8_t)msg, idx) == (int)m);
            assert(fmod_encode_symbols(profs[pi], (uint8_t)msg, sym) == (int)m);
            for (unsigned mask = 0; mask < nmasks; ++mask) {
                fmod_cpx h[FMOD_MAX_DIM], y[FMOD_MAX_DIM];
                for (unsigned j = 0; j < m; ++j) {
                    if (mask & (1u << j)) {
                        h[j] = gains[j];
                        y[j].re = h[j].re * sym[j].re - h[j].im * sym[j].im;
                        y[j].im = h[j].re * sym[j].im + h[j].im * sym[j].re;
                    } else {
                        h[j].re = 0.0f; h[j].im = 0.0f;
                        y[j].re = 0.0f; y[j].im = 0.0f;
                    }
                }
                int dec = fmod_decode_ml(profs[pi], y, h);
                assert(dec == (mask ? (int)msg : -1));
                float llr_ml[FMOD_MAX_DIM], llr_ex[FMOD_MAX_DIM];
                int rc_ml = fmod_demap_llr(profs[pi], y, h, 0.1f, FMOD_LLR_MAXLOG, llr_ml);
                int rc_ex = fmod_demap_llr(profs[pi], y, h, 1e-4f, FMOD_LLR_EXACT_LOGMAP, llr_ex);
                if (mask == 0) {
                    assert(rc_ml == 0 && rc_ex == 0);
                    for (unsigned b = 0; b < m; ++b) assert(llr_ml[b] == 0.0f && llr_ex[b] == 0.0f);
                } else {
                    assert(rc_ml == (int)m && rc_ex == (int)m);
                    for (unsigned b = 0; b < m; ++b) {
                        int hb_ml = (llr_ml[b] < 0.0f) ? 1 : 0;
                        int hb_ex = (llr_ex[b] < 0.0f) ? 1 : 0;
                        assert(hb_ml == (int)((msg >> b) & 1u));
                        assert(hb_ex == (int)((msg >> b) & 1u));
                    }
                }
            }
        }
        printf("[PASS] %-18s algebraic invariants + %u noiseless erasure cases\n", info.name, M * nmasks);
    }

    /* Invalid argument checks */
    fmod_cpx dummy[5] = {{0}};
    float ldummy[5];
    assert(fmod_encode((fmod_profile_t)99, 0, NULL) == -1);
    assert(fmod_decode_ml((fmod_profile_t)99, dummy, dummy) == -1);
    assert(fmod_demap_llr(FMOD_PROFILE_F8, dummy, dummy, -1.0f, FMOD_LLR_EXACT_LOGMAP, ldummy) == -1);
    assert(fmod_demap_llr(FMOD_PROFILE_F8, dummy, dummy, 0.1f, (fmod_llr_mode_t)7, ldummy) == -1);
}

/* Independent double-precision brute-force reference check on 100,000 noisy blocks/profile */
static void test_noisy_reference(void) {
    const fmod_profile_t profs[4] = {
        FMOD_PROFILE_F8, FMOD_PROFILE_F16_RES, FMOD_PROFILE_F16, FMOD_PROFILE_F32
    };
    const int N_BLOCKS = 100000;
    const float n0 = 0.1f; /* 10 dB */
    const float noise_std = sqrtf(n0);
    rng_seed(2026121401ULL);

    for (int pi = 0; pi < 4; ++pi) {
        fmod_info_t info;
        fmod_get_info(profs[pi], &info);
        unsigned m = info.m, M = info.M;

        /* Precompute double-precision exact reference codebook */
        double ref_re[32][5], ref_im[32][5];
        for (unsigned k = 0; k < M; ++k) {
            uint8_t idx[5];
            fmod_encode(profs[pi], (uint8_t)k, idx);
            for (unsigned j = 0; j < m; ++j) {
                double ang = 2.0 * M_PI * (double)idx[j] / (double)M;
                ref_re[k][j] = cos(ang);
                ref_im[k][j] = sin(ang);
            }
        }

        int ml_mismatches = 0;
        double max_llr_err_exact = 0.0;
        double max_llr_err_maxlog = 0.0;
        int blk_errors = 0;

        for (int blk = 0; blk < N_BLOCKS; ++blk) {
            uint8_t msg = (uint8_t)(rng_next() & (uint64_t)(M - 1u));
            fmod_cpx s[5], h[5], y[5];
            fmod_encode_symbols(profs[pi], msg, s);
            for (unsigned j = 0; j < m; ++j) {
                h[j] = rng_cn(1.0f);
                fmod_cpx w = rng_cn(noise_std);
                y[j].re = h[j].re * s[j].re - h[j].im * s[j].im + w.re;
                y[j].im = h[j].re * s[j].im + h[j].im * s[j].re + w.im;
            }

            int dec = fmod_decode_ml(profs[pi], y, h);
            if (dec != (int)msg) blk_errors++;

            /* Reference double-precision Euclidean distance -||y - h*s_k||^2 / N0 */
            double neg_dist[32];
            double best_d = -1e300;
            int ref_dec = -1;
            for (unsigned k = 0; k < M; ++k) {
                double d2 = 0.0;
                for (unsigned j = 0; j < m; ++j) {
                    double hr = (double)h[j].re, hi = (double)h[j].im;
                    double hs_r = hr * ref_re[k][j] - hi * ref_im[k][j];
                    double hs_i = hr * ref_im[k][j] + hi * ref_re[k][j];
                    double er = (double)y[j].re - hs_r;
                    double ei = (double)y[j].im - hs_i;
                    d2 += er * er + ei * ei;
                }
                double ll = -d2 / (double)n0;
                neg_dist[k] = ll;
                if (ll > best_d) { best_d = ll; ref_dec = (int)k; }
            }
            if (dec != ref_dec) ml_mismatches++;

            /* Compare Exact Log-MAP and Max-Log-MAP LLRs */
            float llr_exact[5], llr_maxlog[5];
            assert(fmod_demap_llr(profs[pi], y, h, n0, FMOD_LLR_EXACT_LOGMAP, llr_exact) == (int)m);
            assert(fmod_demap_llr(profs[pi], y, h, n0, FMOD_LLR_MAXLOG, llr_maxlog) == (int)m);

            for (unsigned b = 0; b < m; ++b) {
                double m0 = -1e300, m1 = -1e300, s0 = 0.0, s1 = 0.0;
                for (unsigned k = 0; k < M; ++k) {
                    double ex = exp(neg_dist[k] - best_d);
                    if ((k >> b) & 1u) {
                        if (neg_dist[k] > m1) m1 = neg_dist[k];
                        s1 += ex;
                    } else {
                        if (neg_dist[k] > m0) m0 = neg_dist[k];
                        s0 += ex;
                    }
                }
                double ref_ml = m0 - m1;
                double ref_ex = (s0 > 0.0 && s1 > 0.0) ? (log(s0) - log(s1)) : ref_ml;
                double e_ml = fabs((double)llr_maxlog[b] - ref_ml);
                double e_ex = fabs((double)llr_exact[b] - ref_ex);
                if (e_ml > max_llr_err_maxlog) max_llr_err_maxlog = e_ml;
                if (e_ex > max_llr_err_exact) max_llr_err_exact = e_ex;
            }
        }
        assert(ml_mismatches == 0);
        assert(max_llr_err_maxlog < 1e-2); /* float32 vs double at large LLR ~ 1e2 -> rel err < 1e-5 */
        assert(max_llr_err_exact < 1e-2);
        printf("[PASS] %-18s %d noisy blocks: 0 ML mismatches (BLER@10dB=%.4f%%), max LLR err: exact=%.2e maxlog=%.2e\n",
               info.name, N_BLOCKS, 100.0 * (double)blk_errors / (double)N_BLOCKS,
               max_llr_err_exact, max_llr_err_maxlog);
    }
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static void run_benchmark(void) {
    const fmod_profile_t profs[4] = {
        FMOD_PROFILE_F8, FMOD_PROFILE_F16_RES, FMOD_PROFILE_F16, FMOD_PROFILE_F32
    };
    const int N_BUF = 4096;
    const int ITERS = 2000000;
    fmod_cpx ys[4096][5], hs[4096][5];
    uint8_t msgs[4096];
    rng_seed(987654321ULL);
    for (int i = 0; i < N_BUF; ++i) {
        msgs[i] = (uint8_t)(rng_next() & 31u);
        for (int j = 0; j < 5; ++j) {
            hs[i][j] = rng_cn(1.0f);
            ys[i][j] = rng_cn(1.0f);
        }
    }

    printf("\n=== SINGLE-THREAD C99 THROUGHPUT BENCHMARK (%d blocks/op) ===\n", ITERS);
    volatile uint64_t sink_i = 0;
    volatile float sink_f = 0.0f;

    for (int pi = 0; pi < 4; ++pi) {
        fmod_info_t info;
        fmod_get_info(profs[pi], &info);
        double bits_per_blk = (double)info.m;

        /* 1. Encode symbols */
        double t0 = now_sec();
        for (int i = 0; i < ITERS; ++i) {
            fmod_cpx sym[5];
            fmod_encode_symbols(profs[pi], msgs[i & 4095], sym);
            sink_f += sym[0].re;
        }
        double t_enc = now_sec() - t0;

        /* 2. ML hard decode */
        t0 = now_sec();
        for (int i = 0; i < ITERS; ++i) {
            int k = i & 4095;
            sink_i += (uint64_t)fmod_decode_ml(profs[pi], ys[k], hs[k]);
        }
        double t_ml = now_sec() - t0;

        /* 3. Max-Log-MAP LLR */
        t0 = now_sec();
        for (int i = 0; i < ITERS; ++i) {
            int k = i & 4095;
            float llr[5];
            fmod_demap_llr(profs[pi], ys[k], hs[k], 0.1f, FMOD_LLR_MAXLOG, llr);
            sink_f += llr[0];
        }
        double t_maxlog = now_sec() - t0;

        /* 4. Exact Log-MAP LLR */
        t0 = now_sec();
        for (int i = 0; i < ITERS; ++i) {
            int k = i & 4095;
            float llr[5];
            fmod_demap_llr(profs[pi], ys[k], hs[k], 0.1f, FMOD_LLR_EXACT_LOGMAP, llr);
            sink_f += llr[0];
        }
        double t_exact = now_sec() - t0;

        printf("  %-18s | Enc: %5.2f ns (%6.1f Mbps) | ML: %6.2f ns (%6.1f Mbps) | MaxLog: %6.2f ns (%6.1f Mbps) | LogMAP: %6.2f ns (%5.1f Mbps)\n",
               info.name,
               1e9 * t_enc / ITERS,    (ITERS * bits_per_blk) / (t_enc * 1e6),
               1e9 * t_ml / ITERS,     (ITERS * bits_per_blk) / (t_ml * 1e6),
               1e9 * t_maxlog / ITERS, (ITERS * bits_per_blk) / (t_maxlog * 1e6),
               1e9 * t_exact / ITERS,  (ITERS * bits_per_blk) / (t_exact * 1e6));
    }
    (void)sink_i; (void)sink_f;
}

int main(void) {
    test_algebraic_and_noiseless();
    test_noisy_reference();
    run_benchmark();
    puts("\nALL TESTS PASSED.");
    return 0;
}
