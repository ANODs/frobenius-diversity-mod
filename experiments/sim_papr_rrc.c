/*
 * Continuous-time Root-Raised-Cosine (RRC) pulse-shaping PAPR & Cubic Metric
 * evaluation (alpha = 0.25, 0.35; 8x oversampling; span = 16 symbols = 129 taps).
 *
 * Compares constant-envelope PSK schemes (F8, F16, F32, LCD-1357, BPSK, QPSK,
 * both block-sequential and interleaved across channels) against non-constant-
 * envelope algebraic rotations (BOV 3D/4D/5D, Golden 2x2 QPSK) and 16-QAM.
 *
 * Outputs: results/papr_rrc.csv
 * Compile: cc -std=c99 -O3 -Wall -Wextra -Werror sim_papr_rrc.c -lm -o sim_papr_rrc
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct { double re, im; } cpx;

static uint64_t rng_s[4];
static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(uint64_t seed) { for (int i = 0; i < 4; ++i) rng_s[i] = splitmix64(&seed); }
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(void) {
    const uint64_t res = rotl64(rng_s[1] * 5, 7) * 9;
    const uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0]; rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2]; rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t; rng_s[3] = rotl64(rng_s[3], 45);
    return res;
}

static void design_rrc(double alpha, int sps, int span_half, double *h) {
    int ntaps = 2 * span_half * sps + 1;
    double energy = 0.0;
    for (int i = 0; i < ntaps; ++i) {
        double t = (double)(i - span_half * sps) / (double)sps;
        double val;
        if (fabs(t) < 1e-12) {
            val = 1.0 - alpha + 4.0 * alpha / M_PI;
        } else if (fabs(fabs(4.0 * alpha * t) - 1.0) < 1e-9) {
            val = (alpha / sqrt(2.0)) *
                  ((1.0 + 2.0 / M_PI) * sin(M_PI / (4.0 * alpha)) +
                   (1.0 - 2.0 / M_PI) * cos(M_PI / (4.0 * alpha)));
        } else {
            double num = sin(M_PI * t * (1.0 - alpha)) + 4.0 * alpha * t * cos(M_PI * t * (1.0 + alpha));
            double den = M_PI * t * (1.0 - (4.0 * alpha * t) * (4.0 * alpha * t));
            val = num / den;
        }
        h[i] = val;
        energy += val * val;
    }
    double norm = sqrt(energy);
    for (int i = 0; i < ntaps; ++i) h[i] /= norm;
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

typedef struct {
    double disc_papr_db;
    double rrc_p99_db;
    double rrc_p999_db;
    double rrc_p9999_db;
    double rrc_max_db;
    double raw_cm_db;   /* 20*log10(rms(v_norm^3)) */
    double cm_3gpp_db;  /* (raw_cm - 1.52) / 1.56 */
} PaprStats;

static PaprStats measure_rrc(const cpx *syms, int n_syms, double alpha, int sps, int span_half) {
    int ntaps = 2 * span_half * sps + 1;
    double *h = malloc((size_t)ntaps * sizeof(double));
    design_rrc(alpha, sps, span_half, h);

    /* Discrete PAPR */
    double sym_mean = 0.0, sym_max = 0.0;
    for (int k = 0; k < n_syms; ++k) {
        double p = syms[k].re * syms[k].re + syms[k].im * syms[k].im;
        sym_mean += p;
        if (p > sym_max) sym_max = p;
    }
    sym_mean /= (double)n_syms;

    /* Valid steady-state symbol indices: [span_half, n_syms - span_half) */
    int k_start = span_half;
    int k_end = n_syms - span_half;
    int n_valid_syms = k_end - k_start;
    int n_samples = n_valid_syms * sps;
    double *pwr = malloc((size_t)n_samples * sizeof(double));

    double mean_p = 0.0;
    int idx = 0;
    for (int k = k_start; k < k_end; ++k) {
        for (int ph = 0; ph < sps; ++ph) {
            /* sample time n = k*sps + ph; nonzero inputs at m*sps => tap index = (k-m)*sps + ph + span_half*sps */
            double re = 0.0, im = 0.0;
            for (int d = -span_half; d <= span_half; ++d) {
                int tap = (d + span_half) * sps + ph;
                if (tap >= 0 && tap < ntaps) {
                    double c = h[tap];
                    re += c * syms[k - d].re;
                    im += c * syms[k - d].im;
                }
            }
            double p = re * re + im * im;
            pwr[idx++] = p;
            mean_p += p;
        }
    }
    mean_p /= (double)n_samples;

    /* Cubic metric: rms(v_norm^3) where v_norm = |y| / rms(|y|) => v_norm^6 = (p / mean_p)^3 */
    double sum_v6 = 0.0;
    for (int i = 0; i < n_samples; ++i) {
        double r = pwr[i] / mean_p;
        pwr[i] = r;
        sum_v6 += r * r * r;
    }
    double rms_v3 = sqrt(sum_v6 / (double)n_samples);
    double raw_cm = 20.0 * log10(rms_v3);
    double cm_3gpp = (raw_cm - 1.52) / 1.56;

    qsort(pwr, (size_t)n_samples, sizeof(double), cmp_double);

    PaprStats st;
    st.disc_papr_db = 10.0 * log10(sym_max / sym_mean);
    st.rrc_p99_db   = 10.0 * log10(pwr[(int)(0.99   * (double)n_samples)]);
    st.rrc_p999_db  = 10.0 * log10(pwr[(int)(0.999  * (double)n_samples)]);
    st.rrc_p9999_db = 10.0 * log10(pwr[(int)(0.9999 * (double)n_samples)]);
    st.rrc_max_db   = 10.0 * log10(pwr[n_samples - 1]);
    st.raw_cm_db    = raw_cm;
    st.cm_3gpp_db   = cm_3gpp;

    free(h);
    free(pwr);
    return st;
}

static void gen_psk_interleaved(cpx *out, int n, int M) {
    for (int i = 0; i < n; ++i) {
        int k = (int)(rng_next() & (uint64_t)(M - 1));
        double a = 2.0 * M_PI * (double)k / (double)M;
        out[i].re = cos(a); out[i].im = sin(a);
    }
}

static void gen_psk_block(cpx *out, int n, int M, int m, const uint8_t *P) {
    int pos = 0;
    while (pos < n) {
        uint8_t cur = (uint8_t)(rng_next() & (uint64_t)(M - 1));
        for (int j = 0; j < m && pos < n; ++j) {
            double a = 2.0 * M_PI * (double)cur / (double)M;
            out[pos].re = cos(a); out[pos].im = sin(a);
            pos++;
            cur = P[cur];
        }
    }
}

static void gen_real_bov(cpx *out, int n, int m, const double R[5][5], int interleaved) {
    int M = 1 << m;
    double pts[32][5];
    for (int k = 0; k < M; ++k) {
        double b[5];
        for (int j = 0; j < m; ++j) b[j] = ((k >> j) & 1) ? -1.0 : 1.0;
        for (int i = 0; i < m; ++i) {
            double v = 0.0;
            for (int j = 0; j < m; ++j) v += R[i][j] * b[j];
            pts[k][i] = v;
        }
    }
    if (interleaved) {
        for (int i = 0; i < n; ++i) {
            int k = (int)(rng_next() & (uint64_t)(M - 1));
            int ch = (int)(rng_next() % (uint64_t)m);
            out[i].re = pts[k][ch]; out[i].im = 0.0;
        }
    } else {
        int pos = 0;
        while (pos < n) {
            int k = (int)(rng_next() & (uint64_t)(M - 1));
            for (int j = 0; j < m && pos < n; ++j) {
                out[pos].re = pts[k][j]; out[pos].im = 0.0;
                pos++;
            }
        }
    }
}

static void gen_golden_qpsk(cpx *out, int n, int interleaved) {
    double th = (1.0 + sqrt(5.0)) / 2.0, thb = (1.0 - sqrt(5.0)) / 2.0;
    double inv_s5 = 1.0 / sqrt(5.0), q = 1.0 / sqrt(2.0);
    double u_re[2][2] = { { inv_s5, th * inv_s5 }, { inv_s5, thb * inv_s5 } };
    double u_im[2][2] = { { (1.0 - th) * inv_s5, (1.0 - th) * th * inv_s5 },
                          { (1.0 - thb) * inv_s5, (1.0 - thb) * thb * inv_s5 } };
    cpx pts[16][2];
    for (int k = 0; k < 16; ++k) {
        double qr[2] = { ((k & 1) ? -q : q), ((k & 4) ? -q : q) };
        double qi[2] = { ((k & 2) ? -q : q), ((k & 8) ? -q : q) };
        for (int i = 0; i < 2; ++i) {
            pts[k][i].re = u_re[i][0]*qr[0] - u_im[i][0]*qi[0] + u_re[i][1]*qr[1] - u_im[i][1]*qi[1];
            pts[k][i].im = u_re[i][0]*qi[0] + u_im[i][0]*qr[0] + u_re[i][1]*qi[1] + u_im[i][1]*qr[1];
        }
    }
    for (int i = 0; i < n; ++i) {
        int k = (int)(rng_next() & 15ULL);
        int ch = interleaved ? (int)(rng_next() & 1ULL) : (i & 1);
        out[i] = pts[k][ch];
    }
}

static void gen_16qam(cpx *out, int n) {
    const double lvl[4] = {-3.0, -1.0, 1.0, 3.0};
    const double norm = 1.0 / sqrt(10.0);
    for (int i = 0; i < n; ++i) {
        uint64_t r = rng_next();
        out[i].re = lvl[r & 3ULL] * norm;
        out[i].im = lvl[(r >> 2) & 3ULL] * norm;
    }
}

int main(void) {
    const int N_SYM = 200000;
    const int SPS = 8;
    const int SPAN_HALF = 8;
    cpx *syms = malloc((size_t)N_SYM * sizeof(cpx));

    double R3[5][5] = {{0}}, R4[5][5] = {{0}}, R5[5][5] = {{0}};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            R3[i][j] = (2.0 / sqrt(7.0)) * sin(2.0 * M_PI * (i + 1) * (j + 1) / 7.0);
    double t1 = 0.5 * atan(2.0), t2 = M_PI / 8.0;
    double r5m[2][2] = { { cos(t1), -sin(t1) }, { sin(t1), cos(t1) } };
    double r2m[2][2] = { { cos(t2), -sin(t2) }, { sin(t2), cos(t2) } };
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            R4[i][j] = r5m[i / 2][j / 2] * r2m[i % 2][j % 2];
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            R5[i][j] = (2.0 / sqrt(11.0)) * sin(2.0 * M_PI * (i + 1) * (j + 1) / 11.0);

    const uint8_t P8[8] = {0,2,5,7,3,1,6,4};
    const uint8_t P16_lin[16] = {0,3,6,9,12,15,2,5,8,11,14,1,4,7,10,13};
    const uint8_t P16_frob[16] = {0,11,4,9,6,1,14,7,10,3,15,12,5,8,2,13};
    const uint8_t P32_frob[32] = {0,10,29,21,7,2,20,12,31,9,26,14,23,5,19,3,24,30,13,16,1,8,25,28,11,17,6,22,4,18,27,15};

    FILE *fp = fopen("results/papr_rrc.csv", "w");
    fprintf(fp, "alpha,scheme,disc_PAPR_dB,RRC_99_dB,RRC_999_dB,RRC_9999_dB,RRC_max_dB,raw_CM_dB,CM_3GPP_dB\n");

    const double alphas[2] = {0.25, 0.35};
    for (int ai = 0; ai < 2; ++ai) {
        double alpha = alphas[ai];
        printf("\n=== RRC PAPR & CUBIC METRIC (alpha=%.2f, 8x oversampling, N=%d syms) ===\n", alpha, N_SYM);

        struct { const char *name; int kind; } list[] = {
            {"BPSK",                  0},
            {"QPSK-interleaved",      1},
            {"8PSK-interleaved",      2},
            {"F8-Frob-blockseq",      3},
            {"16PSK-interleaved",     4},
            {"LCD1357-blockseq",      5},
            {"F16-Frob-blockseq",     6},
            {"32PSK-interleaved",     7},
            {"F32-Frob-blockseq",     8},
            {"BOV-3D-interleaved",    9},
            {"BOV-3D-blockseq",      10},
            {"BOV-4D-interleaved",   11},
            {"BOV-4D-blockseq",      12},
            {"BOV-5D-interleaved",   13},
            {"BOV-5D-blockseq",      14},
            {"Golden-QPSK-interl",   15},
            {"16QAM-interleaved",    16},
        };
        int nl = (int)(sizeof(list) / sizeof(list[0]));
        for (int li = 0; li < nl; ++li) {
            rng_seed(555000ULL + (uint64_t)ai * 100 + (uint64_t)li);
            switch (list[li].kind) {
                case 0: gen_psk_interleaved(syms, N_SYM, 2); break;
                case 1: gen_psk_interleaved(syms, N_SYM, 4); break;
                case 2: gen_psk_interleaved(syms, N_SYM, 8); break;
                case 3: gen_psk_block(syms, N_SYM, 8, 3, P8); break;
                case 4: gen_psk_interleaved(syms, N_SYM, 16); break;
                case 5: gen_psk_block(syms, N_SYM, 16, 4, P16_lin); break;
                case 6: gen_psk_block(syms, N_SYM, 16, 4, P16_frob); break;
                case 7: gen_psk_interleaved(syms, N_SYM, 32); break;
                case 8: gen_psk_block(syms, N_SYM, 32, 5, P32_frob); break;
                case 9: gen_real_bov(syms, N_SYM, 3, R3, 1); break;
                case 10: gen_real_bov(syms, N_SYM, 3, R3, 0); break;
                case 11: gen_real_bov(syms, N_SYM, 4, R4, 1); break;
                case 12: gen_real_bov(syms, N_SYM, 4, R4, 0); break;
                case 13: gen_real_bov(syms, N_SYM, 5, R5, 1); break;
                case 14: gen_real_bov(syms, N_SYM, 5, R5, 0); break;
                case 15: gen_golden_qpsk(syms, N_SYM, 1); break;
                case 16: gen_16qam(syms, N_SYM); break;
            }
            PaprStats st = measure_rrc(syms, N_SYM, alpha, SPS, SPAN_HALF);
            fprintf(fp, "%.2f,%s,%.4f,%.4f,%.4f,%.4f,%.4f,%.4f,%.4f\n",
                    alpha, list[li].name, st.disc_papr_db, st.rrc_p99_db, st.rrc_p999_db,
                    st.rrc_p9999_db, st.rrc_max_db, st.raw_cm_db, st.cm_3gpp_db);
            printf("  %-20s disc=%5.2f dB | RRC 99%%=%5.2f  99.9%%=%5.2f  99.99%%=%5.2f dB | CM=%.2f dB\n",
                   list[li].name, st.disc_papr_db, st.rrc_p99_db, st.rrc_p999_db, st.rrc_p9999_db, st.cm_3gpp_db);
        }
    }

    fclose(fp);
    free(syms);
    return 0;
}
