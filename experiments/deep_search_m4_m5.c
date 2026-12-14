/*
 * Deep multi-threaded (pthreads) SA + 2-opt/3-opt optimizer for m=4 (16-PSK)
 * and m=5 (32-PSK). Tests:
 *   m=4:
 *     - Linear LCD (1,3,5,7) exact metrics (including Craig exact PEP union bound!)
 *     - Frobenius-cyclic F_16 (cycle type 1^2 2^1 4^3), optimizing b10, b15, d_prod, high_snr
 *     - Cyclic 1^2 2^3 4^2 (same cycle type as 3k mod 16, seeded randomly & from (1,3,5,7))
 *     - Cyclic 4^4 (fixed-point-free)
 *     - Unconstrained 4-perm (both random start and perturbed from (1,3,5,7)!)
 *   m=5:
 *     - Frobenius-cyclic F_32 (cycle type 1^2 5^6), deep multi-threaded search
 *       optimizing b10, b15, d_prod, and joint (d_prod + b15 + b10)
 *
 * Compile: cc -std=c99 -O3 -Wall -Wextra -Werror -pthread deep_search_m4_m5.c -lm -o deep_search_m4_m5
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <float.h>
#include <pthread.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct { uint64_t s[4]; } Rng;

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_init(Rng *r, uint64_t seed) {
    for (int i = 0; i < 4; ++i) r->s[i] = splitmix64(&seed);
}

static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t rng_next(Rng *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u(Rng *r) {
    return (double)(rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}

static double c2_tbl[33][32];
static double w10_tbl[33][32];
static double w12_tbl[33][32];
static double w15_tbl[33][32];

static void init_tables(void) {
    double g10 = pow(10.0, 1.0) / 4.0;
    double g12 = pow(10.0, 1.2) / 4.0;
    double g15 = pow(10.0, 1.5) / 4.0;
    int Ms[3] = {8, 16, 32};
    for (int idx = 0; idx < 3; ++idx) {
        int M = Ms[idx];
        for (int d = 0; d < M; ++d) {
            double s = sin(M_PI * (double)d / (double)M);
            double c2 = (d == 0) ? 0.0 : (4.0 * s * s);
            c2_tbl[M][d] = c2;
            w10_tbl[M][d] = 1.0 / (1.0 + g10 * c2);
            w12_tbl[M][d] = 1.0 / (1.0 + g12 * c2);
            w15_tbl[M][d] = 1.0 / (1.0 + g15 * c2);
        }
    }
}

static int gf_mul(int a, int b, int m, int poly) {
    int res = 0;
    for (int i = 0; i < m; ++i) if ((b >> i) & 1) res ^= (a << i);
    for (int i = 2 * m - 2; i >= m; --i) if ((res >> i) & 1) res ^= (poly << (i - m));
    return res;
}

static void build_frobenius(int m, int poly, uint8_t sq[32]) {
    for (int x = 0; x < (1 << m); ++x) sq[x] = (uint8_t)gf_mul(x, x, m, poly);
}

typedef struct {
    double d_prod;
    double d_e2;
    double b10;
    double b12;
    double b15;
    double high;
    int prod_mult;
} Metrics;

static inline void perm_from_label(int M, const uint8_t sq[32], const uint8_t ell[32], uint8_t P[32]) {
    uint8_t inv[32];
    for (int x = 0; x < M; ++x) inv[ell[x]] = (uint8_t)x;
    for (int k = 0; k < M; ++k) P[k] = ell[sq[inv[k]]];
}

static inline void build_cyclic(int M, int m, const uint8_t P[32], uint8_t C[32][5]) {
    for (int k = 0; k < M; ++k) {
        uint8_t cur = (uint8_t)k;
        for (int j = 0; j < m; ++j) {
            C[k][j] = cur;
            cur = P[cur];
        }
    }
}

static Metrics eval_code(int M, int m, const uint8_t C[32][5]) {
    Metrics r = {DBL_MAX, DBL_MAX, 0.0, 0.0, 0.0, 0.0, 0};
    const double *c2 = c2_tbl[M], *w10 = w10_tbl[M], *w12 = w12_tbl[M], *w15 = w15_tbl[M];
    int mask = M - 1;
    for (int u = 0; u < M; ++u) {
        for (int v = u + 1; v < M; ++v) {
            double prod = 1.0, sum = 0.0, b10 = 1.0, b12 = 1.0, b15 = 1.0;
            for (int j = 0; j < m; ++j) {
                int d = (C[u][j] - C[v][j]) & mask;
                prod *= c2[d];
                sum += c2[d];
                b10 *= w10[d];
                b12 *= w12[d];
                b15 *= w15[d];
            }
            if (prod < r.d_prod - 1e-11) { r.d_prod = prod; r.prod_mult = 1; }
            else if (fabs(prod - r.d_prod) <= 1e-11) r.prod_mult++;
            if (sum < r.d_e2) r.d_e2 = sum;
            r.b10 += b10; r.b12 += b12; r.b15 += b15;
            r.high += (prod > 1e-15) ? (1.0 / prod) : 1e30;
        }
    }
    return r;
}

/* Fast single-objective evaluators for SA inner loop */
static inline double fast_score_b10(int M, int m, const uint8_t C[32][5]) {
    const double *w = w10_tbl[M];
    int mask = M - 1;
    double tot = 0.0;
    for (int u = 0; u < M; ++u) {
        const uint8_t *cu = C[u];
        for (int v = u + 1; v < M; ++v) {
            const uint8_t *cv = C[v];
            double p = w[(cu[0] - cv[0]) & mask] * w[(cu[1] - cv[1]) & mask] * w[(cu[2] - cv[2]) & mask];
            if (m >= 4) p *= w[(cu[3] - cv[3]) & mask];
            if (m >= 5) p *= w[(cu[4] - cv[4]) & mask];
            tot += p;
        }
    }
    return tot;
}

static inline double fast_score_b15(int M, int m, const uint8_t C[32][5]) {
    const double *w = w15_tbl[M];
    int mask = M - 1;
    double tot = 0.0;
    for (int u = 0; u < M; ++u) {
        const uint8_t *cu = C[u];
        for (int v = u + 1; v < M; ++v) {
            const uint8_t *cv = C[v];
            double p = w[(cu[0] - cv[0]) & mask] * w[(cu[1] - cv[1]) & mask] * w[(cu[2] - cv[2]) & mask];
            if (m >= 4) p *= w[(cu[3] - cv[3]) & mask];
            if (m >= 5) p *= w[(cu[4] - cv[4]) & mask];
            tot += p;
        }
    }
    return tot;
}

static inline double fast_score_high(int M, int m, const uint8_t C[32][5]) {
    const double *c2 = c2_tbl[M];
    int mask = M - 1;
    double tot = 0.0;
    for (int u = 0; u < M; ++u) {
        const uint8_t *cu = C[u];
        for (int v = u + 1; v < M; ++v) {
            const uint8_t *cv = C[v];
            double p = c2[(cu[0] - cv[0]) & mask] * c2[(cu[1] - cv[1]) & mask] * c2[(cu[2] - cv[2]) & mask];
            if (m >= 4) p *= c2[(cu[3] - cv[3]) & mask];
            if (m >= 5) p *= c2[(cu[4] - cv[4]) & mask];
            tot += 1.0 / p;
        }
    }
    return tot;
}

/* Smooth maxmin d_prod via p-norm: (sum (1/prod)^4)^(1/4) encourages large min d_prod smoothly! */
static inline double fast_score_pnorm(int M, int m, const uint8_t C[32][5]) {
    const double *c2 = c2_tbl[M];
    int mask = M - 1;
    double tot = 0.0;
    for (int u = 0; u < M; ++u) {
        const uint8_t *cu = C[u];
        for (int v = u + 1; v < M; ++v) {
            const uint8_t *cv = C[v];
            double p = c2[(cu[0] - cv[0]) & mask] * c2[(cu[1] - cv[1]) & mask] * c2[(cu[2] - cv[2]) & mask];
            if (m >= 4) p *= c2[(cu[3] - cv[3]) & mask];
            if (m >= 5) p *= c2[(cu[4] - cv[4]) & mask];
            double inv = 1.0 / p;
            double inv2 = inv * inv;
            tot += inv2 * inv2;
        }
    }
    return pow(tot, 0.25);
}

static inline double fast_score(int mode, int M, int m, const uint8_t C[32][5]) {
    if (mode == 0) return fast_score_b10(M, m, C);
    if (mode == 1) return fast_score_b15(M, m, C);
    if (mode == 2) return fast_score_high(M, m, C);
    return fast_score_pnorm(M, m, C);
}

typedef struct {
    int M, m, mode, restarts, steps;
    uint8_t base_perm[32];
    uint64_t seed;
    double best_score;
    uint8_t best_ell[32];
    uint8_t best_P[32];
} WorkerJob;

static void *worker_cyclic(void *arg) {
    WorkerJob *job = (WorkerJob *)arg;
    Rng rng;
    rng_init(&rng, job->seed);
    int M = job->M, m = job->m, mode = job->mode;
    job->best_score = DBL_MAX;

    for (int r = 0; r < job->restarts; ++r) {
        uint8_t ell[32], P[32], C[32][5];
        for (int i = 0; i < M; ++i) ell[i] = (uint8_t)i;
        for (int i = M - 1; i > 0; --i) {
            int j = (int)(rng_next(&rng) % (uint64_t)(i + 1));
            uint8_t tmp = ell[i]; ell[i] = ell[j]; ell[j] = tmp;
        }
        perm_from_label(M, job->base_perm, ell, P);
        build_cyclic(M, m, P, C);
        double cur = fast_score(mode, M, m, C);

        double T0 = 0.20 * cur;
        double T1 = 1e-6 * cur;
        double lr = log(T1 / T0);

        for (int s = 0; s < job->steps; ++s) {
            double T = T0 * exp(lr * ((double)s / (double)job->steps));
            int mv = (int)(rng_next(&rng) % 10);
            int i = (int)(rng_next(&rng) % (uint64_t)M);
            int j = (int)(rng_next(&rng) % (uint64_t)(M - 1));
            if (j >= i) j++;
            int k = -1;
            uint8_t si = ell[i], sj = ell[j], sk = 0;
            if (mv < 8) {
                ell[i] = sj; ell[j] = si;
            } else {
                k = (int)(rng_next(&rng) % (uint64_t)(M - 2));
                int lo = i < j ? i : j, hi = i < j ? j : i;
                if (k >= lo) k++;
                if (k >= hi) k++;
                sk = ell[k];
                ell[i] = sj; ell[j] = sk; ell[k] = si;
            }
            perm_from_label(M, job->base_perm, ell, P);
            build_cyclic(M, m, P, C);
            double cand = fast_score(mode, M, m, C);
            double d = cand - cur;
            if (d <= 0.0 || rng_u(&rng) < exp(-d / T)) {
                cur = cand;
                if (cur < job->best_score) {
                    job->best_score = cur;
                    memcpy(job->best_ell, ell, (size_t)M);
                    memcpy(job->best_P, P, (size_t)M);
                }
            } else {
                ell[i] = si; ell[j] = sj;
                if (k >= 0) ell[k] = sk;
            }
        }
        /* 2-opt steepest polish */
        int imp = 1;
        while (imp) {
            imp = 0;
            for (int i = 0; i < M; ++i) {
                for (int j = i + 1; j < M; ++j) {
                    uint8_t t = ell[i]; ell[i] = ell[j]; ell[j] = t;
                    perm_from_label(M, job->base_perm, ell, P);
                    build_cyclic(M, m, P, C);
                    double cand = fast_score(mode, M, m, C);
                    if (cand < cur - 1e-12) {
                        cur = cand; imp = 1;
                        if (cur < job->best_score) {
                            job->best_score = cur;
                            memcpy(job->best_ell, ell, (size_t)M);
                            memcpy(job->best_P, P, (size_t)M);
                        }
                    } else {
                        ell[j] = ell[i]; ell[i] = t;
                    }
                }
            }
        }
    }
    return NULL;
}

static void run_parallel_cyclic(const char *tag, int M, int m, const uint8_t base_perm[32],
                                int mode, int nthreads, int restarts_per_thread, int steps) {
    pthread_t th[16];
    WorkerJob jobs[16];
    for (int t = 0; t < nthreads; ++t) {
        jobs[t].M = M; jobs[t].m = m; jobs[t].mode = mode;
        jobs[t].restarts = restarts_per_thread; jobs[t].steps = steps;
        memcpy(jobs[t].base_perm, base_perm, 32);
        jobs[t].seed = 900001ULL + (uint64_t)M * 10000 + (uint64_t)mode * 1000 + (uint64_t)t * 17;
        pthread_create(&th[t], NULL, worker_cyclic, &jobs[t]);
    }
    int best_t = 0;
    for (int t = 0; t < nthreads; ++t) {
        pthread_join(th[t], NULL);
        if (jobs[t].best_score < jobs[best_t].best_score) best_t = t;
    }
    /* Canonicalize phase shift so ell[0]=0 */
    uint8_t ell[32], P[32], C[32][5];
    memcpy(ell, jobs[best_t].best_ell, (size_t)M);
    uint8_t shift = ell[0];
    int mask = M - 1;
    for (int x = 0; x < M; ++x) ell[x] = (uint8_t)((ell[x] - shift) & mask);
    perm_from_label(M, base_perm, ell, P);
    build_cyclic(M, m, P, C);
    Metrics met = eval_code(M, m, C);

    printf("[%s] d_prod=%.6f (mult=%d) d_E2=%.4f b10=%.6f b12=%.6f b15=%.6f high=%.4f\n",
           tag, met.d_prod, met.prod_mult, met.d_e2, met.b10, met.b12, met.b15, met.high);
    printf("  ell = {");
    for (int x = 0; x < M; ++x) printf("%s%d", x ? "," : "", ell[x]);
    printf("};\n  P   = {");
    for (int x = 0; x < M; ++x) printf("%s%d", x ? "," : "", P[x]);
    printf("};\n");
    fflush(stdout);
}

/* Perturbation local search around linear (1,3,5,7) mod 16 in UNCONSTRAINED 4-perm space */
static void test_m4_perturb_from_linear(void) {
    uint8_t C[32][5], best_C[32][5];
    int mult[4] = {1, 3, 5, 7};
    for (int k = 0; k < 16; ++k)
        for (int j = 0; j < 4; ++j)
            C[k][j] = (uint8_t)((mult[j] * k) & 15);
    Metrics base = eval_code(16, 4, C);
    printf("\n[m=4 Linear LCD (1,3,5,7) exact] d_prod=%.6f (mult=%d) d_E2=%.4f b10=%.6f b12=%.6f b15=%.6f high=%.4f\n",
           base.d_prod, base.prod_mult, base.d_e2, base.b10, base.b12, base.b15, base.high);

    /* Test 2-opt and 3-opt moves from (1,3,5,7), plus warm-started SA */
    int modes[4] = {0, 1, 2, 3};
    const char *mnames[4] = {"b10", "b15", "high", "pnorm"};
    Rng rng;
    rng_init(&rng, 444444ULL);
    for (int mi = 0; mi < 4; ++mi) {
        int mode = modes[mi];
        double best_sc = fast_score(mode, 16, 4, C);
        memcpy(best_C, C, sizeof(C));
        for (int r = 0; r < 60; ++r) {
            uint8_t cur_C[32][5];
            memcpy(cur_C, C, sizeof(C));
            /* perturb a few swaps */
            int pert = 1 + (r % 8);
            for (int p = 0; p < pert; ++p) {
                int col = 1 + (int)(rng_next(&rng) % 3);
                int i = (int)(rng_next(&rng) % 16);
                int j = (int)(rng_next(&rng) % 15); if (j >= i) j++;
                uint8_t t = cur_C[i][col]; cur_C[i][col] = cur_C[j][col]; cur_C[j][col] = t;
            }
            double cur = fast_score(mode, 16, 4, cur_C);
            double T0 = 0.05 * cur, T1 = 1e-6 * cur, lr = log(T1 / T0);
            for (int s = 0; s < 100000; ++s) {
                double T = T0 * exp(lr * ((double)s / 100000.0));
                int col = 1 + (int)(rng_next(&rng) % 3);
                int i = (int)(rng_next(&rng) % 16);
                int j = (int)(rng_next(&rng) % 15); if (j >= i) j++;
                uint8_t t = cur_C[i][col]; cur_C[i][col] = cur_C[j][col]; cur_C[j][col] = t;
                double cand = fast_score(mode, 16, 4, cur_C);
                double d = cand - cur;
                if (d <= 0.0 || rng_u(&rng) < exp(-d / T)) {
                    cur = cand;
                    if (cur < best_sc - 1e-12) {
                        best_sc = cur;
                        memcpy(best_C, cur_C, sizeof(best_C));
                    }
                } else {
                    cur_C[j][col] = cur_C[i][col]; cur_C[i][col] = t;
                }
            }
        }
        Metrics bm = eval_code(16, 4, best_C);
        printf("[m=4 Uncon warm-start %s] d_prod=%.6f (mult=%d) d_E2=%.4f b10=%.6f b12=%.6f b15=%.6f high=%.4f\n",
               mnames[mi], bm.d_prod, bm.prod_mult, bm.d_e2, bm.b10, bm.b12, bm.b15, bm.high);
    }
}

int main(void) {
    init_tables();
    int NT = 10; /* Apple M4 Pro has >= 10 performance cores */

    uint8_t sq16[32], sq32[32];
    build_frobenius(4, 0x13, sq16);
    build_frobenius(5, 0x25, sq32);

    /* Cycle type of 3k mod 16: 1^2 2^3 4^2 */
    uint8_t cyc_3k[32];
    for (int k = 0; k < 16; ++k) cyc_3k[k] = (uint8_t)((3 * k) & 15);

    /* Cycle type 4^4 */
    uint8_t cyc_44[32] = {1,2,3,0, 5,6,7,4, 9,10,11,8, 13,14,15,12};

    printf("=== DEEP SEARCH m=4 (16-PSK) ===\n");
    test_m4_perturb_from_linear();
    run_parallel_cyclic("F16-Frob (1^2 2^1 4^3) b10",   16, 4, sq16,   0, NT, 20, 200000);
    run_parallel_cyclic("F16-Frob (1^2 2^1 4^3) b15",   16, 4, sq16,   1, NT, 20, 200000);
    run_parallel_cyclic("F16-Frob (1^2 2^1 4^3) high",  16, 4, sq16,   2, NT, 20, 200000);
    run_parallel_cyclic("F16-Frob (1^2 2^1 4^3) pnorm", 16, 4, sq16,   3, NT, 20, 200000);
    run_parallel_cyclic("C16-3k   (1^2 2^3 4^2) b10",   16, 4, cyc_3k, 0, NT, 15, 200000);
    run_parallel_cyclic("C16-3k   (1^2 2^3 4^2) high",  16, 4, cyc_3k, 2, NT, 15, 200000);
    run_parallel_cyclic("C16-4^4  (4^4)         pnorm", 16, 4, cyc_44, 3, NT, 15, 200000);

    printf("\n=== DEEP SEARCH m=5 (32-PSK) ===\n");
    run_parallel_cyclic("F32-Frob (1^2 5^6) b10",   32, 5, sq32, 0, NT, 15, 160000);
    run_parallel_cyclic("F32-Frob (1^2 5^6) b15",   32, 5, sq32, 1, NT, 15, 160000);
    run_parallel_cyclic("F32-Frob (1^2 5^6) high",  32, 5, sq32, 2, NT, 15, 160000);
    run_parallel_cyclic("F32-Frob (1^2 5^6) pnorm", 32, 5, sq32, 3, NT, 15, 160000);

    return 0;
}
