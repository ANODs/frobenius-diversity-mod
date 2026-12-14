/*
 * Exhaustive linear baseline enumeration + multi-start SA/local search for
 * Frobenius-cyclic, general cyclic, and unconstrained permutation M-PSK codes
 * for m=3 (8-PSK), m=4 (16-PSK), and m=5 (32-PSK).
 *
 * Compile: cc -std=c99 -O3 -Wall -Wextra -Werror search_f16_f32.c -lm -o search_f16_f32
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <float.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* Deterministic splitmix64 + xoshiro256** PRNG */
static uint64_t rng_s[4];

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(uint64_t seed) {
    for (int i = 0; i < 4; ++i) rng_s[i] = splitmix64(&seed);
}

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_next(void) {
    const uint64_t res = rotl64(rng_s[1] * 5, 7) * 9;
    const uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0];
    rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2];
    rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t;
    rng_s[3] = rotl64(rng_s[3], 45);
    return res;
}

static inline double rng_uniform(void) {
    return (double)(rng_next() >> 11) * (1.0 / 9007199254740992.0);
}

/* Precomputed chord^2 tables */
static double chord2_tbl[33][32];
static double w10_tbl[33][32]; /* 1 / (1 + 2.5 * D)  at Eb/N0 = 10 dB (gamma=10) */
static double w15_tbl[33][32]; /* 1 / (1 + 7.90569415 * D) at Eb/N0 = 15 dB */
static double w12_tbl[33][32]; /* 1 / (1 + 3.96223298 * D) at Eb/N0 = 12 dB */

static void init_tables(void) {
    double g10 = pow(10.0, 10.0 / 10.0) / 4.0;
    double g12 = pow(10.0, 12.0 / 10.0) / 4.0;
    double g15 = pow(10.0, 15.0 / 10.0) / 4.0;
    int Ms[3] = {8, 16, 32};
    for (int idx = 0; idx < 3; ++idx) {
        int M = Ms[idx];
        for (int d = 0; d < M; ++d) {
            double s = sin(M_PI * (double)d / (double)M);
            double c2 = 4.0 * s * s;
            if (d == 0) c2 = 0.0;
            chord2_tbl[M][d] = c2;
            w10_tbl[M][d] = 1.0 / (1.0 + g10 * c2);
            w12_tbl[M][d] = 1.0 / (1.0 + g12 * c2);
            w15_tbl[M][d] = 1.0 / (1.0 + g15 * c2);
        }
    }
}

/* GF(2^m) Frobenius squaring map */
static int gf_mul(int a, int b, int m, int poly) {
    int res = 0;
    for (int i = 0; i < m; ++i) {
        if ((b >> i) & 1) res ^= (a << i);
    }
    for (int i = 2 * m - 2; i >= m; --i) {
        if ((res >> i) & 1) res ^= (poly << (i - m));
    }
    return res;
}

static void build_frobenius(int m, int poly, uint8_t sq[32]) {
    int M = 1 << m;
    for (int x = 0; x < M; ++x) {
        sq[x] = (uint8_t)gf_mul(x, x, m, poly);
    }
}

typedef struct {
    double d_prod;
    double d_e2;
    double bound10;
    double bound12;
    double bound15;
    double high_snr; /* sum of 1/prod if full diversity, else 1e30 */
    int min_hamming;
    int prod_mult;   /* number of pairs achieving within 1e-9 of d_prod */
} Metrics;

/* Evaluate an M x m phase index codebook C[u][j] in {0..M-1} */
static Metrics eval_code(int M, int m, const uint8_t C[32][5]) {
    Metrics r;
    r.d_prod = DBL_MAX;
    r.d_e2 = DBL_MAX;
    r.bound10 = 0.0;
    r.bound12 = 0.0;
    r.bound15 = 0.0;
    r.high_snr = 0.0;
    r.min_hamming = m;
    r.prod_mult = 0;

    const double *c2 = chord2_tbl[M];
    const double *w10 = w10_tbl[M];
    const double *w12 = w12_tbl[M];
    const double *w15 = w15_tbl[M];
    int mask = M - 1;

    for (int u = 0; u < M; ++u) {
        for (int v = u + 1; v < M; ++v) {
            double prod = 1.0, sum = 0.0, b10 = 1.0, b12 = 1.0, b15 = 1.0;
            int ham = 0;
            for (int j = 0; j < m; ++j) {
                int d = (C[u][j] - C[v][j]) & mask;
                if (d != 0) ham++;
                prod *= c2[d];
                sum += c2[d];
                b10 *= w10[d];
                b12 *= w12[d];
                b15 *= w15[d];
            }
            if (ham < r.min_hamming) r.min_hamming = ham;
            if (prod < r.d_prod - 1e-11) {
                r.d_prod = prod;
                r.prod_mult = 1;
            } else if (fabs(prod - r.d_prod) <= 1e-11) {
                r.prod_mult++;
            }
            if (sum < r.d_e2) r.d_e2 = sum;
            r.bound10 += b10;
            r.bound12 += b12;
            r.bound15 += b15;
            if (prod > 1e-15) r.high_snr += 1.0 / prod;
            else r.high_snr = 1e30;
        }
    }
    return r;
}

/* Build cyclic codebook C[k][j] = P^j(k) from permutation P */
static void build_cyclic_code(int M, int m, const uint8_t P[32], uint8_t C[32][5]) {
    for (int k = 0; k < M; ++k) {
        uint8_t cur = (uint8_t)k;
        for (int j = 0; j < m; ++j) {
            C[k][j] = cur;
            cur = P[cur];
        }
    }
}

/* Build P = ell o sq o ell^{-1} from bijection ell[x] in {0..M-1} */
static void perm_from_label(int M, const uint8_t sq[32], const uint8_t ell[32], uint8_t P[32]) {
    uint8_t inv[32];
    for (int x = 0; x < M; ++x) inv[ell[x]] = (uint8_t)x;
    for (int k = 0; k < M; ++k) P[k] = ell[sq[inv[k]]];
}

/* Build linear code C[k][j] = (a[j] * k) % M */
static void build_linear_code(int M, int m, const int a[5], uint8_t C[32][5]) {
    int mask = M - 1;
    for (int k = 0; k < M; ++k) {
        for (int j = 0; j < m; ++j) {
            C[k][j] = (uint8_t)((a[j] * k) & mask);
        }
    }
}

/* Canonicalize linear multiplier tuple a[0..m-1] mod M under:
 * - channel permutation
 * - sign flip a_j -> -a_j mod M (chord distance invariant)
 * - message relabeling k -> u*k mod M for odd u
 */
static void canon_linear(int M, int m, const int in[5], int out[5]) {
    int mask = M - 1;
    int half = M / 2;
    int best[5];
    for (int j = 0; j < m; ++j) best[j] = M;
    for (int u = 1; u < M; u += 2) {
        int tmp[5];
        for (int j = 0; j < m; ++j) {
            int v = (in[j] * u) & mask;
            if (v > half) v = M - v;
            tmp[j] = v;
        }
        /* insertion sort */
        for (int i = 1; i < m; ++i) {
            int key = tmp[i], k = i - 1;
            while (k >= 0 && tmp[k] > key) { tmp[k + 1] = tmp[k]; k--; }
            tmp[k + 1] = key;
        }
        int less = 0;
        for (int j = 0; j < m; ++j) {
            if (tmp[j] < best[j]) { less = 1; break; }
            if (tmp[j] > best[j]) { less = 0; break; }
        }
        if (less) memcpy(best, tmp, sizeof(best));
    }
    memcpy(out, best, sizeof(best));
}

typedef struct {
    int a[5];
    int proper;
    Metrics met;
} LinearEntry;

static int cmp_bound10(const void *p1, const void *p2) {
    const LinearEntry *a = (const LinearEntry *)p1;
    const LinearEntry *b = (const LinearEntry *)p2;
    if (a->met.bound10 < b->met.bound10) return -1;
    if (a->met.bound10 > b->met.bound10) return 1;
    return 0;
}

static int cmp_dprod_desc(const void *p1, const void *p2) {
    const LinearEntry *a = (const LinearEntry *)p1;
    const LinearEntry *b = (const LinearEntry *)p2;
    if (a->met.d_prod > b->met.d_prod + 1e-11) return -1;
    if (a->met.d_prod < b->met.d_prod - 1e-11) return 1;
    if (a->met.bound15 < b->met.bound15) return -1;
    if (a->met.bound15 > b->met.bound15) return 1;
    return 0;
}

static void enumerate_linear(int M, int m) {
    int half = M / 2;
    int cap = 20000;
    LinearEntry *list = malloc((size_t)cap * sizeof(LinearEntry));
    int count = 0;

    /* Enumerate 1 <= a[0] <= a[1] <= ... <= a[m-1] <= half, with at least one odd */
    int a[5] = {1, 1, 1, 1, 1};
    while (1) {
        int has_odd = 0, all_odd = 1;
        for (int j = 0; j < m; ++j) {
            if (a[j] & 1) has_odd = 1;
            else all_odd = 0;
        }
        if (has_odd) {
            int c[5];
            canon_linear(M, m, a, c);
            int dup = 0;
            for (int i = 0; i < count; ++i) {
                if (memcmp(list[i].a, c, (size_t)m * sizeof(int)) == 0) {
                    dup = 1; break;
                }
            }
            if (!dup) {
                uint8_t C[32][5];
                build_linear_code(M, m, c, C);
                memcpy(list[count].a, c, (size_t)m * sizeof(int));
                list[count].proper = all_odd;
                list[count].met = eval_code(M, m, C);
                count++;
            }
        }
        /* increment non-decreasing tuple */
        int pos = m - 1;
        while (pos >= 0 && a[pos] == half) pos--;
        if (pos < 0) break;
        a[pos]++;
        for (int k = pos + 1; k < m; ++k) a[k] = a[pos];
    }

    int proper_cnt = 0;
    for (int i = 0; i < count; ++i) if (list[i].proper) proper_cnt++;
    printf("\n=== LINEAR CODES m=%d (M=%d): %d total classes (%d proper LCD, %d improper) ===\n",
           m, M, count, proper_cnt, count - proper_cnt);

    qsort(list, (size_t)count, sizeof(LinearEntry), cmp_bound10);
    printf("Top 5 ALL linear (by Chernoff bound @ 10 dB):\n");
    for (int i = 0; i < count && i < 5; ++i) {
        printf("  (");
        for (int j = 0; j < m; ++j) printf("%s%d", j ? "," : "", list[i].a[j]);
        printf(") [%s] div=%d d_prod=%.6f (mult=%d) d_E2=%.4f b10=%.6f b12=%.6f b15=%.6f high=%.4f\n",
               list[i].proper ? "LCD" : "IMP", list[i].met.min_hamming,
               list[i].met.d_prod, list[i].met.prod_mult, list[i].met.d_e2,
               list[i].met.bound10, list[i].met.bound12, list[i].met.bound15, list[i].met.high_snr);
    }

    qsort(list, (size_t)count, sizeof(LinearEntry), cmp_dprod_desc);
    printf("Top 5 PROPER LCD (by max d_prod, tie-break b15):\n");
    int shown = 0;
    for (int i = 0; i < count && shown < 5; ++i) {
        if (!list[i].proper) continue;
        printf("  (");
        for (int j = 0; j < m; ++j) printf("%s%d", j ? "," : "", list[i].a[j]);
        printf(") [LCD] div=%d d_prod=%.6f (mult=%d) d_E2=%.4f b10=%.6f b12=%.6f b15=%.6f high=%.4f\n",
               list[i].met.min_hamming, list[i].met.d_prod, list[i].met.prod_mult, list[i].met.d_e2,
               list[i].met.bound10, list[i].met.bound12, list[i].met.bound15, list[i].met.high_snr);
        shown++;
    }
    free(list);
}

/* Objective modes:
 * 0 = minimize bound10
 * 1 = minimize bound15
 * 2 = maximize d_prod (tie-break minimize high_snr / bound15)
 */
static double obj_score(const Metrics *met, int mode) {
    if (mode == 0) return met->bound10;
    if (mode == 1) return met->bound15;
    if (mode == 2) return -met->d_prod + 1e-4 * met->bound15;
    return met->bound12;
}

/* Search over cyclic permutations conjugate to base_perm (e.g. Frobenius sq or cycle-type 4^4) */
static void search_conjugate_cyclic(int M, int m, const char *label, const uint8_t base_perm[32],
                                    int mode, int restarts, int steps_per_restart,
                                    uint8_t out_ell[32], uint8_t out_P[32], Metrics *out_met) {
    double global_best_score = DBL_MAX;
    uint8_t best_ell[32], best_P[32];
    Metrics best_met;
    memset(&best_met, 0, sizeof(best_met));

    for (int r = 0; r < restarts; ++r) {
        uint8_t ell[32], P[32], C[32][5];
        for (int i = 0; i < M; ++i) ell[i] = (uint8_t)i;
        /* Fisher-Yates shuffle */
        for (int i = M - 1; i > 0; --i) {
            int j = (int)(rng_next() % (uint64_t)(i + 1));
            uint8_t tmp = ell[i]; ell[i] = ell[j]; ell[j] = tmp;
        }
        perm_from_label(M, base_perm, ell, P);
        build_cyclic_code(M, m, P, C);
        Metrics cur_met = eval_code(M, m, C);
        double cur_score = obj_score(&cur_met, mode);

        double T0 = (mode == 2) ? 0.5 : (0.15 * cur_score);
        double T1 = (mode == 2) ? 1e-5 : (1e-6 * cur_score);
        double log_ratio = log(T1 / T0);

        for (int step = 0; step < steps_per_restart; ++step) {
            double frac = (double)step / (double)steps_per_restart;
            double T = T0 * exp(log_ratio * frac);

            /* Move: swap two entries of ell (or 3-cycle 20% of the time) */
            int move_type = (int)(rng_next() % 10);
            int i = (int)(rng_next() % (uint64_t)M);
            int j = (int)(rng_next() % (uint64_t)(M - 1));
            if (j >= i) j++;
            int k = -1;
            uint8_t si = ell[i], sj = ell[j], sk = 0;

            if (move_type < 8) {
                ell[i] = sj; ell[j] = si;
            } else {
                k = (int)(rng_next() % (uint64_t)(M - 2));
                if (k >= (i < j ? i : j)) k++;
                if (k >= (i < j ? j : i)) k++;
                sk = ell[k];
                ell[i] = sj; ell[j] = sk; ell[k] = si;
            }

            perm_from_label(M, base_perm, ell, P);
            build_cyclic_code(M, m, P, C);
            Metrics cand_met = eval_code(M, m, C);
            double cand_score = obj_score(&cand_met, mode);
            double delta = cand_score - cur_score;

            if (delta <= 0.0 || rng_uniform() < exp(-delta / T)) {
                cur_score = cand_score;
                cur_met = cand_met;
                if (cur_score < global_best_score) {
                    global_best_score = cur_score;
                    best_met = cur_met;
                    memcpy(best_ell, ell, (size_t)M);
                    memcpy(best_P, P, (size_t)M);
                }
            } else {
                ell[i] = si; ell[j] = sj;
                if (k >= 0) ell[k] = sk;
            }
        }

        /* Steepest-descent 2-opt polish on the final state of this restart */
        int improved = 1;
        while (improved) {
            improved = 0;
            for (int i = 0; i < M; ++i) {
                for (int j = i + 1; j < M; ++j) {
                    uint8_t tmp = ell[i]; ell[i] = ell[j]; ell[j] = tmp;
                    perm_from_label(M, base_perm, ell, P);
                    build_cyclic_code(M, m, P, C);
                    Metrics cand_met = eval_code(M, m, C);
                    double cand_score = obj_score(&cand_met, mode);
                    if (cand_score < cur_score - 1e-12) {
                        cur_score = cand_score;
                        cur_met = cand_met;
                        improved = 1;
                        if (cur_score < global_best_score) {
                            global_best_score = cur_score;
                            best_met = cur_met;
                            memcpy(best_ell, ell, (size_t)M);
                            memcpy(best_P, P, (size_t)M);
                        }
                    } else {
                        ell[j] = ell[i]; ell[i] = tmp;
                    }
                }
            }
        }
    }

    /* Canonicalize phase rotation so ell[0] = 0 (for Frobenius, fixes 0 -> phase 0) */
    uint8_t shift = best_ell[0];
    int mask = M - 1;
    for (int x = 0; x < M; ++x) best_ell[x] = (uint8_t)((best_ell[x] - shift) & mask);
    perm_from_label(M, base_perm, best_ell, best_P);
    uint8_t C[32][5];
    build_cyclic_code(M, m, best_P, C);
    best_met = eval_code(M, m, C);

    memcpy(out_ell, best_ell, (size_t)M);
    memcpy(out_P, best_P, (size_t)M);
    *out_met = best_met;

    printf("  [%s | mode=%d] d_prod=%.6f (mult=%d) d_E2=%.4f b10=%.6f b12=%.6f b15=%.6f high=%.4f\n",
           label, mode, best_met.d_prod, best_met.prod_mult, best_met.d_e2,
           best_met.bound10, best_met.bound12, best_met.bound15, best_met.high_snr);
    printf("    ell = [");
    for (int x = 0; x < M; ++x) printf("%s%d", x ? "," : "", best_ell[x]);
    printf("]\n    P   = [");
    for (int x = 0; x < M; ++x) printf("%s%d", x ? "," : "", best_P[x]);
    printf("]\n");
}

/* Search unconstrained m-permutation codebooks (I, P_1, ..., P_{m-1}) */
static void search_unconstrained(int M, int m, const char *label, int mode,
                                 int restarts, int steps_per_restart) {
    double global_best = DBL_MAX;
    Metrics best_met;
    memset(&best_met, 0, sizeof(best_met));
    uint8_t best_C[32][5];

    for (int r = 0; r < restarts; ++r) {
        uint8_t C[32][5];
        for (int k = 0; k < M; ++k) C[k][0] = (uint8_t)k;
        for (int j = 1; j < m; ++j) {
            for (int k = 0; k < M; ++k) C[k][j] = (uint8_t)k;
            for (int i = M - 1; i > 0; --i) {
                int s = (int)(rng_next() % (uint64_t)(i + 1));
                uint8_t tmp = C[i][j]; C[i][j] = C[s][j]; C[s][j] = tmp;
            }
        }
        Metrics cur_met = eval_code(M, m, C);
        double cur_score = obj_score(&cur_met, mode);
        double T0 = (mode == 2) ? 0.5 : (0.15 * cur_score);
        double T1 = (mode == 2) ? 1e-5 : (1e-6 * cur_score);
        double log_ratio = log(T1 / T0);

        for (int step = 0; step < steps_per_restart; ++step) {
            double T = T0 * exp(log_ratio * (double)step / (double)steps_per_restart);
            int col = 1 + (int)(rng_next() % (uint64_t)(m - 1));
            int i = (int)(rng_next() % (uint64_t)M);
            int j = (int)(rng_next() % (uint64_t)(M - 1));
            if (j >= i) j++;
            uint8_t tmp = C[i][col]; C[i][col] = C[j][col]; C[j][col] = tmp;

            Metrics cand_met = eval_code(M, m, C);
            double cand_score = obj_score(&cand_met, mode);
            double delta = cand_score - cur_score;
            if (delta <= 0.0 || rng_uniform() < exp(-delta / T)) {
                cur_score = cand_score;
                cur_met = cand_met;
                if (cur_score < global_best) {
                    global_best = cur_score;
                    best_met = cur_met;
                    memcpy(best_C, C, sizeof(best_C));
                }
            } else {
                C[j][col] = C[i][col]; C[i][col] = tmp;
            }
        }
    }
    printf("  [%s | mode=%d] d_prod=%.6f (mult=%d) d_E2=%.4f b10=%.6f b12=%.6f b15=%.6f high=%.4f\n",
           label, mode, best_met.d_prod, best_met.prod_mult, best_met.d_e2,
           best_met.bound10, best_met.bound12, best_met.bound15, best_met.high_snr);
}

int main(void) {
    init_tables();
    rng_seed(20261214ULL);

    /* 1. Verify m = 3 (F_8, 8-PSK) */
    enumerate_linear(8, 3);
    {
        uint8_t P8[32] = {0, 2, 5, 7, 3, 1, 6, 4};
        uint8_t C8[32][5];
        build_cyclic_code(8, 3, P8, C8);
        Metrics m8 = eval_code(8, 3, C8);
        printf("  [F8 Frobenius known] d_prod=%.6f (mult=%d) d_E2=%.4f b10=%.6f b12=%.6f b15=%.6f high=%.4f\n",
               m8.d_prod, m8.prod_mult, m8.d_e2, m8.bound10, m8.bound12, m8.bound15, m8.high_snr);
    }

    /* 2. Extension m = 4 (F_16, 16-PSK) */
    enumerate_linear(16, 4);
    {
        uint8_t sq16[32];
        build_frobenius(4, 0x13, sq16); /* t^4 + t + 1 */
        /* Also test cycle type 4^4 (fixed-point-free order-4 cyclic) */
        uint8_t cyc44[32] = {1,2,3,0, 5,6,7,4, 9,10,11,8, 13,14,15,12};
        uint8_t ell[32], P[32];
        Metrics met;
        printf("\n--- Searching m=4 (M=16) Frobenius (1^2 2^1 4^3) ---\n");
        search_conjugate_cyclic(16, 4, "F16-Frob-b10", sq16, 0, 80, 120000, ell, P, &met);
        search_conjugate_cyclic(16, 4, "F16-Frob-b15", sq16, 1, 80, 120000, ell, P, &met);
        search_conjugate_cyclic(16, 4, "F16-Frob-maxprod", sq16, 2, 80, 120000, ell, P, &met);

        printf("\n--- Searching m=4 (M=16) Non-Frobenius cyclic 4^4 ---\n");
        search_conjugate_cyclic(16, 4, "C16-4^4-b10", cyc44, 0, 60, 120000, ell, P, &met);
        search_conjugate_cyclic(16, 4, "C16-4^4-maxprod", cyc44, 2, 60, 120000, ell, P, &met);

        printf("\n--- Searching m=4 (M=16) Unconstrained 4-perm ---\n");
        search_unconstrained(16, 4, "Uncon16-b10", 0, 40, 150000);
        search_unconstrained(16, 4, "Uncon16-maxprod", 2, 40, 150000);
    }

    /* 3. Extension m = 5 (F_32, 32-PSK) */
    enumerate_linear(32, 5);
    {
        uint8_t sq32[32];
        build_frobenius(5, 0x25, sq32); /* t^5 + t^2 + 1 */
        uint8_t ell[32], P[32];
        Metrics met;
        printf("\n--- Searching m=5 (M=32) Frobenius (1^2 5^6) ---\n");
        search_conjugate_cyclic(32, 5, "F32-Frob-b10", sq32, 0, 40, 80000, ell, P, &met);
        search_conjugate_cyclic(32, 5, "F32-Frob-b15", sq32, 1, 40, 80000, ell, P, &met);
        search_conjugate_cyclic(32, 5, "F32-Frob-maxprod", sq32, 2, 40, 80000, ell, P, &met);

        printf("\n--- Searching m=5 (M=32) Unconstrained 5-perm ---\n");
        search_unconstrained(32, 5, "Uncon32-b10", 0, 20, 100000);
        search_unconstrained(32, 5, "Uncon32-maxprod", 2, 20, 100000);
    }

    return 0;
}
