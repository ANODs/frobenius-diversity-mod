/*
 * High-speed multi-threaded C99 Monte Carlo simulator for Frobenius-Cyclic
 * Diversity Modulation (m=3, 4, 5) vs ALL best linear baselines (proper LCD
 * and improper), Repetition QPSK, Uncoded BPSK, and Bayer-Fluckiger-Oggier-
 * Viterbo (BOV) algebraic lattice rotations (equal mean & equal peak power).
 *
 * Outputs:
 *   results/mc_rayleigh_m3.csv, mc_rayleigh_m4.csv, mc_rayleigh_m5.csv
 *   results/mc_impairments.csv (Rician, Correlated, Phase jitter, MMSE pilot est)
 *   results/mc_energy_thresholds.csv (Exact 1% and 0.1% BLER required Eb/N0 in dB)
 *
 * Compile: cc -std=c99 -O3 -Wall -Wextra -Werror -pthread sim_rayleigh.c -lm -o sim_rayleigh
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

typedef struct { float re, im; } cpxf;

typedef struct { uint64_t s[4]; int has_spare; double spare; } Rng;

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_init(Rng *r, uint64_t seed) {
    for (int i = 0; i < 4; ++i) r->s[i] = splitmix64(&seed);
    r->has_spare = 0; r->spare = 0.0;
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
    return (double)((rng_next(r) >> 11) + 1ULL) * (1.0 / 9007199254740993.0);
}

static inline double rng_normal(Rng *r) {
    if (r->has_spare) { r->has_spare = 0; return r->spare; }
    double u1 = rng_u(r), u2 = rng_u(r);
    double mag = sqrt(-2.0 * log(u1));
    double ang = 2.0 * M_PI * u2;
    r->spare = mag * sin(ang);
    r->has_spare = 1;
    return mag * cos(ang);
}

static inline cpxf rng_cn(Rng *r) {
    const float inv_sq2 = 0.70710678118654752f;
    cpxf z = { (float)rng_normal(r) * inv_sq2, (float)rng_normal(r) * inv_sq2 };
    return z;
}

#define MAX_SCHEMES 12
#define MAX_M 32
#define MAX_DIM 5

typedef struct {
    char name[32];
    int M, m;
    int is_const_env; /* 1 if |s|^2 = 1 for all symbols */
    cpxf code[MAX_M][MAX_DIM];
    float norm2[MAX_M][MAX_DIM]; /* |code[k][j]|^2 */
} Scheme;

static void build_psk_perm_scheme(Scheme *sc, const char *name, int M, int m, const uint8_t P[32]) {
    memset(sc, 0, sizeof(*sc));
    strncpy(sc->name, name, sizeof(sc->name) - 1);
    sc->M = M; sc->m = m; sc->is_const_env = 1;
    for (int k = 0; k < M; ++k) {
        uint8_t cur = (uint8_t)k;
        for (int j = 0; j < m; ++j) {
            double ang = 2.0 * M_PI * (double)cur / (double)M;
            sc->code[k][j].re = (float)cos(ang);
            sc->code[k][j].im = (float)sin(ang);
            sc->norm2[k][j] = 1.0f;
            cur = P[cur];
        }
    }
}

static void build_psk_linear_scheme(Scheme *sc, const char *name, int M, int m, const int mult[5]) {
    memset(sc, 0, sizeof(*sc));
    strncpy(sc->name, name, sizeof(sc->name) - 1);
    sc->M = M; sc->m = m; sc->is_const_env = 1;
    int mask = M - 1;
    for (int k = 0; k < M; ++k) {
        for (int j = 0; j < m; ++j) {
            int idx = (mult[j] * k) & mask;
            double ang = 2.0 * M_PI * (double)idx / (double)M;
            sc->code[k][j].re = (float)cos(ang);
            sc->code[k][j].im = (float)sin(ang);
            sc->norm2[k][j] = 1.0f;
        }
    }
}

static void build_uncoded_bpsk(Scheme *sc, const char *name, int m) {
    memset(sc, 0, sizeof(*sc));
    strncpy(sc->name, name, sizeof(sc->name) - 1);
    sc->M = 1 << m; sc->m = m; sc->is_const_env = 1;
    for (int k = 0; k < sc->M; ++k) {
        for (int j = 0; j < m; ++j) {
            sc->code[k][j].re = ((k >> j) & 1) ? -1.0f : 1.0f;
            sc->code[k][j].im = 0.0f;
            sc->norm2[k][j] = 1.0f;
        }
    }
}

static void build_rep2_qpsk_m4(Scheme *sc, const char *name) {
    memset(sc, 0, sizeof(*sc));
    strncpy(sc->name, name, sizeof(sc->name) - 1);
    sc->M = 16; sc->m = 4; sc->is_const_env = 1;
    const float q = 0.70710678118654752f;
    for (int k = 0; k < 16; ++k) {
        cpxf s0 = { ((k & 1) ? -q : q), ((k & 2) ? -q : q) };
        cpxf s1 = { ((k & 4) ? -q : q), ((k & 8) ? -q : q) };
        sc->code[k][0] = s0; sc->code[k][1] = s0;
        sc->code[k][2] = s1; sc->code[k][3] = s1;
        for (int j = 0; j < 4; ++j) sc->norm2[k][j] = 1.0f;
    }
}

static void build_real_bov(Scheme *sc, const char *name, int m, const double R[5][5], int peak_norm) {
    memset(sc, 0, sizeof(*sc));
    strncpy(sc->name, name, sizeof(sc->name) - 1);
    sc->M = 1 << m; sc->m = m; sc->is_const_env = 0;
    double max_amp = 0.0;
    for (int k = 0; k < sc->M; ++k) {
        double b[5];
        for (int j = 0; j < m; ++j) b[j] = ((k >> j) & 1) ? -1.0 : 1.0;
        for (int i = 0; i < m; ++i) {
            double v = 0.0;
            for (int j = 0; j < m; ++j) v += R[i][j] * b[j];
            sc->code[k][i].re = (float)v;
            sc->code[k][i].im = 0.0f;
            if (fabs(v) > max_amp) max_amp = fabs(v);
        }
    }
    double scale = peak_norm ? (1.0 / max_amp) : 1.0;
    for (int k = 0; k < sc->M; ++k) {
        for (int i = 0; i < m; ++i) {
            sc->code[k][i].re = (float)(sc->code[k][i].re * scale);
            sc->norm2[k][i] = sc->code[k][i].re * sc->code[k][i].re;
        }
    }
}

/* Complex 2x2 Golden-rotated QPSK repeated twice (m=4, 1 bit/s/Hz, div 4) */
static void build_golden_qpsk_m4(Scheme *sc, const char *name, int peak_norm) {
    memset(sc, 0, sizeof(*sc));
    strncpy(sc->name, name, sizeof(sc->name) - 1);
    sc->M = 16; sc->m = 4; sc->is_const_env = 0;
    double th = (1.0 + sqrt(5.0)) / 2.0;
    double thb = (1.0 - sqrt(5.0)) / 2.0;
    double inv_s5 = 1.0 / sqrt(5.0);
    double u_re[2][2] = { { 1.0 * inv_s5, th * inv_s5 }, { 1.0 * inv_s5, thb * inv_s5 } };
    double u_im[2][2] = { { (1.0 - th) * inv_s5, (1.0 - th) * th * inv_s5 },
                          { (1.0 - thb) * inv_s5, (1.0 - thb) * thb * inv_s5 } };
    double q = 1.0 / sqrt(2.0);
    double max_amp = 0.0;
    for (int k = 0; k < 16; ++k) {
        double qr[2] = { ((k & 1) ? -q : q), ((k & 4) ? -q : q) };
        double qi[2] = { ((k & 2) ? -q : q), ((k & 8) ? -q : q) };
        for (int i = 0; i < 2; ++i) {
            double re = 0.0, im = 0.0;
            for (int j = 0; j < 2; ++j) {
                re += u_re[i][j] * qr[j] - u_im[i][j] * qi[j];
                im += u_re[i][j] * qi[j] + u_im[i][j] * qr[j];
            }
            sc->code[k][i].re = (float)re; sc->code[k][i].im = (float)im;
            sc->code[k][i + 2] = sc->code[k][i];
            double amp = sqrt(re * re + im * im);
            if (amp > max_amp) max_amp = amp;
        }
    }
    double scale = peak_norm ? (1.0 / max_amp) : 1.0;
    for (int k = 0; k < 16; ++k) {
        for (int j = 0; j < 4; ++j) {
            sc->code[k][j].re = (float)(sc->code[k][j].re * scale);
            sc->code[k][j].im = (float)(sc->code[k][j].im * scale);
            sc->norm2[k][j] = sc->code[k][j].re * sc->code[k][j].re + sc->code[k][j].im * sc->code[k][j].im;
        }
    }
}

/* Channel models */
enum {
    CH_RAYLEIGH = 0,
    CH_RICIAN = 1,
    CH_CORR = 2,
    CH_PHASE_JITTER = 3,
    CH_MMSE_PILOT = 4
};

typedef struct {
    int n_schemes;
    const Scheme *schemes;
    int ref_idx; /* reference scheme index for paired SE */
    int ch_type;
    double snr_db;
    double param; /* K_dB for Rician, rho for Corr, sigma_deg for Phase jitter, pilot_ratio for MMSE */
    int64_t blocks;
    uint64_t seed;
    int64_t errors[MAX_SCHEMES];
    int64_t discord[MAX_SCHEMES];
} SimJob;

static void *sim_worker(void *arg) {
    SimJob *job = (SimJob *)arg;
    Rng rng;
    rng_init(&rng, job->seed);
    int M = job->schemes[0].M;
    int m = job->schemes[0].m;
    int ns = job->n_schemes;
    int ref = job->ref_idx;
    float noise_std = (float)pow(10.0, -job->snr_db / 20.0);
    double K_lin = (job->ch_type == CH_RICIAN) ? pow(10.0, job->param / 10.0) : 0.0;
    float r_los = (float)sqrt(K_lin / (K_lin + 1.0));
    float r_nlos = (float)sqrt(1.0 / (K_lin + 1.0));
    float c_rho = (job->ch_type == CH_CORR) ? (float)sqrt(job->param) : 0.0f;
    float c_ind = (job->ch_type == CH_CORR) ? (float)sqrt(1.0 - job->param) : 1.0f;
    double phi_rad = (job->ch_type == CH_PHASE_JITTER) ? (job->param * M_PI / 180.0) : 0.0;
    double gamma_p = (job->ch_type == CH_MMSE_PILOT) ? (pow(10.0, job->snr_db / 10.0) * job->param) : 0.0;
    float pilot_std = (job->ch_type == CH_MMSE_PILOT) ? (float)(1.0 / sqrt(gamma_p)) : 0.0f;
    float mmse_alpha = (job->ch_type == CH_MMSE_PILOT) ? (float)(gamma_p / (gamma_p + 1.0)) : 1.0f;

    memset(job->errors, 0, sizeof(job->errors));
    memset(job->discord, 0, sizeof(job->discord));

    for (int64_t blk = 0; blk < job->blocks; ++blk) {
        int msg = (int)(rng_next(&rng) & (uint64_t)(M - 1));
        cpxf h[MAX_DIM], h_est[MAX_DIM], w[MAX_DIM], phase[MAX_DIM];
        cpxf common = (job->ch_type == CH_CORR) ? rng_cn(&rng) : (cpxf){0.0f, 0.0f};
        for (int j = 0; j < m; ++j) {
            cpxf g = rng_cn(&rng);
            if (job->ch_type == CH_RAYLEIGH || job->ch_type == CH_PHASE_JITTER || job->ch_type == CH_MMSE_PILOT) {
                h[j] = g;
            } else if (job->ch_type == CH_RICIAN) {
                h[j].re = r_los + r_nlos * g.re;
                h[j].im = r_nlos * g.im;
            } else if (job->ch_type == CH_CORR) {
                h[j].re = c_rho * common.re + c_ind * g.re;
                h[j].im = c_rho * common.im + c_ind * g.im;
            }
            cpxf nw = rng_cn(&rng);
            w[j].re = nw.re * noise_std;
            w[j].im = nw.im * noise_std;

            if (job->ch_type == CH_PHASE_JITTER) {
                double ph = rng_normal(&rng) * phi_rad;
                phase[j].re = (float)cos(ph);
                phase[j].im = (float)sin(ph);
                h_est[j] = h[j];
            } else if (job->ch_type == CH_MMSE_PILOT) {
                cpxf ep = rng_cn(&rng);
                h_est[j].re = mmse_alpha * (h[j].re + ep.re * pilot_std);
                h_est[j].im = mmse_alpha * (h[j].im + ep.im * pilot_std);
                phase[j] = (cpxf){1.0f, 0.0f};
            } else {
                h_est[j] = h[j];
                phase[j] = (cpxf){1.0f, 0.0f};
            }
        }

        int err_flag[MAX_SCHEMES];
        for (int si = 0; si < ns; ++si) {
            const Scheme *sc = &job->schemes[si];
            cpxf z[MAX_DIM];
            float h2[MAX_DIM];
            for (int j = 0; j < m; ++j) {
                cpxf s = sc->code[msg][j];
                /* apply phase jitter to transmitted symbol if active */
                float sr = s.re * phase[j].re - s.im * phase[j].im;
                float si_im = s.re * phase[j].im + s.im * phase[j].re;
                /* y = h * s_rot + w */
                float yr = h[j].re * sr - h[j].im * si_im + w[j].re;
                float yi = h[j].re * si_im + h[j].im * sr + w[j].im;
                /* matched filter z = conj(h_est) * y */
                z[j].re = h_est[j].re * yr + h_est[j].im * yi;
                z[j].im = h_est[j].re * yi - h_est[j].im * yr;
                h2[j] = h_est[j].re * h_est[j].re + h_est[j].im * h_est[j].im;
            }
            int best_k = 0;
            float best_score = -FLT_MAX;
            if (sc->is_const_env) {
                for (int k = 0; k < M; ++k) {
                    float score = 0.0f;
                    for (int j = 0; j < m; ++j) {
                        score += z[j].re * sc->code[k][j].re + z[j].im * sc->code[k][j].im;
                    }
                    if (score > best_score) { best_score = score; best_k = k; }
                }
            } else {
                /* Maximize 2 Re<z, s> - sum |h_est|^2 |s|^2 */
                for (int k = 0; k < M; ++k) {
                    float score = 0.0f;
                    for (int j = 0; j < m; ++j) {
                        score += 2.0f * (z[j].re * sc->code[k][j].re + z[j].im * sc->code[k][j].im)
                                 - h2[j] * sc->norm2[k][j];
                    }
                    if (score > best_score) { best_score = score; best_k = k; }
                }
            }
            err_flag[si] = (best_k != msg);
            job->errors[si] += err_flag[si];
        }
        int rflag = err_flag[ref];
        for (int si = 0; si < ns; ++si) {
            job->discord[si] += (err_flag[si] != rflag);
        }
    }
    return NULL;
}

static void run_scenario(FILE *fp, const char *env_name, int ch_type, double snr_db, double param,
                         int n_schemes, const Scheme *schemes, int ref_idx,
                         int64_t total_blocks, uint64_t base_seed, int nthreads) {
    pthread_t th[16];
    SimJob jobs[16];
    int64_t per = total_blocks / nthreads;
    for (int t = 0; t < nthreads; ++t) {
        jobs[t].n_schemes = n_schemes;
        jobs[t].schemes = schemes;
        jobs[t].ref_idx = ref_idx;
        jobs[t].ch_type = ch_type;
        jobs[t].snr_db = snr_db;
        jobs[t].param = param;
        jobs[t].blocks = (t == nthreads - 1) ? (total_blocks - per * (nthreads - 1)) : per;
        jobs[t].seed = base_seed + (uint64_t)t * 10007ULL;
        pthread_create(&th[t], NULL, sim_worker, &jobs[t]);
    }
    int64_t errs[MAX_SCHEMES] = {0}, disc[MAX_SCHEMES] = {0};
    for (int t = 0; t < nthreads; ++t) {
        pthread_join(th[t], NULL);
        for (int s = 0; s < n_schemes; ++s) {
            errs[s] += jobs[t].errors[s];
            disc[s] += jobs[t].discord[s];
        }
    }
    double N = (double)total_blocks;
    double ref_rate = (double)errs[ref_idx] / N;
    printf("  [%s | m=%d | SNR=%.0fdB | param=%.2f | N=%lld]\n",
           env_name, schemes[0].m, snr_db, param, (long long)total_blocks);
    for (int s = 0; s < n_schemes; ++s) {
        double rate = (double)errs[s] / N;
        double diff = rate - ref_rate;
        double var = ((double)disc[s] / N - diff * diff) / (N - 1.0);
        double se = (var > 0.0) ? sqrt(var) : 0.0;
        double rel = (rate > 0.0) ? 100.0 * (rate - ref_rate) / rate : 0.0;
        fprintf(fp, "%d,%s,%.2f,%.4f,%s,%lld,%lld,%.8e,%.8e,%.8e\n",
                schemes[0].m, env_name, snr_db, param, schemes[s].name,
                (long long)total_blocks, (long long)errs[s], rate, diff, se);
        printf("    %-18s err=%8lld  BLER=%8.5f%%  diff_vs_%s=%+9.5f%% +/- %.5f%% (rel=%+6.2f%%)\n",
               schemes[s].name, (long long)errs[s], 100.0 * rate,
               schemes[ref_idx].name, 100.0 * diff, 100.0 * se, rel);
    }
    fflush(fp);
    fflush(stdout);
}

/* Exact threshold quantile estimator (like phase8/energy.py) for 1% and 0.1% BLER! */
static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static void run_energy_thresholds(FILE *fp, int m, int n_schemes, const Scheme *schemes,
                                  int n_reps, int blocks_per_rep, uint64_t seed_base) {
    int M = 1 << m;
    double *thresh = malloc((size_t)blocks_per_rep * sizeof(double));
    double q99_sum[MAX_SCHEMES] = {0}, q99_sq[MAX_SCHEMES] = {0};
    double q999_sum[MAX_SCHEMES] = {0}, q999_sq[MAX_SCHEMES] = {0};
    double diff99_sum[MAX_SCHEMES] = {0}, diff99_sq[MAX_SCHEMES] = {0};
    double diff999_sum[MAX_SCHEMES] = {0}, diff999_sq[MAX_SCHEMES] = {0};

    /* For each replicate, compute exact required sqrt(Eb/N0) for each block */
    double *rep_q99 = malloc((size_t)(n_reps * n_schemes) * sizeof(double));
    double *rep_q999 = malloc((size_t)(n_reps * n_schemes) * sizeof(double));

    for (int rep = 0; rep < n_reps; ++rep) {
        /* Pre-generate common messages, gains, noise for this replicate */
        Rng rng;
        rng_init(&rng, seed_base + (uint64_t)rep * 7919ULL);
        uint8_t *msgs = malloc((size_t)blocks_per_rep);
        float *gains = malloc((size_t)(blocks_per_rep * m) * sizeof(float));
        cpxf *zs = malloc((size_t)(blocks_per_rep * m) * sizeof(cpxf));
        for (int i = 0; i < blocks_per_rep; ++i) {
            msgs[i] = (uint8_t)(rng_next(&rng) & (uint64_t)(M - 1));
            for (int j = 0; j < m; ++j) {
                cpxf h = rng_cn(&rng);
                gains[i * m + j] = sqrtf(h.re * h.re + h.im * h.im);
                zs[i * m + j] = rng_cn(&rng);
            }
        }
        for (int si = 0; si < n_schemes; ++si) {
            const Scheme *sc = &schemes[si];
            for (int i = 0; i < blocks_per_rep; ++i) {
                int msg = msgs[i];
                const float *g = &gains[i * m];
                const cpxf *z = &zs[i * m];
                double max_t = 0.0;
                for (int k = 0; k < M; ++k) {
                    if (k == msg) continue;
                    double num = 0.0, den = 0.0;
                    for (int j = 0; j < m; ++j) {
                        double dr = (double)g[j] * ((double)sc->code[k][j].re - (double)sc->code[msg][j].re);
                        double di = (double)g[j] * ((double)sc->code[k][j].im - (double)sc->code[msg][j].im);
                        num += 2.0 * ((double)z[j].re * dr + (double)z[j].im * di);
                        den += dr * dr + di * di;
                    }
                    double t = (den > 1e-18) ? (num / den) : 1e9;
                    if (t > max_t) max_t = t;
                }
                thresh[i] = max_t;
            }
            qsort(thresh, (size_t)blocks_per_rep, sizeof(double), cmp_double);
            int idx99 = (int)(0.99 * (double)blocks_per_rep);
            int idx999 = (int)(0.999 * (double)blocks_per_rep);
            double db99 = 20.0 * log10(thresh[idx99]);
            double db999 = 20.0 * log10(thresh[idx999]);
            rep_q99[rep * n_schemes + si] = db99;
            rep_q999[rep * n_schemes + si] = db999;
            q99_sum[si] += db99; q99_sq[si] += db99 * db99;
            q999_sum[si] += db999; q999_sq[si] += db999 * db999;
        }
        for (int si = 0; si < n_schemes; ++si) {
            double d99 = rep_q99[rep * n_schemes + si] - rep_q99[rep * n_schemes + 0];
            double d999 = rep_q999[rep * n_schemes + si] - rep_q999[rep * n_schemes + 0];
            diff99_sum[si] += d99; diff99_sq[si] += d99 * d99;
            diff999_sum[si] += d999; diff999_sq[si] += d999 * d999;
        }
        free(msgs); free(gains); free(zs);
    }

    printf("\n=== EXACT REQUIRED Eb/N0 THRESHOLDS m=%d (%d reps x %d blocks) ===\n", m, n_reps, blocks_per_rep);
    for (int si = 0; si < n_schemes; ++si) {
        double m99 = q99_sum[si] / n_reps;
        double se99 = sqrt((q99_sq[si] - n_reps * m99 * m99) / (n_reps * (n_reps - 1)));
        double dm99 = diff99_sum[si] / n_reps;
        double dse99 = (si == 0) ? 0.0 : sqrt(fmax(0.0, (diff99_sq[si] - n_reps * dm99 * dm99) / (n_reps * (n_reps - 1))));
        double m999 = q999_sum[si] / n_reps;
        double se999 = sqrt((q999_sq[si] - n_reps * m999 * m999) / (n_reps * (n_reps - 1)));
        double dm999 = diff999_sum[si] / n_reps;
        double dse999 = (si == 0) ? 0.0 : sqrt(fmax(0.0, (diff999_sq[si] - n_reps * dm999 * dm999) / (n_reps * (n_reps - 1))));
        double pwr99 = 100.0 * (1.0 - pow(10.0, -dm99 / 10.0));
        double pwr999 = 100.0 * (1.0 - pow(10.0, -dm999 / 10.0));
        fprintf(fp, "%d,%s,%.5f,%.5f,%.5f,%.5f,%.5f,%.5f,%.5f,%.5f\n",
                m, schemes[si].name, m99, se99, dm99, dse99, m999, se999, dm999, dse999);
        printf("  %-18s 1%%: %6.3f +/- %.3f dB (vs %s: %+.3f +/- %.3f dB, %+.2f%% pwr) | 0.1%%: %6.3f +/- %.3f dB (%+.3f +/- %.3f dB, %+.2f%% pwr)\n",
               schemes[si].name, m99, se99, schemes[0].name, dm99, dse99, pwr99,
               m999, se999, dm999, dse999, pwr999);
    }
    fflush(fp);
    free(thresh); free(rep_q99); free(rep_q999);
}

int main(void) {
    const int NT = 10;

    /* BOV rotation matrices */
    double R3[5][5] = {{0}}, R4[5][5] = {{0}}, R5[5][5] = {{0}};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            R3[i][j] = (2.0 / sqrt(7.0)) * sin(2.0 * M_PI * (i + 1) * (j + 1) / 7.0);
    /* BOV 2004 Prop 6: Q(sqrt(5), sqrt(2)) = R_golden kron R_{pi/8} */
    double t1 = 0.5 * atan(2.0), t2 = M_PI / 8.0;
    double r5m[2][2] = { { cos(t1), -sin(t1) }, { sin(t1), cos(t1) } };
    double r2m[2][2] = { { cos(t2), -sin(t2) }, { sin(t2), cos(t2) } };
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            R4[i][j] = r5m[i / 2][j / 2] * r2m[i % 2][j % 2];
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 5; ++j)
            R5[i][j] = (2.0 / sqrt(11.0)) * sin(2.0 * M_PI * (i + 1) * (j + 1) / 11.0);

    /* === m = 3 schemes === */
    Scheme sc3[7];
    const uint8_t P8[32] = {0,2,5,7,3,1,6,4};
    const int m3_123[5] = {1,2,3}, m3_113[5] = {1,1,3}, m3_111[5] = {1,1,1};
    build_psk_perm_scheme(&sc3[0], "F8-Frob", 8, 3, P8);
    build_psk_linear_scheme(&sc3[1], "Lin-123", 8, 3, m3_123);
    build_psk_linear_scheme(&sc3[2], "LCD-113", 8, 3, m3_113);
    build_psk_linear_scheme(&sc3[3], "Rep-8PSK", 8, 3, m3_111);
    build_uncoded_bpsk(&sc3[4], "Uncoded-BPSK", 3);
    build_real_bov(&sc3[5], "BOV-3D-Mean", 3, R3, 0);
    build_real_bov(&sc3[6], "BOV-3D-Peak", 3, R3, 1);

    /* === m = 4 schemes === */
    Scheme sc4[11];
    const uint8_t P16_b15[32] = {0,11,4,9,6,1,14,7,10,3,15,12,5,8,2,13};
    const uint8_t P16_b10[32] = {0,9,12,1,7,3,14,11,8,5,2,15,13,10,6,4};
    const uint8_t P16_44[32]  = {1,5,14,2,8,12,15,3,9,13,6,10,0,4,7,11};
    const int m4_1357[5] = {1,3,5,7}, m4_1345[5] = {1,3,4,5};
    build_psk_linear_scheme(&sc4[0], "LCD-1357", 16, 4, m4_1357);
    build_psk_perm_scheme(&sc4[1], "F16-Frob-b15", 16, 4, P16_b15);
    build_psk_perm_scheme(&sc4[2], "F16-Frob-b10", 16, 4, P16_b10);
    build_psk_linear_scheme(&sc4[3], "IMP-1345", 16, 4, m4_1345);
    build_psk_perm_scheme(&sc4[4], "C16-4^4", 16, 4, P16_44);
    build_rep2_qpsk_m4(&sc4[5], "Rep2-QPSK");
    build_uncoded_bpsk(&sc4[6], "Uncoded-BPSK", 4);
    build_real_bov(&sc4[7], "BOV-4D-Mean", 4, R4, 0);
    build_real_bov(&sc4[8], "BOV-4D-Peak", 4, R4, 1);
    build_golden_qpsk_m4(&sc4[9], "Golden-QPSK-Mean", 0);
    build_golden_qpsk_m4(&sc4[10], "Golden-QPSK-Peak", 1);

    /* === m = 5 schemes === */
    Scheme sc5[8];
    const uint8_t P32[32] = {0,10,29,21,7,2,20,12,31,9,26,14,23,5,19,3,24,30,13,16,1,8,25,28,11,17,6,22,4,18,27,15};
    const int m5_lcd_b10[5] = {1,3,5,11,13};
    const int m5_lcd_dp[5]  = {1,3,5,11,15};
    const int m5_imp[5]     = {1,7,9,12,15};
    const int m5_rep[5]     = {1,1,1,1,1};
    build_psk_perm_scheme(&sc5[0], "F32-Frob", 32, 5, P32);
    build_psk_linear_scheme(&sc5[1], "LCD-1351113", 32, 5, m5_lcd_b10);
    build_psk_linear_scheme(&sc5[2], "LCD-1351115", 32, 5, m5_lcd_dp);
    build_psk_linear_scheme(&sc5[3], "IMP-1791215", 32, 5, m5_imp);
    build_psk_linear_scheme(&sc5[4], "Rep-32PSK", 32, 5, m5_rep);
    build_uncoded_bpsk(&sc5[5], "Uncoded-BPSK", 5);
    build_real_bov(&sc5[6], "BOV-5D-Mean", 5, R5, 0);
    build_real_bov(&sc5[7], "BOV-5D-Peak", 5, R5, 1);

    /* 1. Independent Rayleigh fading sweeps for m=3, 4, 5 */
    FILE *fp_r = fopen("results/mc_rayleigh.csv", "w");
    fprintf(fp_r, "m,env,Eb_N0_dB,param,method,blocks,block_errors,BLER,diff_vs_ref,paired_SE\n");
    const double snrs[5] = {5.0, 8.0, 10.0, 12.0, 15.0};
    printf("=== 1. INDEPENDENT RAYLEIGH FADING SWEEPS ===\n");
    for (int i = 0; i < 5; ++i) {
        int64_t N3 = (snrs[i] >= 15.0) ? 8000000 : 4000000;
        run_scenario(fp_r, "rayleigh", CH_RAYLEIGH, snrs[i], 0.0, 7, sc3, 0, N3, 100000ULL + (uint64_t)i * 999, NT);
    }
    for (int i = 0; i < 5; ++i) {
        int64_t N4 = (snrs[i] >= 15.0) ? 6000000 : 3000000;
        run_scenario(fp_r, "rayleigh", CH_RAYLEIGH, snrs[i], 0.0, 11, sc4, 0, N4, 200000ULL + (uint64_t)i * 999, NT);
    }
    for (int i = 0; i < 5; ++i) {
        int64_t N5 = (snrs[i] >= 15.0) ? 4000000 : 2000000;
        run_scenario(fp_r, "rayleigh", CH_RAYLEIGH, snrs[i], 0.0, 8, sc5, 0, N5, 300000ULL + (uint64_t)i * 999, NT);
    }
    fclose(fp_r);

    /* 2. Realistic Channel Impairments (Rician, Correlated, Phase Jitter, MMSE Pilot Est) at 10 dB */
    FILE *fp_i = fopen("results/mc_impairments.csv", "w");
    fprintf(fp_i, "m,env,Eb_N0_dB,param,method,blocks,block_errors,BLER,diff_vs_ref,paired_SE\n");
    printf("\n=== 2. CHANNEL IMPAIRMENTS (m=3, 4, 5) ===\n");

    /* Use core schemes for impairment sweeps (first 4 of sc3, first 4 of sc4, first 4 of sc5) */
    struct { const char *name; int ch; double snr; double param; } imps[] = {
        {"rician_K3dB",   CH_RICIAN,       10.0, 3.0},
        {"rician_K6dB",   CH_RICIAN,       10.0, 6.0},
        {"corr_rho0.3",   CH_CORR,         10.0, 0.3},
        {"corr_rho0.5",   CH_CORR,         10.0, 0.5},
        {"corr_rho0.8",   CH_CORR,         10.0, 0.8},
        {"corr_rho1.0",   CH_CORR,         10.0, 1.0},
        {"jitter_5deg",   CH_PHASE_JITTER, 10.0, 5.0},
        {"jitter_10deg",  CH_PHASE_JITTER, 10.0, 10.0},
        {"mmse_pilot_1x", CH_MMSE_PILOT,   10.0, 1.0},
        {"mmse_pilot_1x", CH_MMSE_PILOT,   15.0, 1.0},
    };
    int n_imps = (int)(sizeof(imps) / sizeof(imps[0]));
    for (int k = 0; k < n_imps; ++k) {
        run_scenario(fp_i, imps[k].name, imps[k].ch, imps[k].snr, imps[k].param, 4, sc3, 0, 2000000, 400000ULL + (uint64_t)k * 777, NT);
        run_scenario(fp_i, imps[k].name, imps[k].ch, imps[k].snr, imps[k].param, 4, sc4, 0, 1500000, 500000ULL + (uint64_t)k * 777, NT);
        run_scenario(fp_i, imps[k].name, imps[k].ch, imps[k].snr, imps[k].param, 4, sc5, 0, 1000000, 600000ULL + (uint64_t)k * 777, NT);
    }
    fclose(fp_i);

    /* 3. Exact 1% and 0.1% BLER Energy Thresholds */
    FILE *fp_e = fopen("results/mc_energy_thresholds.csv", "w");
    fprintf(fp_e, "m,method,req_1pct_dB,se_1pct_dB,diff_1pct_dB,diff_se_1pct_dB,req_01pct_dB,se_01pct_dB,diff_01pct_dB,diff_se_01pct_dB\n");
    run_energy_thresholds(fp_e, 3, 7, sc3, 20, 200000, 700000ULL);
    run_energy_thresholds(fp_e, 4, 11, sc4, 20, 150000, 800000ULL);
    run_energy_thresholds(fp_e, 5, 8, sc5, 20, 100000, 900000ULL);
    fclose(fp_e);

    return 0;
}
