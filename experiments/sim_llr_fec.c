/*
 * Soft-decision Bit-Level LLR (Exact Log-MAP & Max-Log-MAP) + Outer FEC
 * (Rate-1/2 K=7 (171,133) Convolutional + Viterbi AND Extended Hamming (8,4))
 * + CRC-16-CCITT Packet Error Rate (PER) & Effective Energy per Delivered Bit.
 *
 * Also optimizes BICM bit-to-codeword labeling fairly for every scheme!
 * Tests m=3, 4, 5 schemes + BPSK baseline under identical rate (0.5 bit/s/Hz).
 *
 * Outputs: results/llr_fec_per.csv
 * Compile: cc -std=c99 -O3 -Wall -Wextra -Werror -pthread sim_llr_fec.c -lm -o sim_llr_fec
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
    return (cpxf){ (float)rng_normal(r) * inv_sq2, (float)rng_normal(r) * inv_sq2 };
}

/* CRC-16-CCITT (poly 0x1021) */
static uint16_t crc16_ccitt(const uint8_t *bits, int nbits) {
    uint16_t crc = 0xFFFFu;
    for (int i = 0; i < nbits; ++i) {
        uint16_t fb = ((crc >> 15) ^ bits[i]) & 1u;
        crc = (uint16_t)(crc << 1);
        if (fb) crc ^= 0x1021u;
    }
    return crc;
}

/* Rate-1/2 K=7 Convolutional Code: G0 = 0171 (0x79), G1 = 0133 (0x5B) */
static int popcnt7(unsigned x) {
    int c = 0;
    while (x) { c += (int)(x & 1u); x >>= 1; }
    return c;
}

static uint8_t conv_out[64][2][2]; /* [state][input_bit][branch 0..1] */
static void init_conv(void) {
    for (unsigned st = 0; st < 64; ++st) {
        for (unsigned b = 0; b < 2; ++b) {
            unsigned reg = (b << 6) | st;
            conv_out[st][b][0] = (uint8_t)(popcnt7(reg & 0171u) & 1);
            conv_out[st][b][1] = (uint8_t)(popcnt7(reg & 0133u) & 1);
        }
    }
}

static void conv_encode(const uint8_t *in_bits, int n_in, uint8_t *out_bits) {
    /* n_in includes 6 zero tail bits */
    unsigned st = 0;
    for (int i = 0; i < n_in; ++i) {
        unsigned b = in_bits[i] & 1u;
        out_bits[2 * i]     = conv_out[st][b][0];
        out_bits[2 * i + 1] = conv_out[st][b][1];
        st = ((b << 6) | st) >> 1;
    }
}

static void viterbi_decode(const float *llrs, int n_in, uint8_t *dec_bits) {
    /* llrs[t] = log P(c=0)/P(c=1); maximize sum (c==0 ? +llr : -llr) */
    float pm[64], npm[64];
    uint8_t tb[128][64]; /* n_in <= 128 */
    for (int s = 0; s < 64; ++s) pm[s] = -1e30f;
    pm[0] = 0.0f;

    for (int i = 0; i < n_in; ++i) {
        float l0 = llrs[2 * i];
        float l1 = llrs[2 * i + 1];
        for (int s = 0; s < 64; ++s) npm[s] = -1e30f;
        for (unsigned st = 0; st < 64; ++st) {
            if (pm[st] < -1e20f) continue;
            for (unsigned b = 0; b < 2; ++b) {
                unsigned nst = ((b << 6) | st) >> 1;
                float bm = (conv_out[st][b][0] ? -l0 : l0) + (conv_out[st][b][1] ? -l1 : l1);
                float cand = pm[st] + bm;
                if (cand > npm[nst]) {
                    npm[nst] = cand;
                    tb[i][nst] = (uint8_t)((st << 1) | b);
                }
            }
        }
        memcpy(pm, npm, sizeof(pm));
    }
    /* Tail-terminated to state 0 */
    unsigned st = 0;
    for (int i = n_in - 1; i >= 0; --i) {
        uint8_t entry = tb[i][st];
        dec_bits[i] = entry & 1u;
        st = entry >> 1;
    }
}

/* Extended Hamming (8,4) rate-1/2 block code (d_min = 4): 16 codewords */
static uint8_t ham84_cw[16][8];
static void init_ham84(void) {
    for (int d = 0; d < 16; ++d) {
        uint8_t b0 = (uint8_t)((d >> 0) & 1);
        uint8_t b1 = (uint8_t)((d >> 1) & 1);
        uint8_t b2 = (uint8_t)((d >> 2) & 1);
        uint8_t b3 = (uint8_t)((d >> 3) & 1);
        uint8_t p0 = b0 ^ b1 ^ b3;
        uint8_t p1 = b0 ^ b2 ^ b3;
        uint8_t p2 = b1 ^ b2 ^ b3;
        uint8_t p3 = b0 ^ b1 ^ b2 ^ b3 ^ p0 ^ p1 ^ p2;
        ham84_cw[d][0] = b0; ham84_cw[d][1] = b1; ham84_cw[d][2] = b2; ham84_cw[d][3] = b3;
        ham84_cw[d][4] = p0; ham84_cw[d][5] = p1; ham84_cw[d][6] = p2; ham84_cw[d][7] = p3;
    }
}

static void ham84_encode(const uint8_t *in_bits, int n_in, uint8_t *out_bits) {
    /* n_in multiple of 4 */
    for (int blk = 0; blk < n_in / 4; ++blk) {
        int d = (in_bits[4*blk+0]) | (in_bits[4*blk+1]<<1) | (in_bits[4*blk+2]<<2) | (in_bits[4*blk+3]<<3);
        memcpy(&out_bits[8 * blk], ham84_cw[d], 8);
    }
}

static void ham84_decode_soft(const float *llrs, int n_in, uint8_t *dec_bits) {
    for (int blk = 0; blk < n_in / 4; ++blk) {
        const float *l = &llrs[8 * blk];
        int best_d = 0;
        float best_s = -FLT_MAX;
        for (int d = 0; d < 16; ++d) {
            float s = 0.0f;
            for (int j = 0; j < 8; ++j) s += ham84_cw[d][j] ? -l[j] : l[j];
            if (s > best_s) { best_s = s; best_d = d; }
        }
        dec_bits[4*blk+0] = (uint8_t)((best_d >> 0) & 1);
        dec_bits[4*blk+1] = (uint8_t)((best_d >> 1) & 1);
        dec_bits[4*blk+2] = (uint8_t)((best_d >> 2) & 1);
        dec_bits[4*blk+3] = (uint8_t)((best_d >> 3) & 1);
    }
}

/* Modem codebook with bit-to-codeword permutation map `bmap[msg] = cw_idx` */
typedef struct {
    char name[32];
    int M, m;
    int is_bpsk;
    cpxf code[32][5]; /* code[msg_bits][ch] already permuted by optimal BICM bit labeling */
} ModScheme;

/* Optimize bit-to-codeword labeling to minimize expected BER proxy sum_{u<v} ham(u,v) * W_5dB(cw[u], cw[v]) */
static void optimize_bit_labeling(int M, int m, const cpxf raw[32][5], cpxf out[32][5]) {
    /* Compute pairwise Chernoff weights at coded symbol SNR ~ 6 dB (gamma=4, gamma/4=1.0) */
    double W[32][32];
    for (int u = 0; u < M; ++u) {
        W[u][u] = 0.0;
        for (int v = u + 1; v < M; ++v) {
            double p = 1.0;
            for (int j = 0; j < m; ++j) {
                double dr = (double)raw[u][j].re - (double)raw[v][j].re;
                double di = (double)raw[u][j].im - (double)raw[v][j].im;
                double d2 = dr * dr + di * di;
                p /= (1.0 + 1.0 * d2);
            }
            W[u][v] = W[v][u] = p;
        }
    }
    int perm[32], best_perm[32];
    for (int i = 0; i < M; ++i) perm[i] = best_perm[i] = i;
    Rng rng;
    rng_init(&rng, 777777ULL + (uint64_t)M);

    double best_cost = DBL_MAX;
    for (int r = 0; r < 30; ++r) {
        for (int i = 0; i < M; ++i) perm[i] = i;
        if (r > 0) {
            for (int i = M - 1; i > 0; --i) {
                int j = (int)(rng_next(&rng) % (uint64_t)(i + 1));
                int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
            }
        }
        double cur = 0.0;
        for (int u = 0; u < M; ++u)
            for (int v = u + 1; v < M; ++v)
                cur += (double)popcnt7((unsigned)(u ^ v)) * W[perm[u]][perm[v]];
        double T0 = 0.2 * cur, T1 = 1e-6 * cur, lr = log(T1 / T0);
        for (int s = 0; s < 15000; ++s) {
            double T = T0 * exp(lr * (double)s / 15000.0);
            int i = (int)(rng_next(&rng) % (uint64_t)M);
            int j = (int)(rng_next(&rng) % (uint64_t)(M - 1));
            if (j >= i) j++;
            double delta = 0.0;
            int pi = perm[i], pj = perm[j];
            for (int k = 0; k < M; ++k) {
                if (k == i || k == j) continue;
                int pk = perm[k];
                int hi = popcnt7((unsigned)(i ^ k));
                int hj = popcnt7((unsigned)(j ^ k));
                delta += (double)(hj - hi) * (W[pi][pk] - W[pj][pk]);
            }
            if (delta <= 0.0 || rng_u(&rng) < exp(-delta / T)) {
                perm[i] = pj; perm[j] = pi; cur += delta;
                if (cur < best_cost) { best_cost = cur; memcpy(best_perm, perm, sizeof(perm)); }
            }
        }
    }
    for (int u = 0; u < M; ++u)
        for (int j = 0; j < m; ++j)
            out[u][j] = raw[best_perm[u]][j];
}

static void make_mod_perm(ModScheme *ms, const char *name, int M, int m, const uint8_t P[32], int opt_bits) {
    memset(ms, 0, sizeof(*ms));
    strncpy(ms->name, name, sizeof(ms->name) - 1);
    ms->M = M; ms->m = m; ms->is_bpsk = 0;
    cpxf raw[32][5];
    for (int k = 0; k < M; ++k) {
        uint8_t cur = (uint8_t)k;
        for (int j = 0; j < m; ++j) {
            double a = 2.0 * M_PI * (double)cur / (double)M;
            raw[k][j] = (cpxf){ (float)cos(a), (float)sin(a) };
            cur = P[cur];
        }
    }
    if (opt_bits) optimize_bit_labeling(M, m, raw, ms->code);
    else memcpy(ms->code, raw, sizeof(raw));
}

static void make_mod_linear(ModScheme *ms, const char *name, int M, int m, const int mult[5], int opt_bits) {
    memset(ms, 0, sizeof(*ms));
    strncpy(ms->name, name, sizeof(ms->name) - 1);
    ms->M = M; ms->m = m; ms->is_bpsk = 0;
    cpxf raw[32][5];
    int mask = M - 1;
    for (int k = 0; k < M; ++k) {
        for (int j = 0; j < m; ++j) {
            int idx = (mult[j] * k) & mask;
            double a = 2.0 * M_PI * (double)idx / (double)M;
            raw[k][j] = (cpxf){ (float)cos(a), (float)sin(a) };
        }
    }
    if (opt_bits) optimize_bit_labeling(M, m, raw, ms->code);
    else memcpy(ms->code, raw, sizeof(raw));
}

static void make_mod_bpsk(ModScheme *ms, const char *name) {
    memset(ms, 0, sizeof(*ms));
    strncpy(ms->name, name, sizeof(ms->name) - 1);
    ms->M = 2; ms->m = 1; ms->is_bpsk = 1;
    ms->code[0][0] = (cpxf){ 1.0f, 0.0f };
    ms->code[1][0] = (cpxf){ -1.0f, 0.0f };
}

/* Demap one M-PSK diversity block to m bit LLRs.
 * mode: 0 = Exact Log-MAP, 1 = Max-Log-MAP, 2 = Hard-decision (+/- 1.0)
 */
static void demap_block(const ModScheme *ms, const cpxf z[5], float inv_n0, int mode, float out_llr[5]) {
    int M = ms->M, m = ms->m;
    float lam[32];
    float max_lam = -FLT_MAX;
    int best_k = 0;
    float scale = 2.0f * inv_n0;
    for (int k = 0; k < M; ++k) {
        float dot = 0.0f;
        for (int j = 0; j < m; ++j) {
            dot += z[j].re * ms->code[k][j].re + z[j].im * ms->code[k][j].im;
        }
        float v = scale * dot;
        lam[k] = v;
        if (v > max_lam) { max_lam = v; best_k = k; }
    }
    if (mode == 2) {
        for (int b = 0; b < m; ++b) out_llr[b] = ((best_k >> b) & 1) ? -1.0f : 1.0f;
        return;
    }
    if (mode == 1) {
        for (int b = 0; b < m; ++b) {
            float m0 = -FLT_MAX, m1 = -FLT_MAX;
            for (int k = 0; k < M; ++k) {
                if ((k >> b) & 1) { if (lam[k] > m1) m1 = lam[k]; }
                else              { if (lam[k] > m0) m0 = lam[k]; }
            }
            out_llr[b] = m0 - m1;
        }
        return;
    }
    /* Exact Log-MAP */
    float ex[32];
    for (int k = 0; k < M; ++k) ex[k] = expf(lam[k] - max_lam);
    for (int b = 0; b < m; ++b) {
        float s0 = 0.0f, s1 = 0.0f;
        for (int k = 0; k < M; ++k) {
            if ((k >> b) & 1) s1 += ex[k];
            else              s0 += ex[k];
        }
        out_llr[b] = logf(s0 + 1e-30f) - logf(s1 + 1e-30f);
    }
}

typedef struct {
    const ModScheme *ms;
    int fec_type; /* 0 = K=7 Conv (171,133), 1 = Ext Hamming (8,4) */
    int llr_mode; /* 0 = Exact Log-MAP, 1 = Max-Log-MAP, 2 = Hard */
    double eb_n0_db; /* Energy per FEC-info bit / N0 */
    int64_t packets;
    uint64_t seed;
    int64_t pkt_errors;
    int64_t bit_errors;
} FecJob;

static void *fec_worker(void *arg) {
    FecJob *job = (FecJob *)arg;
    Rng rng;
    rng_init(&rng, job->seed);
    const ModScheme *ms = job->ms;
    int m = ms->m;

    /* Packet: 64 payload bits + 16 CRC-16 = 80 frame bits.
     * Conv K=7: +6 tail bits = 86 input bits -> 172 coded bits.
     * Ham(8,4): 80 input bits -> 160 coded bits.
     */
    const int K_PAY = 64;
    const int K_FRAME = 80;
    const int N_IN = (job->fec_type == 0) ? 86 : 80;
    const int N_CODED = 2 * N_IN;
    /* Pad coded bits to multiple of m */
    int n_blocks = (N_CODED + m - 1) / m;
    int n_padded = n_blocks * m;

    /* Code rate R_eff = K_FRAME / n_padded (all coded symbols have E_s = 1; Eb/N0 is per frame bit!)
     * Thus Es/N0 = R_eff * Eb/N0, i.e., N0 = 1 / (R_eff * 10^(EbN0/10)).
     */
    double R_eff = (double)K_FRAME / (double)n_padded;
    double es_n0 = R_eff * pow(10.0, job->eb_n0_db / 10.0);
    float inv_n0 = (float)es_n0;
    float noise_std = (float)(1.0 / sqrt(es_n0));

    /* Fixed deterministic bit interleaver permutation (prime stride) */
    int inter[200];
    int stride = 17;
    while (stride < n_padded) {
        int a = stride, b = n_padded;
        while (b) { int t = a % b; a = b; b = t; }
        if (a == 1) break;
        stride++;
    }
    for (int i = 0; i < n_padded; ++i) inter[i] = (i * stride) % n_padded;

    uint8_t tx_in[128], coded[200], tx_inter[200], rx_dec[128];
    float llr_inter[200], llr_coded[200];

    int64_t perr = 0, berr = 0;
    for (int64_t pkt = 0; pkt < job->packets; ++pkt) {
        /* Generate 64 payload bits + CRC-16 */
        uint64_t pay = rng_next(&rng);
        for (int i = 0; i < K_PAY; ++i) tx_in[i] = (uint8_t)((pay >> i) & 1ULL);
        uint16_t crc = crc16_ccitt(tx_in, K_PAY);
        for (int i = 0; i < 16; ++i) tx_in[K_PAY + i] = (uint8_t)((crc >> (15 - i)) & 1u);
        for (int i = K_FRAME; i < N_IN; ++i) tx_in[i] = 0;

        if (job->fec_type == 0) conv_encode(tx_in, N_IN, coded);
        else                    ham84_encode(tx_in, N_IN, coded);
        for (int i = N_CODED; i < n_padded; ++i) coded[i] = 0;
        for (int i = 0; i < n_padded; ++i) tx_inter[inter[i]] = coded[i];

        /* Modulate, pass through i.i.d. Rayleigh fading + AWGN, and soft-demap */
        for (int b = 0; b < n_blocks; ++b) {
            int msg = 0;
            for (int bit = 0; bit < m; ++bit) msg |= ((int)tx_inter[b * m + bit] << bit);
            cpxf z[5];
            for (int j = 0; j < m; ++j) {
                cpxf h = rng_cn(&rng);
                cpxf w = rng_cn(&rng);
                cpxf s = ms->code[msg][j];
                float yr = h.re * s.re - h.im * s.im + w.re * noise_std;
                float yi = h.re * s.im + h.im * s.re + w.im * noise_std;
                z[j].re = h.re * yr + h.im * yi;
                z[j].im = h.re * yi - h.im * yr;
            }
            float bllr[5];
            demap_block(ms, z, inv_n0, job->llr_mode, bllr);
            for (int bit = 0; bit < m; ++bit) llr_inter[b * m + bit] = bllr[bit];
        }

        /* Deinterleave and decode */
        for (int i = 0; i < n_padded; ++i) llr_coded[i] = llr_inter[inter[i]];
        if (job->fec_type == 0) viterbi_decode(llr_coded, N_IN, rx_dec);
        else                    ham84_decode_soft(llr_coded, N_IN, rx_dec);

        /* Verify payload + CRC-16 */
        int be = 0;
        for (int i = 0; i < K_PAY; ++i) if (rx_dec[i] != tx_in[i]) be++;
        uint16_t rx_crc = crc16_ccitt(rx_dec, K_PAY);
        int crc_mismatch = 0;
        for (int i = 0; i < 16; ++i) {
            if (rx_dec[K_PAY + i] != ((rx_crc >> (15 - i)) & 1u)) crc_mismatch = 1;
        }
        if (be > 0 || crc_mismatch) perr++;
        berr += be;
    }
    job->pkt_errors = perr;
    job->bit_errors = berr;
    return NULL;
}

static void run_fec_point(FILE *fp, const ModScheme *ms, int fec_type, int llr_mode,
                          double eb_n0_db, int64_t total_pkts, uint64_t seed, int nthreads) {
    pthread_t th[16];
    FecJob jobs[16];
    int64_t per = total_pkts / nthreads;
    for (int t = 0; t < nthreads; ++t) {
        jobs[t].ms = ms; jobs[t].fec_type = fec_type; jobs[t].llr_mode = llr_mode;
        jobs[t].eb_n0_db = eb_n0_db;
        jobs[t].packets = (t == nthreads - 1) ? (total_pkts - per * (nthreads - 1)) : per;
        jobs[t].seed = seed + (uint64_t)t * 13337ULL;
        pthread_create(&th[t], NULL, fec_worker, &jobs[t]);
    }
    int64_t perr = 0, berr = 0;
    for (int t = 0; t < nthreads; ++t) {
        pthread_join(th[t], NULL);
        perr += jobs[t].pkt_errors;
        berr += jobs[t].bit_errors;
    }
    double per_rate = (double)perr / (double)total_pkts;
    double ber_rate = (double)berr / (double)(total_pkts * 64);
    /* Effective energy per successfully delivered payload bit (relative to N0, in dB):
     * includes CRC overhead (80/64 = 1.25x) and ARQ retransmission factor 1/(1 - PER). */
    double eb_lin = pow(10.0, eb_n0_db / 10.0);
    double eff_eb_db = (per_rate < 0.999) ? (10.0 * log10(eb_lin * (80.0 / 64.0) / (1.0 - per_rate))) : 99.0;
    const char *fnames[2] = {"ConvK7", "Ham84"};
    const char *lnames[3] = {"LogMAP", "MaxLog", "Hard"};
    fprintf(fp, "%s,%s,%s,%.1f,%lld,%lld,%.8e,%.8e,%.4f\n",
            fnames[fec_type], lnames[llr_mode], ms->name, eb_n0_db,
            (long long)total_pkts, (long long)perr, per_rate, ber_rate, eff_eb_db);
    printf("  %-7s %-6s %-16s Eb/N0=%4.1fdB | pkt_err=%6lld/%lld PER=%8.5f%% BER=%8.5f%% | Eeff/N0=%6.3f dB\n",
           fnames[fec_type], lnames[llr_mode], ms->name, eb_n0_db,
           (long long)perr, (long long)total_pkts, 100.0 * per_rate, 100.0 * ber_rate, eff_eb_db);
    fflush(fp);
    fflush(stdout);
}

int main(void) {
    init_conv();
    init_ham84();
    const int NT = 10;

    const uint8_t P8[32]  = {0,2,5,7,3,1,6,4};
    const uint8_t P16[32] = {0,11,4,9,6,1,14,7,10,3,15,12,5,8,2,13};
    const uint8_t P32[32] = {0,10,29,21,7,2,20,12,31,9,26,14,23,5,19,3,24,30,13,16,1,8,25,28,11,17,6,22,4,18,27,15};
    const int m3_123[5] = {1,2,3}, m3_113[5] = {1,1,3};
    const int m4_1357[5] = {1,3,5,7};
    const int m5_lcd[5] = {1,3,5,11,13};

    ModScheme ms[8];
    make_mod_perm(&ms[0],   "F8-Frob",      8, 3, P8, 1);
    make_mod_linear(&ms[1], "Lin-123",      8, 3, m3_123, 1);
    make_mod_linear(&ms[2], "LCD-113",      8, 3, m3_113, 1);
    make_mod_linear(&ms[3], "LCD-1357",    16, 4, m4_1357, 1);
    make_mod_perm(&ms[4],   "F16-Frob",    16, 4, P16, 1);
    make_mod_perm(&ms[5],   "F32-Frob",    32, 5, P32, 1);
    make_mod_linear(&ms[6], "LCD-1351113", 32, 5, m5_lcd, 1);
    make_mod_bpsk(&ms[7],   "BPSK-ref");

    FILE *fp = fopen("results/llr_fec_per.csv", "w");
    fprintf(fp, "fec,llr_mode,scheme,Eb_N0_dB,packets,pkt_errors,PER,BER,Eeff_N0_dB\n");

    printf("=== 1. EXTENDED HAMMING (8,4) + CRC-16 (Ultra-Low-Complexity IoT FEC, Soft Log-MAP) ===\n");
    const double snrs_h[4] = {4.0, 6.0, 8.0, 10.0};
    for (int si = 0; si < 4; ++si) {
        int64_t np = (snrs_h[si] >= 10.0) ? 400000 : 200000;
        for (int mi = 0; mi < 8; ++mi) {
            run_fec_point(fp, &ms[mi], 1, 0, snrs_h[si], np, 100000ULL + (uint64_t)si * 100 + (uint64_t)mi, NT);
        }
    }

    printf("\n=== 2. RATE-1/2 K=7 CONVOLUTIONAL (171,133) + CRC-16 (Soft Log-MAP) ===\n");
    const double snrs_c[4] = {3.0, 4.0, 5.0, 6.0};
    for (int si = 0; si < 4; ++si) {
        int64_t np = (snrs_c[si] >= 6.0) ? 400000 : 200000;
        for (int mi = 0; mi < 8; ++mi) {
            run_fec_point(fp, &ms[mi], 0, 0, snrs_c[si], np, 200000ULL + (uint64_t)si * 100 + (uint64_t)mi, NT);
        }
    }

    printf("\n=== 3. LOG-MAP vs MAX-LOG-MAP vs HARD-DECISION ABLATION (Ham84 @ 8 dB & ConvK7 @ 5 dB) ===\n");
    int test_ms[3] = {0, 3, 5}; /* F8-Frob, LCD-1357, F32-Frob */
    for (int ti = 0; ti < 3; ++ti) {
        for (int lm = 0; lm < 3; ++lm) {
            run_fec_point(fp, &ms[test_ms[ti]], 1, lm, 8.0, 200000, 300000ULL + (uint64_t)ti * 10 + (uint64_t)lm, NT);
            run_fec_point(fp, &ms[test_ms[ti]], 0, lm, 5.0, 200000, 400000ULL + (uint64_t)ti * 10 + (uint64_t)lm, NT);
        }
    }

    fclose(fp);
    return 0;
}
