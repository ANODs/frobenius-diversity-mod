/*
 * frobenius_mod.c — Zero-dependency C99 implementation of Frobenius-Cyclic
 * Diversity Modulation (m = 3, 4, 5).
 *
 * SPDX-License-Identifier: MIT
 */
#include "frobenius_mod.h"

#include <float.h>
#include <math.h>

/* Precomputed unit-circle roots exp(2*pi*i*k/32) for k = 0..31.
 * Note:
 *   8-PSK  uses indices 4*k  (k = 0..7)
 *   16-PSK uses indices 2*k  (k = 0..15)
 *   32-PSK uses indices   k  (k = 0..31)
 */
static const fmod_cpx ROOTS32[32] = {
    {  1.000000000f,  0.000000000f }, {  0.980785280f,  0.195090322f },
    {  0.923879533f,  0.382683432f }, {  0.831469612f,  0.555570233f },
    {  0.707106781f,  0.707106781f }, {  0.555570233f,  0.831469612f },
    {  0.382683432f,  0.923879533f }, {  0.195090322f,  0.980785280f },
    {  0.000000000f,  1.000000000f }, { -0.195090322f,  0.980785280f },
    { -0.382683432f,  0.923879533f }, { -0.555570233f,  0.831469612f },
    { -0.707106781f,  0.707106781f }, { -0.831469612f,  0.555570233f },
    { -0.923879533f,  0.382683432f }, { -0.980785280f,  0.195090322f },
    { -1.000000000f,  0.000000000f }, { -0.980785280f, -0.195090322f },
    { -0.923879533f, -0.382683432f }, { -0.831469612f, -0.555570233f },
    { -0.707106781f, -0.707106781f }, { -0.555570233f, -0.831469612f },
    { -0.382683432f, -0.923879533f }, { -0.195090322f, -0.980785280f },
    {  0.000000000f, -1.000000000f }, {  0.195090322f, -0.980785280f },
    {  0.382683432f, -0.923879533f }, {  0.555570233f, -0.831469612f },
    {  0.707106781f, -0.707106781f }, {  0.831469612f, -0.555570233f },
    {  0.923879533f, -0.382683432f }, {  0.980785280f, -0.195090322f }
};

/* m = 3: F_8 = F_2[t]/(t^3 + t^2 + 1) [poly 0x0D], cycle type 1^2 3^2 */
static const uint8_t PERM_F8[8] = {
    0, 2, 5, 7, 3, 1, 6, 4
};
static const uint8_t ELL_F8[8] = {
    0, 6, 1, 7, 2, 4, 3, 5
};

/* m = 4 (resonant): Linear-cyclic LCD (1,3,5,7), P(k) = 3k mod 16, cycle type 1^2 2^3 4^2 */
static const uint8_t PERM_F16_RES[16] = {
    0, 3, 6, 9, 12, 15, 2, 5, 8, 11, 14, 1, 4, 7, 10, 13
};

/* m = 4 (strict Frobenius): F_16 = F_2[t]/(t^4 + t + 1) [poly 0x13], cycle type 1^2 2^1 4^3 */
static const uint8_t PERM_F16[16] = {
    0, 11, 4, 9, 6, 1, 14, 7, 10, 3, 15, 12, 5, 8, 2, 13
};
static const uint8_t ELL_F16[16] = {
    0, 7, 11, 5, 12, 1, 9, 3, 13, 6, 15, 4, 8, 14, 2, 10
};

/* m = 5: F_32 = F_2[t]/(t^5 + t^2 + 1) [poly 0x25], cycle type 1^2 5^6 */
static const uint8_t PERM_F32[32] = {
    0, 10, 29, 21, 7, 2, 20, 12, 31, 9, 26, 14, 23, 5, 19, 3,
    24, 30, 13, 16, 1, 8, 25, 28, 11, 17, 6, 22, 4, 18, 27, 15
};
static const uint8_t ELL_F32[32] = {
    0, 9, 23, 31, 28, 15, 16, 30, 10, 18, 26, 13, 21, 7, 6, 5,
    4, 3, 29, 1, 24, 27, 14, 25, 17, 19, 8, 12, 22, 11, 20, 2
};

typedef struct {
    fmod_info_t info;
    uint8_t root_stride; /* 4 for M=8, 2 for M=16, 1 for M=32 */
} profile_desc_t;

static const profile_desc_t PROFILES[4] = {
    { { FMOD_PROFILE_F8,      3,  8, 0x0D, "F8-Frobenius",      PERM_F8,      ELL_F8  }, 4 },
    { { FMOD_PROFILE_F16_RES, 4, 16, 0x00, "F16-Resonant-1357", PERM_F16_RES, NULL    }, 2 },
    { { FMOD_PROFILE_F16,     4, 16, 0x13, "F16-Frobenius",     PERM_F16,     ELL_F16 }, 2 },
    { { FMOD_PROFILE_F32,     5, 32, 0x25, "F32-Frobenius",     PERM_F32,     ELL_F32 }, 1 }
};

static const profile_desc_t *get_desc(fmod_profile_t profile) {
    if ((unsigned)profile >= 4u) return NULL;
    return &PROFILES[(unsigned)profile];
}

int fmod_get_info(fmod_profile_t profile, fmod_info_t *out_info) {
    const profile_desc_t *d = get_desc(profile);
    if (!d || !out_info) return -1;
    *out_info = d->info;
    return 0;
}

fmod_cpx fmod_phase_symbol(fmod_profile_t profile, uint8_t phase_idx) {
    const profile_desc_t *d = get_desc(profile);
    if (!d) {
        fmod_cpx zero = { 0.0f, 0.0f };
        return zero;
    }
    uint8_t mask = (uint8_t)(d->info.M - 1u);
    return ROOTS32[(unsigned)(phase_idx & mask) * (unsigned)d->root_stride];
}

int fmod_encode(fmod_profile_t profile, uint8_t msg, uint8_t *out_idx) {
    const profile_desc_t *d = get_desc(profile);
    if (!d || !out_idx) return -1;
    const uint8_t m = d->info.m;
    const uint8_t mask = (uint8_t)(d->info.M - 1u);
    const uint8_t *P = d->info.perm;
    uint8_t cur = (uint8_t)(msg & mask);
    for (uint8_t j = 0; j < m; ++j) {
        out_idx[j] = cur;
        cur = P[cur];
    }
    return (int)m;
}

int fmod_encode_symbols(fmod_profile_t profile, uint8_t msg, fmod_cpx *out_sym) {
    const profile_desc_t *d = get_desc(profile);
    if (!d || !out_sym) return -1;
    const uint8_t m = d->info.m;
    const uint8_t mask = (uint8_t)(d->info.M - 1u);
    const uint8_t stride = d->root_stride;
    const uint8_t *P = d->info.perm;
    uint8_t cur = (uint8_t)(msg & mask);
    for (uint8_t j = 0; j < m; ++j) {
        out_sym[j] = ROOTS32[(unsigned)cur * (unsigned)stride];
        cur = P[cur];
    }
    return (int)m;
}

int fmod_decode_ml(fmod_profile_t profile, const fmod_cpx *y, const fmod_cpx *h) {
    const profile_desc_t *d = get_desc(profile);
    if (!d || !y || !h) return -1;
    const uint8_t m = d->info.m;
    const uint8_t M = d->info.M;
    const uint8_t stride = d->root_stride;
    const uint8_t *P = d->info.perm;

    fmod_cpx z[FMOD_MAX_DIM];
    int active = 0;
    for (uint8_t j = 0; j < m; ++j) {
        active |= (h[j].re != 0.0f) || (h[j].im != 0.0f);
        /* Matched filter z[j] = conj(h[j]) * y[j] */
        z[j].re = h[j].re * y[j].re + h[j].im * y[j].im;
        z[j].im = h[j].re * y[j].im - h[j].im * y[j].re;
    }
    if (!active) return -1;

    float best_score = -FLT_MAX;
    int best_k = -1;
    for (uint8_t k = 0; k < M; ++k) {
        uint8_t cur = k;
        float score = 0.0f;
        for (uint8_t j = 0; j < m; ++j) {
            fmod_cpx s = ROOTS32[(unsigned)cur * (unsigned)stride];
            score += z[j].re * s.re + z[j].im * s.im;
            cur = P[cur];
        }
        if (score > best_score) {
            best_score = score;
            best_k = (int)k;
        }
    }
    return best_k;
}

int fmod_demap_llr(fmod_profile_t profile,
                   const fmod_cpx *y,
                   const fmod_cpx *h,
                   float noise_var_n0,
                   fmod_llr_mode_t mode,
                   float *out_llr) {
    const profile_desc_t *d = get_desc(profile);
    if (!d || !y || !h || !out_llr || !(noise_var_n0 > 0.0f)) return -1;
    if (mode != FMOD_LLR_EXACT_LOGMAP && mode != FMOD_LLR_MAXLOG) return -1;

    const uint8_t m = d->info.m;
    const uint8_t M = d->info.M;
    const uint8_t stride = d->root_stride;
    const uint8_t *P = d->info.perm;

    fmod_cpx z[FMOD_MAX_DIM];
    int active = 0;
    for (uint8_t j = 0; j < m; ++j) {
        active |= (h[j].re != 0.0f) || (h[j].im != 0.0f);
        z[j].re = h[j].re * y[j].re + h[j].im * y[j].im;
        z[j].im = h[j].re * y[j].im - h[j].im * y[j].re;
    }
    if (!active) {
        for (uint8_t b = 0; b < m; ++b) out_llr[b] = 0.0f;
        return 0;
    }

    const float scale = 2.0f / noise_var_n0;
    float lam[FMOD_MAX_M];
    float max_lam = -FLT_MAX;
    for (uint8_t k = 0; k < M; ++k) {
        uint8_t cur = k;
        float dot = 0.0f;
        for (uint8_t j = 0; j < m; ++j) {
            fmod_cpx s = ROOTS32[(unsigned)cur * (unsigned)stride];
            dot += z[j].re * s.re + z[j].im * s.im;
            cur = P[cur];
        }
        float v = scale * dot;
        lam[k] = v;
        if (v > max_lam) max_lam = v;
    }

    if (mode == FMOD_LLR_MAXLOG) {
        for (uint8_t b = 0; b < m; ++b) {
            float m0 = -FLT_MAX, m1 = -FLT_MAX;
            uint8_t bit = (uint8_t)(1u << b);
            for (uint8_t k = 0; k < M; ++k) {
                if (k & bit) {
                    if (lam[k] > m1) m1 = lam[k];
                } else {
                    if (lam[k] > m0) m0 = lam[k];
                }
            }
            out_llr[b] = m0 - m1;
        }
        return (int)m;
    }

    /* Exact Log-MAP using max-shifted double accumulation for stability */
    double ex[FMOD_MAX_M];
    for (uint8_t k = 0; k < M; ++k) {
        ex[k] = exp((double)(lam[k] - max_lam));
    }
    for (uint8_t b = 0; b < m; ++b) {
        double s0 = 0.0, s1 = 0.0;
        uint8_t bit = (uint8_t)(1u << b);
        for (uint8_t k = 0; k < M; ++k) {
            if (k & bit) s1 += ex[k];
            else         s0 += ex[k];
        }
        if (s0 <= 0.0 || s1 <= 0.0) {
            /* Extreme high-SNR fallback to Max-Log when one half underflows double */
            float m0 = -FLT_MAX, m1 = -FLT_MAX;
            for (uint8_t k = 0; k < M; ++k) {
                if (k & bit) { if (lam[k] > m1) m1 = lam[k]; }
                else         { if (lam[k] > m0) m0 = lam[k]; }
            }
            out_llr[b] = m0 - m1;
        } else {
            out_llr[b] = (float)(log(s0) - log(s1));
        }
    }
    return (int)m;
}
