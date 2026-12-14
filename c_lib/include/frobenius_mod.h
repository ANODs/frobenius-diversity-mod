/*
 * frobenius_mod.h — Zero-dependency C99 Frobenius-Cyclic Diversity Modulation
 * library for constant-envelope M-PSK (m = 3, 4, 5; 1 bit/s/Hz, full diversity).
 *
 * Supported profiles:
 *   - FMOD_PROFILE_F8      (m=3,  8-PSK, F_8 Frobenius:  d_prod = 4.000, d_E^2 = 6.000)
 *   - FMOD_PROFILE_F16_RES (m=4, 16-PSK, resonant cyclic P(k)=3k mod 16: d_prod = 2.000, d_E^2 = 8.000)
 *   - FMOD_PROFILE_F16     (m=4, 16-PSK, strict F_16 Frobenius: d_prod = 1.373, high-SNR = 40.75)
 *   - FMOD_PROFILE_F32     (m=5, 32-PSK, F_32 Frobenius: d_prod = 0.202, d_E^2 = 6.695)
 *
 * Channel model: y[j] = h[j] * s[j] + w[j],  |s[j]| = 1,  w[j] ~ CN(0, N0).
 * No framing, synchronization, pilot insertion, or FEC is bundled here.
 *
 * SPDX-License-Identifier: MIT
 */
#ifndef FROBENIUS_MOD_H
#define FROBENIUS_MOD_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define FMOD_MAX_DIM 5u
#define FMOD_MAX_M   32u

typedef struct {
    float re;
    float im;
} fmod_cpx;

typedef enum {
    FMOD_PROFILE_F8      = 0, /* m=3,  8-PSK, F_8 Frobenius (provably optimal d_prod=4, d_E^2=6) */
    FMOD_PROFILE_F16_RES = 1, /* m=4, 16-PSK, resonant linear-cyclic (1,3,5,7), P(k)=3k mod 16   */
    FMOD_PROFILE_F16     = 2, /* m=4, 16-PSK, strict F_16 Frobenius (cycle type 1^2 2^1 4^3)     */
    FMOD_PROFILE_F32     = 3  /* m=5, 32-PSK, F_32 Frobenius (beats all 1,911 linear 32-PSK)     */
} fmod_profile_t;

typedef enum {
    FMOD_LLR_EXACT_LOGMAP = 0, /* Exact log-sum-exp bit LLR */
    FMOD_LLR_MAXLOG       = 1  /* Max-Log-MAP approximation (no exp/log calls) */
} fmod_llr_mode_t;

typedef struct {
    fmod_profile_t profile;
    uint8_t m;           /* Diversity order / bits per block (3, 4, or 5) */
    uint8_t M;           /* Constellation size 2^m (8, 16, or 32)         */
    uint8_t gf_poly;     /* Defining irreducible poly over F_2 (0 if non-Frobenius) */
    const char *name;
    const uint8_t *perm; /* Permutation P[0..M-1] with P^m = id           */
    const uint8_t *ell;  /* Frobenius labeling ell[0..M-1] (NULL for F16_RES) */
} fmod_info_t;

/* Query profile metadata (returns 0 on success, -1 on invalid profile). */
int fmod_get_info(fmod_profile_t profile, fmod_info_t *out_info);

/* Fast 2-XOR branchless Frobenius step for m=3 (F_8, P = {0,2,5,7,3,1,6,4}). */
static inline uint8_t fmod_f8_next_fast(uint8_t k) {
    unsigned a = k & 1u;
    unsigned b = (k >> 1) & 1u;
    unsigned c = (k >> 2) & 1u;
    return (uint8_t)((b ^ c) | ((a ^ c) << 1) | (b << 2));
}

/* O(1) table-lookup encoder: maps m-bit `msg` in [0, 2^m - 1] to `m` phase
 * indices out_idx[0..m-1] in [0, 2^m - 1], where index k denotes exp(2*pi*i*k/M).
 * Returns m on success, -1 on invalid profile or NULL pointer. */
int fmod_encode(fmod_profile_t profile, uint8_t msg, uint8_t *out_idx);

/* O(1) table-lookup complex symbol encoder: maps `msg` directly to `m`
 * unit-modulus complex constellation symbols out_sym[0..m-1].
 * Returns m on success, -1 on error. */
int fmod_encode_symbols(fmod_profile_t profile, uint8_t msg, fmod_cpx *out_sym);

/* Map a single phase index `phase_idx` (mod 2^m) to its unit-modulus complex symbol. */
fmod_cpx fmod_phase_symbol(fmod_profile_t profile, uint8_t phase_idx);

/* Exact coherent Maximum-Likelihood (ML) hard decoder for known/estimated
 * channel gains h[0..m-1] and received samples y[0..m-1].
 * Set h[j] = {0, 0} to represent a channel erasure.
 * Returns decoded message in [0, 2^m - 1], or -1 if all channel gains are zero
 * or arguments are invalid. */
int fmod_decode_ml(fmod_profile_t profile, const fmod_cpx *y, const fmod_cpx *h);

/* Soft-output bit-level LLR demapper: computes out_llr[b] = ln(P(bit_b=0|y,h) / P(bit_b=1|y,h))
 * for b = 0..m-1 (LSB-first). `noise_var_n0` is the complex AWGN variance N0 > 0.
 * If all channel gains are zero, outputs all-zero LLRs (maximum uncertainty) and returns 0.
 * Returns m on success, 0 on full erasure, -1 on invalid arguments. */
int fmod_demap_llr(fmod_profile_t profile,
                   const fmod_cpx *y,
                   const fmod_cpx *h,
                   float noise_var_n0,
                   fmod_llr_mode_t mode,
                   float *out_llr);

#ifdef __cplusplus
}
#endif

#endif /* FROBENIUS_MOD_H */
