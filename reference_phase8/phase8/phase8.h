/* A 3-bit to three 8-PSK symbol mapper for experiments with channel diversity.
 * No framing, channel estimation, pilot design or synchronization is included.
 * Phase index k represents exp(2*pi*i*k/8). Inputs use natural binary.
 */
#ifndef PHASE8_H
#define PHASE8_H
#include <stdint.h>
#include <float.h>

typedef struct { float re, im; } phase8_complex;

static inline uint8_t phase8_next(uint8_t k) {
    unsigned a = k & 1u, b = (k >> 1) & 1u, c = (k >> 2) & 1u;
    return (uint8_t)((b ^ c) | ((a ^ c) << 1) | (b << 2));
}

static inline void phase8_encode(uint8_t message, uint8_t out[3]) {
    out[0] = message & 7u;
    out[1] = phase8_next(out[0]);
    out[2] = phase8_next(out[1]);
}

static inline phase8_complex phase8_symbol(uint8_t k) {
    static const float r[8] = {1.f,0.7071067812f,0.f,-0.7071067812f,
                               -1.f,-0.7071067812f,0.f,0.7071067812f};
    const phase8_complex symbol = {r[k & 7u],r[(k+6u) & 7u]};
    return symbol;
}

/* Model y[j] = h[j]*s[j] + noise[j]; equal noise variance and uniform messages.
 * h is the estimated complex gain of each channel use. Set h[j]=0 for an erasure.
 * For all-zero gains there is no information, so return -1. */
static inline int phase8_decode(const phase8_complex y[3], const phase8_complex h[3]) {
    phase8_complex z[3];
    int active=0, choice=-1;
    for (unsigned j=0; j<3; ++j) {
        active |= h[j].re!=0.f || h[j].im!=0.f;
        z[j].re=h[j].re*y[j].re+h[j].im*y[j].im;
        z[j].im=h[j].re*y[j].im-h[j].im*y[j].re;
    }
    if (!active) return -1;
    float best=-FLT_MAX;
    for (uint8_t k=0; k<8; ++k) {
        uint8_t idx[3];
        phase8_encode(k,idx);
        float score=0.f;
        for (unsigned j=0; j<3; ++j) {
            phase8_complex s=phase8_symbol(idx[j]);
            score+=z[j].re*s.re+z[j].im*s.im;
        }
        if (score>best) { best=score; choice=k; }
    }
    return choice;
}
#endif
