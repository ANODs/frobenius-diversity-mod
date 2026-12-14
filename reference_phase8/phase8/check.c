#include "phase8.h"
#include <assert.h>
#include <stdio.h>
#include <math.h>

int main(void) {
    const phase8_complex gains[3] = {{0.5f,-0.7f},{-1.f,0.1f},{0.6f,0.7f}};
    const uint8_t P[8]={0,2,5,7,3,1,6,4};
    const uint8_t label[8]={0,6,1,7,2,4,3,5};
    for (uint8_t x=0;x<8;++x) {
        /* x=x0+x1*t+x2*t^2. In F2[t]/(t^3+t^2+1), t^4=t^2+t+1. */
        const unsigned sq=(x&1u)^((x&2u)?4u:0u)^((x&4u)?7u:0u);
        assert(label[sq]==phase8_next(label[x]));
        uint8_t idx[3];
        phase8_encode(x,idx);
        assert(idx[0]==x && idx[1]==P[x] && idx[2]==P[P[x]] && P[idx[2]]==x);
        for (unsigned mask=0;mask<8;++mask) {
            phase8_complex h[3],y[3];
            for (unsigned j=0;j<3;++j) {
                phase8_complex s=phase8_symbol(idx[j]);
                const double theta=0.7853981633974483*idx[j];
                assert(fabs(s.re-cos(theta))<1e-6 && fabs(s.im-sin(theta))<1e-6);
                h[j]=(mask & (1u<<j))?gains[j]:(phase8_complex){0.f,0.f};
                y[j]=(phase8_complex){h[j].re*s.re-h[j].im*s.im,h[j].im*s.re+h[j].re*s.im};
            }
            assert(phase8_decode(y,h)==(mask?(int)x:-1));
        }
    }
    puts("PASS: Frobenius labeling, phase table and all 64 noiseless message/mask cases.");
}
