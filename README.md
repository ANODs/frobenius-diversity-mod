# Frobenius-Cyclic Diversity Modulation (`m = 3, 4, 5`)

**Constant-envelope full-diversity $M$-PSK phase-permutation modulation ($1$~bit/s/Hz) for independent Rayleigh fading channels — with zero-Mathlib Lean 4.36 optimality proofs, zero-dependency C99 modem library, continuous-time RRC PAPR & soft-LLR FEC benchmarks, IEEE-style preprint PDF, and open-hardware grant proposal.**

[![C99](https://img.shields.io/badge/C99-zero--dependency-blue.svg)](c_lib/)
[![Lean 4.36](https://img.shields.io/badge/Lean-4.36%20(93%20theorems%2C%200%20sorry)-brightgreen.svg)](lean/FrobeniusModOptimality.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

---

## Scientific Positioning & Prior Art

This repository addresses an explicit open problem from **Hongbin Li (2005)**, *"Differential Space-Time Modulation Over Frequency-Selective Channels"*, IEEE Trans. Signal Processing 53(6):2228–2240 (Theorem 4, Example 2, and Remark 3): constructing **nonlinear** full-diversity $M$-PSK permutation codes with higher product distance and coding gain than Linear Constellation Decimation (LCD) codes.

We explicitly credit foundational prior art and make **no overstated priority or patent claims**:
- **Slepian (1965)** — permutation modulation (*Proc. IEEE* 53(3):228–236)
- **Boutros & Viterbo (1998)** — Signal Space Diversity (SSD) via algebraic rotations (*IEEE Trans. Inf. Theory* 44(4):1453–1467)
- **Bayer-Fluckiger, Oggier & Viterbo (2004, 2006)** — orthogonal rotated $\mathbb{Z}^n$-lattices and product-distance bounds (*IEEE Trans. Inf. Theory* 50(4):702–714; 52(1):319–327)
- **Li (2005)** — full-diversity minimum-constellation PSK permutation characterization (Theorem 4) and LCD codes (Example 2, Remark 3)

### What Is New & Formally Verified Here
1. **Exact Global Optimality at $m = 3$ ($\mathbb{F}_8$, 8-PSK):** A Farkas linear certificate over $\mathbb{Z}[\sqrt{2}]$ proves no 3-permutation 8-PSK code among all $(8!)^3$ nonlinear codes can exceed $d_{\mathrm{prod}} = 4$, and an affine-dependence bound proves $d_E^2 \le 6$. Our $\mathbb{F}_8$ Frobenius code $P_8 = (0,2,5,7,3,1,6,4)$ simultaneously attains **both** global bounds ($d_{\mathrm{prod}} = 4$, $3.41\times$ Li's optimum LCD code $(1,1,3)$, and $d_E^2 = 6$) with a branchless 2-XOR encoder.
2. **Power-of-Two Resonance Theorem ($m = 3, 4, 5$):** $|(\mathbb{Z}/2^m\mathbb{Z})^\times / \{\pm 1\}| = 2^{m-2}$ equals $m$ ($m \ge 3$) **if and only if $m = 4$**. Consequently, at **$m = 4$ (16-PSK)**, the resonant linear-cyclic LCD code $(1,3,5,7)$ ($P(k)=3k \bmod 16$, $d_{\mathrm{prod}} = 2$, $d_E^2 = 8$) **honestly outperforms** strict $\mathbb{F}_{16}$ Frobenius by $0.078\text{--}0.100$~dB at practical SNRs — whereas at non-power-of-two orders **$m = 3$ and $m = 5$**, no linear modular multiplier has cyclic order $m$, and Frobenius-cyclic permutations decisively beat **all** linear codes (both proper LCD and improper).
3. **Extension to $m = 5$ ($\mathbb{F}_{32}$, 32-PSK):** Exhaustively auditing all **1,911** linear 32-PSK equivalence classes (99 proper LCD, 1,812 improper), our dihedral reflection-symmetric $\mathbb{F}_{32}$ Frobenius code achieves $d_{\mathrm{prod}} = 0.2018$ (multiplicity 5), strictly beating all 99 proper LCD classes ($\max d_{\mathrm{prod}} = 0.1359$, multiplicity 32) and cutting the high-SNR union bound by $44.5\%$.

---

## Verified Key Numbers

### 1. Independent Rayleigh Fading ($1$~bit/s/Hz, 2M–8M Paired Blocks & Exact 20-Replicate Thresholds)

| Order | Champion Scheme | $d_{\mathrm{prod}}$ (mult) | $d_E^2$ | 1% BLER $E_b/N_0$ | 0.1% BLER $E_b/N_0$ | Saving vs. Best Linear Baseline |
|---|---|---:|---:|---:|---:|---|
| $m=3$ | **F8-Frob** ($\mathbb{F}_8$) | **4.000** (12) | **6.000** | **8.648 ± 0.009 dB** | **12.708 ± 0.025 dB** | **+0.281 dB (6.3%)** / **+0.624 dB (13.4%)** vs. Lin-123; **+0.814** / **+0.928 dB** vs. LCD-113 |
| $m=4$ | **LCD-1357** (resonant $3k\bmod 16$) | **2.000** (64) | **8.000** | **8.089 ± 0.010 dB** | **11.617 ± 0.032 dB** | Beats strict F16-Frob by 0.078–0.100 dB (unique $m=4$ resonance!); beats Golden-QPSK by +1.07 dB (mean) / +3.84 dB (peak) |
| $m=5$ | **F32-Frob** ($\mathbb{F}_{32}$) | **0.2018** (5) | **6.695** | **7.684 ± 0.007 dB** | **10.812 ± 0.019 dB** | **+0.313 dB (7.0%)** / **+0.376 dB (8.3%)** vs. best LCD-1351113; **+0.102** / **+0.115 dB** vs. best improper IMP-1791215 |

### 2. Continuous-Time RRC PAPR ($8\times$ Oversampling, 200k Symbols) & PA Back-Off

| Waveform (Interleaved) | Discrete PAPR | RRC 99.9% ($\alpha=0.25$) | RRC 99.9% ($\alpha=0.35$) | 3GPP Cubic Metric ($\alpha=0.25$) |
|---|---:|---:|---:|---:|
| **8 / 16 / 32-PSK (F8 / LCD1357 / F32)** | **0.00 dB** | **4.04 dB** | **3.34 dB** | **0.49 dB** |
| QPSK / BPSK | 0.00 dB | 4.25 / 4.81 dB | 3.56 / 3.84 dB | 0.48 / 1.54 dB |
| 16-QAM / Golden $2\times 2$ QPSK | 2.55 / 2.77 dB | 5.48 / 5.66 dB | 5.10 / 5.30 dB | 1.74 / 2.00 dB |
| BOV-3D / BOV-4D / BOV-5D (real) | 4.38 / 5.09 / 6.45 dB | 7.70 / 7.82 / 8.51 dB | 7.23 / 7.49 / 8.38 dB | 4.54 / 4.55 / 5.36 dB |

### 3. Soft-Decision LLR + Outer FEC + CRC-16 (64-bit IoT Payload, 0.5 bit/s/Hz)
- **Extended Hamming (8,4) + Log-MAP:** Higher diversity order wins monotonically. At $8$~dB, `F32-Frob` achieves **0.370% PER** (**32× lower** than BPSK+Ham84 `11.93%`, **-21.2%** vs. `LCD-1351113` `0.469%`); at $10$~dB, **0.0065% PER** (**450× lower** than BPSK).
- **Rate-1/2 $K=7$ Convolutional `(171,133)` + Log-MAP:** Under strong outer FEC at low coded symbol SNR ($0\text{--}3$~dB), non-iterative BICM makes **`F8-Frob` ($m=3$) the optimal sweet spot**, achieving **0.0185% PER at $6$~dB** (**21× lower** than BPSK+ConvK7 `0.389%`, **-12.9%** vs. `Lin-123`, **-30.2%** vs. `LCD-113`). Soft LLR is critical (hard decision degrades PER by 86×), while Max-Log-MAP stays within $0.003$~dB of exact Log-MAP with zero `exp`/`log` calls.

### 4. Formal Verification (Lean 4.36) & C99 Throughput (Apple M4 Pro)
- **Lean 4.36 (`lean/FrobeniusModOptimality.lean`):** **58 public + 35 private = 93 formally proven theorems**, zero Mathlib, `0 sorry`, `0 native_decide`, `0 warnings`, full `#print axioms` audit.
- **C99 Library (`c_lib/`):** `cc -std=c99 -O3 -Wall -Wextra -Werror -pedantic`, `0` ML mismatches over `400,000` noisy blocks (`< 6.8e-5` max LLR error), single-thread M4 Pro throughput: **1,453–1,777 Mbps encode**, **65–193 Mbps ML decode**, **38–126 Mbps Max-Log LLR**, **14–43 Mbps Exact Log-MAP**.

---

## Honest Limitations

- **Fading Independence Required:** Gains rely on independent fades across the $m$ channel uses (time/frequency interleaving or OFDM subcarrier spacing). Under fully flat common fading ($\rho = 1$), `F8-Frob` ties `Lin-123` (`4.513%` vs. `4.510%` at $10$~dB).
- **No Over-the-Air Hardware Measurements Yet:** Synchronization preambles, AGC, and physical RF PA distortion are not yet measured on hardware; see [`GRANT_PROPOSAL_WIRELESS_IOT.md`](GRANT_PROPOSAL_WIRELESS_IOT.md) for the planned GNU Radio / USRP / PlutoSDR validation roadmap.

---

## Repository Layout

```
frobenius-diversity-mod/
├── c_lib/                            # Zero-dependency C99 library + 400k-block verifier + benchmark
│   ├── include/frobenius_mod.h
│   ├── src/frobenius_mod.c
│   ├── tests/test_frobenius_mod.c
│   └── Makefile
├── lean/
│   └── FrobeniusModOptimality.lean   # Standalone Lean 4.36 proof (93 theorems, 0 Mathlib, 0 sorry)
├── experiments/                      # Reproducible C99 & Python simulators + raw CSV results
│   ├── search_f16_f32.c              # Exhaustive linear enumeration + initial SA search
│   ├── deep_search_m4_m5.c           # 10-thread SA + 2-opt deep optimizer
│   ├── sim_rayleigh.c                # Paired Rayleigh, Rician, Correlated, Jitter, MMSE & thresholds
│   ├── sim_papr_rrc.c                # Continuous-time 8x RRC PAPR & 3GPP Cubic Metric
│   ├── sim_llr_fec.c                 # Log-MAP / Max-Log LLR + Ham(8,4) / Conv K=7 + CRC-16
│   ├── verify_phase8.py              # Zero-dependency Python verification & Phase 8 audit
│   └── results/                      # Saved CSVs and raw logs
├── paper/
│   ├── main.tex
│   ├── references.bib
│   └── Frobenius_Diversity_Modulation_Paper.pdf  # 10-page IEEE-style preprint (0 warnings)
├── reference_phase8/                 # Archived Phase 8 provenance baseline
├── GRANT_PROPOSAL_WIRELESS_IOT.md    # Open-source SDR / GNU Radio / HDL grant proposal
└── .github/workflows/ci.yml          # Automated C99 + Python + Lean 4 CI
```

## Quick Start

```bash
# 1. Build and run zero-dependency C99 library tests & throughput benchmark
make -C c_lib test

# 2. Verify finite-field algebra, m=3 spectrum, resonance theorem & Phase 8 baseline
python3 experiments/verify_phase8.py

# 3. Formally check all 93 theorems in Lean 4.36 (zero Mathlib)
lean lean/FrobeniusModOptimality.lean

# 4. Recompile the 10-page IEEE-style preprint PDF (requires tectonic)
(cd paper && tectonic main.tex && mv main.pdf Frobenius_Diversity_Modulation_Paper.pdf)

# 5. Build and run any experiment suite (e.g. RRC PAPR or Rayleigh Monte Carlo)
make -C experiments all
(cd experiments && ./sim_papr_rrc)
```
