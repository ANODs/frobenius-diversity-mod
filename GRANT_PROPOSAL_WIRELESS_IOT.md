# Open-Source R&D Grant Proposal: Hardware Validation, GNU Radio OOT Module, and Fixed-Point DSP Core for Frobenius-Cyclic Constant-Envelope Diversity Modulation

**Target Funding Programmes:** NLnet Foundation (NGI0 Commons Fund / NGI0 Core, €5,000–€50,000 micro-grant track), with secondary alignment to ESA Spark Funding (low-power satellite IoT bursts) and Horizon Europe / EIC Open Wireless R&D.  
**Requested Budget:** €48,000 (12-month execution, 4 verifiable milestones).  
**License:** Permissive Open Source (MIT / Apache-2.0 for software and RTL; CC-BY-4.0 for datasets and documentation).  
**Current Maturity:** TRL 3 (formally verified theory in Lean 4.36 + large-scale C99 simulation + zero-dependency C99 library) $\to$ **Target Maturity:** TRL 5–6 (over-the-air SDR validation + GNU Radio module + embedded fixed-point/HDL core).

---

## 1. Executive Summary & Honest Problem Statement

Battery-powered wireless telemetry devices—industrial environmental sensors, agricultural mesh nodes, maritime/remote buoys, and short-burst satellite-IoT uplinks—operate under two simultaneous physical constraints:
1. **Severe Multipath Fading:** Individual time slots or frequency subcarriers experience deep Rayleigh fades, causing uncoded or weakly coded links to waste energy on retransmissions.
2. **Peak-Power-Limited RF Amplifiers:** Cheap, energy-efficient power amplifiers (PAs) require substantial input back-off (IBO) whenever the transmitted waveform has high Peak-to-Average Power Ratio (PAPR).

Classical algebraic Signal Space Diversity (Boutros & Viterbo, 1998; Bayer-Fluckiger, Oggier & Viterbo, 2004) achieves full fading diversity via orthogonal lattice rotations, but destroys constant envelope—producing $4.4\text{--}6.4$~dB discrete PAPR and $7.2\text{--}8.5$~dB continuous-time Root-Raised-Cosine (RRC) $99.9\%$ PAPR. Conversely, constant-envelope $M$-PSK permutation modulation (Slepian, 1965; Li, 2005 Theorem 4) preserves unit symbol modulus at $1$~bit/s/Hz, yet standard Linear Constellation Decimation (LCD) codes $(a_1 k, \dots, a_m k)\bmod 2^m$ leave substantial coding gain on the table whenever $m \ne 4$ (an open problem explicitly identified by Li in IEEE TSP 2005, Remark 3).

**What We Have Already Built and Verified (Pre-Grant TRL 3 Baseline):**
In the open companion repository `frobenius-diversity-mod`, we solved Li's open problem for $m \in \{3, 4, 5\}$ using Frobenius-cyclic phase permutations $P = \ell \circ \sigma \circ \ell^{-1}$ on $\mathbb{F}_{2^m}$, backed by:
- **Formal Machine Proof (Lean 4.36, 93 theorems, zero Mathlib, zero `sorry`):** Proves globally that for $m=3$ (8-PSK), no 3-permutation code out of all $(8!)^3$ nonlinear codes can exceed $d_{\mathrm{prod}} = 4$ or $d_E^2 = 6$, and our $\mathbb{F}_8$ Frobenius code simultaneously attains both bounds ($3.41\times$ Li's optimum LCD code) with a 2-XOR branchless encoder. Also proves a unique power-of-two resonance theorem ($2^{m-2} = m \iff m=4$), explaining honestly why linear-cyclic $(1,3,5,7)$ wins at $m=4$, while proving our reflection-symmetric $\mathbb{F}_{32}$ Frobenius code ($d_{\mathrm{prod}} = 0.2018$, mult.~5) strictly beats all 99 proper 32-PSK LCD classes ($\max d_{\mathrm{prod}} = 0.1359$, mult.~32).
- **Large-Scale Paired Monte Carlo Verification (2M–8M blocks/point):** Confirmed $0.281$~dB ($6.3\%$ power) / $0.624$~dB ($13.4\%$) savings at $1\%$ / $0.1\%$ BLER over best improper linear 8-PSK $(1,2,3)$ (and $0.814$ / $0.928$~dB over Li's LCD $(1,1,3)$) at $m=3$, and $0.313$ / $0.376$~dB ($7.0\%$ / $8.3\%$) over best proper 32-PSK LCD at $m=5$.
- **Continuous-Time RRC PAPR & Soft-LLR FEC Benchmarks:** Verified $3.7\text{--}5.0$~dB lower $99.9\%$ RRC PAPR than real BOV rotations and $1.6\text{--}2.0$~dB lower than $2\times 2$ Golden-rotated QPSK; verified soft Log-MAP / Max-Log-MAP LLR + outer Extended Hamming~$(8,4)$ ($32\times\text{--}450\times$ lower PER than BPSK+Ham84) and $K=7$ convolutional FEC ($21\times$ lower PER for `F8-Frob` vs BPSK+ConvK7 at $6$~dB).
- **Zero-Dependency C99 Library (`libfrobenius_mod`):** Compiles cleanly under `-std=c99 -O3 -Wall -Wextra -Werror`, passes $400{,}000$ noisy-block reference audits with $0$ ML mismatches, and achieves $65\text{--}193$~Mbps ML decoding on a single Apple M4 Pro core.

**Why Grant Funding Is Needed (Closing the Simulation-to-RF Gap):**
Simulation is *not* physical radio proof. Our existing energy savings exclude synchronization preambles, automatic gain control (AGC), real RF PA AM/AM and AM/PM distortion, oscillator phase noise, and real indoor/outdoor fading channels. We seek public-interest R&D funding to move this open-source modulation block from TRL~3 simulation to TRL~5–6 hardware-verified open infrastructure: a GNU Radio out-of-tree module, physical SDR over-the-air measurements with real DC-to-RF Joules-per-packet accounting, and a fixed-point MCU/HDL core.

---

## 2. Explicit Scope, Scientific Honesty & Risk Boundaries

To ensure realistic expectations for reviewers:
- **No Patent Claims / Open Public Good:** PSK permutation modulation and algebraic SSD are established prior art (Slepian 1965; Boutros & Viterbo 1998; BOV 2004; Li 2005). All software, tables, HDL, and datasets produced under this grant will be released under permissive open-source licenses with zero patent encumbrances.
- **Explicit Failure Boundary:** As documented in our correlation sweep ($\rho \in [0, 1]$), diversity gains require distinct channel fades across the $m$ symbols (achieved via time-slot interleaving, frequency hopping, or OFDM subcarrier spacing wider than coherence bandwidth). Under completely flat common fading ($\rho = 1$), `F8-Frob` merely ties linear $(1,2,3)$ and offers no deployment advantage.
- **Go / No-Go Hardware Criterion:** Our primary hardware evaluation metric is **measured DC-to-RF Joules per CRC-16-verified payload bit** (including preamble, pilots, synchronization, and ARQ retransmissions) on real SDR hardware at equal occupied bandwidth ($99\%$ OBW) and equal Adjacent Channel Leakage Ratio (ACLR). If physical PA/sync overheads erode the simulated gain below statistical significance, we will publish the exact negative hardware findings openly.

---

## 3. Work Plan & Verifiable Milestones (12 Months)

### Milestone 1 (Months 1–3, €12,000): Open-Source GNU Radio OOT Module (`gr-frobenius-mod`)
- **Deliverables:**
  - Production GNU Radio 3.10+ Out-of-Tree (OOT) module `gr-frobenius-mod` wrapping `libfrobenius_mod` with C++20/VOLK SIMD acceleration, Python bindings, and GRC flowgraph blocks.
  - Complete transceiver framing chain: Schmidl--Cox / Barker preamble detection, pilot-aided MMSE channel estimation, frequency-hopping / OFDM-subcarrier diversity mapper, exact Log-MAP and Max-Log-MAP LLR soft demapper, and drop-in hooks for GNU Radio `gr-fec` (convolutional, LDPC, and Hamming decoders) + CRC-16.
  - Automated CI regression suite (Linux/macOS) reproducing baseline BLER and PER curves directly inside GNU Radio.
- **Verification:** Public Git repository release (`v0.1.0`) passing automated loopback & fading-channel GNU Radio flowgraph tests.

### Milestone 2 (Months 3–6, €14,000): Physical SDR & Power-Amplifier Hardware Testbed (USRP / PlutoSDR)
- **Deliverables:**
  - Benchtop conducted and over-the-air (OTA) testbed using open-hardware SDRs (ADALM-Pluto and Ettus USRP B210), programmable RF step attenuators, spectrum analyzer / ACLR capture, and external low-cost IoT Class-AB / Class-E PA evaluation boards (e.g., 868/915 MHz ISM band & 2.4 GHz band).
  - Head-to-head physical measurements comparing `F8-Frob` ($m=3$), `LCD-1357` ($m=4$), `F32-Frob` ($m=5$), linear baselines (`Lin-123`, `LCD-113`, `LCD-1351113`), QPSK, and BOV rotated constellations under:
    1. Equal $99\%$ occupied bandwidth and equal ACLR ($-30$~dBc / $-40$~dBc spectral mask compliance) driving real PA compression;
    2. Real indoor non-line-of-sight (NLOS) multipath corridors and outdoor sub-GHz frequency-hopped telemetry links;
    3. Exact wall-plug / DC-rail PA power consumption per successfully delivered CRC-16 packet.
- **Verification:** Open dataset of raw baseband IQ captures + calibration logs + reproducible Python/C analysis scripts + public technical report.

### Milestone 3 (Months 6–9, €12,000): Fixed-Point MCU Firmware & Open-Silicon HDL Core
- **Deliverables:**
  - Zero-float **Q15 fixed-point C99** encoder, ML detector, and Max-Log-MAP LLR demapper benchmarked on real low-power microcontrollers (ARM Cortex-M0+/M4 e.g. STM32/nRF52 and RISC-V RV32IMC), reporting exact Flash bytes, RAM bytes, and cycles per block.
  - Formal **Lean 4 quantization-error bound** certifying worst-case Q15 fixed-point deviation from exact floating-point ML/Max-Log decision boundaries.
  - Synthesizable, vendor-neutral **Verilog / SystemVerilog** encoder and pipelined ML/Max-Log demapper core with Verilator/cocotb testbenches and open-source ASIC synthesis metrics (gate count, area, dynamic power) via OpenLane / Yosys targeting Sky130 / IHP SG13G2 open PDKs.
- **Verification:** Bit-exact Verilator test suite passing $10^6$ test vectors + microcontroller cycle/power report + Lean 4 fixed-point certificate (`0 sorry`).

### Milestone 4 (Months 9–12, €10,000): BICM-ID Iterative Demapping, Public Release & Standards/IoT Integration Guide
- **Deliverables:**
  - Implement and benchmark **Bit-Interleaved Coded Modulation with Iterative Decoding (BICM-ID)** feeding extrinsic LLRs back into the $m=4$ and $m=5$ soft demappers to eliminate the non-iterative low-SNR BICM penalty identified in our TRL~3 simulations.
  - Complete open-access manuscript submitted to *IEEE Transactions on Wireless Communications* / *IEEE Open Journal of the Communications Society* incorporating all physical SDR measurements.
  - Integration guide and reference firmware patches for open IoT / amateur / satellite telemetry stacks (sub-GHz FHSS sensor nodes, LoRa-like burst links, CubeSat UHF/S-band beacons).
- **Verification:** Reproducible public archive (Zenodo DOI + Git release `v1.0.0`) containing all software, RTL, Lean proofs, and OTA IQ datasets.

---

## 4. Budget Summary (€48,000 Total)

| Category | Description | Allocation (€) |
|---|---|---:|
| Engineering & Software (M1) | `gr-frobenius-mod` GNU Radio OOT, VOLK SIMD, framing/sync, CI | 11,500 |
| SDR & RF Test Equipment (M2) | 2× ADALM-Pluto, USRP B210 access/rental, RF attenuators, PA eval boards, cables/antennas | 4,500 |
| OTA Measurements & Analysis (M2) | Conducted ACLR/PA sweeps, indoor/outdoor FHSS/OFDM trials, dataset curation | 9,500 |
| Embedded Q15 & Open HDL (M3) | Cortex-M/RISC-V Q15 firmware, Lean 4 Q15 proof, SystemVerilog + OpenLane Sky130 synthesis | 11,500 |
| BICM-ID, Documentation & Open Access (M4) | BICM-ID extension, integration guide, open-access publication fees & archival | 7,000 |
| Contingency & Independent Audit | Independent third-party hardware reproduction & code review | 4,000 |
| **Total** | **12-Month Open-Source R&D Programme** | **48,000** |

---

## 5. Impact & Alignment with Public-Interest Wireless Ecosystems

1. **Direct Energy Reduction for Open IoT & Environmental Sensing:** Even a $6\text{--}19\%$ RF transmission energy reduction (at $m=3, 5$ vs.\ linear PSK) and $2.7\text{--}6.4$~dB peak-limited link advantage over algebraic rotated constellations directly translates into extended battery life or increased link margin for open-hardware environmental, wildlife, agricultural, and disaster-resilience telemetry networks.
2. **Zero Lock-In, Auditable Mathematics:** Combining a zero-dependency C99/HDL core with a zero-Mathlib Lean~4 formal proof sets a high bar for verifiable, transparent physical-layer engineering in open telecommunications stacks (GNU Radio, OpenWiFi, SatNOGS, and open-silicon RISC-V radios).
3. **Reusable Open Benchmarks:** The released OTA IQ datasets, PA ACLR measurements, and paired C99 simulation harnesses will serve the broader wireless research community as a standardized benchmark for constant-envelope diversity waveforms.
