# Blind to the Coupling: Algebraic Birkhoff Contraction, Cross-Ratio Gauge Classification, Strong-Coupling Saturation, and Multi-Step Projective Obstructions for Coupled Z_2 Transfer Kernels

**AIRR.SCIENCE Record:** [ARR-2026-6M8PMVHTMH8YZ9ND](https://airr.science/papers/ARR-2026-6M8PMVHTMH8YZ9ND/) (Version 2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Code & Data License:** MIT | **Manuscript License:** CC-BY-4.0

## Overview

This repository contains the complete, self-contained Version 2 manuscript, standalone zero-Mathlib Lean 4.36.0 formalization (41 audited headline declarations), AST-audited zero-floating-point Python/SymPy verification suite, and publication figures for **ARR-2026-6M8PMVHTMH8YZ9ND**.

### Main Results
1. **Exact Cross-Ratio Gauge Classification** (`crossRatio_gauge_classify_iff`): $R_B \equiv R_A$ iff $B = D_u A D_v$ for strictly positive diagonal $u, v$.
2. **Complete Algebraic Birkhoff--Bushell Contraction & Sharpness** (`birkhoff_multiplicative_contraction`, `birkhoff_sos_identity`, `birkhoff_tanh_identity`, `birkhoff_image_sharpness`): square-root-free contraction over any ordered field (with constructive `QRat` witness).
3. **Tensor-Product Degeneration & Strong-Coupling Saturation** (`coupled_and_sym_blind_exact`, `strong_coupling_odd_rayleigh`, `strong_coupling_row_sum_upper`, `strong_coupling_saturation_sharp`): $\sup_{w>0} \rho(D_w K_L) = \lim_{\gamma\to\infty} \rho(T_{L,\beta,\gamma}) = \tanh(\beta L) = \kappa(K_L)$.
4. **Multi-Step Blocking Wall & Step-2 Ferromagnetic Worsening** (`multistep_blocking_wall`, `step2_antipodal_expectation_identity`, `step2_open_chain_ferro_worsening`): logarithmic blocking wall $m = \Omega(\log L / \log(1/r))$ for $K_L^m$, and strict ferromagnetic worsening $R_{T^2}(+,-;+,-) > \Phi(K_L^2)$ for all $L \ge 2$ on open chains.
5. **Complete $L=2$ 4-Eigenvalue Spectral Resolution & Finite-Index Collatz--Wielandt** (`L2_perron_and_even_eigenpairs`, `L2_complete_eigenvalue_ordering_and_gap`, `L2_basis_completeness_and_simplicity`, `collatz_wielandt_real`, `collatz_wielandt_complex`).

## Quick Reproduction

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 build & axiom audit
lake build
lake env lean -DwarningAsError=true lean/AuditAxioms.lean

# 2. AST zero-float audit + exact SymPy/Fraction verification + pytest
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
