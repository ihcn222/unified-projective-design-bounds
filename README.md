# Unified Closed-Form Rational Lower Bound for Weighted Real Projective Designs (`v1.0.0`)

This repository contains the LaTeX manuscript, compiled PDF, and exact rational verification suite for:

> **A Unified Closed-Form Rational Lower Bound for Weighted Real Projective Designs via Two $O(d)$-Equivariant Moment Inequalities**
> Yasuyuki Tanaka (ORCID: [0009-0002-6706-4562](https://orcid.org/0009-0002-6706-4562))  
> Zenodo DOI: [10.5281/zenodo.25853353](https://doi.org/10.5281/zenodo.25853353)

## Overview

We establish an explicit, closed-form rational lower bound on the cardinality $N$ of any positively weighted projective $s$-design on $\mathbb{RP}^{d-1}$ (equivalently, any positively weighted antipodal spherical $2s$-design of $2N$ points, i.e., $N$ antipodal pairs with weights $w_i/2$ at $\pm x_i$, on $S^{d-1}$) for all dimensions $d \ge 4$ and strengths $s \ge 2$ **whenever $Q(d,s) > 0$**:

$$
N \ge N_{\mathrm{uni}}(d, 2s) := \binom{d+s-1}{s}\left(1 + \frac{d^2(s^2 - 1 - d)(d + 2s + 4)}{Q(d,s)}\right),
$$

where

$$
Q(d,s) := -d^4 + (2s^2 - 2s - 5)d^3 + (9s^3 + 10s^2 - 12s - 4)d^2 + 4s(s+2)(3s^2 - 2)d + 4s^2(s+2)(s^2 - 1).
$$

Unconditionally, $Q(d,s) > 0$ holds for all $s \ge 3$ and $4 \le d \le s^2 - 1$. For $Q(d,s) \le 0$ (such as $s=2, d \ge 11$), Theorem 1.1 yields no additional lower bound beyond the classical Fisher bound $N \ge D_s(d)$.

### Key Features

- **Zero SDP / LP solvers and zero floating-point arithmetic**: All coefficients in the main theorem are derived algebraically via Dougall's Gegenbauer linearization, Dougall's terminating very-well-poised ${}_5F_4(1)$ summation, explicit $O(d)$ intertwiners, and a null-cone Pfaff--Saalschütz ${}_3F_2(1)$ evaluation.
- **Arbitrary positive weights**: Valid without any equal-weight restriction.
- **Boundary consistency & certified 1D LP improvements**: Strictly exceeds the classical Fisher bound for $4 \le d \le s^2 - 2$, meets $D_s(d)$ at the boundary $d = s^2 - 1$ (consistent with the known tight projective designs $E_8$ at $(d, 2s)=(8,6)$, $N=120$, and the Leech lattice $\Lambda_{24}$ at $(d, 2s)=(24,10)$, $N=98280$), matches the minimal $600$-cell cardinality $N=60$ at $(d, 2s)=(4,10)$, and surpasses the full all-degree 1D Delsarte LP bound in eight spaces across spherical strengths $t = 2s \in \{6,8\}$.
- **Universal Casimir Spectral Cap & Degree-2 Exhaustion (Section 7)**: Proves the universal one-line spectral upper bound $A(a_{2a}) \preceq \frac{a+d-2}{a}I$ for all $I + A(a_{2a}) \succeq 0$, proves via exact $15$-irrep exhaustion on $\mathbb{RP}^5(6,6)$ that $c_{\mathrm{cap}}^{(7,1)} = 143/35$ is the global minimum over all scalar degree-2 Matrix-SOS cubic caps (attained uniquely up to positive scalar multiplication by the $(7,1)$ ray), and verifies the sharp $63$-line $W(E_6)$ boundary spectrum directly in exact $\mathbb{Q}$-arithmetic.

## Selected Specializations (Table 1)

| $t = 2s$ | $d$ | Fisher $D_s(d)$ | $N_{\mathrm{uni}}(d,2s)$ (exact) | $\lceil N_{\mathrm{uni}} \rceil$ | 1D LP $\lceil \cdot \rceil$ | Remarks |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| 6 | 4 | 20 | $236/11 \approx 21.455$ | 22 | 21 | $+1$ over full 1D LP |
| 6 | 5 | 35 | $13720/367 \approx 37.384$ | 38 | 37 | $+1$ over full 1D LP |
| 6 | 6 | 56 | $34776/589 \approx 59.042$ | 60 | 58 | $+2$ over full 1D LP |
| 6 | 7 | 84 | $2278920/26297 \approx 86.661$ | 87 | 86 | $+1$ over full 1D LP |
| 6 | 8 | 120 | $120$ | 120 | 120 | Tight ($E_8$ root system) |
| 8 | 4 | 35 | $5215/138 \approx 37.790$ | 38 | 37 | $+1$ over full 1D LP |
| 8 | 5 | 70 | $50940/667 \approx 76.372$ | 77 | 75 | $+2$ over full 1D LP |
| 8 | 6 | 126 | $114660/829 \approx 138.311$ | 139 | 137 | $+2$ over full 1D LP |
| 8 | 7 | 210 | $357665/1548 \approx 231.050$ | 232 | 231 | $+1$ over full 1D LP |
| 10 | 4 | 56 | $60$ | 60 | 60 | Minimal ($600$-cell) |

## Repository Layout

```text
.
├── paper/
│   ├── main.tex                       # Full LaTeX manuscript
│   └── main.pdf                       # Compiled PDF
├── verify/
│   ├── verify_unified_theorem.py      # Standalone 7/7 exact SymPy verifier
│   ├── verify_lp_benchmarks.py        # Pure rational all-degree 1D LP benchmark verifier
│   ├── lp_certificates_1d.json        # Frozen exact rational 1D LP primal/dual certificates
│   └── run_release_checks.py          # Fail-closed release & integrity gate
├── .zenodo.json                       # Zenodo deposit metadata
├── CITATION.cff                       # Citation File Format metadata
├── LICENSE                            # Dual license (MIT code / CC-BY-4.0 paper)
├── README.md                          # This file
├── SHA256SUMS.txt                     # SHA-256 manifest for all release files
└── requirements.txt                   # Python dependency (sympy>=1.12)
```

## Quick Reproduction

Requirements: Python 3.10+ and SymPy (`pip install -r requirements.txt`; verified with SymPy 1.13.3).

```bash
# 1. Run the standalone 7/7 exact rational symbolic verifier (strict warning mode)
python3 -W error verify/verify_unified_theorem.py

# 2. Run the exact rational all-degree 1D LP benchmark verifier
python3 -W error verify/verify_lp_benchmarks.py

# 3. Run the full release & integrity gate (hashes, metadata, hygiene, & both verifiers)
python3 -W error verify/run_release_checks.py --release-gate --final-release
```

## Scope & Limitations

- The proofs in `paper/main.tex` are self-contained human proofs supplemented by exact rational SymPy verification in `verify/verify_unified_theorem.py` (Blocks 1--7, including explicit $(2,1)$ coordinate tensor norms, symbolic Gegenbauer derivations, finite-sum hypergeometric cross-checks with exact sign matching, full symbolic positivity of $Q(d,s) > 0$, and exact $\mathbb{Q}$-arithmetic diagonalization of the $63$-line $W(E_6)$ boundary configuration).
- The 1D Delsarte LP benchmark column (integer ceilings) in Table 1 is certified by `verify/verify_lp_benchmarks.py` across 9 rows in `verify/lp_certificates_1d.json` (8 rows with exact rational primal + all-degree dual certificates for $t \in \{6, 8\}$, plus the $600$-cell primal certificate with upper bound $60$ from $600$-cell existence; the tight $E_8$ row $120$ relies on the Fisher bound and $E_8$ existence). Floating-point LP was used offline only to discover those certificates; the verifier itself uses zero floating-point operations.
- Formalization in a proof assistant such as Lean 4, as well as $3$-point semidefinite programming bounds for individual spaces (such as $\mathbb{RP}^5(6,6)$ beyond $N \ge 60$), are left for future work.

## License

- **Code** (`verify/`): [MIT License](LICENSE)
- **Manuscript & Documentation** (`paper/`, `README.md`): [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/)

## Tested Environment

- Python 3.11.2 / SymPy 1.13.3 (`python3 -W error`)
- pdfTeX 3.141592653-2.6-1.40.24 (TeX Live 2022/Debian, `lmodern`)
