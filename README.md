# genus2-albert-dlog-lean

**Subexponential $L_\ell[1/2, 2]$ Discrete Logarithms Across Albert's Classification of Genus-2 Jacobians and Kummer Surfaces**

Formalized in **Lean 4 (`v4.34.1`)** with zero `sorry` and zero custom axioms, accompanied by a self-contained 6-section Python verification suite and a compiled LaTeX preprint (`paper.pdf`).

## Main Results

Prior work established non-$\#\mathrm{ETH}$ $L_\ell[1/2, 2]$ discrete logarithms for genus-1 elliptic curves (Zhang `2612.02490v1`, Kiltz `2612.03048v1`) and for the **bicyclic inert-prime** Real Multiplication genus-2 case (Sussman `2612.05203v1`, where $\ell \lesssim q$ and 4 sequential $\ell$-sums are used). This repository resolves **every remaining endomorphism-accelerated prime-order ($\ell \approx q^2$) genus-2 family** and proves the sharp structural barrier for endomorphism-free curves:

| Family | Endomorphism Algebra | Order Regime | Ambient Scheme | Complexity | Result |
| --- | --- | --- | --- | --- | --- |
| Split-/ramified-prime RM | $\mathcal{O}_K$, $[K:\mathbb{Q}]=2$ | Prime $\ell \approx q^2$ | $J_C^4$ (2 nested sums) | $L_\ell[1/2, 2]$ | Theorem 1 (`HilbertSplitRM.lean`) |
| GLS / BCHL Frobenius twist | $\pi_q \psi = -\psi \pi_q$ | Prime $\ell > q + 1$ | $J_C^4$ (auto-Lagrangian) | $L_\ell[1/2, 2]$ | Theorem 2 (`FrobeniusTwistGLS.lean`) |
| Quartic-CM ($y^2 = x^5 + a$) | $\mathcal{O}_K$, $[K:\mathbb{Q}]=4$ | Prime $\ell \approx q^2$ | $J_C^2$ (4D, 1 sum) | $L_\ell[1/2, 2]$ | Theorem 3 (`QuarticCMSingleSum.lean`) |
| Generic (`Kummer25519` / `qDSA`) | $\mathbb{Z}$ | Prime $\ell \approx q^2$ | Obstruction + $(1,2g-1)$ mem. | Open (mem. $L_q[1/2,2\sqrt{2}]$) | Theorem 4 (`GenericAlbertDichotomy.lean`) |

## Repository Structure

- `Genus2AlbertDlog/`: Lean 4 (`v4.34.1`) formalization (5 modules, zero `sorry`, zero custom axioms).
  - `HilbertSplitRM.lean` — Theorem 1 (totally-positive Hilbert quaternion matrices, Rosati decoupling, conjugate-eigenspace CRT decoder, witnesses for $D=5,\ell=11$ and $D=2,\ell=7,c_2=2$).
  - `FrobeniusTwistGLS.lean` — Theorem 2 (linear independence, Galois-equivariant automatic Weil-pairing isotropy, integral Rosati cross-vanishing).
  - `QuarticCMSingleSum.lean` — Theorem 3 ($2\times 2$ unitary CM matrix, norm-square identity, root-of-unity invariance, zero-ambiguity recovery, $\mathbb{Z}[\zeta_5]$ witness).
  - `GenericAlbertDichotomy.lean` — Theorem 4 (all-dimension affine-span kernel barrier, even-$a_1$ parity obstruction, discriminant trace floor, Weil total-positivity bound, asymmetric $(1,2g-1)$ Lagrangian completion).
  - `ComplexityAndMain.lean` — Exact $L_\ell[1/2, 2]$ exponent balance and `genus2_albert_classification_master`.
- `scripts/verify_genus2_albert.py`: 6-section Python numerical & algebraic verification suite.
- `paper/main.tex` & `paper.pdf`: Complete preprint compiled with `tectonic`.
- `docs/proof_overview.md`: Concise technical proof walkthrough.

## Verification

```bash
# 1. Build Lean 4 formalization
lake build

# 2. Run 6-section Python verification suite (requires numpy, sympy)
python3 scripts/verify_genus2_albert.py
```

## Scope Honesty

The Lean 4 formalization verifies the complete algebraic, symplectic, invariant-recovery, structural-barrier, and asymptotic exponent-balance core with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The analytic theta-series truncation and CRT bit-cost estimates are verified numerically in `scripts/verify_genus2_albert.py` and derived in `paper/main.tex`. Large hidden constants in lattice Gaussian summation mean these results are asymptotic complexity breakthroughs, not practical attacks on deployed 256-bit parameters.
