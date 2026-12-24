import Mathlib

namespace Genus2AlbertDlog

/-!
# Theorem 2: Anti-Commuting Frobenius-Twist (GLS / BCHL) Automatic Lagrangian Collapse

On any prime-order (`ℓ > q + 1`) genus-2 Jacobian / Kummer surface equipped with a
geometric endomorphism `ψ` anti-commuting with `𝔽_q`-Frobenius (`π ∘ ψ = - ψ ∘ π`):
1. `P₁ ∈ ker(π - 1)` and `P₂ = ψ(P₁) ∈ ker(π + 1)` are linearly independent over `𝔽_ℓ`.
2. `Q₁ = x • P₁` transfers identically to `ψ(Q₁) = x • P₂`.
3. By Galois equivariance of the Weil pairing, `(q + 1) * ω(P₁, ψ(P₁)) = 0`, so
   `ℓ > q + 1` forces `ω(P₁, ψ(P₁)) = 0` automatically — `span{P₁, ψ(P₁)}` is a
   maximal isotropic (Lagrangian) rank-2 subgroup!
4. When `ψ` is Rosati-symmetric (`E(ψ u, v) = E(u, ψ v)`), skew-symmetry forces
   `E(u, ψ u) = 0` identically over `ℤ`.
-/

/-- Linear independence of `P₁ ∈ ker(π - 1)` and `ψ(P₁) ∈ ker(π + 1)` over `F` (`char ≠ 2`). -/
theorem gls_twist_linear_independent
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (hchar : (2 : F) ≠ 0)
    (π ψ : V →ₗ[F] V)
    (hanti : π.comp ψ = -(ψ.comp π))
    (P1 : V) (hfix : π P1 = P1) (hne : ψ P1 ≠ 0)
    (a b : F) (hlin : a • P1 + b • ψ P1 = 0) :
    a = 0 ∧ b = 0 := by
  have hpi_psi : π (ψ P1) = -(ψ P1) := by
    have := LinearMap.congr_fun hanti P1
    simpa [hfix] using this
  have hlin2 : a • P1 - b • ψ P1 = 0 := by
    have h0 : π (a • P1 + b • ψ P1) = 0 := by rw [hlin, map_zero]
    rw [map_add, map_smul, map_smul, hfix, hpi_psi, smul_neg, ← sub_eq_add_neg] at h0
    exact h0
  have hsum : (2 : F) • (a • P1) = 0 := by
    have := congr_arg₂ (· + ·) hlin hlin2
    have hsimp : (a • P1 + b • ψ P1) + (a • P1 - b • ψ P1) = (2 : F) • (a • P1) := by
      rw [two_smul]; abel
    rw [hsimp, add_zero] at this
    exact this
  have hdiff : (2 : F) • (b • ψ P1) = 0 := by
    have := congr_arg₂ (· - ·) hlin hlin2
    have hsimp : (a • P1 + b • ψ P1) - (a • P1 - b • ψ P1) = (2 : F) • (b • ψ P1) := by
      rw [two_smul]; abel
    rw [hsimp, sub_zero] at this
    exact this
  have hP1_ne : P1 ≠ 0 := by
    intro h0; exact hne (by rw [h0, map_zero])
  constructor
  · have : a • P1 = 0 := (smul_eq_zero.mp hsum).resolve_left hchar
    exact (smul_eq_zero.mp this).resolve_right hP1_ne
  · have : b • ψ P1 = 0 := (smul_eq_zero.mp hdiff).resolve_left hchar
    exact (smul_eq_zero.mp this).resolve_right hne

/-- Scalar transfer: `Q₁ = x • P₁` gives `ψ(Q₁) = x • ψ(P₁)`. -/
theorem gls_twist_scalar_transfer
    {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    (ψ : V →ₗ[F] V) (P1 Q1 : V) (x : F) (hQ : Q1 = x • P1) :
    ψ Q1 = x • ψ P1 := by
  rw [hQ, map_smul]

/-- Galois-equivariant automatic Weil-pairing isotropy: `(q + 1) * ω(P₁, ψ(P₁)) = 0`,
    hence whenever `2 ≠ 0` and `q + 1 ≠ 0` in `F` (e.g. odd prime `ℓ > q + 1`), the
    entire 2D plane `span{P₁, ψ(P₁)}` is isotropic. -/
theorem gls_twist_automatic_lagrangian
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (h2 : (2 : F) ≠ 0)
    (ω : V →ₗ[F] V →ₗ[F] F)
    (hskew : ∀ u v, ω u v = -ω v u)
    (q : F) (hq : q + 1 ≠ 0)
    (π ψ : V →ₗ[F] V)
    (hgal : ∀ u v, ω (π u) (π v) = q * ω u v)
    (hanti : π.comp ψ = -(ψ.comp π))
    (P1 : V) (hfix : π P1 = P1) :
    ω P1 (ψ P1) = 0 ∧
    ∀ a1 b1 a2 b2 : F,
      ω (a1 • P1 + b1 • ψ P1) (a2 • P1 + b2 • ψ P1) = 0 := by
  have hpi_psi : π (ψ P1) = -(ψ P1) := by
    have := LinearMap.congr_fun hanti P1
    simpa [hfix] using this
  have heq : q * ω P1 (ψ P1) = -ω P1 (ψ P1) := by
    have h1 := hgal P1 (ψ P1)
    rw [hfix, hpi_psi, map_neg] at h1
    exact h1.symm
  have hzero : ω P1 (ψ P1) = 0 :=
    (mul_eq_zero.mp (by linear_combination heq : (q + 1) * ω P1 (ψ P1) = 0)).resolve_left hq
  have hzero_rev : ω (ψ P1) P1 = 0 := by rw [hskew, hzero, neg_zero]
  have hself : ∀ u : V, ω u u = 0 := by
    intro u
    have := hskew u u
    exact (mul_eq_zero.mp (by linear_combination this : (2 : F) * ω u u = 0)).resolve_left h2
  refine ⟨hzero, ?_⟩
  intro a1 b1 a2 b2
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
             smul_eq_mul, hself, hzero, hzero_rev, mul_zero, add_zero]

/-- Alternating-form version that also works in characteristic 2 (no `2 ≠ 0` required). -/
theorem gls_twist_automatic_lagrangian_alt
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ω : V →ₗ[F] V →ₗ[F] F)
    (halt : ∀ u, ω u u = 0)
    (hskew : ∀ u v, ω u v = -ω v u)
    (q : F) (hq : q + 1 ≠ 0)
    (π ψ : V →ₗ[F] V)
    (hgal : ∀ u v, ω (π u) (π v) = q * ω u v)
    (hanti : π.comp ψ = -(ψ.comp π))
    (P1 : V) (hfix : π P1 = P1) :
    ω P1 (ψ P1) = 0 ∧
    ∀ a1 b1 a2 b2 : F,
      ω (a1 • P1 + b1 • ψ P1) (a2 • P1 + b2 • ψ P1) = 0 := by
  have hpi_psi : π (ψ P1) = -(ψ P1) := by
    have := LinearMap.congr_fun hanti P1
    simpa [hfix] using this
  have heq : q * ω P1 (ψ P1) = -ω P1 (ψ P1) := by
    have h1 := hgal P1 (ψ P1)
    rw [hfix, hpi_psi, map_neg] at h1
    exact h1.symm
  have hzero : ω P1 (ψ P1) = 0 :=
    (mul_eq_zero.mp (by linear_combination heq : (q + 1) * ω P1 (ψ P1) = 0)).resolve_left hq
  have hzero_rev : ω (ψ P1) P1 = 0 := by rw [hskew, hzero, neg_zero]
  refine ⟨hzero, ?_⟩
  intro a1 b1 a2 b2
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
             smul_eq_mul, halt, hzero, hzero_rev, mul_zero, add_zero]

/-- Exact integral Rosati-symmetric cross-vanishing: if `E` is skew-symmetric,
    `ψ` is Rosati-symmetric (`E (ψ u) v = E u (ψ v)`), and `2` is regular in `R`,
    then `E u (ψ u) = 0` for every `u`. -/
theorem rosati_symmetric_cross_vanishing
    {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (hreg2 : ∀ z : R, 2 * z = 0 → z = 0)
    (E : W →ₗ[R] W →ₗ[R] R)
    (hskew : ∀ u v, E u v = -E v u)
    (ψ : W →ₗ[R] W)
    (hros : ∀ u v, E (ψ u) v = E u (ψ v))
    (u : W) :
    E u (ψ u) = 0 := by
  have h1 : E u (ψ u) = -E u (ψ u) := by
    calc E u (ψ u) = E (ψ u) u := (hros u u).symm
      _ = -E u (ψ u) := hskew (ψ u) u
  apply hreg2
  linear_combination h1

end Genus2AlbertDlog
