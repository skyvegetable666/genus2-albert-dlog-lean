import Mathlib

open Matrix

namespace Genus2AlbertDlog

/-!
# Theorem 3: Quartic-CM Single-Surface `J_C²` Collapse & Root-of-Unity-Invariant Recovery

On a quartic-CM genus-2 Jacobian (`End(J_C) = O_K`, `[K : ℚ] = 4`, `K/K_+` CM involution
`star`), at any degree-1 split prime `l₁ ∣ ℓ` with `l₁ ≠ l̄₁` and `l₁ l̄₁ = (ϖ_+)`,
the `2×2` unitary CM matrix `M₂(u, v) = [[u, v], [-v̄, ū]]` collapses the ambient
abelian scheme from 8D (`J_C⁴`) to 4D (`J_C²`). Its invariants
`(Ã, B̃) = (u ū - v v̄, u v̄)` are invariant under all roots of unity `ζ ∈ μ(K)`
and recover `x ∈ 𝔽_ℓ` with zero sign or unit ambiguity.
-/

/-- The `2×2` unitary CM matrix `[[u, v], [-star v, star u]]`. -/
def cmMat2 {R : Type*} [CommRing R] (star : R →+* R) (u v : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![u, v; -star v, star u]

/-- The Rosati/conjugate-transpose adjoint of `cmMat2`. -/
def cmAdjoint2 {R : Type*} [CommRing R] (star : R →+* R) (u v : R) :
    Matrix (Fin 2) (Fin 2) R :=
  (cmMat2 star u v)ᵀ.map star

/-- Unitary identity: `M₂† M₂ = (u ū + v v̄) I₂`. -/
theorem cmAdjoint2_mul_cmMat2
    {R : Type*} [CommRing R] (star : R →+* R)
    (hinv : ∀ a, star (star a) = a) (u v : R) :
    cmAdjoint2 star u v * cmMat2 star u v =
      (u * star u + v * star v) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cmAdjoint2, cmMat2, Matrix.mul_apply, Fin.sum_univ_two, map_neg, hinv] <;> ring

/-- Unitary identity: `M₂ M₂† = (u ū + v v̄) I₂`. -/
theorem cmMat2_mul_cmAdjoint2
    {R : Type*} [CommRing R] (star : R →+* R)
    (hinv : ∀ a, star (star a) = a) (u v : R) :
    cmMat2 star u v * cmAdjoint2 star u v =
      (u * star u + v * star v) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cmAdjoint2, cmMat2, Matrix.mul_apply, Fin.sum_univ_two, map_neg, hinv] <;> ring

/-- Normalized CM invariants `Ã = u ū - v v̄` and `B̃ = u v̄`. -/
def cmInvA {R : Type*} [CommRing R] (star : R →+* R) (u v : R) : R :=
  u * star u - v * star v

def cmInvB {R : Type*} [CommRing R] (star : R →+* R) (u v : R) : R :=
  u * star v

/-- Exact norm-square identity: `Ã² + 4 B̃ B̃* = (u ū + v v̄)²`. -/
theorem cmInv_norm_sq_identity
    {R : Type*} [CommRing R] (star : R →+* R)
    (hinv : ∀ a, star (star a) = a) (u v : R) :
    (cmInvA star u v) ^ 2 + 4 * cmInvB star u v * star (cmInvB star u v) =
      (u * star u + v * star v) ^ 2 := by
  simp only [cmInvA, cmInvB, map_mul, hinv]
  ring

/-- Complete root-of-unity invariance: scaling `(u, v) ↦ (ζ u, ζ v)` with `ζ ζ* = 1`
    leaves both `Ã` and `B̃` identically unchanged. -/
theorem cmInv_unit_invariance
    {R : Type*} [CommRing R] (star : R →+* R) (ζ u v : R)
    (hunit : ζ * star ζ = 1) :
    cmInvA star (ζ * u) (ζ * v) = cmInvA star u v ∧
    cmInvB star (ζ * u) (ζ * v) = cmInvB star u v := by
  constructor
  · simp only [cmInvA, map_mul]
    calc (ζ * u) * (star ζ * star u) - (ζ * v) * (star ζ * star v)
        = (ζ * star ζ) * (u * star u - v * star v) := by ring
      _ = u * star u - v * star v := by rw [hunit, one_mul]
  · simp only [cmInvB, map_mul]
    calc (ζ * u) * (star ζ * star v)
        = (ζ * star ζ) * (u * star v) := by ring
      _ = u * star v := by rw [hunit, one_mul]

/-- Zero-ambiguity recovery modulo the split prime ideal `l₁`:
    `u + x v ≡ 0 (mod l₁)` and `-v̄ + x ū ≡ 0 (mod l₁)` with `v, ū ≢ 0 (mod l₁)`
    imply `u ū + v v̄ ≡ 0 (mod l₁)`, `B̃* ≢ 0 (mod l₁)`, and
    `-φ₁(Ã) * (2 φ₁(B̃*))⁻¹ = x`. -/
theorem cmInv_zero_ambiguity_recovery
    {R F : Type*} [CommRing R] [Field F]
    (h2 : (2 : F) ≠ 0)
    (star : R →+* R) (hinv : ∀ a, star (star a) = a)
    (φ1 φ1_bar : R →+* F)
    (hcompat : ∀ z, φ1 (star z) = φ1_bar z)
    (u v : R) (x : F)
    (h1 : φ1 u + x * φ1 v = 0)
    (h2eq : -φ1_bar v + x * φ1_bar u = 0)
    (hv : φ1 v ≠ 0) (hubar : φ1_bar u ≠ 0) :
    φ1 (u * star u + v * star v) = 0 ∧
    φ1 (star (cmInvB star u v)) ≠ 0 ∧
    -φ1 (cmInvA star u v) * (2 * φ1 (star (cmInvB star u v)))⁻¹ = x := by
  have hu_eq : φ1 u = -x * φ1 v := by linear_combination h1
  have hvbar_eq : φ1_bar v = x * φ1_bar u := by linear_combination -h2eq
  have hBstar : φ1 (star (cmInvB star u v)) = φ1_bar u * φ1 v := by
    simp only [cmInvB, map_mul, hinv, hcompat]
  have hBne : φ1 (star (cmInvB star u v)) ≠ 0 := by
    rw [hBstar]
    exact mul_ne_zero hubar hv
  have hA : φ1 (cmInvA star u v) = -2 * x * (φ1_bar u * φ1 v) := by
    simp only [cmInvA, map_sub, map_mul, hcompat, hu_eq, hvbar_eq]
    ring
  have hnorm0 : φ1 (u * star u + v * star v) = 0 := by
    simp only [map_add, map_mul, hcompat, hu_eq, hvbar_eq]
    ring
  refine ⟨hnorm0, hBne, ?_⟩
  rw [hA, hBstar]
  have hden : 2 * (φ1_bar u * φ1 v) ≠ 0 := mul_ne_zero h2 (mul_ne_zero hubar hv)
  field_simp [hden]

/-- Cyclotomic integer ring `ℤ[ζ₅]` represented on the basis `(1, ζ₅, ζ₅², ζ₅³)`. -/
@[ext]
structure Zeta5Elem where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
deriving DecidableEq, Repr

namespace Zeta5Elem

def mulExact (x y : Zeta5Elem) : Zeta5Elem :=
  let c0 := x.a0 * y.a0
  let c1 := x.a0 * y.a1 + x.a1 * y.a0
  let c2 := x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0
  let c3 := x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0
  let c4 := x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1
  let c5 := x.a2 * y.a3 + x.a3 * y.a2
  let c6 := x.a3 * y.a3
  ⟨c0 - c4 + c5, c1 - c4 + c6, c2 - c4, c3 - c4⟩

def conj (x : Zeta5Elem) : Zeta5Elem :=
  ⟨x.a0 - x.a1, -x.a1, x.a3 - x.a1, x.a2 - x.a1⟩

def evalZ11 (x : Zeta5Elem) : ZMod 11 :=
  (x.a0 : ZMod 11) + 3 * (x.a1 : ZMod 11) + 9 * (x.a2 : ZMod 11) + 5 * (x.a3 : ZMod 11)

/-- Concrete `ℤ[ζ₅]` witness at split prime `ℓ = 11`, `x = 7`:
    `π₅ = (-3, -2, -1, -3)`, `u = (2, 0, 2, 1)`, `v = (-2, -1, -1, -2)`. -/
theorem witness_zeta5_l11_x7 :
    let pi5 : Zeta5Elem := ⟨-3, -2, -1, -3⟩
    let pi_plus := mulExact pi5 (conj pi5)
    let u : Zeta5Elem := ⟨2, 0, 2, 1⟩
    let v : Zeta5Elem := ⟨-2, -1, -1, -2⟩
    let uu := mulExact u (conj u)
    let vv := mulExact v (conj v)
    let sum_norm : Zeta5Elem := ⟨uu.a0 + vv.a0, uu.a1 + vv.a1, uu.a2 + vv.a2, uu.a3 + vv.a3⟩
    let A_tilde : Zeta5Elem := ⟨uu.a0 - vv.a0, uu.a1 - vv.a1, uu.a2 - vv.a2, uu.a3 - vv.a3⟩
    let B_bar := mulExact (conj u) v
    sum_norm = pi_plus ∧
    evalZ11 pi5 = 0 ∧
    evalZ11 u + 7 * evalZ11 v = 0 ∧
    -evalZ11 A_tilde = (7 : ZMod 11) * (2 * evalZ11 B_bar) ∧
    (2 * evalZ11 B_bar) ≠ 0 := by
  decide

end Zeta5Elem

end Genus2AlbertDlog
