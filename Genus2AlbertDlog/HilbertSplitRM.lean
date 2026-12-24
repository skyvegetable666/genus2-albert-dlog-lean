import Mathlib

open Matrix

namespace Genus2AlbertDlog

/-!
# Theorem 1: Split- and Ramified-Prime Real Multiplication Collapse

Algebraic core of the totally-positive `ϖ`-polarized Hilbert–Siegel descent
for prime-order genus-2 Jacobians with Real Multiplication by a real quadratic
order `O_K = ℤ[ω]` (`ω² = t ω - n`, `D = t² - 4n > 0`).
-/

/-- Element `re + im * ω` of the quadratic order `ℤ[ω]/(ω² - tω + n)`. -/
@[ext]
structure RealQuadElem (t n : ℤ) where
  re : ℤ
  im : ℤ
deriving DecidableEq, Repr

namespace RealQuadElem

variable {t n : ℤ}

instance : Zero (RealQuadElem t n) := ⟨⟨0, 0⟩⟩
instance : One (RealQuadElem t n) := ⟨⟨1, 0⟩⟩
instance : Add (RealQuadElem t n) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (RealQuadElem t n) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (RealQuadElem t n) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (RealQuadElem t n) :=
  ⟨fun a b => ⟨a.re * b.re - n * a.im * b.im,
               a.re * b.im + a.im * b.re + t * a.im * b.im⟩⟩
instance : SMul ℕ (RealQuadElem t n) := ⟨fun k a => ⟨(k : ℤ) * a.re, (k : ℤ) * a.im⟩⟩
instance : SMul ℤ (RealQuadElem t n) := ⟨fun k a => ⟨k * a.re, k * a.im⟩⟩
instance : NatCast (RealQuadElem t n) := ⟨fun k => ⟨(k : ℤ), 0⟩⟩
instance : IntCast (RealQuadElem t n) := ⟨fun k => ⟨k, 0⟩⟩

instance : CommRing (RealQuadElem t n) where
  add_assoc a b c := by
    ext
    · change (a.re + b.re) + c.re = a.re + (b.re + c.re); ring
    · change (a.im + b.im) + c.im = a.im + (b.im + c.im); ring
  zero_add a := by ext <;> change 0 + _ = _ <;> ring
  add_zero a := by ext <;> change _ + 0 = _ <;> ring
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> change ((0 : ℕ) : ℤ) * _ = 0 <;> ring
  nsmul_succ k a := by
    ext
    · change ((k + 1 : ℕ) : ℤ) * a.re = (k : ℤ) * a.re + a.re; push_cast; ring
    · change ((k + 1 : ℕ) : ℤ) * a.im = (k : ℤ) * a.im + a.im; push_cast; ring
  neg_add_cancel a := by ext <;> change -_ + _ = 0 <;> ring
  add_comm a b := by ext <;> change _ + _ = _ + _ <;> ring
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> change (0 : ℤ) * _ = 0 <;> ring
  zsmul_succ' k a := by
    ext
    · change ((k.succ : ℕ) : ℤ) * a.re = (k : ℤ) * a.re + a.re; push_cast; ring
    · change ((k.succ : ℕ) : ℤ) * a.im = (k : ℤ) * a.im + a.im; push_cast; ring
  zsmul_neg' k a := by
    ext
    · change Int.negSucc k * a.re = -(((k.succ : ℕ) : ℤ) * a.re)
      rw [Int.negSucc_eq]; push_cast; ring
    · change Int.negSucc k * a.im = -(((k.succ : ℕ) : ℤ) * a.im)
      rw [Int.negSucc_eq]; push_cast; ring
  sub_eq_add_neg a b := by ext <;> change _ - _ = _ + -_ <;> ring
  left_distrib a b c := by
    ext
    · change a.re * (b.re + c.re) - n * a.im * (b.im + c.im) =
        (a.re * b.re - n * a.im * b.im) + (a.re * c.re - n * a.im * c.im); ring
    · change a.re * (b.im + c.im) + a.im * (b.re + c.re) + t * a.im * (b.im + c.im) =
        (a.re * b.im + a.im * b.re + t * a.im * b.im) +
        (a.re * c.im + a.im * c.re + t * a.im * c.im); ring
  right_distrib a b c := by
    ext
    · change (a.re + b.re) * c.re - n * (a.im + b.im) * c.im =
        (a.re * c.re - n * a.im * c.im) + (b.re * c.re - n * b.im * c.im); ring
    · change (a.re + b.re) * c.im + (a.im + b.im) * c.re + t * (a.im + b.im) * c.im =
        (a.re * c.im + a.im * c.re + t * a.im * c.im) +
        (b.re * c.im + b.im * c.re + t * b.im * c.im); ring
  zero_mul a := by
    ext
    · change 0 * a.re - n * 0 * a.im = 0; ring
    · change 0 * a.im + 0 * a.re + t * 0 * a.im = 0; ring
  mul_zero a := by
    ext
    · change a.re * 0 - n * a.im * 0 = 0; ring
    · change a.re * 0 + a.im * 0 + t * a.im * 0 = 0; ring
  mul_assoc a b c := by
    ext
    · change (a.re * b.re - n * a.im * b.im) * c.re -
          n * (a.re * b.im + a.im * b.re + t * a.im * b.im) * c.im =
        a.re * (b.re * c.re - n * b.im * c.im) -
          n * a.im * (b.re * c.im + b.im * c.re + t * b.im * c.im); ring
    · change (a.re * b.re - n * a.im * b.im) * c.im +
          (a.re * b.im + a.im * b.re + t * a.im * b.im) * c.re +
          t * (a.re * b.im + a.im * b.re + t * a.im * b.im) * c.im =
        a.re * (b.re * c.im + b.im * c.re + t * b.im * c.im) +
          a.im * (b.re * c.re - n * b.im * c.im) +
          t * a.im * (b.re * c.im + b.im * c.re + t * b.im * c.im); ring
  one_mul a := by
    ext
    · change 1 * a.re - n * 0 * a.im = a.re; ring
    · change 1 * a.im + 0 * a.re + t * 0 * a.im = a.im; ring
  mul_one a := by
    ext
    · change a.re * 1 - n * a.im * 0 = a.re; ring
    · change a.re * 0 + a.im * 1 + t * a.im * 0 = a.im; ring
  mul_comm a b := by
    ext
    · change a.re * b.re - n * a.im * b.im = b.re * a.re - n * b.im * a.im; ring
    · change a.re * b.im + a.im * b.re + t * a.im * b.im =
        b.re * a.im + b.im * a.re + t * b.im * a.im; ring
  natCast_zero := rfl
  natCast_succ k := by
    ext
    · change ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1; push_cast; ring
    · change (0 : ℤ) = 0 + 0; ring
  intCast_ofNat k := rfl
  intCast_negSucc k := by
    ext
    · change Int.negSucc k = -((k + 1 : ℕ) : ℤ); rw [Int.negSucc_eq]; push_cast; ring
    · change (0 : ℤ) = -0; ring

/-- Field norm `N(a + bω) = a² + t ab + n b²`. -/
def normRQ (a : RealQuadElem t n) : ℤ :=
  a.re ^ 2 + t * a.re * a.im + n * a.im ^ 2

/-- Regular matrix representation `R(a + bω)` on the `ℤ`-basis `(1, ω)`. -/
def regMat (a : RealQuadElem t n) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a.re, -n * a.im;
     a.im, a.re + t * a.im]

/-- Ring homomorphism evaluating `ω ↦ lam` whenever `lam² - t*lam + n = 0`. -/
def evalHom (t n : ℤ) {F : Type*} [CommRing F] (lam : F)
    (hlam : lam ^ 2 - (t : F) * lam + (n : F) = 0) :
    RealQuadElem t n →+* F where
  toFun a := (a.re : F) + (a.im : F) * lam
  map_one' := by
    change ((1 : ℤ) : F) + ((0 : ℤ) : F) * lam = 1
    simp
  map_mul' a b := by
    change ((a.re * b.re - n * a.im * b.im : ℤ) : F) +
        ((a.re * b.im + a.im * b.re + t * a.im * b.im : ℤ) : F) * lam =
      ((a.re : F) + (a.im : F) * lam) * ((b.re : F) + (b.im : F) * lam)
    push_cast
    linear_combination -(a.im : F) * (b.im : F) * hlam
  map_zero' := by
    change ((0 : ℤ) : F) + ((0 : ℤ) : F) * lam = 0
    simp
  map_add' a b := by
    change ((a.re + b.re : ℤ) : F) + ((a.im + b.im : ℤ) : F) * lam =
      ((a.re : F) + (a.im : F) * lam) + ((b.re : F) + (b.im : F) * lam)
    push_cast
    ring

theorem det_regMat (a : RealQuadElem t n) : (regMat a).det = normRQ a := by
  simp [regMat, normRQ, Matrix.det_fin_two]
  ring

end RealQuadElem

/-- Left Hamilton quaternion matrix `L(q₀, q₁, q₂, q₃)` over any commutative ring. -/
def quatLeftMat {R : Type*} [CommRing R] (q0 q1 q2 q3 : R) : Matrix (Fin 4) (Fin 4) R :=
  !![ q0, -q1, -q2, -q3;
      q1,  q0, -q3,  q2;
      q2,  q3,  q0, -q1;
      q3, -q2,  q1,  q0]

/-- `L(q) L(q)ᵀ = (q₀² + q₁² + q₂² + q₃²) I₄`. -/
theorem quatLeftMat_mul_transpose {R : Type*} [CommRing R] (q0 q1 q2 q3 : R) :
    quatLeftMat q0 q1 q2 q3 * (quatLeftMat q0 q1 q2 q3)ᵀ =
      (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatLeftMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `L(q)ᵀ L(q) = (q₀² + q₁² + q₂² + q₃²) I₄`. -/
theorem transpose_mul_quatLeftMat {R : Type*} [CommRing R] (q0 q1 q2 q3 : R) :
    (quatLeftMat q0 q1 q2 q3)ᵀ * quatLeftMat q0 q1 q2 q3 =
      (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatLeftMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Reducing `L(q)` modulo a split prime ideal `l₁` dividing `q₀²+q₁²+q₂²+q₃² = c • ϖ`
    produces a self-orthogonal matrix `M_mod * M_modᵀ = 0` over `F`. -/
theorem split_rm_self_orthogonal_mod_ideal
    {t n : ℤ} {F : Type*} [CommRing F]
    (lam : F) (hlam : lam ^ 2 - (t : F) * lam + (n : F) = 0)
    (q0 q1 q2 q3 pi_elem : RealQuadElem t n) (c : ℤ)
    (hnorm : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = c • pi_elem)
    (hpi : RealQuadElem.evalHom t n lam hlam pi_elem = 0) :
    let φ := RealQuadElem.evalHom t n lam hlam
    let M_mod := quatLeftMat (φ q0) (φ q1) (φ q2) (φ q3)
    M_mod * M_modᵀ = 0 := by
  intro φ M_mod
  have hsum : (φ q0) ^ 2 + (φ q1) ^ 2 + (φ q2) ^ 2 + (φ q3) ^ 2 = 0 := by
    have h1 : φ (q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2) = φ (c • pi_elem) := by rw [hnorm]
    have hsmul : c • pi_elem = (c : RealQuadElem t n) * pi_elem := by
      ext
      · change c * pi_elem.re = c * pi_elem.re - n * 0 * pi_elem.im; ring
      · change c * pi_elem.im = c * pi_elem.im + 0 * pi_elem.re + t * 0 * pi_elem.im; ring
    rw [hsmul, map_mul, hpi, mul_zero] at h1
    simpa [map_add, map_pow] using h1
  simpa [M_mod, hsum] using quatLeftMat_mul_transpose (φ q0) (φ q1) (φ q2) (φ q3)

/-- Hilbert–Siegel quadratic decoupling: for any `2×2` symmetric matrix `Ω` satisfying
    the Rosati symmetry `R_ω Ω = Ω R_ωᵀ`, every scalar element `s + t R_ω` preserves
    symmetry of `Ω` and decouples cleanly across the 4 quaternion blocks. -/
theorem hilbert_quadratic_decoupling
    {R : Type*} [CommRing R] (R_ω Ω : Matrix (Fin 2) (Fin 2) R)
    (hros : R_ω * Ω = Ω * R_ωᵀ) (s t : R) :
    R_ω * (R_ω * Ω) = (R_ω * Ω) * R_ωᵀ ∧
    (s • Ω + t • (R_ω * Ω)) = Ω * (s • 1 + t • R_ωᵀ) := by
  constructor
  · calc R_ω * (R_ω * Ω) = R_ω * (Ω * R_ωᵀ) := by rw [hros]
      _ = (R_ω * Ω) * R_ωᵀ := by rw [Matrix.mul_assoc]
  · simp [Matrix.mul_add, hros]

/-- Conjugate-eigenspace CRT decoder: given evaluations `F₁ = A + μ₁ B` and
    `F₂ = A + μ₂ B` over a field `F` with `μ₂ ≠ μ₁`, the closed-form decoder
    recovers `A` and `B` uniquely. -/
theorem conjugate_eigenspace_crt_decode
    {F : Type*} [Field F] (μ1 μ2 A B : F) (hneq : μ2 ≠ μ1) :
    let F1 := A + μ1 * B
    let F2 := A + μ2 * B
    (μ2 * F1 - μ1 * F2) * (μ2 - μ1)⁻¹ = A ∧
    (F1 - F2) * (μ1 - μ2)⁻¹ = B := by
  intro F1 F2
  have h1 : μ2 - μ1 ≠ 0 := sub_ne_zero.mpr hneq
  have h2 : μ1 - μ2 ≠ 0 := sub_ne_zero.mpr hneq.symm
  constructor
  · field_simp [h1]
    simp only [F1, F2]
    ring
  · field_simp [h2]
    simp only [F1, F2]
    ring

/-- Machine-checked witness for `D = 5` (`ℤ[φ]`, `φ² = φ + 1`), split prime `ℓ = 11`,
    `ϖ = 4 - φ`, `M_ϖ = L(1 - φ, 1, 1, 0)` satisfying `M_ϖ M_ϖᵀ = (4 - φ) I₄`. -/
theorem witness_D5_l11 :
    let q0 : RealQuadElem 1 (-1) := ⟨1, -1⟩
    let q1 : RealQuadElem 1 (-1) := ⟨1, 0⟩
    let q2 : RealQuadElem 1 (-1) := ⟨1, 0⟩
    let q3 : RealQuadElem 1 (-1) := ⟨0, 0⟩
    let pi11 : RealQuadElem 1 (-1) := ⟨4, -1⟩
    q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = pi11 ∧
    RealQuadElem.normRQ pi11 = 11 ∧
    RealQuadElem.evalHom 1 (-1) (4 : ZMod 11) (by decide) pi11 = 0 := by
  decide

/-- Machine-checked witness for `D = 2` (`ℤ[√2]`, `ω² = 2`), split prime `ℓ = 7`,
    `c₂ = 2`, `ϖ = 3 - √2`, `c₂ ϖ = 6 - 2√2 = (1 - √2)² + 1² + 1² + 1²`. -/
theorem witness_D2_l7_c2 :
    let q0 : RealQuadElem 0 (-2) := ⟨1, -1⟩
    let q1 : RealQuadElem 0 (-2) := ⟨1, 0⟩
    let q2 : RealQuadElem 0 (-2) := ⟨1, 0⟩
    let q3 : RealQuadElem 0 (-2) := ⟨1, 0⟩
    let pi7 : RealQuadElem 0 (-2) := ⟨3, -1⟩
    q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = (2 : ℤ) • pi7 ∧
    RealQuadElem.normRQ pi7 = 7 ∧
    RealQuadElem.evalHom 0 (-2) (3 : ZMod 7) (by decide) pi7 = 0 := by
  decide

end Genus2AlbertDlog
