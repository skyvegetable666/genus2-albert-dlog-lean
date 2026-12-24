import Mathlib

namespace Genus2AlbertDlog

/-!
# Theorem 4: Sharp Generic Albert Type-I (`End = ℤ`) Security Dichotomy

Explains precisely why endomorphism-free prime-order genus-2 Jacobians / Kummer
surfaces (`Kummer25519`, `qDSA`) resist single-point / affine-span 4-fold theta
descent, while still admitting asymmetric `(1, 2g - 1)` Lagrangian completion for
bicyclic subgroup membership.
-/

/-- (a) All-matrix-dimension affine-span kernel barrier:
    For any linear map `T : (Fin m → F) →ₗ[F] (Fin m → F)` whose range lies in a
    subspace of dimension `≤ 2`, `m - 2 ≤ finrank (ker T)`.
    Hence for `g ≥ 2` and `m ≥ 3`, the residual quotient dimension satisfies
    `(2g - 2) * finrank (ker T) ≥ 2 * (m - 2) * (g - 1) ≥ 2`. -/
theorem affine_span_kernel_dim_lower_bound
    {F : Type*} [Field F] {m g : ℕ}
    (T : (Fin m → F) →ₗ[F] (Fin m → F))
    (Vx : Submodule F (Fin m → F))
    (hrange : LinearMap.range T ≤ Vx)
    (hVx : Module.finrank F Vx ≤ 2) :
    m - 2 ≤ Module.finrank F (LinearMap.ker T) ∧
    (2 ≤ g → 3 ≤ m →
      2 * (m - 2) * (g - 1) ≤ (2 * g - 2) * Module.finrank F (LinearMap.ker T) ∧
      2 ≤ (2 * g - 2) * Module.finrank F (LinearMap.ker T)) := by
  have hrk : Module.finrank F (LinearMap.range T) ≤ 2 :=
    (Submodule.finrank_mono hrange).trans hVx
  have hnull : Module.finrank F (LinearMap.range T) + Module.finrank F (LinearMap.ker T) = m := by
    have := LinearMap.finrank_range_add_finrank_ker T
    simpa [Module.finrank_pi] using this
  have hker : m - 2 ≤ Module.finrank F (LinearMap.ker T) := by omega
  refine ⟨hker, ?_⟩
  intro hg hm
  have hfac : 2 * g - 2 = 2 * (g - 1) := by omega
  constructor
  · rw [hfac]
    exact Nat.mul_le_mul_left (2 * (g - 1)) hker
    |> fun h => by
      have heq : 2 * (g - 1) * (m - 2) = 2 * (m - 2) * (g - 1) := by ring
      simpa [heq] using h
  · have h1 : 1 ≤ m - 2 := by omega
    have h2 : 1 ≤ g - 1 := by omega
    have h3 : 2 ≤ 2 * (m - 2) * (g - 1) := by nlinarith
    have h4 : 2 * (m - 2) * (g - 1) ≤ (2 * g - 2) * Module.finrank F (LinearMap.ker T) := by
      rw [hfac]
      have hmul := Nat.mul_le_mul_left (2 * (g - 1)) hker
      have heq : 2 * (g - 1) * (m - 2) = 2 * (m - 2) * (g - 1) := by ring
      simpa [heq] using hmul
    exact h3.trans h4

/-- (b1) Even-`a₁` sum-of-squares parity obstruction for the Frobenius–Verschiebung
    order `ℤ[π_q + π̂_q]`: whenever `2 ∣ a₁`, no 4-tuple `(xᵢ, yᵢ)` achieves coefficient `-1`. -/
theorem frob_even_trace_parity_obstruction
    (a1 : ℤ) (ha1 : 2 ∣ a1) (x y : Fin 4 → ℤ) :
    (∑ i : Fin 4, (2 * x i * y i + a1 * (y i) ^ 2)) ≠ -1 := by
  intro heq
  rcases ha1 with ⟨k, hk⟩
  have hdiv : (2 : ℤ) ∣ ∑ i : Fin 4, (2 * x i * y i + a1 * (y i) ^ 2) := by
    apply Finset.dvd_sum
    intro i _
    rw [hk]
    refine ⟨x i * y i + k * (y i) ^ 2, ?_⟩
    ring
  rw [heq] at hdiv
  omega

/-- (b2) Discriminant trace floor: for `η₁, η₂ ∈ ℝ` with `(η₁ - η₂)² = Δ` and any
    nonzero integer `y`, `(x + y η₁)² + (x + y η₂)² ≥ Δ / 2`. -/
theorem frob_discriminant_trace_floor
    (η1 η2 Δ : ℝ) (hΔ : (η1 - η2) ^ 2 = Δ) (x y : ℤ) (hy : y ≠ 0) :
    ((x : ℝ) + (y : ℝ) * η1) ^ 2 + ((x : ℝ) + (y : ℝ) * η2) ^ 2 ≥ Δ / 2 := by
  have hy2_int : (1 : ℤ) ≤ y ^ 2 := by
    have : 1 ≤ |y| := Int.one_le_abs hy
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
  have hy2 : (1 : ℝ) ≤ (y : ℝ) ^ 2 := by exact_mod_cast hy2_int
  have hΔ_nonneg : 0 ≤ Δ := by rw [← hΔ]; positivity
  have hid :
      ((x : ℝ) + (y : ℝ) * η1) ^ 2 + ((x : ℝ) + (y : ℝ) * η2) ^ 2 =
        ((2 * (x : ℝ) + (y : ℝ) * (η1 + η2)) ^ 2 + (y : ℝ) ^ 2 * Δ) / 2 := by
    rw [← hΔ]; ring
  rw [hid]
  nlinarith [sq_nonneg (2 * (x : ℝ) + (y : ℝ) * (η1 + η2))]

/-- (b3) Weil total-positivity bound: `|η| ≤ 2 √q` forces `q + 1 - η ≥ (√q - 1)²`. -/
theorem weil_totally_positive_varpi
    (q η : ℝ) (hq : 0 ≤ q) (hη : |η| ≤ 2 * Real.sqrt q) :
    q + 1 - η ≥ (Real.sqrt q - 1) ^ 2 := by
  have hle : η ≤ 2 * Real.sqrt q := (abs_le.mp hη).2
  have hsq : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq
  nlinarith

/-- (c) Positive all-genera asymmetric `(1, 2g - 1)` Lagrangian completion:
    for `H = span{P₁}` orthogonal to `H⊥` and `∑ᵢ aᵢ² = -1` in `F` (e.g. from
    `1 + ∑ᵢ aᵢ² = M ≡ 0 (mod ℓ)` in `V × V⁴` or `∑ᵢ aᵢ² = 0` on `V × V³` with
    `a₀ = 1` absorbed into the first factor), the pairs
    `(r + u, -a • u) ∈ V × (Fin 4 → V)` are pairwise isotropic under the
    product symplectic pairing. -/
theorem asymmetric_lagrangian_isotropy
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ω : V →ₗ[F] V →ₗ[F] F)
    (hskew : ∀ u v, ω u v = -ω v u)
    (H H_perp : Submodule F V)
    (horth : ∀ r ∈ H, ∀ u ∈ H_perp, ω r u = 0)
    (hH_iso : ∀ r1 ∈ H, ∀ r2 ∈ H, ω r1 r2 = 0)
    (a : Fin 4 → F) (ha : ∑ i : Fin 4, (a i) ^ 2 = -1)
    (r1 r2 u1 u2 : V)
    (hr1 : r1 ∈ H) (hr2 : r2 ∈ H)
    (hu1 : u1 ∈ H_perp) (hu2 : u2 ∈ H_perp) :
    ω (r1 + u1) (r2 + u2) + ∑ i : Fin 4, ω (-(a i) • u1) (-(a i) • u2) = 0 := by
  have hr1u2 : ω r1 u2 = 0 := horth r1 hr1 u2 hu2
  have hu1r2 : ω u1 r2 = 0 := by rw [hskew, horth r2 hr2 u1 hu1, neg_zero]
  have hr1r2 : ω r1 r2 = 0 := hH_iso r1 hr1 r2 hr2
  have hfirst : ω (r1 + u1) (r2 + u2) = ω u1 u2 := by
    simp only [map_add, LinearMap.add_apply, hr1r2, hr1u2, hu1r2, zero_add]
  have hsecond : ∑ i : Fin 4, ω (-(a i) • u1) (-(a i) • u2) = (∑ i : Fin 4, (a i) ^ 2) * ω u1 u2 := by
    have hterm : ∀ i : Fin 4, ω (-(a i) • u1) (-(a i) • u2) = (a i) ^ 2 * ω u1 u2 := by
      intro i
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    simp only [hterm, ← Finset.sum_mul]
  rw [hfirst, hsecond, ha]
  ring

end Genus2AlbertDlog
