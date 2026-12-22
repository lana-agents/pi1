/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.EllipticArith
public import Pi1.Orbicurve.EllipticRamification
public import Pi1.Orbicurve.HemiArith
public import Pi1.Orbicurve.LevelFive
public import Pi1.Orbicurve.LevelSix

/-!
# [CanLift], Proposition 2.7, arithmetic case without complex multiplication

`AffOrbicurve.canLift27ArithNonCM : CanLift27ArithNonCM`: if `j(E) = 2¹⁴·31³/5³` or
`j(E) = 2²·73³/3⁴`, then `E ∖ {0}` is `k`-arithmetic, over every field `k` of characteristic `0`.

The proof is algebraic and explicit:

* the stabilizers of `(E ∖ {0}) / {±1}` sit at the zeros of the 2-division polynomial `ψ_E`
  (`AffOrbicurve.hemi_mult_eq`); two curves with the same `j ≠ 0, 1728` have 2-division
  polynomials related by an affine change of variable and a scalar
  (`AffOrbicurve.psi_aeval_eq`), so `(E ∖ {0}) / {±1}` is isomorphic to an explicit orbicurve on
  the line (`AffOrbicurve.hemiIso`);
* for `j = 2¹⁴·31³/5³` this is the Atkin–Lehner quotient `Y₀(5) / w₅`, for `j = 2²·73³/3⁴` it is
  `Y₀(6)⁺`; both are `k`-arithmetic by a Hecke pair (`LevelFive.isArithmetic_hemi5`,
  `LevelSix.isArithmetic_hemi6`);
* `E ∖ {0}` is then `k`-arithmetic (`AffOrbicurve.isArithmetic_punctured_of_hemi`).
-/

@[expose] public section

universe u

open Polynomial

namespace AffOrbicurve

variable {k : Type u} [Field k] [CharZero k]

/-- **Normalization of the 2-division polynomial**: if `c₄(E) = c₄(B) μ²` and `c₆(E) = c₆(B) μ³`
for the invariants of the cubic `4x³ + B₂x² + 2B₄x + B₆`, then
`ψ_E(μx + (B₂μ − b₂)/12) = μ³ (4x³ + B₂x² + 2B₄x + B₆)`. -/
lemma psi_aeval_eq (E : WeierstrassCurve k) [E.IsElliptic] {B₂ B₄ B₆ μ : k}
    (hc₄ : E.c₄ = (B₂ ^ 2 - 24 * B₄) * μ ^ 2)
    (hc₆ : E.c₆ = (-B₂ ^ 3 + 36 * B₂ * B₄ - 216 * B₆) * μ ^ 3) :
    aeval (C μ * X + C ((B₂ * μ - E.b₂) / 12)) (psi E) =
      C (μ ^ 3) * (C 4 * X ^ 3 + C B₂ * X ^ 2 + C (2 * B₄) * X + C B₆) := by
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  apply Polynomial.funext
  intro x
  rw [← comp_eq_aeval, eval_comp]
  simp only [psi, Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, eval_add, eval_mul,
    eval_C, eval_pow, eval_X]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆] at hc₄ hc₆
  linear_combination (-(B₂ * μ / 144 + μ * x / 12)) * hc₄ + (-1 / 216) * hc₆

/-- **Curves with the same `j ≠ 0, 1728` have proportional `c₄³` and `c₆²`**: if `j(E) = j₀` and
`C₄³ (j₀ − 1728) = j₀ C₆²`, then `c₄(E) = C₄ μ²` and `c₆(E) = C₆ μ³` for some `μ ≠ 0`. -/
lemma exists_c_eq (E : WeierstrassCurve k) [E.IsElliptic] {j₀ C₄ C₆ : k} (hj : E.j = j₀)
    (hC : C₄ ^ 3 * (j₀ - 1728) = j₀ * C₆ ^ 2) (hC₄ : C₄ ≠ 0) (hC₆ : C₆ ≠ 0) (hj₀ : j₀ ≠ 0)
    (hj₁ : j₀ ≠ 1728) : ∃ μ : k, μ ≠ 0 ∧ E.c₄ = C₄ * μ ^ 2 ∧ E.c₆ = C₆ * μ ^ 3 := by
  have hΔ : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have h1 : E.c₄ ^ 3 = j₀ * E.Δ := by
    rw [← hj, WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
    field_simp
  have h2 := E.c_relation
  have hc₄ : E.c₄ ≠ 0 := by
    intro h
    rw [h] at h1
    exact mul_ne_zero hj₀ hΔ (by rw [← h1]; ring)
  have hc₆ : E.c₆ ≠ 0 := by
    intro h
    rw [h] at h2
    exact mul_ne_zero (sub_ne_zero.2 hj₁) hΔ (by linear_combination -h1 - h2)
  have key : E.c₆ ^ 2 * C₄ ^ 3 = E.c₄ ^ 3 * C₆ ^ 2 := by
    have : j₀ * (E.c₆ ^ 2 * C₄ ^ 3 - E.c₄ ^ 3 * C₆ ^ 2) = 0 := by
      linear_combination (j₀ * C₄ ^ 3) * h2 + (j₀ * C₄ ^ 3 - j₀ * C₆ ^ 2) * h1 + (j₀ * E.Δ) * hC
    have := (mul_eq_zero.1 this).resolve_left hj₀
    linear_combination this
  refine ⟨E.c₆ * C₄ / (E.c₄ * C₆), div_ne_zero (mul_ne_zero hc₆ hC₄) (mul_ne_zero hc₄ hC₆), ?_, ?_⟩
  · field_simp
    linear_combination (-(E.c₄ + 1)) * key
  · field_simp
    linear_combination (-(1 + E.c₆)) * key

/-- **`(E ∖ {0}) / {±1}` as an orbicurve on the line**: an affine change of variable
`x ↦ μx + β` carrying `ψ_E` to a multiple of `P₁ P₂` identifies `(E ∖ {0}) / {±1}` with
`lineOrb P₁ P₂ 2 2`. -/
noncomputable def hemiIso (E : WeierstrassCurve k) [E.IsElliptic] {P₁ P₂ : k[X]} (h₁ : P₁ ≠ 0)
    (h₂ : P₂ ≠ 0) {μ β c : k} (hμ : μ ≠ 0) (hc : c ≠ 0)
    (hψ : aeval (C μ * X + C β) (psi E) = C c * (P₁ * P₂)) :
    Iso (hemi E) (lineOrb P₁ P₂ 2 2 h₁ h₂ two_pos two_pos) := by
  classical
  let σ : k[X] ≃ₐ[k] k[X] := AlgEquiv.ofAlgHom (aeval (C μ * X + C β))
    (aeval (C μ⁻¹ * (X - C β)))
    (Polynomial.algHom_ext (by
      simp only [AlgHom.comp_apply, aeval_X, map_mul, map_sub, aeval_C, AlgHom.id_apply,
        algebraMap_eq]
      rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hμ, C_1, one_mul]))
    (Polynomial.algHom_ext (by
      simp only [AlgHom.comp_apply, aeval_X, map_mul, map_add, aeval_C, AlgHom.id_apply,
        algebraMap_eq]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hμ, C_1, one_mul, sub_add_cancel]))
  have hmem : ∀ v : Ideal k[X], v.IsPrime → (psi E ∈ v.comap σ ↔ P₁ ∈ v ∨ P₂ ∈ v) := by
    intro v hv
    have hσ : σ (psi E) = aeval (C μ * X + C β) (psi E) := rfl
    rw [Ideal.mem_comap, hσ, hψ, mul_comm,
      Ideal.mul_unit_mem_iff_mem v (isUnit_C.2 (isUnit_iff_ne_zero.2 hc))]
    exact ⟨hv.mem_or_mem, fun h => h.elim (v.mul_mem_right _) (v.mul_mem_left _)⟩
  refine Iso.ofAlgEquiv (X := hemi E) (Y := lineOrb P₁ P₂ 2 2 h₁ h₂ two_pos two_pos) σ ?_
  intro w hw
  haveI : (w.comap σ).IsMaximal := Ideal.comap_isMaximal_of_surjective σ σ.surjective
  have hmem := hmem w hw.isPrime
  change (if P₁ ∈ w then 2 else if P₂ ∈ w then 2 else 1) = (hemi E).mult (w.comap σ)
  rw [hemi_mult_eq E (w.comap σ)]
  by_cases a : P₁ ∈ w
  · rw [if_pos a, if_pos (hmem.2 (Or.inl a))]
  · by_cases b : P₂ ∈ w
    · rw [if_neg a, if_pos b, if_pos (hmem.2 (Or.inr b))]
    · rw [if_neg a, if_neg b, if_neg (fun h => (hmem.1 h).elim a b)]

/-- For `j(E) = 2¹⁴·31³/5³`, `E ∖ {0}` is `k`-arithmetic. -/
theorem isArithmetic_punctured_five (E : WeierstrassCurve k) [E.IsElliptic]
    (hj : E.j = ((488095744 / 125 : ℚ) : k)) : IsArithmetic (punctured E) := by
  obtain ⟨μ, hμ, hc₄, hc₆⟩ := exists_c_eq E (C₄ := 31744) (C₆ := 5654528) hj
    (by push_cast; norm_num) (by norm_num) (by norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num)
  have hψ := psi_aeval_eq E (μ := μ) (B₂ := 88) (B₄ := -1000) (B₆ := -44000)
    (by rw [hc₄]; norm_num) (by rw [hc₆]; norm_num)
  have hψ' : aeval (C μ * X + C ((88 * μ - E.b₂) / 12)) (psi E) =
      C (4 * μ ^ 3) * ((X + C 22) * (X ^ 2 - C 500)) := by
    rw [hψ]
    simp only [map_mul, map_pow, map_ofNat, map_neg]
    ring
  exact isArithmetic_punctured_of_hemi E fun hC =>
    LevelFive.isArithmetic_hemi5 (k := k) (by
      obtain ⟨C, hC⟩ := hC
      exact ⟨C, hC.congr_left (hemiIso E (X_add_C_ne_zero 22) LevelFive.sep_X2_sub.ne_zero hμ
        (mul_ne_zero four_ne_zero (pow_ne_zero 3 hμ)) hψ')⟩)

/-- For `j(E) = 2²·73³/3⁴`, `E ∖ {0}` is `k`-arithmetic. -/
theorem isArithmetic_punctured_six (E : WeierstrassCurve k) [E.IsElliptic]
    (hj : E.j = ((1556068 / 81 : ℚ) : k)) : IsArithmetic (punctured E) := by
  obtain ⟨μ, hμ, hc₄, hc₆⟩ := exists_c_eq E (C₄ := 18688) (C₆ := 2437120) hj
    (by push_cast; norm_num) (by norm_num) (by norm_num) (by push_cast; norm_num)
    (by push_cast; norm_num)
  have hψ := psi_aeval_eq E (μ := μ) (B₂ := 80) (B₄ := -512) (B₆ := -20480)
    (by rw [hc₄]; norm_num) (by rw [hc₆]; norm_num)
  have hψ' : aeval (C μ * X + C ((80 * μ - E.b₂) / 12)) (psi E) =
      C (4 * μ ^ 3) * ((X + C 20) * (X ^ 2 - C 256)) := by
    rw [hψ]
    simp only [map_mul, map_pow, map_ofNat, map_neg]
    ring
  exact isArithmetic_punctured_of_hemi E fun hC =>
    LevelSix.isArithmetic_hemi6 (k := k) (by
      obtain ⟨C, hC⟩ := hC
      exact ⟨C, hC.congr_left (hemiIso E (X_add_C_ne_zero 20) LevelSix.sep_X2_sub.ne_zero hμ
        (mul_ne_zero four_ne_zero (pow_ne_zero 3 hμ)) hψ')⟩)

/-- **[CanLift], Proposition 2.7, arithmetic case without complex multiplication.** -/
theorem canLift27ArithNonCM : CanLift27ArithNonCM.{u} := by
  intro k _ _ E _ ⟨c, hc, hj⟩
  simp only [excJNonCM, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact isArithmetic_punctured_five E hj
  · exact isArithmetic_punctured_six E hj

end AffOrbicurve
