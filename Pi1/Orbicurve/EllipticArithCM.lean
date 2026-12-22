/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.CoreTransfer
public import Pi1.Orbicurve.EllipticArithNonCM
public import Pi1.Orbicurve.LevelTwo
public import Pi1.Orbicurve.LineMaps

/-!
# [CanLift], Proposition 2.7, arithmetic case with complex multiplication

`AffOrbicurve.canLift27ArithCM : CanLift27ArithCM`: if `j(E) = 0` or `j(E) = 1728`, then
`E ∖ {0}` is `k`-arithmetic, over every field `k` of characteristic `0`.

* `j = 0`: after a translation, `ψ_E = 4(x³ + B)`, and `x ↦ −1728 x³ / B` is a finite étale
  morphism from `(E ∖ {0}) / {±1}` to `Y(1)` (`AffOrbicurve.homY1`);
* `j = 1728`: after a translation, `ψ_E = 4x(x² + A)`, and `x ↦ −256 x² / A − 128` is a finite
  étale morphism from `(E ∖ {0}) / {±1}` to `Y₀(2)⁺` (`AffOrbicurve.homY02p`);
* `Y(1)` and `Y₀(2)⁺` are `k`-arithmetic (`LevelTwo.isArithmetic_Y1`,
  `LevelTwo.isArithmetic_Y02p`), and arithmeticity is invariant under finite étale morphisms
  (`AffOrbicurve.isArithmetic_iff_of_hom`).
-/

@[expose] public section

universe u

open Polynomial
open scoped Classical

namespace AffOrbicurve

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
lemma c₄_pow_three_eq (E : WeierstrassCurve k) [E.IsElliptic] {j₀ : k} (hj : E.j = j₀) :
    E.c₄ ^ 3 = j₀ * E.Δ := by
  have hΔ : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  rw [← hj, WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
  field_simp

omit [CharZero k] in
lemma notMem_of_isUnit' {w : Ideal k[X]} [hw : w.IsPrime] {c : k} (hc : c ≠ 0) :
    Polynomial.C c ∉ w := fun h =>
  hw.ne_top (Ideal.eq_top_of_isUnit_mem w h (isUnit_C.2 (isUnit_iff_ne_zero.2 hc)))

section JZero

variable {B : k} (hB : B ≠ 0)

include hB in
lemma sep_cube : (X ^ 3 + Polynomial.C B : k[X]).Separable :=
  separable_of_forall_eval (a := Polynomial.C (1 / B)) (b := Polynomial.C (-1 / (3 * B)) * X)
    fun x => by
      simp only [eval_C, eval_mul, eval_X, eval_add, eval_pow, derivative_add, derivative_X_pow,
        derivative_C, add_zero]
      push_cast
      field_simp
      ring

/-- The orbicurve `(E ∖ {0}) / {±1}` for `ψ_E = 4(x³ + B)`. -/
noncomputable def hemiZero : AffOrbicurve k :=
  lineOrb (X ^ 3 + Polynomial.C B) 1 2 2 (sep_cube hB).ne_zero one_ne_zero two_pos two_pos

/-- `x ↦ −1728 x³ / B`, from `(E ∖ {0}) / {±1}` to `Y(1)` for `j(E) = 0`. -/
noncomputable def homY1 : Hom (hemiZero hB) (LevelFive.Y1 (k := k)) :=
  lineHom' _ _ _ _ _ _ _ _ (J := Polynomial.C (-1728 / B) * X ^ 3)
    (by rw [natDegree_C_mul_X_pow 3 _ (div_ne_zero (by norm_num) hB)]; norm_num)
    separable_X separable_X_sub_C
    (A₁ := X ^ 3) (A₂ := X ^ 3 + Polynomial.C B) (D := X ^ 2)
    (c₁ := -1728 / B) (c₂ := -1728 / B) (c₃ := -5184 / B)
    (div_ne_zero (by norm_num) hB) (div_ne_zero (by norm_num) hB) (div_ne_zero (by norm_num) hB)
    (by rw [aeval_X]; ring)
    (by
      rw [map_sub, aeval_X, aeval_C, algebraMap_eq, add_mul, ← Polynomial.C_mul,
        show B * (-1728 / B) = -1728 by field_simp]
      simp only [map_neg, map_ofNat]
      ring)
    (by
      rw [derivative_C_mul_X_pow, show (-5184 / B) = (-1728 / B) * ((3 : ℕ) : k) by
        push_cast; ring, Polynomial.C_mul]
      ring)
    ⟨X * (X ^ 3 + Polynomial.C B), by ring⟩ ⟨X ^ 3, by ring⟩ ⟨X ^ 3 * (X ^ 3 + Polynomial.C B),
      by ring⟩
    (fun w hw hw0 h => by
      have hX : X ∈ w := hw.mem_of_pow_mem 3 h
      have hQ : X ^ 3 + Polynomial.C B ∉ w := fun hQ => notMem_of_isUnit' hB (by
        have := w.sub_mem hQ h
        rwa [add_sub_cancel_left] at this)
      have h1 : (1 : k[X]) ∉ w := (Ideal.ne_top_iff_one w).1 hw.ne_top
      rw [if_neg hQ, if_neg h1, ordAt_pow w X_ne_zero, ordAt_of_separable hw0 separable_X,
        if_pos hX])
    (fun w hw hw0 _ h => by
      rw [if_pos h, ordAt_of_separable hw0 (sep_cube hB), if_pos h])

end JZero

section J1728

variable {A : k} (hA : A ≠ 0)

include hA in
lemma sep_sq : (X ^ 2 + Polynomial.C A : k[X]).Separable :=
  separable_of_forall_eval (a := Polynomial.C (1 / A)) (b := Polynomial.C (-1 / (2 * A)) * X)
    fun x => by
      simp only [eval_C, eval_mul, eval_X, eval_add, eval_pow, derivative_add, derivative_X_pow,
        derivative_C, add_zero]
      push_cast
      field_simp
      ring

/-- The orbicurve `(E ∖ {0}) / {±1}` for `ψ_E = 4x(x² + A)`. -/
noncomputable def hemi1728 : AffOrbicurve k :=
  lineOrb X (X ^ 2 + Polynomial.C A) 2 2 X_ne_zero (sep_sq hA).ne_zero two_pos two_pos

/-- `x ↦ −256 x² / A − 128`, from `(E ∖ {0}) / {±1}` to `Y₀(2)⁺` for `j(E) = 1728`. -/
noncomputable def homY02p : Hom (hemi1728 hA) (LevelTwo.Y02p (k := k)) :=
  lineHom' _ _ _ _ _ _ _ _ (J := Polynomial.C (-256 / A) * X ^ 2 - Polynomial.C 128)
    (by
      rw [natDegree_sub_C, natDegree_C_mul_X_pow 2 _ (div_ne_zero (by norm_num) hA)]; norm_num)
    (separable_X_add_C 128) separable_X_sub_C
    (A₁ := X ^ 2) (A₂ := X ^ 2 + Polynomial.C A) (D := X)
    (c₁ := -256 / A) (c₂ := -256 / A) (c₃ := -512 / A)
    (div_ne_zero (by norm_num) hA) (div_ne_zero (by norm_num) hA) (div_ne_zero (by norm_num) hA)
    (by rw [map_add, aeval_X, aeval_C, algebraMap_eq]; ring)
    (by
      rw [map_sub, aeval_X, aeval_C, algebraMap_eq, add_mul, ← Polynomial.C_mul,
        show A * (-256 / A) = -256 by field_simp]
      simp only [map_neg, map_ofNat]
      ring)
    (by
      rw [derivative_sub, derivative_C, sub_zero, derivative_C_mul_X_pow,
        show (-512 / A) = (-256 / A) * ((2 : ℕ) : k) by push_cast; ring, Polynomial.C_mul]
      ring)
    ⟨X * (X ^ 2 + Polynomial.C A), by ring⟩ ⟨X * (X ^ 2 + Polynomial.C A), by ring⟩
    ⟨X ^ 2, by ring⟩
    (fun w hw hw0 h => by
      have hX : X ∈ w := hw.mem_of_pow_mem 2 h
      rw [if_pos hX, ordAt_pow w X_ne_zero, ordAt_of_separable hw0 separable_X, if_pos hX])
    (fun w hw hw0 hA₁ h => by
      have hX : X ∉ w := fun hX => hA₁ (Ideal.pow_mem_of_mem w hX 2 (by norm_num))
      rw [if_neg hX, if_pos h, ordAt_of_separable hw0 (sep_sq hA), if_pos h])

end J1728

/-- For `j(E) = 0`, `E ∖ {0}` is `k`-arithmetic. -/
theorem isArithmetic_punctured_zero (E : WeierstrassCurve k) [E.IsElliptic] (hj : E.j = 0) :
    IsArithmetic (punctured E) := by
  have hΔ : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have hc₄ : E.c₄ = 0 := by
    have := c₄_pow_three_eq E hj
    rw [zero_mul] at this
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 this
  have hc₆ : E.c₆ ≠ 0 := by
    intro h
    have := E.c_relation
    rw [hc₄, h] at this
    exact hΔ (by linear_combination this / 1728)
  set B : k := -E.c₆ / 864 with hBdef
  have hB : B ≠ 0 := by rw [hBdef]; exact div_ne_zero (neg_ne_zero.2 hc₆) (by norm_num)
  have hψ := psi_aeval_eq E (μ := 1) (B₂ := 0) (B₄ := 0) (B₆ := 4 * B)
    (by rw [hc₄]; ring) (by rw [hBdef]; ring)
  have hψ' : aeval (Polynomial.C 1 * X + Polynomial.C ((0 * 1 - E.b₂) / 12)) (psi E) =
      Polynomial.C 4 * ((X ^ 3 + Polynomial.C B) * 1) := by
    rw [hψ]
    simp only [map_mul, map_pow, map_ofNat, map_one, map_zero]
    ring
  refine isArithmetic_punctured_of_hemi E ?_
  rw [isArithmetic_iff_of_iso (hemiIso E (sep_cube hB).ne_zero one_ne_zero one_ne_zero
    (by norm_num) hψ')]
  exact (isArithmetic_iff_of_hom (homY1 hB)).2 LevelTwo.isArithmetic_Y1

/-- For `j(E) = 1728`, `E ∖ {0}` is `k`-arithmetic. -/
theorem isArithmetic_punctured_1728 (E : WeierstrassCurve k) [E.IsElliptic]
    (hj : E.j = 1728) : IsArithmetic (punctured E) := by
  have hΔ : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have h1 := c₄_pow_three_eq E hj
  have h2 := E.c_relation
  have hc₆ : E.c₆ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1
    (by linear_combination h1 + h2)
  have hc₄ : E.c₄ ≠ 0 := by
    intro h
    rw [h] at h1
    exact hΔ (by linear_combination -h1 / 1728)
  set A : k := -E.c₄ / 48 with hAdef
  have hA : A ≠ 0 := by rw [hAdef]; exact div_ne_zero (neg_ne_zero.2 hc₄) (by norm_num)
  have hψ := psi_aeval_eq E (μ := 1) (B₂ := 0) (B₄ := 2 * A) (B₆ := 0)
    (by rw [hAdef]; ring) (by rw [hc₆]; ring)
  have hψ' : aeval (Polynomial.C 1 * X + Polynomial.C ((0 * 1 - E.b₂) / 12)) (psi E) =
      Polynomial.C 4 * (X * (X ^ 2 + Polynomial.C A)) := by
    rw [hψ]
    simp only [map_mul, map_pow, map_ofNat, map_one, map_zero]
    ring
  refine isArithmetic_punctured_of_hemi E ?_
  rw [isArithmetic_iff_of_iso (hemiIso E X_ne_zero (sep_sq hA).ne_zero one_ne_zero
    (by norm_num) hψ')]
  exact (isArithmetic_iff_of_hom (homY02p hA)).2 LevelTwo.isArithmetic_Y02p

/-- **[CanLift], Proposition 2.7, arithmetic case with complex multiplication.** -/
theorem canLift27ArithCM : CanLift27ArithCM.{u} := by
  intro k _ _ E _ ⟨c, hc, hj⟩
  simp only [excJCM, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact isArithmetic_punctured_zero E (by simpa using hj)
  · exact isArithmetic_punctured_1728 E (by simpa using hj)

/-- **[CanLift], Proposition 2.7, arithmetic case**: for each of the four exceptional
`j`-invariants, `E ∖ {0}` is `k`-arithmetic. -/
theorem canLift27Arith : CanLift27Arith.{u} :=
  canLift27Arith_iff.2 ⟨canLift27ArithCM, canLift27ArithNonCM⟩

end AffOrbicurve
