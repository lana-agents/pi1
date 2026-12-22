/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.LevelFive

/-!
# The modular curve `Y₀(2)`, its Hecke pair to `Y(1)`, and `Y₀(2)⁺`

Over any field `k` of characteristic `0`, with the Hauptmodul `t` of `X₀(2)` (cusps at `t = 0, ∞`,
`j(τ) = (t + 16)³ / t`, `j(2τ) = (t + 256)³ / t²`, `w₂ : t ↦ 4096 / t`):

* `AffOrbicurve.LevelTwo.Y02`: `Y₀(2) = Spec k[t, t⁻¹]`, with a stabilizer of order `2` at
  `t = −64`;
* `AffOrbicurve.LevelTwo.Y02p`: `Y₀(2)⁺ = Y₀(2) / w₂ = Spec k[s]`, `s = t + 4096 / t`, with
  stabilizers of order `4` at `s = −128` and `2` at `s = 128` (the triangle orbicurve `(2, 4, ∞)`);
* the finite étale morphisms `phi, psi : Y02 → Y(1)` (`τ ↦ j(τ)`, `τ ↦ j(2τ)`) and
  `pi : Y02 → Y02p`, and `isArithmetic_Y02p`.

The multiplicity conditions follow from `j(τ) − 1728 = (t + 64)(t − 8)² / t`,
`j(2τ) − 1728 = (t + 64)(t − 512)² / t²`, `s ± 128 = (t ± 64)² / t`.
-/

@[expose] public section

universe u

open Polynomial
open scoped LaurentPolynomial Classical

namespace AffOrbicurve.LevelTwo

open LevelFive (Y1 ne_zero_of_eval)

variable {k : Type u} [Field k] [CharZero k]

/-- `t + c`. -/
noncomputable abbrev L (c : k) : k[X] := X + Polynomial.C c

omit [CharZero k] in
lemma sep_L (c : k) : (L c).Separable := separable_X_add_C c

omit [CharZero k] in
lemma L_ne_zero (c : k) : L c ≠ 0 := X_add_C_ne_zero c

lemma cop_L {a b : k} (h : a ≠ b) : IsCoprime (L a) (L b) :=
  isCoprime_of_forall_eval (a := Polynomial.C (-1 / (b - a))) (b := Polynomial.C (1 / (b - a)))
    fun x => by
      simp only [eval_C, eval_add, eval_X]
      field_simp [sub_ne_zero.2 h.symm]
      ring

/-- `Y₀(2)`. -/
noncomputable def Y02 : AffOrbicurve k := gmOrb (L (64 : k)) (L_ne_zero 64)

/-- `Y₀(2)⁺`. -/
noncomputable def Y02p : AffOrbicurve k :=
  lineOrb (X + Polynomial.C 128) (X - Polynomial.C 128) 4 2 (X_add_C_ne_zero 128)
    (X_sub_C_ne_zero 128) (by norm_num) (by norm_num)

omit [CharZero k] in
lemma natDegree_L_pow (c : k) (n : ℕ) : (L c ^ n).natDegree = n := by
  rw [natDegree_pow, natDegree_X_add_C, mul_one]

omit [CharZero k] in
lemma ordAt_L_pow {w : Ideal k[T;T⁻¹]} [w.IsPrime] (hw0 : w ≠ ⊥) {c : k}
    (h : toLaurent (L c) ∈ w) (n : ℕ) : ordAt w (toLaurent (L c ^ n)) = n := by
  rw [ordAt_toLaurent_pow (L_ne_zero c), ordAt_toLaurent_of_separable hw0 (sep_L c), if_pos h,
    mul_one]

omit [CharZero k] in
lemma mem_of_pow {w : Ideal k[T;T⁻¹]} [hw : w.IsPrime] {c : k} {n : ℕ}
    (h : toLaurent (L c ^ n) ∈ w) : toLaurent (L c) ∈ w := by
  rw [map_pow] at h; exact hw.mem_of_pow_mem n h

omit [CharZero k] in
lemma T_one_mul (n : ℕ) : (LaurentPolynomial.T (n : ℤ) : k[T;T⁻¹]) *
    LaurentPolynomial.T (-(n : ℤ)) = 1 := by
  rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-- `Y₀(2) → Y(1)`, `τ ↦ j(τ)`. -/
noncomputable def phi : Hom (Y02 (k := k)) (Y1 (k := k)) :=
  gmHom' (L_ne_zero 64) _ _ _ _ ((monic_X_add_C 16).pow 3) (a := 1) one_pos
    (by rw [natDegree_L_pow]; norm_num) (by rw [coeff_zero_eq_eval_zero]; norm_num)
    separable_X separable_X_sub_C
    (A₁ := L (16 : k) ^ 3) (A₂ := L (64 : k) * L (-8 : k) ^ 2) (D := L (16 : k) ^ 2 * L (-8 : k))
    (u₁ := LaurentPolynomial.T (-((1 : ℕ) : ℤ))) (u₂ := LaurentPolynomial.T (-((1 : ℕ) : ℤ)))
    (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _)
    (isUnit_C_mul_T (c := (2 : k)) (by norm_num) (-1))
    (by rw [aeval_X])
    (by
      rw [map_sub, aeval_X, aeval_C,
        show L (64 : k) * L (-8 : k) ^ 2 = L (16 : k) ^ 3 - Polynomial.C 1728 * X ^ 1 by
          simp only [map_neg, map_ofNat, L]; ring]
      simp only [map_sub, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h3 : algebraMap k k[T;T⁻¹] 1728 = LaurentPolynomial.C 1728 := rfl
      have h1 := T_one_mul (k := k) 1
      push_cast at h1 ⊢
      linear_combination (LaurentPolynomial.C (1728 : k)) * h1 - h3)
    (by
      rw [eulerDer_toLaurent_mul_T]
      have : X * derivative (L (16 : k) ^ 3) + Polynomial.C (((-((1 : ℕ) : ℤ)) : ℤ) : k) *
          L (16 : k) ^ 3 = L (16 : k) ^ 2 * L (-8 : k) * Polynomial.C 2 := by
        simp only [L, derivative_pow, derivative_add, derivative_X, derivative_C]
        push_cast
        simp only [map_neg, map_one, map_ofNat]
        ring
      rw [this, map_mul, Polynomial.toLaurent_C, mul_assoc]
      rfl)
    ⟨L (16 : k) * L (64 : k) * L (-8 : k), by ring⟩ ⟨L (16 : k) ^ 3 * L (-8 : k) ^ 2, by ring⟩
    (fun w hw hw0 h => by
      have h16 := mem_of_pow h
      rw [if_neg (notMem_of_isCoprime (cop_L (by norm_num : (16 : k) ≠ 64)) h16),
        ordAt_L_pow hw0 h16])
    (fun w hw hw0 _ h => by
      rw [ordAt_toLaurent_mul (L_ne_zero _) (pow_ne_zero _ (L_ne_zero _)),
        ordAt_toLaurent_pow (L_ne_zero _), ordAt_toLaurent_of_separable hw0 (sep_L _),
        ordAt_toLaurent_of_separable hw0 (sep_L _)]
      by_cases h64 : toLaurent (L (64 : k)) ∈ w
      · simp only [h64, notMem_of_isCoprime (cop_L (by norm_num : (64 : k) ≠ -8)) h64, if_true,
          if_false]
      · have h8 : toLaurent (L (-8 : k)) ∈ w := by
          rw [map_mul, map_pow] at h
          exact hw.mem_of_pow_mem 2 ((hw.mem_or_mem h).resolve_left h64)
        simp only [h64, h8, if_true, if_false])

/-- `Y₀(2) → Y(1)`, `τ ↦ j(2τ)`. -/
noncomputable def psi : Hom (Y02 (k := k)) (Y1 (k := k)) :=
  gmHom' (L_ne_zero 64) _ _ _ _ ((monic_X_add_C 256).pow 3) (a := 2) (by norm_num)
    (by rw [natDegree_L_pow]; norm_num) (by rw [coeff_zero_eq_eval_zero]; norm_num)
    separable_X separable_X_sub_C
    (A₁ := L (256 : k) ^ 3) (A₂ := L (64 : k) * L (-512 : k) ^ 2)
    (D := L (256 : k) ^ 2 * L (-512 : k))
    (u₁ := LaurentPolynomial.T (-((2 : ℕ) : ℤ))) (u₂ := LaurentPolynomial.T (-((2 : ℕ) : ℤ)))
    (u₃ := LaurentPolynomial.T (-((2 : ℕ) : ℤ)))
    (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _)
    (by rw [aeval_X])
    (by
      rw [map_sub, aeval_X, aeval_C,
        show L (64 : k) * L (-512 : k) ^ 2 = L (256 : k) ^ 3 - Polynomial.C 1728 * X ^ 2 by
          simp only [map_neg, map_ofNat, L]; ring]
      simp only [map_sub, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h3 : algebraMap k k[T;T⁻¹] 1728 = LaurentPolynomial.C 1728 := rfl
      have h1 : (LaurentPolynomial.T 1 : k[T;T⁻¹]) ^ 2 * LaurentPolynomial.T (-((2 : ℕ) : ℤ)) =
          1 := by
        rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; norm_num
      linear_combination (LaurentPolynomial.C (1728 : k)) * h1 - h3)
    (by
      rw [eulerDer_toLaurent_mul_T]
      have : X * derivative (L (256 : k) ^ 3) + Polynomial.C (((-((2 : ℕ) : ℤ)) : ℤ) : k) *
          L (256 : k) ^ 3 = L (256 : k) ^ 2 * L (-512) := by
        simp only [L, derivative_pow, derivative_add, derivative_X, derivative_C]
        push_cast
        simp only [map_neg, map_ofNat]
        ring
      rw [this])
    ⟨L (256 : k) * L (64 : k) * L (-512 : k), by ring⟩
    ⟨L (256 : k) ^ 3 * L (-512 : k) ^ 2, by ring⟩
    (fun w hw hw0 h => by
      have h256 := mem_of_pow h
      rw [if_neg (notMem_of_isCoprime (cop_L (by norm_num : (256 : k) ≠ 64)) h256),
        ordAt_L_pow hw0 h256])
    (fun w hw hw0 _ h => by
      rw [ordAt_toLaurent_mul (L_ne_zero _) (pow_ne_zero _ (L_ne_zero _)),
        ordAt_toLaurent_pow (L_ne_zero _), ordAt_toLaurent_of_separable hw0 (sep_L _),
        ordAt_toLaurent_of_separable hw0 (sep_L _)]
      by_cases h64 : toLaurent (L (64 : k)) ∈ w
      · simp only [h64, notMem_of_isCoprime (cop_L (by norm_num : (64 : k) ≠ -512)) h64,
          if_true, if_false]
      · have h512 : toLaurent (L (-512 : k)) ∈ w := by
          rw [map_mul, map_pow] at h
          exact hw.mem_of_pow_mem 2 ((hw.mem_or_mem h).resolve_left h64)
        simp only [h64, h512, if_true, if_false])

/-- `Y₀(2) → Y₀(2)⁺`, `s = t + 4096 / t`. -/
noncomputable def pi : Hom (Y02 (k := k)) (Y02p (k := k)) :=
  gmHom' (L_ne_zero 64) _ _ _ _ (N := X ^ 2 + 4096) (by monicity!) (a := 1) one_pos
    (by rw [show (X ^ 2 + 4096 : k[X]).natDegree = 2 by compute_degree!]; norm_num)
    (by rw [coeff_zero_eq_eval_zero]; norm_num)
    (separable_X_add_C 128) separable_X_sub_C
    (A₁ := L (64 : k) ^ 2) (A₂ := L (-64 : k) ^ 2) (D := L (64 : k) * L (-64 : k))
    (u₁ := LaurentPolynomial.T (-((1 : ℕ) : ℤ))) (u₂ := LaurentPolynomial.T (-((1 : ℕ) : ℤ)))
    (u₃ := LaurentPolynomial.T (-((1 : ℕ) : ℤ)))
    (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _)
    (by
      rw [map_add, aeval_X, aeval_C,
        show L (64 : k) ^ 2 = X ^ 2 + 4096 + Polynomial.C 128 * X by
          simp only [map_ofNat, L]; ring]
      simp only [map_add, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h1 := T_one_mul (k := k) 1
      have h3 : algebraMap k k[T;T⁻¹] 128 = LaurentPolynomial.C 128 := rfl
      push_cast at h1 ⊢
      linear_combination -(LaurentPolynomial.C (128 : k)) * h1 + h3)
    (by
      rw [map_sub, aeval_X, aeval_C,
        show L (-64 : k) ^ 2 = X ^ 2 + 4096 - Polynomial.C 128 * X by
          simp only [map_neg, map_ofNat, L]; ring]
      simp only [map_sub, map_add, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h1 := T_one_mul (k := k) 1
      have h3 : algebraMap k k[T;T⁻¹] 128 = LaurentPolynomial.C 128 := rfl
      push_cast at h1 ⊢
      linear_combination (LaurentPolynomial.C (128 : k)) * h1 - h3)
    (by
      rw [eulerDer_toLaurent_mul_T]
      have : X * derivative (X ^ 2 + 4096 : k[X]) + Polynomial.C (((-((1 : ℕ) : ℤ)) : ℤ) : k) *
          (X ^ 2 + 4096) = L (64 : k) * L (-64) := by
        simp only [L, derivative_add, derivative_X_pow, derivative_ofNat]
        push_cast
        simp only [map_neg, map_one, map_ofNat]
        ring
      rw [this])
    ⟨L (64 : k) * L (-64 : k), by ring⟩ ⟨L (64 : k) * L (-64 : k) ^ 2, by ring⟩
    (fun w hw hw0 h => by
      have h64 := mem_of_pow h
      rw [if_pos h64, ordAt_L_pow hw0 h64])
    (fun w hw hw0 hA h => by
      have h64 : toLaurent (L (64 : k)) ∉ w := fun h64 => hA (by
        rw [map_pow]; exact Ideal.pow_mem_of_mem w h64 2 (by norm_num))
      rw [if_neg h64, ordAt_L_pow hw0 (mem_of_pow h)])

/-- `j(τ)` and `j(2τ)` agree on no non-constant function on `Y(1)`. -/
lemma phi_psi_sep (q : (Y1 (k := k)).A) (h : (phi (k := k)).f q = (psi (k := k)).f q) :
    q ∈ Set.range (algebraMap k (Y1 (k := k)).A) :=
  mem_range_of_aeval_eq (N₁ := L (16 : k) ^ 3) (N₂ := L (256 : k) ^ 3) (a₁ := 1) (a₂ := 2)
    (by rw [natDegree_L_pow]; norm_num) (by rw [natDegree_L_pow]; norm_num)
    (by rw [natDegree_L_pow, natDegree_L_pow]; norm_num) h

/-- **`Y₀(2)⁺` (the triangle orbicurve `(2, 4, ∞)`) is `k`-arithmetic.** -/
theorem isArithmetic_Y02p : IsArithmetic (Y02p (k := k)) :=
  isArithmetic_of_hecke_of_hom pi phi psi phi_psi_sep

/-- **`Y(1)` (the triangle orbicurve `(2, 3, ∞)`) is `k`-arithmetic.** -/
theorem isArithmetic_Y1 : IsArithmetic (Y1 (k := k)) :=
  isArithmetic_of_hecke_of_hom phi phi psi phi_psi_sep

end AffOrbicurve.LevelTwo
