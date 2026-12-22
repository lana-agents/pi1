/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.PuncturedLine

/-!
# The modular curve `Y₀(5)`, its Hecke pair to `Y(1)`, and its Atkin–Lehner quotient

Over any field `k` of characteristic `0`, with the Hauptmodul `t` of `X₀(5)` (cusps at `t = 0, ∞`):

* `AffOrbicurve.LevelFive.Y05`: `Y₀(5) = Spec k[t, t⁻¹]`, with stabilizers of order `2` at the
  zeros of `G = t² + 22t + 125` (the elliptic points of `Γ₀(5)`);
* `AffOrbicurve.LevelFive.Y1`: `Y(1) = Spec k[j]`, with stabilizers of order `3` at `j = 0` and
  `2` at `j = 1728`;
* `AffOrbicurve.LevelFive.hemi5`: `Y₀(5) / w₅ = Spec k[s]`, with stabilizers of order `2` at the
  zeros of `(s + 22)(s² − 500)`;
* the finite étale morphisms `phi : Y05 → Y1`, `j = (t² + 10t + 5)³ / t` (`τ ↦ j(5τ)`),
  `psi : Y05 → Y1`, `j = (t² + 250t + 3125)³ / t⁵` (`τ ↦ j(τ)`), and `pi : Y05 → hemi5`,
  `s = t + 125 / t` (the quotient by `w₅ : t ↦ 125 / t`).

All multiplicity conditions are checked algebraically (`AffOrbicurve.gmHom'`) from the
factorizations `j(5τ) − 1728 = G (t² + 4t − 1)² / t`, `j(τ) − 1728 = G (t² − 500t − 15625)² / t⁵`,
`s + 22 = G / t`, `s² − 500 = (t² − 125)² / t²`.
-/

@[expose] public section

universe u

open Polynomial
open scoped LaurentPolynomial
open scoped Classical

namespace AffOrbicurve.LevelFive

variable (k : Type u) [Field k] [CharZero k]

/-- `t² + 22t + 125`: the elliptic points of `Γ₀(5)`. -/
noncomputable abbrev G : k[X] := X ^ 2 + 22 * X + 125
/-- `t² + 10t + 5`: `j(5τ) = F³ / t`. -/
noncomputable abbrev F : k[X] := X ^ 2 + 10 * X + 5
/-- `t² + 4t − 1`: `j(5τ) − 1728 = G H² / t`. -/
noncomputable abbrev H : k[X] := X ^ 2 + 4 * X - 1
/-- `t² + 250t + 3125`: `j(τ) = F'³ / t⁵`. -/
noncomputable abbrev F' : k[X] := X ^ 2 + 250 * X + 3125
/-- `t² − 500t − 15625`: `j(τ) − 1728 = G H'² / t⁵`. -/
noncomputable abbrev H' : k[X] := X ^ 2 - 500 * X - 15625
/-- `t² − 125`: `s² − 500 = K² / t²` for `s = t + 125 / t`. -/
noncomputable abbrev K : k[X] := X ^ 2 - 125

variable {k}

omit [CharZero k] in
lemma ne_zero_of_eval {f : k[X]} (h : eval 0 f ≠ 0) : f ≠ 0 := by
  rintro rfl; simp at h

lemma G_ne_zero : G k ≠ 0 := ne_zero_of_eval (by norm_num)

lemma sep_G : (G k).Separable :=
  separable_of_forall_eval (a := C (1 / 4)) (b := C (-11 / 8) + C (-1 / 8) * X)
    fun x => by simp; ring
lemma sep_F : (F k).Separable :=
  separable_of_forall_eval (a := C (-1 / 20)) (b := C (1 / 8) + C (1 / 40) * X)
    fun x => by simp; ring
lemma sep_H : (H k).Separable :=
  separable_of_forall_eval (a := C (-1 / 5)) (b := C (1 / 5) + C (1 / 10) * X)
    fun x => by simp; ring
lemma sep_F' : (F' k).Separable :=
  separable_of_forall_eval (a := C (-1 / 12500)) (b := C (1 / 200) + C (1 / 25000) * X)
    fun x => by simp; ring
lemma sep_H' : (H' k).Separable :=
  separable_of_forall_eval (a := C (-1 / 78125)) (b := C (-1 / 625) + C (1 / 156250) * X)
    fun x => by simp; ring
lemma sep_K : (K k).Separable :=
  separable_of_forall_eval (a := C (-1 / 125)) (b := C (1 / 250) * X)
    fun x => by simp; ring
lemma sep_X2_sub : (X ^ 2 - C 500 : k[X]).Separable :=
  separable_of_forall_eval (a := C (-1 / 500)) (b := C (1 / 1000) * X)
    fun x => by simp; ring

lemma cop_FG : IsCoprime (F k) (G k) :=
  isCoprime_of_forall_eval (a := C (1 / 5) + C (1 / 60) * X) (b := C (-1 / 60) * X)
    fun x => by simp; ring
lemma cop_GH : IsCoprime (G k) (H k) :=
  isCoprime_of_forall_eval (a := C (1 / 120) + C (-1 / 360) * X)
    (b := C (1 / 24) + C (1 / 360) * X) fun x => by simp; ring
lemma cop_F'G : IsCoprime (F' k) (G k) :=
  isCoprime_of_forall_eval (a := C (-14 / 3125) + C (-19 / 37500) * X)
    (b := C (3 / 25) + C (19 / 37500) * X) fun x => by simp; ring
lemma cop_GH' : IsCoprime (G k) (H' k) :=
  isCoprime_of_forall_eval (a := C (41 / 15000) + C (-29 / 5625000) * X)
    (b := C (-79 / 1875000) + C (29 / 5625000) * X) fun x => by simp; ring

/-- `Y₀(5)`. -/
noncomputable def Y05 : AffOrbicurve k := gmOrb (G k) G_ne_zero

/-- `Y(1)`. -/
noncomputable def Y1 : AffOrbicurve k :=
  lineOrb X (X - C 1728) 3 2 X_ne_zero (X_sub_C_ne_zero 1728) (by norm_num) (by norm_num)

/-- `Y₀(5) / w₅`. -/
noncomputable def hemi5 : AffOrbicurve k :=
  lineOrb (X + C 22) (X ^ 2 - C 500) 2 2 (X_add_C_ne_zero 22) sep_X2_sub.ne_zero (by norm_num)
    (by norm_num)

section Phi

/-- `x ↦ j(5τ) = F³ / t`. -/
lemma monic_F : (F k).Monic := by
  show (X ^ 2 + 10 * X + 5 : k[X]).Monic
  monicity!

lemma natDegree_F : (F k).natDegree = 2 := by
  show (X ^ 2 + 10 * X + 5 : k[X]).natDegree = 2
  compute_degree!

lemma ordAt_F_pow {w : Ideal k[T;T⁻¹]} [w.IsPrime] (hw0 : w ≠ ⊥) (hF : toLaurent (F k) ∈ w)
    (n : ℕ) : ordAt w (toLaurent (F k ^ n)) = n := by
  rw [ordAt_toLaurent_pow sep_F.ne_zero, ordAt_toLaurent_of_separable hw0 sep_F, if_pos hF,
    mul_one]

/-- `Y₀(5) → Y(1)`, `τ ↦ j(5τ)`. -/
noncomputable def phi : Hom (Y05 (k := k)) (Y1 (k := k)) :=
  gmHom' G_ne_zero _ _ _ _ (monic_F.pow 3) (a := 1) one_pos
    (by rw [monic_F.natDegree_pow, natDegree_F]; norm_num)
    (by rw [coeff_zero_eq_eval_zero]; norm_num)
    (separable_X) (separable_X_sub_C)
    (A₁ := F k ^ 3) (A₂ := G k * H k ^ 2) (D := F k ^ 2 * H k)
    (u₁ := LaurentPolynomial.T (-((1 : ℕ) : ℤ))) (u₂ := LaurentPolynomial.T (-((1 : ℕ) : ℤ)))
    (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _)
    (isUnit_C_mul_T (c := (5 : k)) (by norm_num) (-1))
    (by rw [aeval_X])
    (by
      rw [map_sub, aeval_X, aeval_C,
        show G k * H k ^ 2 = F k ^ 3 - C 1728 * X by simp only [map_ofNat]; ring]
      simp only [map_sub, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X, sub_mul,
        mul_assoc, ← LaurentPolynomial.T_add]
      simp)
    (by
      rw [eulerDer_toLaurent_mul_T]
      have : X * derivative (F k ^ 3) + C (((-((1 : ℕ) : ℤ)) : ℤ) : k) * F k ^ 3 =
          F k ^ 2 * H k * C 5 := by
        simp only [derivative_pow, derivative_add, derivative_mul,
          derivative_X, derivative_ofNat, map_ofNat]
        simp only [Nat.cast_ofNat, map_ofNat]
        push_cast
        simp only [map_neg, map_one]
        ring
      rw [this, map_mul, Polynomial.toLaurent_C, mul_assoc]
      rfl)
    ⟨F k * G k * H k, by ring⟩ ⟨F k ^ 3 * H k ^ 2, by ring⟩
    (fun w hw hw0 h => by
      have hF : toLaurent (F k) ∈ w := by rw [map_pow] at h; exact hw.mem_of_pow_mem 3 h
      rw [if_neg (notMem_of_isCoprime cop_FG hF), ordAt_F_pow hw0 hF])
    (fun w hw hw0 _ h => by
      rw [ordAt_toLaurent_mul G_ne_zero (pow_ne_zero _ sep_H.ne_zero),
        ordAt_toLaurent_pow sep_H.ne_zero, ordAt_toLaurent_of_separable hw0 sep_G,
        ordAt_toLaurent_of_separable hw0 sep_H]
      by_cases hG : toLaurent (G k) ∈ w
      · simp only [hG, notMem_of_isCoprime cop_GH hG, if_true, if_false]
      · have hH : toLaurent (H k) ∈ w := by
          rw [map_mul, map_pow] at h
          exact hw.mem_of_pow_mem 2 ((hw.mem_or_mem h).resolve_left hG)
        simp only [hG, hH, if_true, if_false])

end Phi

section Psi

lemma monic_F' : (F' k).Monic := by
  show (X ^ 2 + 250 * X + 3125 : k[X]).Monic
  monicity!

lemma natDegree_F' : (F' k).natDegree = 2 := by
  show (X ^ 2 + 250 * X + 3125 : k[X]).natDegree = 2
  compute_degree!

/-- `Y₀(5) → Y(1)`, `τ ↦ j(τ)`. -/
noncomputable def psi : Hom (Y05 (k := k)) (Y1 (k := k)) :=
  gmHom' G_ne_zero _ _ _ _ (monic_F'.pow 3) (a := 5) (by norm_num)
    (by rw [monic_F'.natDegree_pow, natDegree_F']; norm_num)
    (by rw [coeff_zero_eq_eval_zero]; norm_num)
    (separable_X) (separable_X_sub_C)
    (A₁ := F' k ^ 3) (A₂ := G k * H' k ^ 2) (D := F' k ^ 2 * H' k)
    (u₁ := LaurentPolynomial.T (-((5 : ℕ) : ℤ))) (u₂ := LaurentPolynomial.T (-((5 : ℕ) : ℤ)))
    (u₃ := LaurentPolynomial.T (-((5 : ℕ) : ℤ)))
    (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _)
    (by rw [aeval_X])
    (by
      rw [map_sub, aeval_X, aeval_C,
        show G k * H' k ^ 2 = F' k ^ 3 - C 1728 * X ^ 5 by simp only [map_ofNat]; ring]
      simp only [map_sub, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
        sub_mul, mul_assoc, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      simp)
    (by
      rw [eulerDer_toLaurent_mul_T]
      have : X * derivative (F' k ^ 3) + C (((-((5 : ℕ) : ℤ)) : ℤ) : k) * F' k ^ 3 =
          F' k ^ 2 * H' k := by
        simp only [derivative_pow, derivative_add, derivative_mul,
          derivative_X, derivative_ofNat]
        simp only [Nat.cast_ofNat, map_ofNat]
        push_cast
        simp only [map_neg, map_ofNat]
        ring
      rw [this])
    ⟨F' k * G k * H' k, by ring⟩ ⟨F' k ^ 3 * H' k ^ 2, by ring⟩
    (fun w hw hw0 h => by
      have hF : toLaurent (F' k) ∈ w := by rw [map_pow] at h; exact hw.mem_of_pow_mem 3 h
      rw [if_neg (notMem_of_isCoprime cop_F'G hF), ordAt_toLaurent_pow sep_F'.ne_zero,
        ordAt_toLaurent_of_separable hw0 sep_F', if_pos hF])
    (fun w hw hw0 _ h => by
      rw [ordAt_toLaurent_mul G_ne_zero (pow_ne_zero _ sep_H'.ne_zero),
        ordAt_toLaurent_pow sep_H'.ne_zero, ordAt_toLaurent_of_separable hw0 sep_G,
        ordAt_toLaurent_of_separable hw0 sep_H']
      by_cases hG : toLaurent (G k) ∈ w
      · simp only [hG, notMem_of_isCoprime cop_GH' hG, if_true, if_false]
      · have hH : toLaurent (H' k) ∈ w := by
          rw [map_mul, map_pow] at h
          exact hw.mem_of_pow_mem 2 ((hw.mem_or_mem h).resolve_left hG)
        simp only [hG, hH, if_true, if_false])

end Psi

section Pi

/-- `Y₀(5) → Y₀(5) / w₅`, `s = t + 125 / t`. -/
noncomputable def pi : Hom (Y05 (k := k)) (hemi5 (k := k)) :=
  gmHom' G_ne_zero _ _ _ _ (N := X ^ 2 + 125) (by monicity!) (a := 1) one_pos
    (by rw [show (X ^ 2 + 125 : k[X]).natDegree = 2 by compute_degree!]; norm_num)
    (by rw [coeff_zero_eq_eval_zero]; norm_num)
    (separable_X_add_C 22) sep_X2_sub
    (A₁ := G k) (A₂ := K k ^ 2) (D := K k)
    (u₁ := LaurentPolynomial.T (-((1 : ℕ) : ℤ))) (u₂ := LaurentPolynomial.T (-2))
    (u₃ := LaurentPolynomial.T (-((1 : ℕ) : ℤ)))
    (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _)
    (by
      rw [map_add, aeval_X, aeval_C,
        show G k = X ^ 2 + 125 + C 22 * X by simp only [map_ofNat]; ring]
      simp only [map_add, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h1 : (LaurentPolynomial.T 1 : k[T;T⁻¹]) * LaurentPolynomial.T (-((1 : ℕ) : ℤ)) = 1 := by
        rw [← LaurentPolynomial.T_add]; norm_num
      have h3 : algebraMap k k[T;T⁻¹] 22 = LaurentPolynomial.C 22 := rfl
      linear_combination -(LaurentPolynomial.C (22 : k)) * h1 + h3)
    (by
      rw [map_sub, map_pow, aeval_X, aeval_C,
        show K k ^ 2 = (X ^ 2 + 125) ^ 2 - C 500 * X ^ 2 by simp only [map_ofNat]; ring]
      simp only [map_sub, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h1 : (LaurentPolynomial.T (-((1 : ℕ) : ℤ)) : k[T;T⁻¹]) ^ 2 =
          LaurentPolynomial.T (-2) := by
        rw [LaurentPolynomial.T_pow]; norm_num
      have h2 : (LaurentPolynomial.T 1 : k[T;T⁻¹]) ^ 2 * LaurentPolynomial.T (-2) = 1 := by
        rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; norm_num
      have h3 : algebraMap k k[T;T⁻¹] 500 = LaurentPolynomial.C 500 := rfl
      linear_combination (toLaurent (X ^ 2 + 125 : k[X])) ^ 2 * h1 +
        LaurentPolynomial.C (500 : k) * h2 - h3)
    (by
      rw [eulerDer_toLaurent_mul_T]
      have : X * derivative (X ^ 2 + 125 : k[X]) + C (((-((1 : ℕ) : ℤ)) : ℤ) : k) *
          (X ^ 2 + 125) = K k := by
        simp only [derivative_add, derivative_X_pow, derivative_ofNat]
        push_cast
        simp only [map_neg, map_one, map_ofNat]
        ring
      rw [this])
    ⟨K k * G k, by ring⟩ ⟨K k ^ 2, by ring⟩
    (fun w hw hw0 h => by
      rw [if_pos h, ordAt_toLaurent_of_separable hw0 sep_G, if_pos h])
    (fun w hw hw0 hG h => by
      have hK : toLaurent (K k) ∈ w := by rw [map_pow] at h; exact hw.mem_of_pow_mem 2 h
      rw [if_neg hG, ordAt_toLaurent_pow sep_K.ne_zero, ordAt_toLaurent_of_separable hw0 sep_K,
        if_pos hK])

end Pi

/-- **`j(5τ)` and `j(τ)` agree on no non-constant function on `Y(1)`.** -/
lemma phi_psi_sep (q : (Y1 (k := k)).A) (h : (phi (k := k)).f q = (psi (k := k)).f q) :
    q ∈ Set.range (algebraMap k (Y1 (k := k)).A) :=
  mem_range_of_aeval_eq (N₁ := F k ^ 3) (N₂ := F' k ^ 3) (a₁ := 1) (a₂ := 5)
    (by rw [monic_F.natDegree_pow, natDegree_F]; norm_num)
    (by rw [monic_F'.natDegree_pow, natDegree_F']; norm_num)
    (by rw [monic_F.natDegree_pow, natDegree_F, monic_F'.natDegree_pow, natDegree_F']; norm_num) h

/-- **`Y₀(5) / w₅` is `k`-arithmetic**: the Hecke pair `j(5τ), j(τ) : Y₀(5) ⇉ Y(1)` lies over the
finite étale cover `Y₀(5) → Y₀(5) / w₅`. -/
theorem isArithmetic_hemi5 : IsArithmetic (hemi5 (k := k)) :=
  isArithmetic_of_hecke_of_hom pi phi psi phi_psi_sep

end AffOrbicurve.LevelFive
