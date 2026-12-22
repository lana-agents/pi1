/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.PuncturedLine

/-!
# The modular curve `Y₀(6) / w₃`, its Hecke pair to `Y₀(3)⁺`, and its quotient `Y₀(6)⁺`

Over any field `k` of characteristic `0`. Let `t` be the Hauptmodul of `X₀(6)` with
`j = (t + 6)³ (t³ + 18t² + 84t + 24)³ / (t (t + 8)³ (t + 9)²)`; the Atkin–Lehner involutions are
`w₂ : t ↦ −8(t + 9)/(t + 8)`, `w₃ : t ↦ −9(t + 8)/(t + 9)`, `w₆ : t ↦ 72/t`.

* `AffOrbicurve.LevelSix.Z`: `Y₀(6) / w₃ = Spec k[u, u⁻¹]`, `u = t(t + 8)/(t + 9)`, with
  stabilizers of order `2` at the zeros of `G = (u + 4)(u + 16)` (the fixed points of `w₃`);
* `AffOrbicurve.LevelSix.Y3p`: `Y₀(3)⁺ = Y₀(3) / w₃ = Spec k[r]`, `r = t₃ + 729/t₃` for the
  Hauptmodul `t₃ = t(t + 9)²/(t + 8)` of `X₀(3)`, with stabilizers of order `6` at `r = −54` and `2`
  at `r = 54`;
* `AffOrbicurve.LevelSix.hemi6`: `Y₀(6)⁺ = Y₀(6) / ⟨w₂, w₃⟩ = Spec k[s]`, `s = u + 64/u`, with
  stabilizers of order `2` at the zeros of `(s + 20)(s² − 256)`;
* the finite étale morphisms `phi : Z → Y3p`, `r = (u³ + 12u² − 6u + 64)/u` (`τ ↦ τ`),
  `psi : Z → Y3p`, `r = (u³ − 6u² + 768u + 4096)/u²` (`τ ↦ 2τ`), and `pi : Z → hemi6`
  (the quotient by `w₂ : u ↦ 64/u`).

The multiplicity conditions follow from `r + 54 = (u + 4)³/u`, `r − 54 = (u − 2)²(u + 16)/u`
(resp. `(u + 16)³/u²`, `(u − 32)²(u + 4)/u²`), `s + 20 = G/u`, `s² − 256 = (u² − 64)²/u²`.
-/

@[expose] public section

universe u

open Polynomial
open scoped LaurentPolynomial Classical

namespace AffOrbicurve.LevelSix

variable (k : Type u) [Field k] [CharZero k]

/-- `(u + 4)(u + 16)`: the elliptic points of `Y₀(6) / w₃`. -/
noncomputable abbrev G : k[X] := X ^ 2 + 20 * X + 64
/-- `u² − 64`. -/
noncomputable abbrev K : k[X] := X ^ 2 - 64
noncomputable abbrev L4 : k[X] := X + 4
noncomputable abbrev L16 : k[X] := X + 16
noncomputable abbrev L2 : k[X] := X - 2
noncomputable abbrev L32 : k[X] := X - 32
/-- `r = N₁ / u` for `τ ↦ τ`. -/
noncomputable abbrev N₁ : k[X] := X ^ 3 + 12 * X ^ 2 - 6 * X + 64
/-- `r = N₂ / u²` for `τ ↦ 2τ`. -/
noncomputable abbrev N₂ : k[X] := X ^ 3 - 6 * X ^ 2 + 768 * X + 4096

variable {k}

omit [CharZero k] in
lemma ne_zero_of_eval {f : k[X]} (h : eval 0 f ≠ 0) : f ≠ 0 := by
  rintro rfl; simp at h

lemma G_ne_zero : G k ≠ 0 := ne_zero_of_eval (by norm_num)

omit [CharZero k] in
lemma G_eq : G k = L4 k * L16 k := by ring

lemma sep_G : (G k).Separable :=
  separable_of_forall_eval (a := C (-1 / 36)) (b := C (20 / 144) + C (2 / 144) * X)
    fun x => by simp; ring
lemma sep_K : (K k).Separable :=
  separable_of_forall_eval (a := C (-1 / 64)) (b := C (1 / 128) * X) fun x => by simp; ring
lemma sep_L4 : (L4 k).Separable :=
  separable_of_forall_eval (a := 0) (b := 1) fun x => by simp
lemma sep_L16 : (L16 k).Separable :=
  separable_of_forall_eval (a := 0) (b := 1) fun x => by simp
lemma sep_L2 : (L2 k).Separable :=
  separable_of_forall_eval (a := 0) (b := 1) fun x => by simp
lemma sep_L32 : (L32 k).Separable :=
  separable_of_forall_eval (a := 0) (b := 1) fun x => by simp
lemma sep_X2_sub : (X ^ 2 - C 256 : k[X]).Separable :=
  separable_of_forall_eval (a := C (-1 / 256)) (b := C (1 / 512) * X) fun x => by simp; ring

lemma cop_16_2 : IsCoprime (L16 k) (L2 k) :=
  isCoprime_of_forall_eval (a := C (1 / 18)) (b := C (-1 / 18)) fun x => by simp; ring
lemma cop_4_32 : IsCoprime (L4 k) (L32 k) :=
  isCoprime_of_forall_eval (a := C (1 / 36)) (b := C (-1 / 36)) fun x => by simp; ring

omit [CharZero k] in
lemma mem_G_iff {w : Ideal k[T;T⁻¹]} [hw : w.IsPrime] :
    toLaurent (G k) ∈ w ↔ toLaurent (L4 k) ∈ w ∨ toLaurent (L16 k) ∈ w := by
  rw [G_eq, map_mul]
  exact ⟨hw.mem_or_mem, fun h => h.elim (w.mul_mem_right _) (w.mul_mem_left _)⟩

/-- `Y₀(6) / w₃`. -/
noncomputable def Z : AffOrbicurve k := gmOrb (G k) G_ne_zero

/-- `Y₀(3)⁺`. -/
noncomputable def Y3p : AffOrbicurve k :=
  lineOrb (X + C 54) (X - C 54) 6 2 (X_add_C_ne_zero 54) (X_sub_C_ne_zero 54) (by norm_num)
    (by norm_num)

/-- `Y₀(6)⁺`. -/
noncomputable def hemi6 : AffOrbicurve k :=
  lineOrb (X + C 20) (X ^ 2 - C 256) 2 2 (X_add_C_ne_zero 20) sep_X2_sub.ne_zero (by norm_num)
    (by norm_num)

lemma natDegree_N₁ : (N₁ k).natDegree = 3 := by
  show (X ^ 3 + 12 * X ^ 2 - 6 * X + 64 : k[X]).natDegree = 3
  compute_degree!

lemma natDegree_N₂ : (N₂ k).natDegree = 3 := by
  show (X ^ 3 - 6 * X ^ 2 + 768 * X + 4096 : k[X]).natDegree = 3
  compute_degree!

lemma monic_N₁ : (N₁ k).Monic := by
  show (X ^ 3 + 12 * X ^ 2 - 6 * X + 64 : k[X]).Monic
  monicity!

lemma monic_N₂ : (N₂ k).Monic := by
  show (X ^ 3 - 6 * X ^ 2 + 768 * X + 4096 : k[X]).Monic
  monicity!

/-- `Y₀(6) / w₃ → Y₀(3)⁺`, `τ ↦ τ`. -/
noncomputable def phi : Hom (Z (k := k)) (Y3p (k := k)) :=
  gmHom' G_ne_zero _ _ _ _ monic_N₁ (a := 1) one_pos (by rw [natDegree_N₁]; norm_num)
    (by rw [coeff_zero_eq_eval_zero]; norm_num)
    (separable_X_add_C 54) (separable_X_sub_C)
    (A₁ := L4 k ^ 3) (A₂ := L2 k ^ 2 * L16 k) (D := L2 k * L4 k ^ 2)
    (u₁ := LaurentPolynomial.T (-((1 : ℕ) : ℤ))) (u₂ := LaurentPolynomial.T (-((1 : ℕ) : ℤ)))
    (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _)
    (isUnit_C_mul_T (c := (2 : k)) (by norm_num) (-1))
    (by
      rw [map_add, aeval_X, aeval_C, show L4 k ^ 3 = N₁ k + C 54 * X by simp only [map_ofNat]; ring]
      simp only [map_add, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h1 : (LaurentPolynomial.T 1 : k[T;T⁻¹]) * LaurentPolynomial.T (-((1 : ℕ) : ℤ)) = 1 := by
        rw [← LaurentPolynomial.T_add]; norm_num
      have h3 : algebraMap k k[T;T⁻¹] 54 = LaurentPolynomial.C 54 := rfl
      linear_combination -(LaurentPolynomial.C (54 : k)) * h1 + h3)
    (by
      rw [map_sub, aeval_X, aeval_C,
        show L2 k ^ 2 * L16 k = N₁ k - C 54 * X by simp only [map_ofNat]; ring]
      simp only [map_sub, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h1 : (LaurentPolynomial.T 1 : k[T;T⁻¹]) * LaurentPolynomial.T (-((1 : ℕ) : ℤ)) = 1 := by
        rw [← LaurentPolynomial.T_add]; norm_num
      have h3 : algebraMap k k[T;T⁻¹] 54 = LaurentPolynomial.C 54 := rfl
      linear_combination (LaurentPolynomial.C (54 : k)) * h1 - h3)
    (by
      rw [eulerDer_toLaurent_mul_T]
      have : X * derivative (N₁ k) + C (((-((1 : ℕ) : ℤ)) : ℤ) : k) * N₁ k =
          L2 k * L4 k ^ 2 * C 2 := by
        simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
          derivative_X, derivative_ofNat]
        try simp only [map_ofNat]
        push_cast
        simp only [map_neg, map_one, map_ofNat]
        ring
      rw [this, map_mul, Polynomial.toLaurent_C, mul_assoc]
      rfl)
    ⟨L4 k * L16 k * L2 k, by ring⟩ ⟨L4 k ^ 2 * L2 k ^ 2, by rw [G_eq]; ring⟩
    (fun w hw hw0 h => by
      have h4 : toLaurent (L4 k) ∈ w := by rw [map_pow] at h; exact hw.mem_of_pow_mem 3 h
      rw [if_pos (mem_G_iff.2 (Or.inl h4)), ordAt_toLaurent_pow sep_L4.ne_zero,
        ordAt_toLaurent_of_separable hw0 sep_L4, if_pos h4])
    (fun w hw hw0 hA h => by
      have h4 : toLaurent (L4 k) ∉ w := fun h4 => hA (by
        rw [map_pow]; exact Ideal.pow_mem_of_mem w h4 3 (by norm_num))
      rw [ordAt_toLaurent_mul (pow_ne_zero _ sep_L2.ne_zero) sep_L16.ne_zero,
        ordAt_toLaurent_pow sep_L2.ne_zero, ordAt_toLaurent_of_separable hw0 sep_L2,
        ordAt_toLaurent_of_separable hw0 sep_L16]
      by_cases h16 : toLaurent (L16 k) ∈ w
      · simp only [h16, notMem_of_isCoprime cop_16_2 h16, mem_G_iff.2 (Or.inr h16), if_true,
          if_false]
      · have h2 : toLaurent (L2 k) ∈ w := by
          rw [map_mul, map_pow] at h
          exact hw.mem_of_pow_mem 2 ((hw.mem_or_mem h).resolve_right h16)
        have hG : toLaurent (G k) ∉ w := fun hG => (mem_G_iff.1 hG).elim h4 h16
        simp only [h16, h2, hG, if_true, if_false])

/-- `Y₀(6) / w₃ → Y₀(3)⁺`, `τ ↦ 2τ`. -/
noncomputable def psi : Hom (Z (k := k)) (Y3p (k := k)) :=
  gmHom' G_ne_zero _ _ _ _ monic_N₂ (a := 2) (by norm_num) (by rw [natDegree_N₂]; norm_num)
    (by rw [coeff_zero_eq_eval_zero]; norm_num)
    (separable_X_add_C 54) (separable_X_sub_C)
    (A₁ := L16 k ^ 3) (A₂ := L32 k ^ 2 * L4 k) (D := L32 k * L16 k ^ 2)
    (u₁ := LaurentPolynomial.T (-((2 : ℕ) : ℤ))) (u₂ := LaurentPolynomial.T (-((2 : ℕ) : ℤ)))
    (u₃ := LaurentPolynomial.T (-((2 : ℕ) : ℤ)))
    (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _)
    (by
      rw [map_add, aeval_X, aeval_C,
        show L16 k ^ 3 = N₂ k + C 54 * X ^ 2 by simp only [map_ofNat]; ring]
      simp only [map_add, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h1 : (LaurentPolynomial.T 1 : k[T;T⁻¹]) ^ 2 * LaurentPolynomial.T (-((2 : ℕ) : ℤ)) =
          1 := by
        rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; norm_num
      have h3 : algebraMap k k[T;T⁻¹] 54 = LaurentPolynomial.C 54 := rfl
      linear_combination -(LaurentPolynomial.C (54 : k)) * h1 + h3)
    (by
      rw [map_sub, aeval_X, aeval_C,
        show L32 k ^ 2 * L4 k = N₂ k - C 54 * X ^ 2 by simp only [map_ofNat]; ring]
      simp only [map_sub, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h1 : (LaurentPolynomial.T 1 : k[T;T⁻¹]) ^ 2 * LaurentPolynomial.T (-((2 : ℕ) : ℤ)) =
          1 := by
        rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; norm_num
      have h3 : algebraMap k k[T;T⁻¹] 54 = LaurentPolynomial.C 54 := rfl
      linear_combination (LaurentPolynomial.C (54 : k)) * h1 - h3)
    (by
      rw [eulerDer_toLaurent_mul_T]
      have : X * derivative (N₂ k) + C (((-((2 : ℕ) : ℤ)) : ℤ) : k) * N₂ k =
          L32 k * L16 k ^ 2 := by
        simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow,
          derivative_X, derivative_ofNat]
        try simp only [map_ofNat]
        push_cast
        simp only [map_neg, map_ofNat]
        ring
      rw [this])
    ⟨L16 k * L4 k * L32 k, by ring⟩ ⟨L16 k ^ 2 * L32 k ^ 2, by rw [G_eq]; ring⟩
    (fun w hw hw0 h => by
      have h16 : toLaurent (L16 k) ∈ w := by rw [map_pow] at h; exact hw.mem_of_pow_mem 3 h
      rw [if_pos (mem_G_iff.2 (Or.inr h16)), ordAt_toLaurent_pow sep_L16.ne_zero,
        ordAt_toLaurent_of_separable hw0 sep_L16, if_pos h16])
    (fun w hw hw0 hA h => by
      have h16 : toLaurent (L16 k) ∉ w := fun h16 => hA (by
        rw [map_pow]; exact Ideal.pow_mem_of_mem w h16 3 (by norm_num))
      rw [ordAt_toLaurent_mul (pow_ne_zero _ sep_L32.ne_zero) sep_L4.ne_zero,
        ordAt_toLaurent_pow sep_L32.ne_zero, ordAt_toLaurent_of_separable hw0 sep_L32,
        ordAt_toLaurent_of_separable hw0 sep_L4]
      by_cases h4 : toLaurent (L4 k) ∈ w
      · simp only [h4, notMem_of_isCoprime cop_4_32 h4, mem_G_iff.2 (Or.inl h4), if_true,
          if_false]
      · have h32 : toLaurent (L32 k) ∈ w := by
          rw [map_mul, map_pow] at h
          exact hw.mem_of_pow_mem 2 ((hw.mem_or_mem h).resolve_right h4)
        have hG : toLaurent (G k) ∉ w := fun hG => (mem_G_iff.1 hG).elim h4 h16
        simp only [h4, h32, hG, if_true, if_false])

/-- `Y₀(6) / w₃ → Y₀(6)⁺`, `s = u + 64/u`. -/
noncomputable def pi : Hom (Z (k := k)) (hemi6 (k := k)) :=
  gmHom' G_ne_zero _ _ _ _ (N := X ^ 2 + 64) (by monicity!) (a := 1) one_pos
    (by rw [show (X ^ 2 + 64 : k[X]).natDegree = 2 by compute_degree!]; norm_num)
    (by rw [coeff_zero_eq_eval_zero]; norm_num)
    (separable_X_add_C 20) sep_X2_sub
    (A₁ := G k) (A₂ := K k ^ 2) (D := K k)
    (u₁ := LaurentPolynomial.T (-((1 : ℕ) : ℤ))) (u₂ := LaurentPolynomial.T (-2))
    (u₃ := LaurentPolynomial.T (-((1 : ℕ) : ℤ)))
    (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _) (LaurentPolynomial.isUnit_T _)
    (by
      rw [map_add, aeval_X, aeval_C,
        show G k = X ^ 2 + 64 + C 20 * X by simp only [map_ofNat]; ring]
      simp only [map_add, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h1 : (LaurentPolynomial.T 1 : k[T;T⁻¹]) * LaurentPolynomial.T (-((1 : ℕ) : ℤ)) = 1 := by
        rw [← LaurentPolynomial.T_add]; norm_num
      have h3 : algebraMap k k[T;T⁻¹] 20 = LaurentPolynomial.C 20 := rfl
      linear_combination -(LaurentPolynomial.C (20 : k)) * h1 + h3)
    (by
      rw [map_sub, map_pow, aeval_X, aeval_C,
        show K k ^ 2 = (X ^ 2 + 64) ^ 2 - C 256 * X ^ 2 by simp only [map_ofNat]; ring]
      simp only [map_sub, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
      have h1 : (LaurentPolynomial.T (-((1 : ℕ) : ℤ)) : k[T;T⁻¹]) ^ 2 =
          LaurentPolynomial.T (-2) := by
        rw [LaurentPolynomial.T_pow]; norm_num
      have h2 : (LaurentPolynomial.T 1 : k[T;T⁻¹]) ^ 2 * LaurentPolynomial.T (-2) = 1 := by
        rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]; norm_num
      have h3 : algebraMap k k[T;T⁻¹] 256 = LaurentPolynomial.C 256 := rfl
      linear_combination (toLaurent (X ^ 2 + 64 : k[X])) ^ 2 * h1 +
        LaurentPolynomial.C (256 : k) * h2 - h3)
    (by
      rw [eulerDer_toLaurent_mul_T]
      have : X * derivative (X ^ 2 + 64 : k[X]) + C (((-((1 : ℕ) : ℤ)) : ℤ) : k) *
          (X ^ 2 + 64) = K k := by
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

/-- **The two degeneracy maps `Y₀(6) / w₃ ⇉ Y₀(3)⁺` agree on no non-constant function.** -/
lemma phi_psi_sep (q : (Y3p (k := k)).A) (h : (phi (k := k)).f q = (psi (k := k)).f q) :
    q ∈ Set.range (algebraMap k (Y3p (k := k)).A) :=
  mem_range_of_aeval_eq (N₁ := N₁ k) (N₂ := N₂ k) (a₁ := 1) (a₂ := 2)
    (by rw [natDegree_N₁]; norm_num) (by rw [natDegree_N₂]; norm_num)
    (by rw [natDegree_N₁, natDegree_N₂]; norm_num) h

/-- **`Y₀(6)⁺` is `k`-arithmetic**: the Hecke pair `Y₀(6) / w₃ ⇉ Y₀(3)⁺` lies over the finite
étale cover `Y₀(6) / w₃ → Y₀(6)⁺`. -/
theorem isArithmetic_hemi6 : IsArithmetic (hemi6 (k := k)) :=
  isArithmetic_of_hecke_of_hom pi phi psi phi_psi_sep

end AffOrbicurve.LevelSix
