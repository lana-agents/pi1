/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.LaurentLine
public import Mathlib.FieldTheory.Perfect

/-!
# Orbicurves on the line and on the punctured line

* `LaurentPolynomial.eulerDer`: the Euler derivation `t d/dt` of `k[t, t⁻¹]`;
* `AffOrbicurve.lineOrb P₁ P₂ m₁ m₂`: the line `Spec k[x]` with stabilizers of order `m₁` at the
  zeros of `P₁`, of order `m₂` at the other zeros of `P₂`, trivial elsewhere;
* `AffOrbicurve.gmOrb G`: the punctured line `Spec k[t, t⁻¹]` with stabilizers of order `2` at
  the zeros of `G`, trivial elsewhere;
* `AffOrbicurve.isIntegral_aeval_laurent`: for `J = N(t) / tᵃ` with `N` monic of degree `> a ≥ 1`
  and `N(0) ≠ 0`, `k[t, t⁻¹]` is integral over `k[J]`;
* `AffOrbicurve.gmHom`: the finite étale morphism `gmOrb G → lineOrb P₁ P₂ m₁ m₂`, `x ↦ J`,
  from the multiplicity condition at the principal primes of `k[x]`;
* `AffOrbicurve.ordAt_aeval_eq_of_mem`, `AffOrbicurve.ordAt_toLaurent_of_separable`,
  `AffOrbicurve.ordAt_aeval_eq_one`: computing the orders `e(w | v) = ord_w (p(J))`.
-/

@[expose] public section

universe u

open Polynomial LaurentPolynomial

namespace LaurentPolynomial

variable {k : Type u} [Field k]

/-- The `k`-linear map `∑ aₙ tⁿ ↦ ∑ n aₙ tⁿ`. -/
noncomputable def eulerLin : k[T;T⁻¹] →ₗ[k] k[T;T⁻¹] :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    (Finsupp.lsum k fun n : ℤ => (n : k) • Finsupp.lsingle n) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

lemma eulerLin_C_mul_T (n : ℤ) (a : k) :
    eulerLin (C a * T n : k[T;T⁻¹]) = C ((n : k) * a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  simp only [eulerLin, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single, Finsupp.lsum_single,
    LinearMap.smul_apply, Finsupp.lsingle_apply, AddMonoidAlgebra.coeffLinearEquiv_symm_apply,
    Finsupp.smul_single, smul_eq_mul, AddMonoidAlgebra.ofCoeff_single]

lemma eulerLin_leibniz (a b : k[T;T⁻¹]) :
    eulerLin (a * b) = a • eulerLin b + b • eulerLin a := by
  induction a using LaurentPolynomial.induction_on' with
  | add a₁ a₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, smul_eq_mul]; ring
  | C_mul_T m x =>
    induction b using LaurentPolynomial.induction_on' with
    | add b₁ b₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, smul_eq_mul]; ring
    | C_mul_T n y =>
      have h : (C x * T m * (C y * T n) : k[T;T⁻¹]) = C (x * y) * T (m + n) := by
        rw [map_mul, T_add]; ring
      rw [h, eulerLin_C_mul_T, eulerLin_C_mul_T, eulerLin_C_mul_T, smul_eq_mul, smul_eq_mul,
        show (C x * T m * (C ((n : k) * y) * T n) : k[T;T⁻¹]) =
          C (x * ((n : k) * y)) * T (m + n) by simp only [map_mul, T_add]; ring,
        show (C y * T n * (C ((m : k) * x) * T m) : k[T;T⁻¹]) =
          C (y * ((m : k) * x)) * T (m + n) by simp only [map_mul, T_add]; ring,
        ← add_mul, ← map_add]
      congr 2
      push_cast
      ring

/-- **The Euler derivation** `t d/dt` of `k[t, t⁻¹]`. -/
noncomputable def eulerDer : Derivation k k[T;T⁻¹] k[T;T⁻¹] :=
  Derivation.mk' eulerLin eulerLin_leibniz

lemma eulerDer_C_mul_T (n : ℤ) (a : k) :
    eulerDer (C a * T n : k[T;T⁻¹]) = C ((n : k) * a) * T n :=
  eulerLin_C_mul_T n a

lemma eulerDer_T (n : ℤ) : eulerDer (T n : k[T;T⁻¹]) = C (n : k) * T n := by
  have h := eulerDer_C_mul_T n (1 : k)
  rwa [map_one, one_mul, mul_one] at h

lemma eulerDer_toLaurent (f : k[X]) :
    eulerDer (toLaurent f) = toLaurent (X * derivative f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, mul_add, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_X_pow, eulerDer_C_mul_T,
      derivative_C_mul_X_pow]
    rcases n with _ | n
    · simp
    · rw [show n + 1 - 1 = n by omega, ← mul_assoc, mul_comm X, mul_assoc,
        ← pow_succ', Polynomial.toLaurent_C_mul_X_pow]
      push_cast
      ring_nf

end LaurentPolynomial

namespace AffOrbicurve

variable {k : Type u} [Field k]

section Laurent

instance isDedekindDomain_laurent : IsDedekindDomain k[T;T⁻¹] :=
  IsLocalization.isDedekindDomain k[X]
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero) k[T;T⁻¹]

instance : IsScalarTower k k[X] k[T;T⁻¹] :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change LaurentPolynomial.C c = toLaurent (Polynomial.C c)
    rw [Polynomial.toLaurent_C]

instance finiteType_laurent : Algebra.FiniteType k k[T;T⁻¹] :=
  .trans (inferInstance : Algebra.FiniteType k k[X])
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (X : k[X])) k[T;T⁻¹])

lemma laurent_not_isField : ¬ IsField k[T;T⁻¹] := by
  intro h
  let ev : k[T;T⁻¹] →+* k := LaurentPolynomial.eval₂ (RingHom.id k) 1
  have h0 : (T 1 - 1 : k[T;T⁻¹]) ≠ 0 := by
    rw [← Polynomial.toLaurent_X, ← map_one Polynomial.toLaurent, ← map_sub]
    exact (map_ne_zero_iff _ Polynomial.toLaurent_injective).2 (X_sub_C_ne_zero 1)
  obtain ⟨b, hb⟩ := h.mul_inv_cancel h0
  have := congrArg ev hb
  simp [ev, LaurentPolynomial.eval₂_T] at this

lemma T_mul_T_neg (n : ℤ) : (T n * T (-n) : k[T;T⁻¹]) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

lemma aeval_T_one (f : k[X]) : aeval (T 1 : k[T;T⁻¹]) f = toLaurent f := by
  rw [← Polynomial.toLaurent_X, ← Polynomial.toLaurentAlg_apply, aeval_algHom_apply,
    aeval_X_left_apply, Polynomial.toLaurentAlg_apply]

/-- For `J = N(t) / tᵃ` with `N` monic of degree `> a ≥ 1` and `N(0) ≠ 0`, `k[t, t⁻¹]` is
integral over `k[J]`. -/
theorem isIntegral_aeval_laurent {N : k[X]} (hN : N.Monic) {a : ℕ} (ha0 : 0 < a)
    (ha : a < N.natDegree) (hN0 : N.coeff 0 ≠ 0) :
    (aeval (toLaurent N * T (-(a : ℤ))) : k[X] →ₐ[k] k[T;T⁻¹]).toRingHom.IsIntegral := by
  set J : k[T;T⁻¹] := toLaurent N * T (-(a : ℤ)) with hJ
  letI : Algebra k[X] k[T;T⁻¹] := (aeval J).toRingHom.toAlgebra
  have halg : ∀ p : k[X], algebraMap k[X] k[T;T⁻¹] p = aeval J p := fun _ => rfl
  have hC : ∀ c : k, IsIntegral k[X] (LaurentPolynomial.C c : k[T;T⁻¹]) := by
    intro c
    have : (LaurentPolynomial.C c : k[T;T⁻¹]) = algebraMap k[X] k[T;T⁻¹] (Polynomial.C c) := by
      rw [halg, aeval_C]; rfl
    rw [this]; exact isIntegral_algebraMap
  -- `t` is integral: a root of `N(Y) - J Yᵃ`
  have hT : IsIntegral k[X] (T 1 : k[T;T⁻¹]) := by
    refine ⟨N.map Polynomial.C - Polynomial.C X * X ^ a, ?_, ?_⟩
    · refine (hN.map _).sub_of_left ?_
      rw [degree_map_eq_of_injective (Polynomial.C_injective), degree_eq_natDegree hN.ne_zero]
      exact (degree_C_mul_X_pow_le a X).trans_lt (by exact_mod_cast ha)
    · rw [eval₂_sub, eval₂_map, eval₂_mul, Polynomial.eval₂_C, eval₂_X_pow]
      have h1 : (algebraMap k[X] k[T;T⁻¹]).comp Polynomial.C = algebraMap k k[T;T⁻¹] := by
        ext c; simp [halg]
      rw [h1, ← aeval_def, aeval_T_one, halg, aeval_X, hJ, T_pow, mul_assoc, ← T_add]
      simp
  have hpoly : ∀ f : k[X], IsIntegral k[X] (toLaurent f) := by
    intro f
    induction f using Polynomial.induction_on with
    | C c => rw [Polynomial.toLaurent_C]; exact hC c
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | monomial n c _ =>
      rw [Polynomial.toLaurent_C_mul_X_pow]
      exact (hC c).mul (by rw [show (T (n + 1 : ℕ) : k[T;T⁻¹]) = T 1 ^ (n + 1) by
        rw [T_pow, mul_one]]; exact hT.pow _)
  have hJint : IsIntegral k[X] J := by
    have : J = algebraMap k[X] k[T;T⁻¹] X := by rw [halg, aeval_X]
    rw [this]; exact isIntegral_algebraMap
  -- `t⁻¹ = N(0)⁻¹ (J t^(a-1) - (N - N(0)) / t)`
  have hTinv : IsIntegral k[X] (T (-1) : k[T;T⁻¹]) := by
    have key : (T (-1) : k[T;T⁻¹]) =
        LaurentPolynomial.C (N.coeff 0)⁻¹ * (J * T ((a : ℤ) - 1) - toLaurent (divX N)) := by
      have h2 : (T 1 : k[T;T⁻¹]) * (J * T ((a : ℤ) - 1) - toLaurent (divX N)) =
          LaurentPolynomial.C (N.coeff 0) := by
        have h3 := congrArg toLaurent (X_mul_divX_add N)
        rw [map_add, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C] at h3
        rw [mul_sub, hJ, show (T 1 : k[T;T⁻¹]) * (toLaurent N * T (-(a : ℤ)) * T ((a : ℤ) - 1)) =
          toLaurent N * (T 1 * T (-(a : ℤ)) * T ((a : ℤ) - 1)) by ring, ← T_add, ← T_add,
          show (1 + -(a : ℤ) + ((a : ℤ) - 1)) = 0 by ring, T_zero, mul_one]
        rw [← h3]; ring
      have hc : (LaurentPolynomial.C (N.coeff 0)⁻¹ * LaurentPolynomial.C (N.coeff 0) :
          k[T;T⁻¹]) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hN0, map_one]
      calc (T (-1) : k[T;T⁻¹]) = T (-1) * (LaurentPolynomial.C (N.coeff 0)⁻¹ *
            LaurentPolynomial.C (N.coeff 0)) := by rw [hc, mul_one]
        _ = LaurentPolynomial.C (N.coeff 0)⁻¹ * (T (-1) * T 1 *
              (J * T ((a : ℤ) - 1) - toLaurent (divX N))) := by rw [← h2]; ring
        _ = _ := by rw [← T_add]; simp
    rw [key]
    refine (hC _).mul ((hJint.mul ?_).sub (hpoly _))
    have : (T ((a : ℤ) - 1) : k[T;T⁻¹]) = T 1 ^ (a - 1) := by
      rw [T_pow, mul_one]; congr 1; omega
    rw [this]; exact hT.pow _
  intro x
  change IsIntegral k[X] x
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact hp.add hq
  | C_mul_T n c =>
    refine (hC c).mul ?_
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [show (T (m : ℤ) : k[T;T⁻¹]) = T 1 ^ m by rw [T_pow, mul_one]]; exact hT.pow _
    · rw [show (T (-(m : ℤ)) : k[T;T⁻¹]) = T (-1) ^ m by rw [T_pow]; ring_nf]
      exact hTinv.pow _

end Laurent

section Orbicurves

open scoped Classical

/-- **The line** `Spec k[x]` with stabilizers of order `m₁` at the zeros of `P₁`, of order `m₂` at
the other zeros of `P₂`, and trivial stabilizers elsewhere. -/
noncomputable def lineOrb (P₁ P₂ : k[X]) (m₁ m₂ : ℕ) (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) : AffOrbicurve k where
  A := k[X]
  not_isField := Polynomial.not_isField k
  mult v := if P₁ ∈ v then m₁ else if P₂ ∈ v then m₂ else 1
  mult_pos v _ := by split_ifs <;> omega
  finite_mult := by
    refine ((finite_setOf_isMaximal_mem h₁).union (finite_setOf_isMaximal_mem h₂)).subset ?_
    rintro v ⟨hv, hne⟩
    by_cases a : P₁ ∈ v
    · exact Or.inl ⟨hv, a⟩
    · by_cases b : P₂ ∈ v
      · exact Or.inr ⟨hv, b⟩
      · simp [a, b] at hne

/-- **The punctured line** `Spec k[t, t⁻¹]` with stabilizers of order `2` at the zeros of `G` and
trivial stabilizers elsewhere. -/
noncomputable def gmOrb (G : k[X]) (hG : G ≠ 0) : AffOrbicurve k where
  A := k[T;T⁻¹]
  not_isField := laurent_not_isField
  mult w := if toLaurent G ∈ w then 2 else 1
  mult_pos w _ := by split_ifs <;> omega
  finite_mult := by
    refine (finite_setOf_isMaximal_mem
      ((map_ne_zero_iff _ Polynomial.toLaurent_injective).2 hG)).subset ?_
    rintro w ⟨hw, hne⟩
    by_cases a : toLaurent G ∈ w
    · exact ⟨hw, a⟩
    · simp [a] at hne

/-- `k[x] → k[t, t⁻¹]`, `x ↦ J`, is injective when `k[t, t⁻¹]` is integral over it. -/
lemma aeval_injective_of_isIntegral {J : k[T;T⁻¹]}
    (hint : (aeval J : k[X] →ₐ[k] k[T;T⁻¹]).toRingHom.IsIntegral) :
    Function.Injective (aeval J : k[X] →ₐ[k] k[T;T⁻¹]) := by
  letI : Algebra k[X] k[T;T⁻¹] := (aeval J).toRingHom.toAlgebra
  obtain ⟨w, hw⟩ := Ideal.exists_maximal k[T;T⁻¹]
  have hw0 : w ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hw laurent_not_isField
  obtain ⟨x, hxw, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw0
  have hlt := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := k[X]) (bot_le : ⊥ ≤ w)
    ⟨hxw, fun h => hx0 ((Ideal.mem_bot).1 h)⟩ (hint x)
  have hker : (⊥ : Ideal k[T;T⁻¹]).comap (algebraMap k[X] k[T;T⁻¹]) = ⊥ := by
    by_contra hne
    haveI : ((⊥ : Ideal k[T;T⁻¹]).comap (algebraMap k[X] k[T;T⁻¹])).IsPrime :=
      Ideal.comap_isPrime _ _
    have hmax := Ideal.IsPrime.isMaximal inferInstance hne
    have := hmax.eq_of_le (Ideal.comap_ne_top _ hw.ne_top) hlt.le
    exact hlt.ne this
  rw [injective_iff_map_eq_zero]
  intro p hp
  have : p ∈ (⊥ : Ideal k[T;T⁻¹]).comap (algebraMap k[X] k[T;T⁻¹]) := by
    rw [Ideal.mem_comap, Ideal.mem_bot]; exact hp
  rw [hker] at this
  exact (Ideal.mem_bot).1 this

/-- The multiplicity condition for `x ↦ J = N(t) / tᵃ`, from the condition at the principal
primes `(p)` of `k[x]`. -/
lemma gmHom_etale {G P₁ P₂ : k[X]} {m₁ m₂ : ℕ} {N : k[X]} (hN : N.Monic) {a : ℕ} (ha0 : 0 < a)
    (ha : a < N.natDegree) (hN0 : N.coeff 0 ≠ 0)
    (H : ∀ w : Ideal k[T;T⁻¹], w.IsMaximal → ∀ p : k[X], Irreducible p →
      w.comap (aeval (toLaurent N * T (-(a : ℤ)))) = Ideal.span {p} →
      ordAt w (aeval (toLaurent N * T (-(a : ℤ))) p) * (if toLaurent G ∈ w then 2 else 1) =
        if P₁ ∈ Ideal.span {p} then m₁ else if P₂ ∈ Ideal.span {p} then m₂ else 1)
    (w : Ideal k[T;T⁻¹]) (hw : w.IsMaximal) :
    (letI := (aeval (toLaurent N * T (-(a : ℤ))) : k[X] →ₐ[k] k[T;T⁻¹]).toRingHom.toAlgebra;
      w.ramificationIdx k[X]) * (if toLaurent G ∈ w then 2 else 1) =
      if P₁ ∈ w.comap (aeval (toLaurent N * T (-(a : ℤ)))) then m₁
      else if P₂ ∈ w.comap (aeval (toLaurent N * T (-(a : ℤ)))) then m₂ else 1 := by
  set φ : k[X] →ₐ[k] k[T;T⁻¹] := aeval (toLaurent N * T (-(a : ℤ))) with hφ
  have hint := isIntegral_aeval_laurent hN ha0 ha hN0
  have hinj := aeval_injective_of_isIntegral hint
  letI : Algebra k[X] k[T;T⁻¹] := φ.toRingHom.toAlgebra
  have hw0 : w ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hw laurent_not_isField
  obtain ⟨x, hxw, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw0
  have hc0 : w.comap φ ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem (R := k[X]) hx0 hxw (show IsIntegral k[X] x from hint x)
  haveI : (w.comap φ).IsPrime := Ideal.comap_isPrime φ w
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal (w.comap φ)).principal
  have hp' : w.comap φ = Ideal.span {p} := hp
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [hp']; simp)
  have hpirr : Irreducible p := by
    have : (Ideal.span {p}).IsPrime := hp' ▸ inferInstance
    exact ((Ideal.span_singleton_prime hp0).1 this).irreducible
  have hram := ramificationIdx_eq_ordAt φ.toRingHom hinj w hp0 hp'
  rw [hram, hp']
  exact H w hw p hpirr hp'

/-- **A finite étale morphism `gmOrb G → lineOrb P₁ P₂ m₁ m₂`, `x ↦ J = N(t) / tᵃ`**, from the
multiplicity condition at the principal primes `(p)` of `k[x]`. -/
noncomputable def gmHom {G : k[X]} (hG : G ≠ 0) {P₁ P₂ : k[X]} {m₁ m₂ : ℕ} (h₁ : P₁ ≠ 0)
    (h₂ : P₂ ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {N : k[X]} (hN : N.Monic) {a : ℕ} (ha0 : 0 < a)
    (ha : a < N.natDegree) (hN0 : N.coeff 0 ≠ 0)
    (H : ∀ w : Ideal k[T;T⁻¹], w.IsMaximal → ∀ p : k[X], Irreducible p →
      w.comap (aeval (toLaurent N * T (-(a : ℤ)))) = Ideal.span {p} →
      ordAt w (aeval (toLaurent N * T (-(a : ℤ))) p) * (if toLaurent G ∈ w then 2 else 1) =
        if P₁ ∈ Ideal.span {p} then m₁ else if P₂ ∈ Ideal.span {p} then m₂ else 1) :
    Hom (gmOrb G hG) (lineOrb P₁ P₂ m₁ m₂ h₁ h₂ hm₁ hm₂) where
  f := aeval (toLaurent N * T (-(a : ℤ)))
  injective := aeval_injective_of_isIntegral (isIntegral_aeval_laurent hN ha0 ha hN0)
  isIntegral := isIntegral_aeval_laurent hN ha0 ha hN0
  etale w hw := gmHom_etale hN ha0 ha hN0 H w hw

@[simp] lemma gmHom_f {G : k[X]} (hG : G ≠ 0) {P₁ P₂ : k[X]} {m₁ m₂ : ℕ} (h₁ : P₁ ≠ 0)
    (h₂ : P₂ ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {N : k[X]} (hN : N.Monic) {a : ℕ} (ha0 : 0 < a)
    (ha : a < N.natDegree) (hN0 : N.coeff 0 ≠ 0) (H) :
    (gmHom hG h₁ h₂ hm₁ hm₂ hN ha0 ha hN0 H).f = aeval (toLaurent N * T (-(a : ℤ))) := rfl

end Orbicurves

end AffOrbicurve
