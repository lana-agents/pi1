/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.LaurentLine
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.RatFunc.Degree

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

section Orders

open scoped Classical

lemma isCoprime_of_forall_eval [CharZero k] {f g a b : k[X]}
    (h : ∀ x : k, eval x a * eval x f + eval x b * eval x g = 1) : IsCoprime f g :=
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  ⟨a, b, Polynomial.funext fun x => by simpa using h x⟩

lemma separable_of_forall_eval [CharZero k] {f a b : k[X]}
    (h : ∀ x : k, eval x a * eval x f + eval x b * eval x (derivative f) = 1) : f.Separable :=
  isCoprime_of_forall_eval h

lemma notMem_of_isCoprime {w : Ideal k[T;T⁻¹]} [hw : w.IsPrime] {f g : k[X]} (hfg : IsCoprime f g)
    (hf : toLaurent f ∈ w) : toLaurent g ∉ w := by
  intro hg
  obtain ⟨a, b, hab⟩ := hfg
  apply hw.ne_top
  rw [Ideal.eq_top_iff_one, ← map_one toLaurent, ← hab, map_add, map_mul, map_mul]
  exact w.add_mem (w.mul_mem_left _ hf) (w.mul_mem_left _ hg)

lemma toLaurent_ne_zero {f : k[X]} (hf : f ≠ 0) : toLaurent f ≠ 0 :=
  (map_ne_zero_iff _ Polynomial.toLaurent_injective).2 hf

lemma ordAt_mul_T {w : Ideal k[T;T⁻¹]} [w.IsPrime] (hw0 : w ≠ ⊥) {x : k[T;T⁻¹]} (hx : x ≠ 0)
    (n : ℤ) : ordAt w (x * T n) = ordAt w x := by
  rw [ordAt_mul w hx (isUnit_T n).ne_zero, ordAt_unit hw0 (isUnit_T n), add_zero]

/-- The order of a separable polynomial is `1` at the primes containing it. -/
lemma ordAt_toLaurent_of_separable {w : Ideal k[T;T⁻¹]} [hw : w.IsPrime] (hw0 : w ≠ ⊥)
    {F : k[X]} (hF : F.Separable) : ordAt w (toLaurent F) = if toLaurent F ∈ w then 1 else 0 := by
  split_ifs with h
  · refine ordAt_eq_one hw0 h fun h2 => ?_
    have h3 := mem_of_aeval_mem_sq eulerDer w hF (J := T 1) (by rwa [aeval_T_one])
    rw [eulerDer_T, Int.cast_one, map_one, one_mul] at h3
    exact hw.ne_top (Ideal.eq_top_of_isUnit_mem w h3 (isUnit_T 1))
  · exact ordAt_eq_zero hw0 h

/-- If `φ⁻¹(w) = (p)` and `p` divides a separable `P`, then `ord_w (φ p) = ord_w (φ P)`. -/
lemma ordAt_aeval_eq_of_mem {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra k R] {J : R}
    (hinj : Function.Injective (aeval J : k[X] →ₐ[k] R)) {w : Ideal R}
    [hw : w.IsPrime] (hw0 : w ≠ ⊥) {p : k[X]} (hp : w.comap (aeval J) = Ideal.span {p})
    {P : k[X]} (hP : P ∈ Ideal.span {p}) (hPs : P.Separable) :
    ordAt w (aeval J p) = ordAt w (aeval J P) := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hP
  have hP0 : p * r ≠ 0 := hPs.ne_zero
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hP0
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hP0
  have hr : aeval J r ∉ w := by
    intro hr
    have hrp : r ∈ Ideal.span {p} := by rw [← hp, Ideal.mem_comap]; exact hr
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 hrp
    have hu : IsUnit p := hPs.squarefree p ⟨s, by ring⟩
    have : w.comap (aeval J : k[X] →ₐ[k] R) = ⊤ := by
      rw [hp, Ideal.span_singleton_eq_top]; exact hu
    exact (Ideal.comap_ne_top _ hw.ne_top) this
  rw [map_mul, ordAt_mul w ((map_ne_zero_iff _ hinj).2 hp0) ((map_ne_zero_iff _ hinj).2 hr0),
    ordAt_eq_zero hw0 hr, add_zero]

/-- If `p` is separable, `p(J) ∈ w` and `t dJ/dt ∉ w`, then `ord_w (p(J)) = 1`. -/
lemma ordAt_aeval_eq_one {J : k[T;T⁻¹]} {w : Ideal k[T;T⁻¹]} [w.IsPrime] (hw0 : w ≠ ⊥)
    {p : k[X]} (hp : p.Separable) (h1 : aeval J p ∈ w) (h2 : eulerDer J ∉ w) :
    ordAt w (aeval J p) = 1 :=
  ordAt_eq_one hw0 h1 fun h => h2 (mem_of_aeval_mem_sq eulerDer w hp h)

lemma eulerDer_toLaurent_mul_T (N : k[X]) (a : ℤ) :
    eulerDer (toLaurent N * T a) =
      toLaurent (X * derivative N + Polynomial.C (a : k) * N) * T a := by
  rw [Derivation.leibniz, eulerDer_T, eulerDer_toLaurent, smul_eq_mul, smul_eq_mul, map_add,
    map_mul, map_mul, Polynomial.toLaurent_C]
  ring

lemma ordAt_mul_unit {w : Ideal k[T;T⁻¹]} [w.IsPrime] (hw0 : w ≠ ⊥) {x u : k[T;T⁻¹]}
    (hx : x ≠ 0) (hu : IsUnit u) : ordAt w (x * u) = ordAt w x := by
  rw [ordAt_mul w hx hu.ne_zero, ordAt_unit hw0 hu, add_zero]

lemma ordAt_toLaurent_mul {w : Ideal k[T;T⁻¹]} {A B : k[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    ordAt w (toLaurent (A * B)) = ordAt w (toLaurent A) + ordAt w (toLaurent B) := by
  rw [map_mul, ordAt_mul w (toLaurent_ne_zero hA) (toLaurent_ne_zero hB)]

lemma ordAt_toLaurent_pow {w : Ideal k[T;T⁻¹]} {A : k[X]} (hA : A ≠ 0) (n : ℕ) :
    ordAt w (toLaurent (A ^ n)) = n * ordAt w (toLaurent A) := by
  rw [map_pow, ordAt_pow w (toLaurent_ne_zero hA)]

lemma isUnit_C_mul_T {c : k} (hc : c ≠ 0) (n : ℤ) : IsUnit (LaurentPolynomial.C c * T n) :=
  ((isUnit_iff_ne_zero.2 hc).map LaurentPolynomial.C).mul (isUnit_T n)

/-- **A finite étale morphism `gmOrb G → lineOrb P₁ P₂ m₁ m₂`, `x ↦ J = N(t) / tᵃ`, from
explicit factorizations**: `P₁(J) = A₁ · unit`, `P₂(J) = A₂ · unit`, `t dJ/dt = D · unit`, with
`D` and `G` dividing `A₁ A₂` (so `J` is unramified, and `gmOrb G` has trivial stabilizers, away
from `A₁ A₂ = 0`), and the multiplicity condition at the zeros of `A₁` and `A₂`. -/
noncomputable def gmHom' [CharZero k] {G : k[X]} (hG : G ≠ 0) {P₁ P₂ : k[X]} {m₁ m₂ : ℕ}
    (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {N : k[X]} (hN : N.Monic) {a : ℕ}
    (ha0 : 0 < a)
    (ha : a < N.natDegree) (hN0 : N.coeff 0 ≠ 0) (hP₁ : P₁.Separable) (hP₂ : P₂.Separable)
    {A₁ A₂ D : k[X]} {u₁ u₂ u₃ : k[T;T⁻¹]} (hu₁ : IsUnit u₁) (hu₂ : IsUnit u₂) (hu₃ : IsUnit u₃)
    (e₁ : aeval (toLaurent N * T (-(a : ℤ))) P₁ = toLaurent A₁ * u₁)
    (e₂ : aeval (toLaurent N * T (-(a : ℤ))) P₂ = toLaurent A₂ * u₂)
    (e₃ : eulerDer (toLaurent N * T (-(a : ℤ))) = toLaurent D * u₃)
    (hD : D ∣ A₁ * A₂) (hGA : G ∣ A₁ * A₂)
    (l₁ : ∀ w : Ideal k[T;T⁻¹], w.IsPrime → w ≠ ⊥ → toLaurent A₁ ∈ w →
      ordAt w (toLaurent A₁) * (if toLaurent G ∈ w then 2 else 1) = m₁)
    (l₂ : ∀ w : Ideal k[T;T⁻¹], w.IsPrime → w ≠ ⊥ → toLaurent A₁ ∉ w → toLaurent A₂ ∈ w →
      ordAt w (toLaurent A₂) * (if toLaurent G ∈ w then 2 else 1) = m₂) :
    Hom (gmOrb G hG) (lineOrb P₁ P₂ m₁ m₂ h₁ h₂ hm₁ hm₂) :=
  gmHom hG h₁ h₂ hm₁ hm₂ hN ha0 ha hN0 fun w hw p hp hc => by
    haveI := hw.isPrime
    set J := toLaurent N * T (-(a : ℤ)) with hJ
    have hw0 : w ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hw laurent_not_isField
    have hinj : Function.Injective (aeval J : k[X] →ₐ[k] k[T;T⁻¹]) :=
      aeval_injective_of_isIntegral (isIntegral_aeval_laurent hN ha0 ha hN0)
    have hmem : ∀ P : k[X], P ∈ Ideal.span {p} ↔ aeval J P ∈ w := fun P => by
      rw [← hc, Ideal.mem_comap]
    have hA₁0 : A₁ ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at e₁
      exact h₁ (hinj (e₁.trans (map_zero _).symm))
    have hA₂0 : A₂ ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at e₂
      exact h₂ (hinj (e₂.trans (map_zero _).symm))
    have hm₁' : P₁ ∈ Ideal.span {p} ↔ toLaurent A₁ ∈ w := by
      rw [hmem, e₁, Ideal.mul_unit_mem_iff_mem w hu₁]
    have hm₂' : P₂ ∈ Ideal.span {p} ↔ toLaurent A₂ ∈ w := by
      rw [hmem, e₂, Ideal.mul_unit_mem_iff_mem w hu₂]
    have hprod : ∀ B : k[X], B ∣ A₁ * A₂ → toLaurent B ∈ w →
        toLaurent A₁ ∈ w ∨ toLaurent A₂ ∈ w := by
      rintro B ⟨C, hC⟩ hB
      have : toLaurent (A₁ * A₂) ∈ w := by rw [hC, map_mul]; exact w.mul_mem_right _ hB
      rw [map_mul] at this
      exact hw.isPrime.mem_or_mem this
    by_cases c₁ : P₁ ∈ Ideal.span {p}
    · rw [if_pos c₁, ordAt_aeval_eq_of_mem hinj hw0 hc c₁ hP₁, e₁, ordAt_mul_unit hw0
        (toLaurent_ne_zero hA₁0) hu₁]
      exact l₁ w hw.isPrime hw0 (hm₁'.1 c₁)
    · rw [if_neg c₁]
      by_cases c₂ : P₂ ∈ Ideal.span {p}
      · rw [if_pos c₂, ordAt_aeval_eq_of_mem hinj hw0 hc c₂ hP₂, e₂, ordAt_mul_unit hw0
          (toLaurent_ne_zero hA₂0) hu₂]
        exact l₂ w hw.isPrime hw0 (fun h => c₁ (hm₁'.2 h)) (hm₂'.1 c₂)
      · rw [if_neg c₂]
        have hnot : ∀ B : k[X], B ∣ A₁ * A₂ → toLaurent B ∉ w := fun B hB hBw =>
          (hprod B hB hBw).elim (fun h => c₁ (hm₁'.2 h)) (fun h => c₂ (hm₂'.2 h))
        have hθ : eulerDer J ∉ w := by
          rw [e₃, Ideal.mul_unit_mem_iff_mem w hu₃]; exact hnot D hD
        rw [if_neg (hnot G hGA), ordAt_aeval_eq_one hw0 (PerfectField.separable_of_irreducible hp)
          ((hmem p).1 (Ideal.mem_span_singleton_self p)) hθ]


end Orders

section Separation

/-- `k[t, t⁻¹] → k(t)`. -/
noncomputable def toRatFunc : k[T;T⁻¹] →+* RatFunc k :=
  LaurentPolynomial.eval₂ (algebraMap k (RatFunc k)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

lemma toRatFunc_toLaurent (p : k[X]) :
    toRatFunc (toLaurent p) = algebraMap k[X] (RatFunc k) p := by
  rw [toRatFunc, LaurentPolynomial.eval₂_toLaurent, Units.val_mk0, ← RatFunc.algebraMap_X]
  exact eval₂_algebraMap_X p (IsScalarTower.toAlgHom k k[X] (RatFunc k))

lemma toRatFunc_T (n : ℤ) : toRatFunc (T n : k[T;T⁻¹]) = RatFunc.X ^ n := by
  rw [toRatFunc, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

lemma toRatFunc_aeval (J : k[T;T⁻¹]) (q : k[X]) :
    toRatFunc (aeval J q) = aeval (toRatFunc J) q := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  ext c
  change toRatFunc (LaurentPolynomial.C c) = _
  simp [toRatFunc]

lemma intDegree_pow' {x : RatFunc k} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = n * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih]; push_cast; ring

lemma intDegree_add_of_lt {y z : RatFunc k} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : y.intDegree < z.intDegree) : y + z ≠ 0 ∧ (y + z).intDegree = z.intDegree := by
  have hyz : y + z ≠ 0 := by
    intro h0
    have : y = -z := eq_neg_of_add_eq_zero_left h0
    rw [this, RatFunc.intDegree_neg] at h
    exact lt_irrefl _ h
  refine ⟨hyz, le_antisymm ?_ ?_⟩
  · exact (RatFunc.intDegree_add_le hz hyz).trans (max_le h.le le_rfl)
  · have h2 := RatFunc.intDegree_add_le (x := y + z) (y := -y) (neg_ne_zero.2 hy)
      (by rw [add_neg_cancel_comm]; exact hz)
    rw [add_neg_cancel_comm, RatFunc.intDegree_neg] at h2
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

/-- If `x` has positive degree, `deg q(x) = deg q · deg x`. -/
lemma intDegree_aeval {x : RatFunc k} (hx0 : x ≠ 0) (hx : 0 < x.intDegree) :
    ∀ q : k[X], q ≠ 0 → aeval x q ≠ 0 ∧ (aeval x q).intDegree = q.natDegree * x.intDegree := by
  intro q
  induction h : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ d ih =>
    intro hq
    subst h
    have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
    have hmon : aeval x (Polynomial.C q.leadingCoeff * X ^ q.natDegree) ≠ 0 ∧
        (aeval x (Polynomial.C q.leadingCoeff * X ^ q.natDegree)).intDegree =
          q.natDegree * x.intDegree := by
      rw [map_mul, map_pow, aeval_C, aeval_X]
      have hc : algebraMap k (RatFunc k) q.leadingCoeff ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap k (RatFunc k)).injective).2 hlc
      refine ⟨mul_ne_zero hc (pow_ne_zero _ hx0), ?_⟩
      rw [RatFunc.intDegree_mul hc (pow_ne_zero _ hx0), intDegree_pow' hx0,
        show algebraMap k (RatFunc k) q.leadingCoeff = RatFunc.C q.leadingCoeff from rfl,
        RatFunc.intDegree_C, zero_add]
    conv => enter [1, 1, 2]; rw [← eraseLead_add_C_mul_X_pow q]
    conv => enter [2, 1, 1, 2]; rw [← eraseLead_add_C_mul_X_pow q]
    rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero q with hlt | h0
    · by_cases he : q.eraseLead = 0
      · rw [he, zero_add]; exact hmon
      · obtain ⟨h1, h2⟩ := ih _ hlt q.eraseLead rfl he
        rw [map_add]
        have hlt' : (aeval x q.eraseLead).intDegree <
            (aeval x (Polynomial.C q.leadingCoeff * X ^ q.natDegree)).intDegree := by
          rw [h2, hmon.2]
          exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hx
        rw [← hmon.2]
        exact intDegree_add_of_lt h1 hmon.1 hlt'
    · rw [h0, zero_add]; exact hmon

lemma intDegree_toRatFunc {N : k[X]} (hN : N ≠ 0) (a : ℕ) :
    toRatFunc (toLaurent N * T (-(a : ℤ))) ≠ 0 ∧
      (toRatFunc (toLaurent N * T (-(a : ℤ)))).intDegree = N.natDegree - a := by
  rw [map_mul, toRatFunc_toLaurent, toRatFunc_T, zpow_neg, zpow_natCast]
  have h1 : algebraMap k[X] (RatFunc k) N ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 hN
  have h2 : (RatFunc.X ^ a : RatFunc k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)
  refine ⟨mul_ne_zero h1 h2, ?_⟩
  rw [RatFunc.intDegree_mul h1 h2, RatFunc.intDegree_inv, RatFunc.intDegree_polynomial,
    ← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  ring

/-- **Separation of a Hecke pair**: if `J₁ = N₁ / t^{a₁}` and `J₂ = N₂ / t^{a₂}` have different
positive degrees `deg N₁ − a₁ ≠ deg N₂ − a₂`, then `q(J₁) = q(J₂)` only for constant `q`. -/
theorem mem_range_of_aeval_eq {N₁ N₂ : k[X]} {a₁ a₂ : ℕ} (h₁ : a₁ < N₁.natDegree)
    (h₂ : a₂ < N₂.natDegree) (hne : N₁.natDegree - a₁ ≠ N₂.natDegree - a₂) {q : k[X]}
    (h : aeval (toLaurent N₁ * T (-(a₁ : ℤ))) q = aeval (toLaurent N₂ * T (-(a₂ : ℤ))) q) :
    q ∈ Set.range (algebraMap k k[X]) := by
  by_cases hq : q = 0
  · exact ⟨0, by rw [hq, map_zero]⟩
  have hN₁ : N₁ ≠ 0 := by rintro rfl; simp at h₁
  have hN₂ : N₂ ≠ 0 := by rintro rfl; simp at h₂
  obtain ⟨x₁0, hx₁⟩ := intDegree_toRatFunc hN₁ a₁
  obtain ⟨x₂0, hx₂⟩ := intDegree_toRatFunc hN₂ a₂
  have p₁ : 0 < (toRatFunc (toLaurent N₁ * T (-(a₁ : ℤ)))).intDegree := by rw [hx₁]; omega
  have p₂ : 0 < (toRatFunc (toLaurent N₂ * T (-(a₂ : ℤ)))).intDegree := by rw [hx₂]; omega
  have e := congrArg (fun f => (toRatFunc f).intDegree) h
  simp only [toRatFunc_aeval] at e
  rw [(intDegree_aeval x₁0 p₁ q hq).2, (intDegree_aeval x₂0 p₂ q hq).2, hx₁, hx₂] at e
  have hd : q.natDegree = 0 := by
    by_contra hd
    have : (N₁.natDegree : ℤ) - a₁ = N₂.natDegree - a₂ :=
      mul_left_cancel₀ (by exact_mod_cast hd) e
    omega
  exact ⟨q.coeff 0, by rw [Polynomial.algebraMap_eq]; exact (eq_C_of_natDegree_eq_zero hd).symm⟩

end Separation

end AffOrbicurve
