/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.PuncturedLine
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# Finite étale morphisms between orbicurves on the line

`AffOrbicurve.lineHom'`: the finite étale morphism `lineOrb Q₁ Q₂ n₁ n₂ → lineOrb P₁ P₂ m₁ m₂`,
`x ↦ J(x)` for a non-constant polynomial `J`, from explicit factorizations of `P₁(J)`, `P₂(J)` and
`J'` (the analogue of `AffOrbicurve.gmHom'` for the line).
-/

@[expose] public section

universe u

open Polynomial
open scoped Classical

namespace AffOrbicurve

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The order of a separable polynomial is `1` at the primes of `k[x]` containing it. -/
lemma ordAt_of_separable {w : Ideal k[X]} [hw : w.IsPrime] (hw0 : w ≠ ⊥) {F : k[X]}
    (hF : F.Separable) : ordAt w F = if F ∈ w then 1 else 0 := by
  split_ifs with h
  · refine ordAt_eq_one hw0 h fun h2 => ?_
    have h3 := mem_of_aeval_mem_sq derivative' w hF (J := X) (by rwa [aeval_X_left_apply])
    rw [derivative'_apply, derivative_X] at h3
    exact hw.ne_top ((Ideal.eq_top_iff_one w).2 h3)
  · exact ordAt_eq_zero hw0 h

omit [CharZero k] in
/-- `k[x]` is integral over `k[J]` for a non-constant `J`. -/
lemma isIntegral_aeval_poly {J : k[X]} (hJ : 0 < J.natDegree) :
    (aeval J : k[X] →ₐ[k] k[X]).toRingHom.IsIntegral := by
  letI : Algebra k[X] k[X] := (aeval J).toRingHom.toAlgebra
  have halg : ∀ p : k[X], algebraMap k[X] k[X] p = aeval J p := fun _ => rfl
  have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ
  have hlc : J.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hJ0
  have hX : IsIntegral k[X] (X : k[X]) := by
    refine ⟨Polynomial.C (Polynomial.C J.leadingCoeff⁻¹) * (J.map Polynomial.C - Polynomial.C X),
      ?_, ?_⟩
    · have hm : (J.map (Polynomial.C : k →+* k[X])).degree = J.natDegree := by
        rw [degree_map_eq_of_injective Polynomial.C_injective, degree_eq_natDegree hJ0]
      have hlt : (Polynomial.C X : k[X][X]).degree < (J.map Polynomial.C).degree := by
        rw [hm]
        exact degree_C_le.trans_lt (by exact_mod_cast hJ)
      have hsub : (J.map Polynomial.C - Polynomial.C X).leadingCoeff =
          Polynomial.C J.leadingCoeff := by
        rw [leadingCoeff_sub_of_degree_lt hlt, leadingCoeff_map]
      have hdeg : (J.map Polynomial.C - Polynomial.C X).natDegree = J.natDegree := by
        rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_map]; exact hJ),
          natDegree_map]
      unfold Monic
      rw [leadingCoeff_mul, leadingCoeff_C, hsub, ← Polynomial.C_mul, inv_mul_cancel₀ hlc,
        Polynomial.C_1]
    · rw [eval₂_mul, eval₂_C, eval₂_sub, eval₂_map, eval₂_C, halg, halg, aeval_X]
      have h1 : (algebraMap k[X] k[X]).comp Polynomial.C = algebraMap k k[X] := by
        ext c; simp [halg]
      rw [h1, ← aeval_def, aeval_X_left_apply, sub_self, mul_zero]
  intro x
  change IsIntegral k[X] x
  induction x using Polynomial.induction_on with
  | C c =>
    have : (Polynomial.C c : k[X]) = algebraMap k[X] k[X] (Polynomial.C c) := by
      rw [halg, aeval_C]; rfl
    rw [this]; exact isIntegral_algebraMap
  | add p q hp hq => exact hp.add hq
  | monomial n c hp =>
    rw [pow_succ, ← mul_assoc]
    exact hp.mul hX

omit [CharZero k] in
/-- `x ↦ J` is injective for a non-constant `J`. -/
lemma aeval_poly_injective {J : k[X]} (hJ : 0 < J.natDegree) :
    Function.Injective (aeval J : k[X] →ₐ[k] k[X]) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  rw [← comp_eq_aeval] at hq
  have h := congrArg natDegree hq
  rw [natDegree_comp, natDegree_zero] at h
  have hq0 : q.natDegree = 0 := (mul_eq_zero.1 h).resolve_right hJ.ne'
  rw [eq_C_of_natDegree_eq_zero hq0] at hq ⊢
  rw [C_comp] at hq
  exact hq

/-- **A finite étale morphism `lineOrb Q₁ Q₂ n₁ n₂ → lineOrb P₁ P₂ m₁ m₂`, `x ↦ J`, from explicit
factorizations**: `P₁(J) = A₁ · c₁`, `P₂(J) = A₂ · c₂`, `J' = D · c₃` with nonzero constants
`cᵢ`, with `D`, `Q₁`, `Q₂` dividing `A₁ A₂`, and the multiplicity condition at the zeros of `A₁`
and `A₂`. -/
noncomputable def lineHom' {Q₁ Q₂ : k[X]} {n₁ n₂ : ℕ} (hq₁ : Q₁ ≠ 0) (hq₂ : Q₂ ≠ 0)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {P₁ P₂ : k[X]} {m₁ m₂ : ℕ} (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {J : k[X]} (hJ : 0 < J.natDegree)
    (hP₁ : P₁.Separable) (hP₂ : P₂.Separable)
    {A₁ A₂ D : k[X]} {c₁ c₂ c₃ : k} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (e₁ : aeval J P₁ = A₁ * Polynomial.C c₁) (e₂ : aeval J P₂ = A₂ * Polynomial.C c₂)
    (e₃ : derivative J = D * Polynomial.C c₃)
    (hD : D ∣ A₁ * A₂) (hQ₁ : Q₁ ∣ A₁ * A₂) (hQ₂ : Q₂ ∣ A₁ * A₂)
    (l₁ : ∀ w : Ideal k[X], w.IsPrime → w ≠ ⊥ → A₁ ∈ w →
      ordAt w A₁ * (if Q₁ ∈ w then n₁ else if Q₂ ∈ w then n₂ else 1) = m₁)
    (l₂ : ∀ w : Ideal k[X], w.IsPrime → w ≠ ⊥ → A₁ ∉ w → A₂ ∈ w →
      ordAt w A₂ * (if Q₁ ∈ w then n₁ else if Q₂ ∈ w then n₂ else 1) = m₂) :
    Hom (lineOrb Q₁ Q₂ n₁ n₂ hq₁ hq₂ hn₁ hn₂) (lineOrb P₁ P₂ m₁ m₂ h₁ h₂ hm₁ hm₂) where
  f := aeval J
  injective := aeval_poly_injective hJ
  isIntegral := isIntegral_aeval_poly hJ
  etale w hw := by
    change Ideal k[X] at w
    set φ : k[X] →ₐ[k] k[X] := aeval J with hφ
    have hint := isIntegral_aeval_poly hJ
    have hinj := aeval_poly_injective hJ
    letI : Algebra k[X] k[X] := φ.toRingHom.toAlgebra
    haveI := hw.isPrime
    have hw0 : w ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hw (Polynomial.not_isField k)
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
    change (letI := φ.toRingHom.toAlgebra; w.ramificationIdx k[X]) *
      (if Q₁ ∈ w then n₁ else if Q₂ ∈ w then n₂ else 1) =
      (if P₁ ∈ w.comap φ then m₁ else if P₂ ∈ w.comap φ then m₂ else 1)
    rw [hram]
    have hmem : ∀ P : k[X], P ∈ w.comap φ ↔ aeval J P ∈ w := fun P => Ideal.mem_comap
    have hu : ∀ {c : k}, c ≠ 0 → IsUnit (Polynomial.C c) := fun hc =>
      isUnit_C.2 (isUnit_iff_ne_zero.2 hc)
    have hA₁0 : A₁ ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e₁
      exact h₁ (hinj (e₁.trans (map_zero _).symm))
    have hA₂0 : A₂ ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e₂
      exact h₂ (hinj (e₂.trans (map_zero _).symm))
    have hm₁' : P₁ ∈ w.comap φ ↔ A₁ ∈ w := by
      rw [hmem, e₁, Ideal.mul_unit_mem_iff_mem w (hu hc₁)]
    have hm₂' : P₂ ∈ w.comap φ ↔ A₂ ∈ w := by
      rw [hmem, e₂, Ideal.mul_unit_mem_iff_mem w (hu hc₂)]
    have hprod : ∀ B : k[X], B ∣ A₁ * A₂ → B ∈ w → A₁ ∈ w ∨ A₂ ∈ w := by
      rintro B ⟨C', hC⟩ hB
      have : A₁ * A₂ ∈ w := by rw [hC]; exact w.mul_mem_right _ hB
      exact hw.isPrime.mem_or_mem this
    have hspan : ∀ P : k[X], P ∈ w.comap φ → P ∈ Ideal.span {p} := fun P h => hp' ▸ h
    by_cases c₁ : P₁ ∈ w.comap φ
    · rw [if_pos c₁]
      change ordAt w (aeval J p) * _ = _
      rw [ordAt_aeval_eq_of_mem hinj hw0 hp' (hspan _ c₁) hP₁, e₁,
        ordAt_mul w hA₁0 (hu hc₁).ne_zero, ordAt_unit hw0 (hu hc₁), add_zero]
      exact l₁ w hw.isPrime hw0 (hm₁'.1 c₁)
    · rw [if_neg c₁]
      by_cases c₂ : P₂ ∈ w.comap φ
      · rw [if_pos c₂]
        change ordAt w (aeval J p) * _ = _
        rw [ordAt_aeval_eq_of_mem hinj hw0 hp' (hspan _ c₂) hP₂, e₂,
          ordAt_mul w hA₂0 (hu hc₂).ne_zero, ordAt_unit hw0 (hu hc₂), add_zero]
        exact l₂ w hw.isPrime hw0 (fun h => c₁ (hm₁'.2 h)) (hm₂'.1 c₂)
      · rw [if_neg c₂]
        have hnot : ∀ B : k[X], B ∣ A₁ * A₂ → B ∉ w := fun B hB hBw =>
          (hprod B hB hBw).elim (fun h => c₁ (hm₁'.2 h)) (fun h => c₂ (hm₂'.2 h))
        have hθ : derivative' J ∉ w := by
          rw [derivative'_apply, e₃, Ideal.mul_unit_mem_iff_mem w (hu hc₃)]; exact hnot D hD
        rw [if_neg (hnot Q₁ hQ₁), if_neg (hnot Q₂ hQ₂), mul_one]
        exact ordAt_eq_one hw0 ((hmem p).1 (hp' ▸ Ideal.mem_span_singleton_self p))
          fun h => hθ (mem_of_aeval_mem_sq derivative' w
            (PerfectField.separable_of_irreducible hpirr) h)

end AffOrbicurve
