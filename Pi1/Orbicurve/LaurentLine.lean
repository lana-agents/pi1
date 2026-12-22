/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.Hecke
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Orders at primes, the punctured line, and explicit finite étale morphisms

Tools to check the multiplicity condition `e(w | v) · m_Y(w) = m_C(v)` of `AffOrbicurve.Hom`
for explicit morphisms between the line `A¹ = Spec k[x]` and the punctured line
`𝔾_m = Spec k[t, t⁻¹]`.

* `AffOrbicurve.ordAt w x`: the exponent of a prime `w` in `(x)`, in a Dedekind domain;
  `AffOrbicurve.mem_pow_iff_le_ordAt`, `AffOrbicurve.ordAt_mul`;
* `AffOrbicurve.ramificationIdx_eq_ordAt`: if `φ⁻¹(w) = (p)`, then `e(w | (p)) = ord_w (φ p)`;
* `AffOrbicurve.finite_setOf_isMaximal_mem`: a non-zero element lies in finitely many maximal
  ideals;
* `LaurentPolynomial.eulerDer`: the Euler derivation `t d/dt` of `k[t, t⁻¹]`;
* `AffOrbicurve.mem_of_aeval_mem_sq`: if `p` is separable and `p(J) ∈ w²` for a prime `w`, then
  `D J ∈ w` for every derivation `D` (the ramification of `J` is located at the zeros of `D J`).
-/

@[expose] public section

universe u

open Polynomial LaurentPolynomial UniqueFactorizationMonoid

namespace AffOrbicurve

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

open scoped Classical in
/-- The exponent of the ideal `w` in the factorization of `(x)`. -/
noncomputable def ordAt (w : Ideal R) (x : R) : ℕ :=
  (normalizedFactors (Ideal.span {x})).count w

lemma mem_pow_iff_le_ordAt {w : Ideal R} [hw : w.IsPrime] (hw0 : w ≠ ⊥) {x : R} (hx : x ≠ 0)
    (n : ℕ) : x ∈ w ^ n ↔ n ≤ ordAt w x := by
  classical
  have hwirr := (Ideal.prime_of_isPrime hw0 hw).irreducible
  have hx0 : Ideal.span {x} ≠ ⊥ := by simpa using hx
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ hw0) hx0,
    normalizedFactors_pow, normalizedFactors_irreducible hwirr, normalize_eq,
    Multiset.nsmul_singleton, ← Multiset.le_count_iff_replicate_le, ordAt]

lemma ordAt_mul (w : Ideal R) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordAt w (x * y) = ordAt w x + ordAt w y := by
  classical
  have hx0 : Ideal.span {x} ≠ 0 := by simpa using hx
  have hy0 : Ideal.span {y} ≠ 0 := by simpa using hy
  simp only [ordAt]
  rw [← Ideal.span_singleton_mul_span_singleton, normalizedFactors_mul hx0 hy0,
    Multiset.count_add]

lemma ordAt_pow (w : Ideal R) {x : R} (hx : x ≠ 0) (n : ℕ) :
    ordAt w (x ^ n) = n * ordAt w x := by
  induction n with
  | zero =>
    classical
    simp [ordAt, Ideal.span_singleton_one, ← Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ, ordAt_mul w (pow_ne_zero _ hx) hx, ih]
    ring

lemma ordAt_eq_zero_iff {w : Ideal R} [w.IsPrime] (hw0 : w ≠ ⊥) {x : R} (hx : x ≠ 0) :
    ordAt w x = 0 ↔ x ∉ w := by
  rw [← pow_one w, mem_pow_iff_le_ordAt hw0 hx, pow_one]
  omega

lemma ordAt_eq_zero {w : Ideal R} [w.IsPrime] (hw0 : w ≠ ⊥) {x : R} (hx : x ∉ w) :
    ordAt w x = 0 :=
  (ordAt_eq_zero_iff hw0 (fun h => hx (by rw [h]; exact zero_mem w))).2 hx

lemma ordAt_eq_one {w : Ideal R} [w.IsPrime] (hw0 : w ≠ ⊥) {x : R} (h1 : x ∈ w)
    (h2 : x ∉ w ^ 2) : ordAt w x = 1 := by
  have hx : x ≠ 0 := fun h => h2 (h ▸ zero_mem _)
  have a := (mem_pow_iff_le_ordAt hw0 hx 1).1 (by rwa [pow_one])
  have b := (mem_pow_iff_le_ordAt hw0 hx 2).not.1 h2
  omega

lemma ordAt_unit {w : Ideal R} [w.IsPrime] (hw0 : w ≠ ⊥) {x : R} (hx : IsUnit x) :
    ordAt w x = 0 :=
  ordAt_eq_zero hw0 fun h => (Ideal.IsPrime.ne_top inferInstance)
    (Ideal.eq_top_of_isUnit_mem w h hx)

/-- **Ramification index at a principal prime**: if `φ⁻¹(w) = (p)` with `p ≠ 0`, then
`e(w | (p)) = ord_w (φ p)`. -/
lemma ramificationIdx_eq_ordAt {A : Type*} [CommRing A] (φ : A →+* R)
    (hφ : Function.Injective φ) (w : Ideal R) {p : A} (hp : p ≠ 0)
    (hv : w.comap φ = Ideal.span {p}) :
    (letI := φ.toAlgebra; w.ramificationIdx A) = ordAt w (φ p) := by
  classical
  letI := φ.toAlgebra
  haveI : w.LiesOver (w.comap φ) := ⟨rfl⟩
  have hmap : (w.comap φ).map (algebraMap A R) = Ideal.span {φ p} := by
    rw [hv, Ideal.map_span, Set.image_singleton]
    rfl
  have h0 : (w.comap φ).map (algebraMap A R) ≠ ⊥ := by
    rw [hmap]
    simpa using (map_ne_zero_iff φ hφ).2 hp
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (w.comap φ) w h0, hmap,
    ordAt]

/-- A non-zero element of a Dedekind domain lies in only finitely many maximal ideals. -/
lemma finite_setOf_isMaximal_mem {x : R} (hx : x ≠ 0) :
    {v : Ideal R | v.IsMaximal ∧ x ∈ v}.Finite := by
  classical
  have hx0 : Ideal.span {x} ≠ 0 := by simpa using hx
  refine (normalizedFactors (Ideal.span {x})).toFinset.finite_toSet.subset ?_
  rintro v ⟨hv, hxv⟩
  have hv0 : v ≠ ⊥ := fun h => hx (by rw [h] at hxv; exact (Ideal.mem_bot).1 hxv)
  have hdvd : v ∣ Ideal.span {x} := Ideal.dvd_iff_le.2 (Ideal.span_singleton_le_iff_mem v |>.2 hxv)
  obtain ⟨q, hq, hassoc⟩ := exists_mem_normalizedFactors_of_dvd hx0
    (Ideal.prime_of_isPrime hv0 hv.isPrime).irreducible hdvd
  rw [associated_iff_eq] at hassoc
  simpa [hassoc] using hq

end Dedekind

section Derivation

variable {k : Type u} [Field k] {R : Type*} [CommRing R] [Algebra k R]

/-- A derivation maps `w²` into `w`. -/
lemma derivation_mem_of_mem_sq (D : Derivation k R R) (w : Ideal R) {x : R} (hx : x ∈ w ^ 2) :
    D x ∈ w := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact w.add_mem (w.mul_mem_right _ ha) (w.mul_mem_right _ hb)
  · rw [map_add]
    exact w.add_mem ha hb

/-- **Ramification is located at the zeros of the derivative**: if `p` is separable, `w` is a
prime and `p(J) ∈ w²`, then `D J ∈ w` for every derivation `D`. -/
lemma mem_of_aeval_mem_sq (D : Derivation k R R) (w : Ideal R) [hw : w.IsPrime] {p : k[X]}
    (hp : p.Separable) {J : R} (hJ : aeval J p ∈ w ^ 2) : D J ∈ w := by
  have h1 := derivation_mem_of_mem_sq D w hJ
  rw [Derivation.map_aeval, smul_eq_mul] at h1
  refine (hw.mem_or_mem h1).resolve_left fun h2 => hw.ne_top ?_
  obtain ⟨a, b, hab⟩ := hp
  have h3 := congrArg (aeval J) hab
  rw [map_add, map_mul, map_mul, map_one] at h3
  have hp1 : aeval J p ∈ w := by
    have := Ideal.pow_le_self (two_ne_zero) hJ
    exact this
  rw [Ideal.eq_top_iff_one, ← h3]
  exact w.add_mem (w.mul_mem_left _ hp1) (w.mul_mem_left _ h2)

end Derivation

end AffOrbicurve
