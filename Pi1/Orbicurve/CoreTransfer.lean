/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.CoreCriterion
public import Pi1.Orbicurve.Pullback

/-!
# Cores and arithmeticity are invariant under finite étale morphisms

For a finite étale morphism `A → B` of affine orbicurves over a field of characteristic `0`,
every finite étale cover of `B` is dominated by a finite étale cover of `A`
(`AffOrbicurve.exists_pullback`: a component of the fibre product, constructed inside
`Ω = \overline{k(t)}` after a Noether normalization of `B`). Hence `A` and `B` have the same
`k`-cores (`AffOrbicurve.isCoreOf_iff_of_hom`, [CanLift], Remark 2.1.1), and `A` is `k`-arithmetic
if and only if `B` is (`AffOrbicurve.isArithmetic_iff_of_hom`).
-/

@[expose] public section

universe u

namespace AffOrbicurve

variable {k : Type u} [Field k] [CharZero k]

set_option maxHeartbeats 1000000 in
/-- **Pullbacks along finite étale morphisms**: if `A → B` is finite étale, every finite étale
`Z → B` is dominated by a finite étale cover of `A`. -/
theorem exists_pullback {A B : AffOrbicurve k} (φ : Hom A B) (Z : AffOrbicurve k)
    (χ : Hom Z B) : ∃ Z' : AffOrbicurve k, Nonempty (Hom Z' Z) ∧ Nonempty (Hom Z' A) := by
  have ht := transcendental_tR k
  haveI : CharZero (K₀ k (tR k)) :=
    charZero_of_injective_algebraMap (algebraMap k (K₀ k (tR k))).injective
  obtain ⟨g, hg, hgi⟩ := exists_integral_param B
  let e := coordRingBotEquiv (Ω := ΩR k) ht
  let g' : coordRing k (tR k) (⊥ : IntermediateField (K₀ k (tR k)) (ΩR k)) →ₐ[k] B.A :=
    g.comp e.symm.toAlgHom
  have hg' : Function.Injective g' := hg.comp e.symm.injective
  have hgi' : g'.toRingHom.IsIntegral := by
    have : g'.toRingHom = g.toRingHom.comp e.symm.toRingEquiv.toRingHom := rfl
    rw [this]
    exact RingHom.IsIntegral.trans _ _
      (RingHom.IsIntegral.of_finite (RingHom.Finite.of_surjective _ e.symm.surjective)) hgi
  obtain ⟨LB, _, -, ψB, -⟩ := exists_algEquiv_coordRing (tR k) B.A g' hg' hgi'
  haveI : Algebra.IsSeparable (K₀ k (tR k)) LB := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let eB := isoOfEquiv ht LB B ψB
  let φ' : Hom A (ofEquiv ht LB B ψB) := φ.comp eB.inv
  obtain ⟨LA, _, hBA, ψA, hψA⟩ :=
    exists_algEquiv_coordRing (tR k) A.A φ'.f φ'.injective φ'.isIntegral
  haveI : Algebra.IsSeparable (K₀ k (tR k)) LA := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let eA := isoOfEquiv ht LA A ψA
  have hf : (eA.hom.comp φ').f = ringMap (tR k) hBA := AlgHom.ext hψA
  have hA : ∀ w : Ideal (coordRing k (tR k) LA), w.IsMaximal →
      (letI := algRing (tR k) hBA; w.ramificationIdx (coordRing k (tR k) LB)) *
        (ofEquiv ht LA A ψA).mult w =
        (ofEquiv ht LB B ψB).mult (w.comap (ringMap (tR k) hBA)) := by
    intro w hw
    have h := (eA.hom.comp φ').etale w hw
    rw [hf] at h
    exact h
  obtain ⟨Z', ⟨p⟩, ⟨q⟩⟩ := pullback_ofSubfield (tR k) ht hBA hA Z (χ.comp eB.inv)
  exact ⟨Z', ⟨p⟩, ⟨q.comp eA.hom⟩⟩

/-- **Finite étale morphisms preserve cores** ([CanLift], Remark 2.1.1): if `A → B` is finite
étale, `A` and `B` have the same `k`-cores. -/
theorem isCoreOf_iff_of_hom {A B : AffOrbicurve k} (φ : Hom A B) (C : AffOrbicurve k) :
    IsCoreOf A C ↔ IsCoreOf B C :=
  ⟨IsCoreOf.of_hom_of_pullback φ (fun Z χ => exists_pullback φ Z χ), IsCoreOf.of_hom φ⟩

/-- If `A → B` is finite étale, `A` is `k`-arithmetic if and only if `B` is. -/
theorem isArithmetic_iff_of_hom {A B : AffOrbicurve k} (φ : Hom A B) :
    IsArithmetic A ↔ IsArithmetic B :=
  not_congr ⟨fun ⟨C, hC⟩ => ⟨C, (isCoreOf_iff_of_hom φ C).1 hC⟩,
    fun ⟨C, hC⟩ => ⟨C, (isCoreOf_iff_of_hom φ C).2 hC⟩⟩

/-- `k`-arithmeticity is invariant under isomorphisms. -/
theorem isArithmetic_iff_of_iso {A B : AffOrbicurve k} (e : Iso A B) :
    IsArithmetic A ↔ IsArithmetic B :=
  isArithmetic_iff_of_hom e.hom

end AffOrbicurve
