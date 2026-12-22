/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.CoreCriterion
public import Pi1.Orbicurve.EllipticSubfield
public import Pi1.Orbicurve.Pullback

/-!
# Arithmeticity of `E ∖ {0}` from arithmeticity of `(E ∖ {0}) / {±1}`

`AffOrbicurve.isArithmetic_punctured_of_hemi`: if the punctured hemi-elliptic orbicurve
`(E ∖ {0}) / {±1}` is `k`-arithmetic, so is `E ∖ {0}`. A `k`-core of `E ∖ {0}` would be a
`k`-core of `(E ∖ {0}) / {±1}`: every finite étale cover of `(E ∖ {0}) / {±1}` is dominated by a
finite étale cover of `E ∖ {0}` (a component of the fibre product,
`AffOrbicurve.isCoreOf_ofSubfield_iff`). The function field `k(E)` is embedded into
`Ω = \overline{k(x)}` over `x ↦ x`.
-/

@[expose] public section

universe u

open Polynomial

namespace AffOrbicurve

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] FractionRing.liftAlgebra

omit [CharZero k] in
/-- An embedding `k(E) → \overline{k(x)}` with `x ↦ x`. -/
lemma exists_embedding_ΩR (E : WeierstrassCurve k) [E.IsElliptic] :
    ∃ j : E.toAffine.FunctionField →ₐ[k] ΩR k, tE j = tR k := by
  haveI : Module.IsTorsionFree k[X] (ΩR k) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq k[X] (RatFunc k) (ΩR k)]
    exact (algebraMap (RatFunc k) (ΩR k)).injective.comp
      (IsFractionRing.injective k[X] (RatFunc k))
  haveI : Algebra.IsAlgebraic (FractionRing k[X]) E.toAffine.FunctionField :=
    Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsAlgebraic k[X] E.toAffine.FunctionField :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing k[X])).2 inferInstance
  let ι : E.toAffine.FunctionField →ₐ[k[X]] ΩR k := IsAlgClosed.lift
  refine ⟨ι.restrictScalars k, ?_⟩
  change ι (ellX E) = _
  have : ellX E = algebraMap k[X] E.toAffine.FunctionField X := rfl
  rw [this, ι.commutes, IsScalarTower.algebraMap_apply k[X] (RatFunc k) (ΩR k),
    RatFunc.algebraMap_X]
  rfl

set_option maxHeartbeats 1000000 in
/-- **If `(E ∖ {0}) / {±1}` is `k`-arithmetic, so is `E ∖ {0}`.** -/
theorem isArithmetic_punctured_of_hemi (E : WeierstrassCurve k) [E.IsElliptic]
    (h : IsArithmetic (hemi E)) : IsArithmetic (punctured E) := by
  rintro ⟨C, hC⟩
  apply h
  refine ⟨C, ?_⟩
  obtain ⟨j, hj⟩ := exists_embedding_ΩR E
  haveI : Normal (K₀ k (tE j)) (ΩR k) := by rw [hj]; infer_instance
  have ht := transcendental_tE j
  have hC' : IsCoreOf (ofSubfieldScheme (tE j) ht (fnFieldE j)) C :=
    hC.congr_left (isoPuncturedE j).symm
  have hC'' : IsCoreOf (hemiE j) C :=
    (isCoreOf_ofSubfield_iff (tE j) ht (bot_le_fnFieldE j)
      (fun w hw => by rw [mul_one]; exact multE_eq j w) C).1 hC'
  exact hC''.congr_left (isoHemiE j)

end AffOrbicurve
