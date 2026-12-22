/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
module

public import Pi1.Orbicurve.Morphisms

/-!
# A Hecke criterion for arithmeticity

If `X` has a `k`-core `C`, then every object of `\overline{Loc}_k(X)` has exactly one morphism to
`C`. So two finite étale morphisms `φ, ψ : Z → Y` between objects of `\overline{Loc}_k(X)` become
equal after composing with `Y → C`. If `φ` and `ψ` agree on no non-constant function of `Y` (a
*Hecke pair*, such as `τ ↦ j(τ)` and `τ ↦ j(Nτ)` on `Y₀(N) → Y(1)`), this is impossible: the
image of `C.A` in `Y.A` contains non-constant functions.

* `AffOrbicurve.exists_ne_zero_not_isUnit`: the coordinate ring of an affine orbicurve has a
  non-zero non-unit;
* `AffOrbicurve.Hom.f_notMem_range`: a finite étale morphism `Y → C` maps non-zero non-units of
  `C.A` to non-constant functions on `Y`;
* `AffOrbicurve.isArithmetic_of_hecke`: **the Hecke criterion**.
-/

@[expose] public section

universe u

namespace AffOrbicurve

variable {k : Type u} [Field k]

/-- The coordinate ring of an affine orbicurve has a non-zero non-unit. -/
lemma exists_ne_zero_not_isUnit (C : AffOrbicurve k) : ∃ c : C.A, c ≠ 0 ∧ ¬ IsUnit c := by
  by_contra h
  push Not at h
  exact C.not_isField ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha =>
    ⟨((h a ha).unit⁻¹ : C.Aˣ), (h a ha).mul_val_inv⟩⟩

/-- A finite étale morphism `Y → C` maps non-zero non-units of `C.A` to non-constant functions
on `Y`. -/
lemma Hom.f_notMem_range {Y C : AffOrbicurve k} (g : Hom Y C) {c : C.A} (hc0 : c ≠ 0)
    (hcu : ¬ IsUnit c) : g.f c ∉ Set.range (algebraMap k Y.A) := by
  rintro ⟨a, ha⟩
  have hc : c = algebraMap k C.A a := g.injective (by rw [AlgHom.commutes]; exact ha.symm)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [hc, map_zero])
  exact hcu (hc ▸ (IsUnit.mk0 a ha0).map (algebraMap k C.A))

/-- **The Hecke criterion for arithmeticity.** If some `Z ∈ \overline{Loc}_k(X)` admits two
finite étale morphisms `φ, ψ : Z → Y` that agree on no non-constant function on `Y`, then `X` is
`k`-arithmetic: it has no `k`-core. -/
theorem isArithmetic_of_hecke {X Y Z : AffOrbicurve k} (hZ : LocBar X Z) (φ ψ : Hom Z Y)
    (hsep : ∀ a : Y.A, φ.f a = ψ.f a → a ∈ Set.range (algebraMap k Y.A)) : IsArithmetic X := by
  rintro ⟨C, -, hC⟩
  have hY : LocBar X Y := by
    obtain ⟨W, hWX, ⟨hWZ⟩⟩ := hZ
    exact ⟨W, hWX, ⟨hWZ.comp φ⟩⟩
  obtain ⟨⟨g⟩, -⟩ := hC Y hY
  obtain ⟨-, hsub⟩ := hC Z hZ
  have heq := congrArg (fun h : Hom Z C => h.f) (hsub.elim (φ.comp g) (ψ.comp g))
  obtain ⟨c, hc0, hcu⟩ := C.exists_ne_zero_not_isUnit
  have hc := DFunLike.congr_fun heq c
  simp only [Hom.comp_f, AlgHom.comp_apply] at hc
  exact g.f_notMem_range hc0 hcu (hsep _ hc)

/-- The Hecke criterion for two morphisms out of a finite étale cover `Z → X`. -/
theorem isArithmetic_of_hecke_of_hom {X Y Z : AffOrbicurve k} (π : Hom Z X) (φ ψ : Hom Z Y)
    (hsep : ∀ a : Y.A, φ.f a = ψ.f a → a ∈ Set.range (algebraMap k Y.A)) : IsArithmetic X :=
  isArithmetic_of_hecke (LocBar.of_hom π) φ ψ hsep

end AffOrbicurve
