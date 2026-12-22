Independent review of lana-agents/pi1 PR #2 at be3a34845ef0ff73ff186c8c89d1f99e8d8d3113

Scope: all of `git diff origin/master...be3a348` (17 files, +2747/−7), including commit
cac8778 (PR #1, T. Dupuy, `EllipticRamification.lean` / `hemi_mult_eq`), which is merged into this branch.

## 1. Shells / trust escapes — none found
- No `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`/`extern`/`unsafe` added.
  The only options are two `set_option maxHeartbeats 1000000 in` (`CoreTransfer.exists_pullback`,
  `HemiArith.isArithmetic_punctured_of_hemi`).
- Local build (Mathlib cache, `LEAN_NUM_THREADS=2`): `lake build Pi1.Orbicurve.EllipticArithCM`
  succeeds (2886 jobs, 0 warnings).
  All 12 new modules are in its import closure, and CI builds the root file.
  `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for
  `canLift27ArithNonCM`, `canLift27ArithCM`, `canLift27Arith`, `hemi_mult_eq`,
  `isArithmetic_of_hecke`, `isArithmetic_iff_of_hom`.
- No hypothesis is smuggled in. The final theorems take no arguments:
  `canLift27ArithNonCM : CanLift27ArithNonCM`, `canLift27ArithCM : CanLift27ArithCM`,
  `canLift27Arith : CanLift27Arith` (checked with `#check`). New structures/defs (`lineOrb`, `gmOrb`,
  `Y1`, `Y02`, `Y02p`, `Y05`, `hemi5`, `Z`, `Y3p`, `hemi6`, `hemiZero`, `hemi1728`, `lineHom'`,
  `gmHom'`) are plain `AffOrbicurve`/`Hom` values. Lean checks all their fields, so they cannot carry
  unproved content. They are auxiliary, and the final statements mention only master definitions.

## 2. Statements
- `CanLift27ArithCM`, `CanLift27ArithNonCM`, `CanLift27Arith`, `excJ`, `excJCM`, `excJNonCM`,
  `IsArithmetic`, `IsCoreOf`, `LocBar`, `Hom`, `hemi`, `punctured`: **unchanged** vs master. In
  `Elliptic.lean` and `EllipticArith.lean` only docstrings changed.
- The master definitions follow [CanLift] Def 2.1 / Rem 2.1.1: the core is terminal in LocBar, and
  arithmetic means there is no core. Nothing is true by definition: `IsArithmetic` is a negated
  existence over all orbicurves and has real content.
- Hecke criterion (`isArithmetic_of_hecke`): correctly stated and proved. Two Homs `Z ⇉ Y`
  with Z ∈ LocBar X agree, after composing with Y → C, by uniqueness of maps to the core. Since `C.A`
  has a non-zero non-unit and Homs are injective, this contradicts the separation hypothesis
  (equalizer = constants). The separation hypotheses (`phi_psi_sep` at levels 2, 5, 6) are proved by
  a degree argument.
- `isArithmetic_iff_of_hom` (CoreTransfer) uses the pre-existing pullback machinery. It is correct
  in char 0, which is assumed.
- Explicit modular data checked by hand against the standard formulas:
  - level 5: `j(5τ) = (t²+10t+5)³/t` and `j(τ) = (t²+250t+3125)³/t⁵`. Elliptic points of Γ₀(5) are
    at `t²+22t+125`, and `s = t+125/t`. `hemi5 = (2,2,2,∞)` on the line, at `x+22` and `x²−500`.
  - level 2: `(t+16)³/t` and `(t+256)³/t²`, with the elliptic point at −64, `w₂ : t ↦ 4096/t`, and
    `Y₀(2)⁺ = (2,4,∞)`.
  - `Y(1)` has stabilizers 3 at 0 and 2 at 1728.
  - CM maps: `x ↦ −1728x³/B` (e = 3 over j = 0, unramified over 1728 at the order-2 points) and
    `x ↦ −256x²/A − 128`.

  In every case the multiplicity conditions are verified by Lean anyway. The level-2 labels of
  j(τ)/j(2τ) correspond to the Hauptmodul 4096/t of the usual convention. This is harmless: the
  maps are just the two degeneracy maps.
- Reduction to the line: `psi_aeval_eq` / `exists_c_eq` (curves with the same j ≠ 0, 1728 have
  ψ related by an affine change and a scalar). `j = 0, 1728` are handled directly.
  `hemiIso` uses `hemi_mult_eq`.
- PR #1 code (`hemi_mult_eq`): the statement is the right one (stabilizer 2 iff ψ ∈ v, else 1).
  The proof goes through the Galois group of order 2 and inertia. It uses standard axioms only.

## 3. Build / CI
- CI on head be3a348: both `build` check runs are `completed / success` (CI uses `--wfail`).
- The root import file `Pi1.lean` contains all 12 new modules and is alphabetically sorted.

## 4. Description / docs
- The PR body is stale ("work towards…"). The last commit message accurately states the final status.
- README, formalization.yaml and the docstrings of Elliptic/EllipticArith are updated accurately.
  `CanLift27` is still correctly marked "stated".

## 5. Non-blocking remarks (no change required)
- formalization.yaml `key_declarations` could list `AffOrbicurve.canLift27Arith` with its axioms.
  The statements/alignment section already lists it.
- Small duplicated helpers: `ne_zero_of_eval` in both LevelFive and LevelSix, and
  `notMem_of_isUnit'`. Also, the name `psi` is used both for `AffOrbicurve.psi` (2-division
  polynomial) and for `LevelN.psi` (Hom). This works through namespaces, but is easy to confuse.
- The PR includes third-party code (cac8778 by Taylor Dupuy, an outside contributor). It was
  reviewed here and is fine, but the manager should be aware that merging #2 merges it.

## Summary for the manager (usable as final PR description)

**[CanLift] Prop. 2.7, arithmetic case: proved.**

The PR proves `AffOrbicurve.canLift27ArithNonCM : CanLift27ArithNonCM`,
`AffOrbicurve.canLift27ArithCM : CanLift27ArithCM` and `AffOrbicurve.canLift27Arith : CanLift27Arith`.
For `j(E) ∈ {0, 1728, 2¹⁴·31³/5³, 2²·73³/3⁴}`, `E ∖ {0}` has no `k`-core, over any field of
characteristic 0. The statements are exactly the existing definitions (unchanged). Axioms:
`propext, Classical.choice, Quot.sound`. There is no sorry/admit/axiom/native_decide.
`CanLift27` (the non-arithmetic direction) remains a statement only.

Proof (algebraic, explicit):
- Hecke criterion `isArithmetic_of_hecke` (`Hecke.lean`): two finite étale maps `Z ⇉ Y` with
  `Z ∈ \overline{Loc}_k(X)` that agree on no non-constant function imply that `X` has no core.
- Orbicurves on `𝔸¹` / `𝔾_m` (`lineOrb`, `gmOrb`) and finite étale maps given by explicit
  factorizations (`LaurentLine`, `PuncturedLine`, `LineMaps`).
- `Y₀(5)/w₅`, `Y₀(6)⁺`, `Y₀(2)⁺` and `Y(1)` are `k`-arithmetic via the Hecke pairs `j(τ), j(Nτ)`
  (N = 2, 5) and `Y₀(6)/w₃ ⇉ Y₀(3)⁺` (`LevelFive`, `LevelSix`, `LevelTwo`).
- `(E ∖ {0})/{±1}` is identified with an explicit line orbicurve: `hemi_mult_eq`
  (`EllipticRamification.lean`, from PR #1 by T. Dupuy) and normalization of the 2-division
  polynomial. It is `Y₀(5)/w₅` resp. `Y₀(6)⁺` (non-CM) and maps finite-étale to `Y(1)` resp.
  `Y₀(2)⁺` (CM).
- Arithmeticity is invariant under finite étale maps (`isArithmetic_iff_of_hom`, `CoreTransfer`)
  and passes from `(E∖{0})/{±1}` to `E∖{0}` (`HemiArith`).

Docs: README and formalization.yaml are updated. CI is green on be3a348. The local build of
`Pi1.Orbicurve.EllipticArithCM` has no warnings.

VERDICT: APPROVE be3a34845ef0ff73ff186c8c89d1f99e8d8d3113
