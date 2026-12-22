Independent review of lana-agents/pi1 PR #2 at be3a34845ef0ff73ff186c8c89d1f99e8d8d3113

Status: IN PROGRESS (partial findings).

- CI on head: `build` completed / success (both check runs).
- `CanLift27ArithCM`/`CanLift27ArithNonCM`/`CanLift27Arith`/`excJ*` definitions: unchanged vs master (only docstrings touched).
- No `sorry`/`admit`/`axiom`/`native_decide`/`opaque` added; two `set_option maxHeartbeats 1000000 in`.
- Hecke criterion (`Hecke.lean`), CoreTransfer, HemiArith: read, sound.

Remaining: explicit level 2/5/6 equations, hemi ≅ line orbicurve, PR #1 commit, final theorem types.

VERDICT: CHANGES NEEDED
1. (placeholder: review not finished)
