Independent review of lana-agents/pi1 PR #3 at 3ae743a14a4faefcd55896f4ca6654f55275fb1d

## Findings
1. **No Lean/trust issues.** The diff touches only `.github/workflows/lean_action_ci.yml`, `README.md` and 5 scripts under `scripts/`. There is no Lean code, so no `sorry`, `axiom` or `native_decide`, and no hypothesis standing in for a proof.
2. **Port is faithful to iut PR #41 (82f5ee4).** The three scripts `lake-cache-key.sh`, `lake-cache-pack.sh` and `lake-cache-publish.sh` match iut's byte for byte except for the "iut" to "pi1" text. `fetch-lake-cache.sh` differs only in the repo default (`lana-agents/pi1`), in the text, and in dropping iut's `Comparator/` module-path special case. That case does not apply here, because the lakefile has a single `Pi1` library.
   - **Key formula** is identical: the first 12 hex of sha256(lake-manifest.json ++ lean-toolchain).
   - **Packages.** `lake-manifest.json` lists mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries and Cli. These are all mathlib or its dependencies, so the pack script excludes every one and packs only `.lake/build` of pi1. The packed `.lake/build` includes the `.trace` and `.hash` files, because the whole directory is archived. The empty `packages` array is safe under `set -u` on bash ≥ 4.4.
   - **Part size.** `split -b 1900M` keeps each part below the 2 GiB release-asset limit.
   - **Cleanup.** Releases with other keys are pruned to the newest 2 (`LAKE_CACHE_KEEP_OTHER`). Stale assets of the same release are deleted, and the manifest is uploaded last.
3. **Default branch is correct.** The workflow uses `refs/heads/master` throughout (iut uses main). The README says master. Minor: comments in `fetch-lake-cache.sh` and `lake-cache-publish.sh`, and the log text "(main <sha>)", still say "main". This is cosmetic.
4. **Security.**
   - Only `lake-cache-publish` has `contents: write`. The top-level `contents: read`, `pages: write` and `id-token: write` are pre-existing and unchanged.
   - The new actions are pinned by commit sha. I checked with the API that all four shas exist: upload-artifact cf430e0, download-artifact 9000827, checkout 3d3c42e and lean-action ba3fdfe.
   - The publish job runs only on `refs/heads/master` for push or workflow_dispatch, so PRs and forks never write.
   - No untrusted input reaches a shell. Only `$GITHUB_EVENT_NAME`, `$GITHUB_REPOSITORY`, `runner.temp` and `github.token` are used, via env or quoted paths.
   - The artifact is built from master's own build in the same run. It has 1-day retention.
5. **Existing CI left intact.** The `build` job (checkout@v4, lean-action@v1, `--wfail`, and lean-action's own Actions cache) is unchanged. The only additions are the archive and upload steps. They are gated to master or non-push events, so pushes to other branches do not archive or upload. The `import-order` job is new and equals the check in `.orchestra/validation.sh`.
6. **CI on head 3ae743a is green.** `build`, `import-order`, `changes`, `lake-cache-dry-run` (3m58s) and `lake-cache-verify` all pass on the pull_request run. `lake-cache-publish` is correctly skipped. The dry run exercised pack, publish `--dry-run`, and a fetch with `--strict` run twice (idempotent) on a fresh checkout. So the fetch path, the stale-module detection and the xz/tar round trip work for this repo.
7. **PR description** is accurate. It could add the "Can only be verified after merge" list below.

## Can only be verified after merge
- The real `lake-cache-publish` run on master. This covers the `contents: write` permission, `gh release create/upload`, the 2 GiB parts, and pruning of old releases.
- `lake-cache-verify` with `--strict` against the real published release.
- That the first `build` run on master archives and uploads the artifact (the master-push condition).
- Whether the repo allows releases to be created with the default `GITHUB_TOKEN`. It needs "Read and write permissions" or the explicit job permission, which the job sets.

## Summary for the manager (PR description text)
Ports iut's downloadable lake build cache (iut PR #41) to pi1. After each successful build of master, `lake-cache-publish` (the only job with `contents: write`) packs `.lake/build` of Pi1 and publishes it as the release `lake-cache-<12 hex of sha256(lake-manifest.json + lean-toolchain)>`, split into parts below 2 GiB and keeping the 2 newest other releases. Pi1 depends only on Mathlib and its dependencies, so nothing else is packed. `lake-cache-dry-run` and `lake-cache-verify` run on PRs that touch the cache machinery. Agents run `scripts/fetch-lake-cache.sh` instead of `lake exe cache get`. The `build` job gains only an artifact upload, and its `--wfail` build and Actions cache are unchanged. A new `import-order` job checks that every file is imported by `Pi1.lean`. No Lean code changed. Verified by CI on the PR (dry run and verify green). The real publish can only be seen after the first master build.

VERDICT: APPROVE 3ae743a14a4faefcd55896f4ca6654f55275fb1d
