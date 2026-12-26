# Verifying a result

Open the entry from the [catalogue](../CONTENTS.md). Compare its theorem with the cited question, then follow the link to the named Lean declaration. The entry gives the working directory, pinned Lean and dependency versions, and commands to reproduce the check from a clean checkout.

For a Left to Solve submission, the entry also identifies the problem or reduction ID, the upstream revision, the official checker verdict, and the pull request. The verdict records which target passed. The pull request records whether that proof has been accepted upstream.

## Automatic checks

Open [Verify collection](https://github.com/pietrobogani/solved-conjectures/actions/workflows/verify.yml) and select a run. Its summary lists the projects selected for that revision. Open a Lean job to see the toolchain, build log and axiom reports. A run that checks only documentation does not recompile the proofs.

* Every pull request into `main` and every push to `main` checks the catalogue, local links, section navigation, PDFs, source files and correspondence maps. External publications and their availability are reviewed separately.
* Changes to a Lean project or its accompanying paper trigger a fresh build of that entry. Changes to the workflow or shared verification code select all entries. Each selected entry runs on a separate GitHub-hosted machine using pinned dependencies and the Mathlib cache.
* A scheduled run on the first of each month and manual runs check the entire collection. The **Collection verified** check requires a successful catalogue check and every selected proof job.

For each main theorem the allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The weak tiling entry also replays the covering certificate and uses the pinned Left to Solve checker. The [verification script](../.github/ci/verify.py) lists the exact declarations. A missing declaration or an unexpected axiom fails the check.

These checks do not determine whether the statements faithfully capture the original questions, certify the prose proofs, or settle originality and attribution.

## Adding an entry

Add the result and its Lean project under the same directory name, add its main declarations to `TARGETS` in the verification script, and include a `Verify.lean` file or an explicit replay procedure. Update the homepage and proof index together. Check the pull request summary to confirm that the new project ran.
