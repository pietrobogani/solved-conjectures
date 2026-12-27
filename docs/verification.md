# Verifying a result

Open the entry from the [catalogue](../CONTENTS.md). Compare its theorem with the cited question, then follow the link to the named Lean declaration. The entry gives the working directory, pinned Lean and dependency versions, and commands to reproduce the check from a clean checkout.

For a Left to Solve submission, the entry also identifies the problem or reduction ID, the upstream revision, the official checker verdict, and the pull request. The verdict records which target passed. The pull request records whether that proof has been accepted upstream.

## Reading the review record

Each entry ends with a review record under **Credits and history**. The checks answer different questions.

- **Statement.** Does the Lean proposition express the question in the cited paper? For this edition, OpenAI Codex compared the public statements with their sources. Each entry describes the scope of the comparison. The [weak tiling entry](../results/weak-tiling-4-2/#lean-verification) also links to an external statement review.
- **Proof and sources.** AI reviewers read the mathematics and compared it with earlier work. The entry records which argument the PDF covers and any known limits of the literature check. This comparison cannot establish priority.
- **Human review.** Project direction and selection are distinct from checking a proposition or reading a proof. We credit a human check only when its scope is documented. An unrecorded check may have occurred.
- **Lean.** The kernel checks that a proof establishes its formal proposition. The build also reports which axioms the theorem depends on. Neither check verifies the wording of the original question.

## Automatic checks

Open [Verify collection](https://github.com/pietrobogani/solved-conjectures/actions/workflows/verify.yml) and select a run. Its summary lists the projects selected for that revision. Open a Lean job to see the toolchain, build log and axiom reports. A run that checks only documentation does not recompile the proofs.

* Every pull request into `main` and every push to `main` checks the catalogue, local links, section navigation, PDFs, source files and correspondence maps. External publications and their availability are reviewed separately.
* Changes to a Lean project or its accompanying paper trigger a fresh build of that entry. Changes to the workflow or shared verification code select all entries. Each selected entry runs on a separate GitHub-hosted machine using pinned dependencies and the Mathlib cache.
* A scheduled run on the first of each month and manual runs check the entire collection. The **Collection verified** check requires a successful catalogue check and every selected proof job.

For each main theorem the allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The weak tiling entry also replays the covering certificate and uses the pinned Left to Solve checker. The [verification script](../.github/ci/verify.py) lists the exact declarations. A missing declaration or an unexpected axiom fails the check.

These checks do not determine whether the statements faithfully capture the original questions, certify the prose proofs, or settle originality and attribution.

## Adding an entry

Add the result and its Lean project under the same directory name, add its main declarations to `TARGETS` in the verification script, and include a `Verify.lean` file or an explicit replay procedure. Update the homepage and proof index together. Check the pull request summary to confirm that the new project ran.
