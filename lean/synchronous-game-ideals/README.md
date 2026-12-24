# Synchronous game ideals in Lean

[Question, proof outline and rebuild commands](../../results/synchronous-game-ideals/README.md#lean-verification) · [Verification record](verification.txt)

Both examples answer HMPS Problem 3.14 negatively. The shared [definitions](Hmps/Defs.lean) include the losing ideal, the order by sums of hermitian squares, the hereditary ideal Iʰ and the Hilbert-space ideal Iᶜ. See [the eight-question game](Hmps/Small/Game.lean) and [the graph](Hmps/Graph.lean) for the inputs.

## Declaration map

Use the prefix [`Hmps.Small`](Hmps/Small/Main.lean) for the eight-question game and [`Hmps.Published`](Hmps/Main.lean) for the 3-colouring game. All declarations except the last occur in both namespaces.

| Declaration | Conclusion |
| --- | --- |
| `main` | w belongs to Iᶜ and lies outside Iʰ. |
| `Ic_ne_Ih` | The two ideals differ for this game. |
| `problem_3_14` | The assertion of equality for every finite synchronous game is false. |
| `w_mul_star_w_mem` | The losing ideal contains ww∗. |
| `star_w_not_realRadical` | For a = w∗, Iʰ contains a∗a and excludes a. |
| `w_not_mem_hereditarySubspace` | w lies outside even the smallest hereditary self-adjoint subspace containing the losing ideal. |
| `exists_matrix_hom` | A unital star homomorphism to a nonzero complex matrix algebra annihilates the losing ideal. |
| `ideals_proper` | Both ideals are proper. |
| `word_main` | The product `e 0 0 * e 3 1` also separates the ideals in the eight-question game. |

## Checks

[VerifySmall.lean](VerifySmall.lean) and [Verify.lean](Verify.lean) restate the conclusions and print their axioms. [Independence.lean](checks/Independence.lean) follows constants in the types and proofs, checking that neither example depends on modules specific to the other. The examples share [Core](Hmps/Core.lean), [Defs](Hmps/Defs.lean), [Dual](Hmps/Dual.lean) and [Universal](Hmps/Universal.lean).

The [graph generator](checks/gen_model.py) uses [exact arithmetic](checks/small_graph.py), checks the [graph data](checks/small_graph.json) and rewrites [ModelData.lean](Hmps/ModelData.lean). Python is optional. Lean verifies the supplied data without invoking the generator. Allow several GB of memory for the matrix calculations.
