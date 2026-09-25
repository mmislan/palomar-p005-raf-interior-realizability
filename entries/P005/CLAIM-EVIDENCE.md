# P005: claim-to-evidence correspondence

Source-reading review dated 2026-09-24. No Lean was executed for this review.
This is an agent-assisted reading of the statements, adapters and sources, not
an independent human review.

## 1. Same-ground family characterization (problem 8 in the project literature index)

Selected declaration:
`RAFInteriorRealizability.palomar_same_ground_family_characterization`.

| Part of the equivalence | Exact formal meaning |
| --- | --- |
| Input family | `InteriorOperator E` abbreviates finite union-closed data containing the empty set, on a finite E. |
| Realization | `LiteralRealization E` supplies a finite molecule type, food, inputs, outputs and catalysis with reaction type exactly E. |
| Family equality | A set belongs exactly when empty or a literal nonempty food-generated, reflexively autocatalytic set. |
| Accessible family | `AntimatroidData E` is union-closed, contains the empty set and permits deletion of some element from every nonempty feasible set. |
| Graph condition | `PredSupported P S` requires each e in S to have some u in S belonging to P(e); self-predecessors are permitted. |
| Characterization | Membership in the realized family is equivalent to simultaneous membership in the accessible family and satisfaction of the graph condition. |

The [Solution adapter](../../Registry/P005/Solution.lean) rewrites the existing
`rafInteriorOperator_realizable_iff` theorem using
`sameGroundRAFRealizable_iff_fixedFamily` and `mem_fixedFamily`.
Manuscript: Theorem 1.1 (`thm:main`) (antimatroid ∩ in-neighbour digraph family).
The accessible family need not contain every ground element in some feasible
set; the public abstract states accessibility and union closure explicitly.

## 2. Sharp threshold for C⁺₃ (problem 10)

Selected declaration: `RAFInteriorRealizability.palomar_cplusThree_threshold`.

For every finite reaction type `E` with decidable equality: there is a literal
same-ground realization `W` whose empty-or-RAF family equals
`{S | S = ∅ ∨ 3 ≤ |S|}` **if and only if** `Fintype.card E ≤ 4`. Both
directions are asserted: realizations exist for at most four reactions, and
none exists for five or more.

The Challenge states this in the same literal-family language as section 1,
so it needs no definitions beyond those already exposed. The Solution derives
it from the research theorem
`RAFInteriorRealizability.cplusThree_realizable_iff_card_le_four`
(`SameGroundRAFRealizable (cplusThreeOperator E) ↔ Fintype.card E ≤ 4`) with
`sameGroundRAFRealizable_iff_fixedFamily`, `mem_fixedFamily` and
`mem_cplusThreeOperator`. Manuscript: Theorem 6.6 (`thm:cplus3`).

The research proof uses a five-element obstruction, restriction/transport and
explicit small realizations. It does **not** formalize the manuscript's general
`k` counting bound (Corollary 6.5 (`cor:cplus-bound`)), which remains a conventional
proof and is not claimed by this entry.

Import evidence: [P005-THRESHOLD-IMPORT.json](../../preparation/P005-THRESHOLD-IMPORT.json).
At the original import, all 27 modules matched the research receipt and source, including eight unmodified `CPlusThree*` modules. That receipt recorded a strict Lean 4.30 compilation. Subsequent target-toolchain repairs are covered by the local verification receipt below; the import record is historical evidence.

## Literature correspondence

[Steel (2023), Acta Biotheoretica 71, article 21](https://doi.org/10.1007/s10441-023-09472-8)
(preprint: [arXiv:2305.16714v4](https://arxiv.org/abs/2305.16714v4))
identifies finite interior operators with union-closed fixed families, asks
which arise from RAF systems (problem 8 in the project literature index), and shows C⁺₃ is not realizable once
|E| ≥ 12 while exhibiting a four-reaction realization (Proposition 5 and the
following remarks; problem 10 in the project literature index concerns the exact threshold). The companion
manuscript's Theorem 6.6 gives the exact threshold 4.

## Verification evidence

The official local verification of commit 16248da56f9c175762946ff2bc6161b99319d810 completed on 2026-09-25 at 18:11 UTC: Solution compilation, exact Comparator comparison of both selected declarations, and con-ron, NanoDa and Lean kernel checks passed on Lean 4.35.0-rc2. The current candidate preserves every verified proof, Challenge, Comparator, toolchain and dependency file byte-for-byte; subsequent changes concern documentation and metadata. The Palomar cloud check and editorial review have not run for this candidate.

[Local receipt](../../preparation/verification/P005-release-candidate-run/result.json). The companion PDF and all proof files are unchanged from the locally verified candidate. Its Section 7.1 records the separately checked threshold proof and the scope of the general bound of Corollary 6.5.
