# P005: claim-to-evidence correspondence

Source-reading review dated 2026-09-24. No Lean was executed for this review.
This is an agent-assisted reading of the statements, adapters and sources, not
an independent human review.

## 1. Same-ground family characterization (problem 8)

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
All 27 modules of the research receipt's closure match the research source and
this repository byte-for-byte; the 8 new `CPlusThree*` modules were copied
unmodified. The research receipt is a strict Lean 4.30 warning-as-error
compilation with axioms `propext`, `Classical.choice`, `Quot.sound`. It is not
a target-toolchain (4.35.0-rc2) pass, and the new Registry wrapper has never
been compiled.

## Literature correspondence

[Steel (2023), Acta Biotheoretica 71, article 21](https://doi.org/10.1007/s10441-023-09472-8)
identifies finite interior operators with union-closed fixed families, asks
which arise from RAF systems (problem 8), and shows C⁺₃ is not realizable once
|E| ≥ 12 while exhibiting a four-reaction realization (Proposition 5 and the
following remarks; problem 10 asks for the exact threshold). The companion
manuscript's Theorem 6.6 gives the exact threshold 4.

## Evidence boundary

- The Challenge was edited on 2026-09-24 to add the threshold theorem, so the
  previous statement-only check no longer applies to its current bytes.
- Target Solution compilation, Comparator and kernel checks are pending for
  both declarations.
- The included companion PDF was rebuilt from the corrected canonical
  manuscript; its Section 7.1 records the separately checked threshold proof
  and states that the general bound of Corollary 6.5 is not formalized.
