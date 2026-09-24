import proofs.RAFInteriorRealizability.Characterization
import proofs.RAFInteriorRealizability.CPlusThreeFiveGraph

namespace RAFInteriorRealizability
open RAF RAF.Frankl
universe u
variable {E : Type u} [Fintype E] [DecidableEq E]

/-- Same-ground realizability expressed directly by the empty set and literal
RAFs, equivalent to equality of the induced finite interior operators. -/
theorem palomar_same_ground_family_characterization (ψ : InteriorOperator E) :
    (∃ W : LiteralRealization E, ∀ S : Finset E,
      S ∈ ψ.family ↔ S = ∅ ∨ @IsRAF W.M E W.decEqM W.Q W.C S) ↔
    ∃ A : AntimatroidData E, ∃ P : E → Finset E,
      ∀ S : Finset E, S ∈ ψ.family ↔ S ∈ A.family ∧ PredSupported P S := by
  have hf (W : LiteralRealization E) (S : Finset E) :
      S ∈ W.fixedData.family ↔ S = ∅ ∨ @IsRAF W.M E W.decEqM W.Q W.C S := by
    letI : Fintype W.M := W.fintypeM
    letI : DecidableEq W.M := W.decEqM
    change S ∈ fixedFamily W.Q W.C ↔ _
    exact mem_fixedFamily W.Q W.C S
  rw [← rafInteriorOperator_realizable_iff ψ, sameGroundRAFRealizable_iff_fixedFamily]
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨W, ?_⟩
    ext S
    exact (hf W S).trans (hW S).symm
  · rintro ⟨W, hW⟩
    refine ⟨W, ?_⟩
    intro S
    rw [← hW]
    exact hf W S

/-- The sharp `k = 3` threshold, stated in the same literal-family language. -/
theorem palomar_cplusThree_threshold :
    (∃ W : LiteralRealization E, ∀ S : Finset E,
      (S = ∅ ∨ 3 ≤ S.card) ↔ S = ∅ ∨ @IsRAF W.M E W.decEqM W.Q W.C S) ↔
    Fintype.card E ≤ 4 := by
  have hf (W : LiteralRealization E) (S : Finset E) :
      S ∈ W.fixedData.family ↔ S = ∅ ∨ @IsRAF W.M E W.decEqM W.Q W.C S := by
    letI : Fintype W.M := W.fintypeM
    letI : DecidableEq W.M := W.decEqM
    change S ∈ fixedFamily W.Q W.C ↔ _
    exact mem_fixedFamily W.Q W.C S
  refine Iff.trans ?_ (cplusThree_realizable_iff_card_le_four (E := E))
  rw [sameGroundRAFRealizable_iff_fixedFamily]
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨W, ?_⟩
    ext S
    exact (hf W S).trans ((hW S).symm.trans (mem_cplusThreeOperator S).symm)
  · rintro ⟨W, hW⟩
    refine ⟨W, ?_⟩
    intro S
    rw [← mem_cplusThreeOperator S, ← hW]
    exact hf W S

end RAFInteriorRealizability
