import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union

/-!
# Same-ground RAF realizability
This entry addresses literature problems 8 and 10: finite interior operators
realizable by literal RAF systems on the same reaction set, and the sharp
threshold for the family consisting of the empty set and all sets with at least
three elements. The fixed family includes the empty set. Food generation uses
iterated closure of the actual reaction inputs and outputs. No auxiliary
reaction coordinates are allowed.
-/

namespace RAF

structure CRS (M R : Type*) [DecidableEq M] where
  inputs : R → Finset M
  outputs : R → Finset M
  food : Finset M

def Catalysis (M R : Type*) := M → R → Prop

variable {M R : Type*} [DecidableEq M]

def Enabled (Q : CRS M R) (available : Finset M) (r : R) : Prop :=
  Q.inputs r ⊆ available

instance enabledDecidable (Q : CRS M R) (available : Finset M) (r : R) :
    Decidable (Enabled Q available r) := by
  unfold Enabled
  infer_instance

def closureStep (Q : CRS M R) (S : Finset R) (available : Finset M) : Finset M :=
  available ∪ S.biUnion (fun r => if Enabled Q available r then Q.outputs r else ∅)

def closureAt (Q : CRS M R) (S : Finset R) : Nat → Finset M
  | 0 => Q.food
  | k + 1 => closureStep Q S (closureAt Q S k)

variable [DecidableEq R]

def FoodGenerated (Q : CRS M R) (S : Finset R) : Prop :=
  ∀ r ∈ S, ∃ k, Q.inputs r ⊆ closureAt Q S k

def CatalyzedFromClosure (Q : CRS M R) (C : Catalysis M R)
    (S : Finset R) (r : R) : Prop :=
  ∃ x k, x ∈ closureAt Q S k ∧ C x r

def ReflexivelyAutocatalytic (Q : CRS M R) (C : Catalysis M R)
    (S : Finset R) : Prop :=
  ∀ r ∈ S, CatalyzedFromClosure Q C S r

def IsRAF (Q : CRS M R) (C : Catalysis M R) (S : Finset R) : Prop :=
  S.Nonempty ∧ FoodGenerated Q S ∧ ReflexivelyAutocatalytic Q C S

end RAF

namespace RAF.Frankl

structure UnionClosedData (U : Type*) [DecidableEq U] where
  family : Finset (Finset U)
  empty_mem : ∅ ∈ family
  union_mem : ∀ {A B}, A ∈ family → B ∈ family → A ∪ B ∈ family

end RAF.Frankl

namespace RAFInteriorRealizability
open RAF RAF.Frankl
universe u v

abbrev InteriorOperator (E : Type u) [DecidableEq E] := UnionClosedData E

structure LiteralRealization (E : Type u) [Fintype E] [DecidableEq E] where
  M : Type u
  fintypeM : Fintype M
  decEqM : DecidableEq M
  Q : @CRS M E decEqM
  C : Catalysis M E

structure AntimatroidData (E : Type v) [DecidableEq E]
    extends UnionClosedData E where
  accessible : ∀ {S}, S ∈ family → S.Nonempty →
    ∃ e ∈ S, S.erase e ∈ family

variable {E : Type v} [Fintype E] [DecidableEq E]

def PredSupported (P : E → Finset E) (S : Finset E) : Prop :=
  ∀ e ∈ S, ∃ u ∈ S, u ∈ P e

end RAFInteriorRealizability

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
  sorry

/-- The empty set together with all sets of at least three reactions is a
same-ground literal RAF family exactly when there are at most four reactions. -/
theorem palomar_cplusThree_threshold :
    (∃ W : LiteralRealization E, ∀ S : Finset E,
      (S = ∅ ∨ 3 ≤ S.card) ↔ S = ∅ ∨ @IsRAF W.M E W.decEqM W.Q W.C S) ↔
    Fintype.card E ≤ 4 := by
  sorry
end RAFInteriorRealizability
