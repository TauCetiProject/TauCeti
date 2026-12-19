/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.OmegaModels.TuringIdeal
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import TauCeti.SetTheory.Descriptive.Tree.LeftmostBranch

/-!
# Scott sets

This file defines **Scott sets** (`TauCeti.SecondOrderArithmetic.IsScottSet`) as Turing ideals in
which every coded infinite binary tree `T : Descriptive.tree Bool` has at least one infinite branch
coded in the ideal, and establishes the witness `isScottSet_univ` together with the existence of a
coded infinite branch in `S` for every infinite binary tree computable relative to any `X ∈ S`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsScottSet`: a Turing ideal in which every infinite binary tree
  whose encoded node set lies in `S` has a coded infinite branch in `S`.

## Main results

* `TauCeti.SecondOrderArithmetic.IsScottSet.exists_isBranch_of_turingReducible`: in a Scott set
  `S`, every infinite binary tree computable relative to a member `X ∈ S` has a coded infinite
  branch in `S`.
* `TauCeti.SecondOrderArithmetic.isScottSet_univ`: `Set.univ` is a Scott set.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §VIII.2.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §4.6.3.
-/

public section

namespace TauCeti.SecondOrderArithmetic

/-- A **Scott set**: a Turing ideal in which every infinite binary tree coded in `S` has an
infinite branch coded in `S` [S, VIII.2; DM, 4.6.3]. -/
structure IsScottSet (S : Set (Set ℕ)) : Prop extends IsTuringIdeal S where
  /-- Every infinite binary tree coded in `S` has a coded infinite branch in `S`. -/
  exists_isBranch :
    ∀ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite →
      Encodable.encode '' (T : Set (List Bool)) ∈ S →
      ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧ {n | f n = true} ∈ S

/-- Unfolding `IsScottSet`. -/
theorem isScottSet_iff {S : Set (Set ℕ)} :
    IsScottSet S ↔
      IsTuringIdeal S ∧
        ∀ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite →
          Encodable.encode '' (T : Set (List Bool)) ∈ S →
          ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧ {n | f n = true} ∈ S :=
  ⟨fun h => ⟨h.toIsTuringIdeal, h.exists_isBranch⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

namespace IsScottSet

/-- Every infinite binary tree whose encoded node set is Turing reducible to a member `X` of a
Scott set `S` has a coded infinite branch in `S`. -/
theorem exists_isBranch_of_turingReducible {S : Set (Set ℕ)} (hS : IsScottSet S) {X : Set ℕ}
    (hX : X ∈ S) {T : Descriptive.tree Bool} (hT : (T : Set (List Bool)).Infinite)
    (hTX : TuringReducible (Encodable.encode '' (T : Set (List Bool))).oracle X.oracle) :
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧ {n | f n = true} ∈ S :=
  hS.exists_isBranch T hT (hS.downward hX hTX)

end IsScottSet

/-- The full powerset `Set.univ` of `ℕ` is a Scott set. -/
theorem isScottSet_univ : IsScottSet Set.univ :=
  ⟨isTuringIdeal_univ, fun T hT _ =>
    ⟨Descriptive.Tree.leftmostBranch T, Descriptive.Tree.isBranch_leftmostBranch hT,
      Set.mem_univ _⟩⟩

end TauCeti.SecondOrderArithmetic
