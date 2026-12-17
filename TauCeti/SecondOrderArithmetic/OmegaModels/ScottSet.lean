/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Tree.Basic
public import TauCeti.SecondOrderArithmetic.OmegaModels.TuringIdeal
public import TauCeti.SetTheory.Descriptive.WellFoundedTree
import TauCeti.SetTheory.Descriptive.Tree.FiniteBranching

/-!
# Scott sets

Building on the descriptive-tree encodings in `TauCeti.Computability.Tree.Basic` and König's
lemma in `TauCeti.SetTheory.Descriptive.Tree.FiniteBranching`, this file defines **Scott sets**:
Turing ideals `S : Set (Set ℕ)` such that every infinite binary tree whose encoding belongs to `S`
has an infinite branch whose coded set `TauCeti.Computability.pathSet f` belongs to `S`.
Equivalently, Scott sets are the second-order parts of `ω`-models of `WKL₀`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsScottSet`: Turing ideals in which every coded infinite binary
  tree has an infinite branch whose coded set belongs to the ideal.

## Main results

* `TauCeti.SecondOrderArithmetic.isScottSet_univ`: `Set.univ` is a Scott set.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §VIII.2.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §4.6.3.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.Computability

/-! ### Scott sets -/

/-- A **Scott set**: a Turing ideal in which every infinite binary tree whose encoding belongs to
the ideal has an infinite branch whose coded set belongs to the ideal [S, VIII.2; DM, 4.6.3]. -/
structure IsScottSet (S : Set (Set ℕ)) : Prop extends IsTuringIdeal S where
  /-- Every infinite binary tree coded in `S` has an infinite branch coded in `S`. -/
  has_path : ∀ T : Descriptive.tree Bool, (T : Set (List Bool)).Infinite → encodeTree T ∈ S →
    ∃ f : ℕ → Bool, Descriptive.Tree.IsBranch T f ∧ pathSet f ∈ S

/-- The full powerset `Set.univ` of `ℕ` is a Scott set. -/
theorem isScottSet_univ : IsScottSet Set.univ where
  toIsTuringIdeal := isTuringIdeal_univ
  has_path _ hT _ :=
    let ⟨f, hf⟩ := Descriptive.Tree.exists_isBranch_of_infinite_of_finite hT
    ⟨f, hf, Set.mem_univ _⟩

end TauCeti.SecondOrderArithmetic
