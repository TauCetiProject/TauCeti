/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Definable
public import TauCeti.SetTheory.Forcing.CodedPreorder

/-!
# The codes of a coded preorder are definable parameters

The set of conditions and the order of a preorder `P` coded in a set `M` are elements of `M`, so
they can be used as parameters in sets definable over `M`. This file records the two atomic
definable sets they give: being a condition, `x ∈ C` for the set `C` of conditions, and the order
condition `⟨x, y⟩ ∈ R` for the code `R` of the order, the latter over a transitive `M`. Together
with `TauCeti.Forcing.CodedPreorder.forall_le_iff_forall_pair_mem_rel`, which turns a quantifier
over the strengthenings of a condition into a quantifier over `M`, they let assertions about the
conditions of `P` be shown definable over `M`, as is done for atomic forcing.

## Main declarations

* `TauCeti.Forcing.CodedPreorder.definable_mem_carrier`: being a condition is definable.
* `TauCeti.Forcing.CodedPreorder.definable_pair_mem_rel`: over a transitive set, the order
  between conditions is definable.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter IV (relativization to transitive models) and Chapter VII (forcing notions in a
  transitive model).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet

variable {M : ZFSet.{u}} (P : CodedPreorder M) {α : Type*}

/-- Being a condition of a preorder coded in `M`, for an entry of a tuple of elements of `M`, is
definable over `M`, with the set of conditions as a parameter. -/
theorem definable_mem_carrier (i : α) :
    (Set.univ : Set M).Definable Language.set
      {v : α → M | (v i : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})} :=
  Set.Definable.ofPred_const (L := Language.set) (p := fun (v : α → M) (C : M) ↦
    (v i : ZFSet.{u}) ∈ (C : ZFSet.{u})) (definable_mem _ _ _) (Set.mem_univ P.carrier)

/-- Over a transitive set `M`, the condition `⟨x, y⟩ ∈ R` for the code `R` of the order of a
preorder coded in `M`, between entries of a tuple of elements of `M`, is definable over `M`, with
the code of the order as a parameter. -/
theorem definable_pair_mem_rel (hM : M.IsTransitive) (i j : α) :
    (Set.univ : Set M).Definable Language.set
      {v : α → M | pair (v i : ZFSet.{u}) (v j : ZFSet.{u}) ∈ (P.rel : ZFSet.{u})} :=
  Set.Definable.ofPred_const (L := Language.set) (p := fun (v : α → M) (R : M) ↦
    pair (v i : ZFSet.{u}) (v j : ZFSet.{u}) ∈ (R : ZFSet.{u}))
    (hM.definable_pair_mem _ _ _ _) (Set.mem_univ P.rel)

end TauCeti.Forcing.CodedPreorder
