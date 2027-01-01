/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.CategoryTheory.Simple.Classes
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The simple classes of the category of representations of a finite group

Let `k` be an algebraically closed field and `G` a finite group whose order is invertible in `k`.
This file restates two results on the irreducible representations of `G` for the type
`TauCeti.SimpleClasses (FDRep k G)` of simple classes of the category `FDRep k G`: there are as many
classes as conjugacy classes of `G`, and the squares of the dimensions of the chosen representatives
add up to the order of `G`.

The condition on the order is stated as `NeZero (Nat.card G : k)`, which implies that `G` is finite.

The bijection between `TauCeti.SimpleClasses (FDRep k G)` and the other type of classes of simple
representations, `TauCeti.SimpleFDRepClasses k G`, is in
`TauCeti.RepresentationTheory.Simple.Classes`.

## Main results

* `TauCeti.FDRep.natCard_simpleClasses`: the number of simple classes is the number of conjugacy
  classes.
* `TauCeti.FDRep.sum_finrank_repr_sq`: the squares of the dimensions of the simple representations
  add up to the order of the group, as natural numbers and in every characteristic allowed.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §2.4 and §2.5.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v

namespace FDRep

variable (k : Type u) (G : Type v) [Field k] [Group G] [IsAlgClosed k] [NeZero (Nat.card G : k)]

/-- **There are as many simple representations as conjugacy classes**, up to isomorphism, over an
algebraically closed field in which the order of the group is invertible. -/
theorem natCard_simpleClasses :
    Nat.card (SimpleClasses (FDRep k G)) = Nat.card (ConjClasses G) := by
  have : Finite G := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne _)
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  obtain ⟨d, ρ, hirr, hind, -⟩ := exists_irreducible_family_conjClasses k G
  refine (Nat.card_congr (SimpleClasses.equivOfFamily (fun C ↦ FDRep.of (ρ C))
    (fun X _ ↦ ?_) fun i j h ↦ ?_)).symm
  · have := FDRep.isIrreducible_of_simple X
    obtain ⟨i, hi⟩ := ClassFunction.exists_nonempty_equiv ρ hind rfl X.ρ
    exact ⟨i, nonempty_fdRepIso_iff.2 (by rwa [FDRep.of_ρ'])⟩
  · rw [nonempty_fdRepIso_iff, FDRep.of_ρ', FDRep.of_ρ'] at h
    exact (Representation.nonempty_equiv_iff_eq ρ hind).1 h

/-- **The squares of the dimensions of the simple representations add up to the order of the
group**, for the chosen representatives of the simple classes. -/
theorem sum_finrank_repr_sq [Fintype (SimpleClasses (FDRep k G))] :
    ∑ S : SimpleClasses (FDRep k G), Module.finrank k S.repr ^ 2 = Nat.card G := by
  have : Finite G := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne _)
  have (S : SimpleClasses (FDRep k G)) : _root_.Representation.IsIrreducible S.repr.ρ :=
    FDRep.isIrreducible_of_simple _
  refine sum_finrank_sq_eq_card (fun S : SimpleClasses (FDRep k G) ↦ S.repr.ρ) (fun S T h ↦ ?_)
    (natCard_simpleClasses k G)
  exact not_nonempty_iff.1 fun e ↦
    h ((SimpleClasses.eq_iff_nonempty_iso S T).2 (nonempty_fdRepIso_iff.2 e))

end FDRep

end TauCeti
