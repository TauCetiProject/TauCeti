/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim
public import TauCeti.CategoryTheory.Simple.Classes
public import TauCeti.RepresentationTheory.FDRep.Pivotal
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The global dimension of the representations of a finite group

Let `k` be an algebraically closed field and `G` a finite group whose order is invertible in `k`.
This file restates two results on the irreducible representations of `G` for the chosen
representatives of the simple classes of the category `FDRep k G`: there are as many classes as
conjugacy classes of `G`, and the squares of the dimensions add up to the order of `G`. The
quantum dimension of a representation is its dimension, so the global dimension of `FDRep k G` is
the order of `G`.

The condition on the order is stated as `NeZero (Nat.card G : k)`, which implies that `G` is finite.

For `G = S₃` over `ℂ`, the simple objects have dimensions `1`, `1` and `2`, and the global dimension
is `1 + 1 + 4 = 6`.

## Main results

* `FDRep.natCard_simpleClasses`: the number of simple classes is the number of conjugacy classes.
* `FDRep.sum_finrank_repr_sq`: the squares of the dimensions of the simple representations add up
  to the order of the group, as natural numbers and in every characteristic allowed.
* `FDRep.globalDim_eq_smul`: the global dimension is the order of the group.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §2.4 and §2.5.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.21.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace FDRep

universe u v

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
    (fun X _ ↦ ?_) fun i j ⟨e⟩ ↦ ?_)).symm
  · have := isIrreducible_of_simple X
    obtain ⟨i, ⟨e⟩⟩ := ClassFunction.exists_nonempty_equiv ρ hind rfl X.ρ
    exact ⟨i, ⟨eqToIso (of_ρ_eq_self X).symm ≪≫ e.toFDRepIso⟩⟩
  · by_contra h
    have e' := isoToEquiv e
    rw [of_ρ', of_ρ'] at e'
    exact (hind h).false e'

/-- **The squares of the dimensions of the simple representations add up to the order of the
group**, for the chosen representatives of the simple classes. -/
theorem sum_finrank_repr_sq [Fintype (SimpleClasses (FDRep k G))] :
    ∑ S : SimpleClasses (FDRep k G), Module.finrank k S.repr ^ 2 = Nat.card G := by
  have : Finite G := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne _)
  have (S : SimpleClasses (FDRep k G)) : Representation.IsIrreducible S.repr.ρ :=
    isIrreducible_of_simple _
  refine sum_finrank_sq_eq_card (fun S : SimpleClasses (FDRep k G) ↦ S.repr.ρ) (fun S T h ↦ ?_)
    (natCard_simpleClasses k G)
  refine ⟨fun e ↦ h ((SimpleClasses.eq_iff_nonempty_iso S T).2 ⟨?_⟩)⟩
  exact eqToIso (of_ρ_eq_self S.repr).symm ≪≫ e.toFDRepIso ≪≫ eqToIso (of_ρ_eq_self T.repr)

/-- **The global dimension of the category of representations is the order of the group**, as a
scalar endomorphism of the trivial representation. The pivotal structure is the standard one; by
`TauCeti.globalDim_pivotalCategory_eq` the global dimension does not depend on it. -/
theorem globalDim_eq_smul [Fintype (SimpleClasses (FDRep k G))] :
    globalDim (FDRep k G) = (Nat.card G : k) • 𝟙 (𝟙_ (FDRep k G)) := by
  simp only [globalDim_eq_sum_quantumDim_comp_quantumDim, quantumDim_eq_smul, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, smul_smul, ← Finset.sum_smul, ← sum_finrank_repr_sq k G,
    Nat.cast_sum, Nat.cast_mul, sq]

end FDRep
