/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Abelian
public import TauCeti.CategoryTheory.Monoidal.Center.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Center.Simple
public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim
public import TauCeti.RepresentationTheory.FDRep.FrobeniusPerron
public import TauCeti.RepresentationTheory.FDRep.Pivotal
import TauCeti.CategoryTheory.Monoidal.Center.FrobeniusPerron
import TauCeti.RepresentationTheory.FDRep.GlobalDimension
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The Drinfeld centre of the representations of a finite group is finite semisimple

Let `k` be an algebraically closed field and `G` a finite group whose order is invertible in `k`.
Then `FDRep k G` is a fusion category of nonzero global dimension `|G|`, so its Drinfeld centre is
finite semisimple, with finitely many simple objects up to isomorphism. The squares of their
dimensions, with one representative for every isomorphism class, add up to `|G|²`, as natural
numbers and in every characteristic allowed: the Frobenius–Perron dimension of an object of the
centre is the dimension of its underlying vector space, and the Frobenius–Perron dimension of the
centre of a fusion category is the square of that of the category.

The condition on the order is stated as `NeZero (Nat.card G : k)`, which implies that `G` is finite.

## Main results

* `TauCeti.CategoryTheory.Center.fdRep_isFiniteSemisimpleCategory`: the centre is finite semisimple.
* `TauCeti.CategoryTheory.Center.fdRep_finite_simpleClasses`: it has finitely many simple objects up
  to isomorphism.
* `CategoryTheory.Center.fdRep_frobeniusPerronDim_eq_finrank`: the Frobenius–Perron dimension of an
  object of the centre is the dimension of the underlying vector space.
* `TauCeti.CategoryTheory.Center.fdRep_sum_finrank_repr_sq`: the squares of the dimensions of the
  simple objects of the centre, one for every isomorphism class, add up to `|G|²`.
* `TauCeti.CategoryTheory.Center.fdRep_globalDim_eq_smul`: the global dimension of the centre is
  `|G|²`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§4.5, 7.16
-/

public section

open CategoryTheory MonoidalCategory Module TauCeti

universe w u v

variable (k : Type u) (G : Type v) [Field k] [Group G] [IsAlgClosed k] [NeZero (Nat.card G : k)]

namespace TauCeti.CategoryTheory.Center

open _root_.CategoryTheory

/-- **The Drinfeld centre of the representations of a finite group is finite semisimple**, over an
algebraically closed field in which the order of the group is invertible. -/
instance fdRep_isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory (Center (FDRep k G)) := by
  have := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  let _ := Fintype.ofFinite (SimpleClasses (FDRep k G))
  refine Center.isFiniteSemisimpleCategory_of_globalDim_ne_zero k ?_
  rw [TauCeti.FDRep.globalDim_eq_smul]
  exact smul_ne_zero (NeZero.ne _) (id_ne_zero _)

/-- The Drinfeld centre of the representations of a finite group has finitely many simple
objects up to isomorphism. -/
instance fdRep_finite_simpleClasses : Finite (SimpleClasses (Center (FDRep k G))) :=
  have := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  Center.finite_simpleClasses k

end TauCeti.CategoryTheory.Center

variable {G} in
/-- The Frobenius–Perron dimension of an object of the Drinfeld centre is the dimension of the
underlying vector space. -/
@[simp]
theorem CategoryTheory.Center.fdRep_frobeniusPerronDim_eq_finrank
    [EssentiallySmall.{w} (Center (FDRep k G))] (Z : Center (FDRep k G)) :
    frobeniusPerronDim.{w} k Z = finrank k Z.1 := by
  have := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  have := essentiallySmallSelf.{0} (FDRep k G)
  rw [← _root_.FDRep.frobeniusPerronDim_eq_finrank]
  exact ((Center.forget (FDRep k G)).frobeniusPerronDim_obj Z).symm

namespace TauCeti.CategoryTheory.Center

open _root_.CategoryTheory

/-- **The squares of the dimensions of the simple objects of the Drinfeld centre add up to
`|G|²`**, with one representative for every isomorphism class of simple objects. -/
theorem fdRep_sum_finrank_repr_sq [Fintype (SimpleClasses (Center (FDRep k G)))] :
    ∑ S : SimpleClasses (Center (FDRep k G)), finrank k S.repr.1 ^ 2 = Nat.card G ^ 2 := by
  have := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  let _ := Fintype.ofFinite (SimpleClasses (FDRep k G))
  have := essentiallySmallSelf.{0} (FDRep k G)
  have := essentiallySmallSelf.{0} (Center (FDRep k G))
  have h := frobeniusPerronGlobalDim_center k (FDRep k G)
  rw [TauCeti.FDRep.frobeniusPerronGlobalDim_eq_natCard, frobeniusPerronGlobalDim_def] at h
  simp only [Center.fdRep_frobeniusPerronDim_eq_finrank] at h
  exact_mod_cast h

/-- **The global dimension of the Drinfeld centre is `|G|²`**, as a scalar endomorphism of the
unit. -/
@[simp]
theorem fdRep_globalDim_eq_smul [Fintype (SimpleClasses (Center (FDRep k G)))] :
    globalDim (Center (FDRep k G)) =
      (Nat.card G : k) ^ 2 • 𝟙 (𝟙_ (Center (FDRep k G))) := by
  have := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  let _ := Fintype.ofFinite (SimpleClasses (FDRep k G))
  ext : 1
  rw [Center.globalDim_f k]
  simp [smul_smul, sq]
  -- By definition, the underlying object of the unit of the centre is the unit.
  rfl

end TauCeti.CategoryTheory.Center
