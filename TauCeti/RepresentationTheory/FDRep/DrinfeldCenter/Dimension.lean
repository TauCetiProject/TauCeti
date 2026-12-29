/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Abelian
public import TauCeti.CategoryTheory.Monoidal.Center.Pivotal
public import TauCeti.CategoryTheory.Monoidal.Center.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Center.Simple
public import TauCeti.CategoryTheory.Monoidal.Pivotal.GlobalDim
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
public import TauCeti.RepresentationTheory.FDRep.Pivotal
public import TauCeti.RepresentationTheory.FDRep.Semisimple
import TauCeti.CategoryTheory.Monoidal.Center.FrobeniusPerron
import TauCeti.CategoryTheory.Monoidal.Center.Semisimple
import TauCeti.RepresentationTheory.FDRep.GlobalDimension
import TauCeti.RepresentationTheory.FDRep.SimpleClasses
import TauCeti.RepresentationTheory.RepresentationRing.Finrank
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The Drinfeld centre of the representations of a finite group is finite semisimple

Let `k` be an algebraically closed field and `G` a finite group whose order is invertible in `k`.
Then `FDRep k G` is a fusion category of nonzero global dimension `|G|`, so its Drinfeld centre is
finite semisimple. The squares of the dimensions of the simple objects of the centre add up to
`|G|²`, as natural numbers and in every characteristic allowed: the Frobenius–Perron dimension of a
representation is its dimension, and the Frobenius–Perron dimension of the centre of a fusion
category is the square of that of the category.

The condition on the order is stated as `NeZero (Nat.card G : k)`, which implies that `G` is finite.

## Main results

* `FDRep.frobeniusPerronDim_eq_finrank`: the Frobenius–Perron dimension of a representation
  is its dimension.
* `CategoryTheory.Center.fdRep_isFiniteSemisimpleCategory`: the centre is finite semisimple.
* `CategoryTheory.Center.fdRep_frobeniusPerronDim_eq_finrank`: the Frobenius–Perron dimension of an
  object of the centre is the dimension of the underlying vector space.
* `CategoryTheory.Center.fdRep_sum_finrank_repr_sq`: the squares of the dimensions of the simple
  objects of the centre add up to `|G|²`.
* `CategoryTheory.Center.fdRep_globalDim_eq_smul`: the global dimension of the centre is `|G|²`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§4.5, 7.16
-/

public section

open CategoryTheory MonoidalCategory Module

universe w u v

/-- The trivial representation is simple. -/
instance FDRep.simple_tensorUnit {k : Type u} {G : Type v} [Field k] [Monoid G] :
    Simple (𝟙_ (FDRep k G)) := by
  rw [FDRep.simple_iff_isIrreducible]
  -- The unit is the field `k` with the trivial action.
  exact Representation.isIrreducible_of_finrank_eq_one _ (finrank_self k)

section

variable (k : Type u) {G : Type v} [Field k] [Group G] [IsAlgClosed k] [NeZero (Nat.card G : k)]

open TauCeti

/-- **The Frobenius–Perron dimension of a representation is its dimension.** -/
@[simp]
theorem FDRep.frobeniusPerronDim_eq_finrank [EssentiallySmall.{w} (FDRep k G)]
    [Finite (SimpleClasses (FDRep k G))] (X : FDRep k G) :
    frobeniusPerronDim.{w} k X = finrank k X := by
  -- The representation ring is formed in the universe `max u v`.
  have hw : frobeniusPerronDim.{w} k ((𝟭 (FDRep k G)).obj X) = frobeniusPerronDim.{max u v} k X :=
    Functor.frobeniusPerronDim_obj.{max u v, u, u, max (u + 1) v, w} (𝟭 (FDRep k G)) X
  refine hw.trans ?_
  have h : (Int.castRingHom ℝ).comp (repRingFinrank k G) =
      SplitK0.frobeniusPerronChar.{max u v} k (FDRep k G) :=
    SplitK0.eq_frobeniusPerronChar k fun S ↦ by simp [SplitK0.simpleBasis_apply]
  rw [← SplitK0.frobeniusPerronChar_of, ← h]
  simp

variable (G) in
/-- The Frobenius–Perron dimension of the category of representations is the order of the group. -/
@[simp]
theorem TauCeti.FDRep.frobeniusPerronGlobalDim_eq_natCard [EssentiallySmall.{w} (FDRep k G)]
    [Fintype (SimpleClasses (FDRep k G))] :
    frobeniusPerronGlobalDim.{w} k (FDRep k G) = Nat.card G := by
  simp only [frobeniusPerronGlobalDim_def, _root_.FDRep.frobeniusPerronDim_eq_finrank]
  exact_mod_cast TauCeti.FDRep.sum_finrank_repr_sq k G

end

namespace CategoryTheory.Center

open TauCeti

variable (k : Type u) (G : Type v) [Field k] [Group G]

section

variable {k G}

/-- Isomorphic objects of the Drinfeld centre have the same dimension. -/
theorem fdRep_finrank_eq_of_iso {X Y : Center (FDRep k G)} (e : X ≅ Y) :
    finrank k X.1 = finrank k Y.1 :=
  (FDRep.isoToLinearEquiv ((Center.forget _).mapIso e)).finrank_eq

/-- Simple objects of the Drinfeld centre have positive dimension. -/
theorem fdRep_finrank_pos (X : Center (FDRep k G)) [Simple X] : 0 < finrank k X.1 := by
  refine Nat.pos_of_ne_zero fun h ↦ id_ne_zero X (Center.Hom.ext ?_)
  have := finrank_zero_iff.1 h
  ext x
  exact Subsingleton.elim (α := X.1) _ _

end

variable [IsAlgClosed k] [NeZero (Nat.card G : k)]

/-- **The Drinfeld centre of the representations of a finite group is finite semisimple**, over an
algebraically closed field in which the order of the group is invertible. -/
instance fdRep_isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory (Center (FDRep k G)) := by
  have := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  let _ := Fintype.ofFinite (SimpleClasses (FDRep k G))
  refine isFiniteSemisimpleCategory_of_globalDim_ne_zero k ?_
  rw [TauCeti.FDRep.globalDim_eq_smul]
  exact smul_ne_zero (NeZero.ne _) (id_ne_zero _)

/-- The Drinfeld centre of the representations of a finite group has finitely many simple
objects. -/
instance fdRep_finite_simpleClasses : Finite (SimpleClasses (Center (FDRep k G))) :=
  have := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  finite_simpleClasses k

variable {G} in
/-- The Frobenius–Perron dimension of an object of the Drinfeld centre is the dimension of the
underlying vector space. -/
@[simp]
theorem fdRep_frobeniusPerronDim_eq_finrank [EssentiallySmall.{w} (Center (FDRep k G))]
    (Z : Center (FDRep k G)) : frobeniusPerronDim.{w} k Z = finrank k Z.1 := by
  have := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  rw [← _root_.FDRep.frobeniusPerronDim_eq_finrank]
  exact ((forget (FDRep k G)).frobeniusPerronDim_obj Z).symm

/-- **The squares of the dimensions of the simple objects of the Drinfeld centre add up to
`|G|²`**, for the chosen representatives of the simple classes. -/
theorem fdRep_sum_finrank_repr_sq [Fintype (SimpleClasses (Center (FDRep k G)))] :
    ∑ S : SimpleClasses (Center (FDRep k G)), finrank k S.repr.1 ^ 2 = Nat.card G ^ 2 := by
  have := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : k))
  let _ := Fintype.ofFinite (SimpleClasses (FDRep k G))
  have := essentiallySmallSelf.{0} (FDRep k G)
  have := essentiallySmallSelf.{0} (Center (FDRep k G))
  have h := frobeniusPerronGlobalDim_center k (FDRep k G)
  rw [TauCeti.FDRep.frobeniusPerronGlobalDim_eq_natCard, frobeniusPerronGlobalDim_def] at h
  simp only [fdRep_frobeniusPerronDim_eq_finrank] at h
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
  rw [globalDim_f k, TauCeti.FDRep.globalDim_eq_smul, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, smul_smul, smul_f, id_f, sq]
  -- By definition, the underlying object of the unit of the centre is the unit.
  rfl

end CategoryTheory.Center
