/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
public import TauCeti.RepresentationTheory.FDRep.Rigid
public import TauCeti.RepresentationTheory.FDRep.Semisimple
public import TauCeti.RepresentationTheory.FDRep.Unit
import TauCeti.RepresentationTheory.FDRep.SimpleClasses
import TauCeti.RepresentationTheory.RepresentationRing.Finrank

/-!
# Frobenius–Perron dimensions of the representations of a finite group

Let `k` be an algebraically closed field and `G` a finite group whose order is invertible in `k`,
so that `FDRep k G` is a fusion category. The Frobenius–Perron dimension of a representation is its
dimension: the dimension is a ring homomorphism on the representation ring which is nonnegative on
the simple classes, and there is only one such homomorphism to `ℝ`. Hence the Frobenius–Perron
dimension of the category is the order of `G`.

The condition on the order is stated as `NeZero (Nat.card G : k)`, which implies that `G` is finite.

## Main results

* `FDRep.frobeniusPerronDim_eq_finrank`: the Frobenius–Perron dimension of a representation is its
  dimension.
* `TauCeti.FDRep.frobeniusPerronGlobalDim_eq_natCard`: the Frobenius–Perron dimension of
  `FDRep k G` is the order of `G`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §4.5
-/

public section

open CategoryTheory Module TauCeti

universe w u v

variable (k : Type u) {G : Type v} [Field k] [Group G] [IsAlgClosed k] [NeZero (Nat.card G : k)]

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
