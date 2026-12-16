/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.ProjectivePresentation.Map
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Induced.Lift
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Induced.Tower

/-!
# Shifted Yoneda multiplication on syzygies

The representative of the first class lifts along the tower by acting on the
homogeneous generators and retaining the right suffix. The second representative
evaluates the lifted map after `q` steps. Theorem `diagonalEquiv_comp_shift`
expresses the product as a single representative in total weight `p + q`.

Adapted from an earlier unpublished formalization by The Tau Ceti contributors.
The convention here uses right modules and composes in chronological order, as in
the degree-two calculation in `Koszul.Yoneda.Comparison`.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open CategoryTheory CategoryTheory.Abelian GradedModuleCat ProjectivePresentationChain
open scoped FirstLetter

universe w u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "C" => GradedModuleCat G.opposite.piece
local notation "H" => G.rightAugmentationModule

/-- Identify shifts first by `q` and then by `p` with the single shift by `p + q`. -/
def totalShift (p q : ℕ) : ((H).shiftObj q).shiftObj p ≅ (H).shiftObj (p + q : ℕ) :=
  ((shiftFunctorAddIso G.opposite.piece q p).app H) ≪≫
    eqToIso (congrArg (H).shiftObj (by omega : (q : ℤ) + p = ↑(p + q)))

/-- Combining the two shifts preserves the underlying vectors. -/
@[simp↓] theorem totalShift_apply (p q : ℕ) (x : H) :
    (totalShift G p q).hom.hom x = x := by
  simp only [totalShift, Iso.trans_hom, Iso.app_hom, GradedModuleCat.hom_comp,
    LinearMap.comp_apply, eqToIso.hom, hom_shiftFunctorAddIso_hom_app, LinearMap.id_apply]
  exact LinearMap.congr_fun
    (hom_eqToHom_shiftObj G.opposite.piece H (by omega : (q : ℤ) + p = ↑(p + q))) x

variable (h : G.IsRightKoszul) [IsSemisimpleRing (G.piece 0)] (p : ℕ)

local notation "T" => tower G h
local notation "F" => shiftFunctor (𝒜 := G.opposite.piece) (p : ℤ)

/-- The length-`q` tail of the tower starting at the `p`th syzygy. -/
private def tail : (q : ℕ) → ProjectivePresentationChain C q (T p).obj (T (p + q)).obj
  | 0 => .nil _
  | q + 1 =>
    .snoc (tail q) (shortExact_kernelι ((T (p + q)).projection G)
      ((GradedModuleCat.epi_iff_surjective _).1 inferInstance)) ((T (p + q)).projective_induced G)

private theorem append_tail (q : ℕ) :
    (T p).chain.append (tail G h p q) = (T (p + q)).chain := by
  induction q with
  | zero => exact append_nil (T p).chain
  | succ q ih =>
    -- The final object of the tail reduces to the kernel in the successor stage.
    erw [tail, append_snoc, ih]
    exact (tower_chain_succ G h (p + q)).symm

/-- Lift a representative in degree `p` through `q` successive presentations. -/
def liftRepresentative (f : (T p).obj ⟶ (H).shiftObj p) :
    (q : ℕ) → (T (p + q)).obj ⟶ (F).obj (T q).obj
  | 0 => f
  | q + 1 => (liftDiagram G (p + q : ℕ) q p (by omega) (liftRepresentative f q)).τ₁

@[simp] theorem liftRepresentative_zero (f : (T p).obj ⟶ (H).shiftObj p) :
    liftRepresentative G h p f 0 = f := (rfl)

theorem liftRepresentative_succ (f : (T p).obj ⟶ (H).shiftObj p) (q : ℕ) :
    liftRepresentative G h p f (q + 1) =
      (liftDiagram G (p + q : ℕ) q p (by omega) (liftRepresentative G h p f q)).τ₁ := (rfl)

private theorem liftRepresentative_ladder (f : (T p).obj ⟶ (H).shiftObj p) (q : ℕ) :
    Ladder (tail G h p q) ((T q).chain.mapExact F) f (liftRepresentative G h p f q) := by
  -- Mapping the chain uses the head and the successive kernels as its endpoint objects.
  induction q with
  | zero =>
    erw [tail, liftRepresentative_zero, tower_chain_zero, mapExact_nil]
    exact .nil f
  | succ q ih =>
    erw [tail, liftRepresentative_succ, tower_chain_succ, mapExact_snoc]
    refine .snoc (liftDiagram G (p + q : ℕ) q p (by omega) (liftRepresentative G h p f q)) ?_
    rw [liftDiagram_τ₃]
    exact ih

variable [HasExt.{w} (GradedModuleCat.{u} G.opposite.piece)]

/-- The Yoneda product evaluates a shifted representative after the iterated lift.
The second class can take values in any graded module. -/
theorem boundary_comp_shift (f : (T p).obj ⟶ (H).shiftObj p) (q : ℕ)
    {Y : C} (g : (T q).obj ⟶ Y) :
    ((T p).chain.boundary f).comp (((T q).chain.boundary g).mapExactFunctor F) rfl =
      (T (p + q)).chain.boundary (liftRepresentative G h p f q ≫ (F).map g) := by
  rw [mapExact_boundary, boundary_comp_of_ladder _ (liftRepresentative_ladder G h p f q),
    append_tail]

/-- Under the diagonal equivalences, `f` acts first and `g` second. This includes
degree zero in either argument and combines the two shifts into a single shift. -/
theorem diagonalEquiv_comp_shift (f : (T p).obj ⟶ (H).shiftObj p)
    (q : ℕ) (g : (T q).obj ⟶ (H).shiftObj q) :
    ((diagonalEquiv G h p f).comp ((diagonalEquiv G h q g).mapExactFunctor F) rfl).comp
        (Ext.mk₀ (totalShift G p q).hom) (add_zero _) =
      diagonalEquiv G h (p + q)
        (liftRepresentative G h p f q ≫ (F).map g ≫ (totalShift G p q).hom) := by
  simp only [diagonalEquiv_apply, boundary_comp_shift, boundary_comp_mk₀, Category.assoc]

end TauCeti.InternalGrading.RightInduced
