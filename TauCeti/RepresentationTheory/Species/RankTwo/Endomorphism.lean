/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.Survival
public import TauCeti.Algebra.Category.FGModuleCat.End
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.CategoryTheory.Comma.Projection

/-!
# Vertex division rings from reflected indecomposables

An indecomposable of index `k` reaches the sink of the `k`th dual without
changing its endomorphism ring. The endomorphisms of a regular left module
act by right multiplication. Comparing the two descriptions for the source
simple identifies the two vertex division rings when the class count is odd.

This supplies the division-ring part of the necessity argument for Dowbor,
Ringel and Simson, *Hereditary artinian rings of finite representation type*,
LNM 832 (1980), Proposition 1, p. 233. It does not identify the bimodule actions.
-/

public section

open CategoryTheory Comma Limits ZeroObject FGModuleCat

universe u

namespace TauCeti.Species.Arrow

variable {M : Arrow.{u}} (h : M.FiniteLeft) (hf : Finite (M.IndecomposableClasses h))

noncomputable section

/-- The representation supported at the source with its regular module. -/
abbrev sourceObj : Comma (M.tensorFunctor h) (𝟭 _) :=
  ⟨of M.right M.right, 0, 0⟩

/-- The regular object at the source is indecomposable. -/
theorem indecomposable_sourceObj : Indecomposable (sourceObj h) :=
  indecomposable_of_epi_of_left_regular (F := M.tensorFunctor h)
    (0 : (M.tensorFunctor h).obj (of M.right M.right) ⟶ 0)

@[simp]
theorem dimensionVector_sourceObj : (sourceObj h).dimensionVector = (1, 0) := by
  simp [sourceObj, Prod.ext_iff]

instance : Epi (sourceObj h).hom :=
  -- The structure map of the source object has zero target.
  inferInstanceAs (Epi (0 : (M.tensorFunctor h).obj (of M.right M.right) ⟶ 0))

private def sourceProjection :
    End (sourceObj h) ≃+* End (of M.right M.right) := by
  have hz : IsZero (sourceObj h).right := isZero_zero _
  refine RingEquiv.ofBijective ((fst (M.tensorFunctor h) (𝟭 _)).mapEndRingHom (sourceObj h)) ?_
  rw [Functor.mapEndRingHom_bijective_iff]
  exact fst_map_bijective_of_isTerminal hz.isTerminal hz.isTerminal

/-- Source scalars act by right multiplication at the source. -/
def sourceEnd : M.rightᵐᵒᵖ ≃+* End (sourceObj h) :=
  (regularEnd M.right).trans (sourceProjection h).symm

@[simp]
theorem sourceEnd_left (b : M.rightᵐᵒᵖ) :
    (sourceEnd h b).asHom.left = (regularEnd M.right b).asHom := by
  simpa only [sourceEnd, RingEquiv.trans_apply, sourceProjection, RingEquiv.ofBijective_apply,
    Functor.mapEndRingHom_apply_asHom, fst_map] using
      congrArg End.asHom ((sourceProjection h).apply_symm_apply (regularEnd M.right b))

@[simp]
theorem sourceEnd_symm_apply (f : End (sourceObj h)) :
    (sourceEnd h).symm f = MulOpposite.op (f.asHom.left.hom.hom 1) := by
  rw [sourceEnd, RingEquiv.symm_trans_apply, RingEquiv.symm_symm, regularEnd_symm_apply,
    sourceProjection, RingEquiv.ofBijective_apply, Functor.mapEndRingHom_apply_asHom, fst_map]

private def sinkProjection :
    End (atSink (M.tensorFunctor h) (of M.left M.left)) ≃+* End (of M.left M.left) := by
  let F := M.tensorFunctor h
  let X := atSink F (of M.left M.left)
  have hz : IsZero X.left := isZero_zero _
  refine RingEquiv.ofBijective ((snd F (𝟭 _)).mapEndRingHom X) ?_
  rw [Functor.mapEndRingHom_bijective_iff]
  exact snd_map_bijective_of_isInitial hz.isInitial (F.map_isZero hz).isInitial

/-- Sink scalars act by right multiplication at the sink. -/
def sinkEnd : M.leftᵐᵒᵖ ≃+* End (atSink (M.tensorFunctor h) (of M.left M.left)) :=
  (regularEnd M.left).trans (sinkProjection h).symm

@[simp]
theorem sinkEnd_right (a : M.leftᵐᵒᵖ) :
    (sinkEnd h a).asHom.right = (regularEnd M.left a).asHom := by
  simpa only [sinkEnd, RingEquiv.trans_apply, sinkProjection, RingEquiv.ofBijective_apply,
    Functor.mapEndRingHom_apply_asHom, snd_map] using
      congrArg End.asHom ((sinkProjection h).apply_symm_apply (regularEnd M.left a))

@[simp]
theorem sinkEnd_symm_apply (f : End (atSink (M.tensorFunctor h) (of M.left M.left))) :
    (sinkEnd h).symm f = MulOpposite.op (f.asHom.right.hom.hom (1 : M.left)) := by
  rw [sinkEnd, RingEquiv.symm_trans_apply, RingEquiv.symm_symm, regularEnd_symm_apply,
    sinkProjection, RingEquiv.ofBijective_apply, Functor.mapEndRingHom_apply_asHom, snd_map]

end

/-- The endomorphism ring of an indecomposable at position `k` is the opposite
of the target division ring of the `k`th right dual. -/
theorem nonempty_ringEquiv_end_mulOpposite_left_rightDualIterate
    {X : Comma (M.tensorFunctor h) (𝟭 _)}
    (hX : Indecomposable X) (k : ℕ)
    (hk : k = (indecomposableIndexEquiv h hf (toSkeleton ⟨X, hX⟩)).val) :
    Nonempty (End X ≃+* (rightDual^[k] M).leftᵐᵒᵖ) := by
  obtain ⟨e⟩ := nonempty_iso_atSink_rightDualReflection_obj h hf hX k hk
  have he := (forall_lt_epi_rightDualReflection_obj_iff h hf hX k).mpr hk.le
  have hd := finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf
  -- Use the zeroth dual as the source for typeclass inference on the endomorphism ring.
  let X₀ : Comma ((rightDual^[0] M).tensorFunctor (hd 0).1) (𝟭 _) := X
  exact ⟨(rightDualReflectionEndEquiv hd k X₀ he).trans
    (e.endRingEquiv.trans (sinkEnd (hd k).1).symm)⟩

/-- At the last position one obtains the original source division ring. -/
theorem nonempty_ringEquiv_right_left_rightDualIterate (k : ℕ)
    (hk : k + 1 = Nat.card (M.IndecomposableClasses h)) :
    Nonempty (M.right ≃+* (rightDual^[k] M).left) := by
  have hf := Nat.finite_of_card_ne_zero (hk.symm.trans_ne (Nat.succ_ne_zero _))
  have hX := indecomposable_sourceObj h
  have hi := indecomposableIndexEquiv_add_one_eq_card_of_dimensionVector_eq_source h hf hX
    (dimensionVector_sourceObj h)
  obtain ⟨e⟩ := nonempty_ringEquiv_end_mulOpposite_left_rightDualIterate
    h hf hX k (Nat.succ.inj (hk.trans hi.symm))
  exact ⟨RingEquiv.unop ((sourceEnd h).trans e)⟩

/-- If the number of indecomposable classes is odd, the two vertex division rings
are isomorphic. No isomorphism of bimodules is assumed. -/
theorem nonempty_ringEquiv_right_left_of_odd_card
    (ho : Odd (Nat.card (M.IndecomposableClasses h))) :
    Nonempty (M.right ≃+* M.left) := by
  obtain ⟨n, hn⟩ := ho
  obtain ⟨e⟩ := nonempty_ringEquiv_right_left_rightDualIterate h (2 * n) hn.symm
  suffices he : Nonempty ((rightDual^[2 * n] M).left ≃+* M.left) from
    he.map fun f ↦ e.trans f
  clear hn e
  induction n with
  | zero => exact ⟨RingEquiv.refl _⟩
  | succ n ih =>
    -- Two successive duals restore the vertex rings definitionally.
    rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih

end TauCeti.Species.Arrow
