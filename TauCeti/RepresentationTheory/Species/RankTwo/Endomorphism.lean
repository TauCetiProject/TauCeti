/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.Survival
import TauCeti.Algebra.Category.FGModuleCat.End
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

/-- The endomorphism ring of an indecomposable at position `k` is the opposite
of the target division ring of the `k`th right dual. -/
theorem nonempty_ringEquiv_end_mulOpposite_left_rightDualIterate
    {X : Comma (M.tensorFunctor h) (𝟭 _)}
    (hX : Indecomposable X) (k : ℕ)
    (hk : k = (indecomposableIndexEquiv h hf (toSkeleton ⟨X, hX⟩)).val) :
    Nonempty (End X ≃+* (rightDual^[k] M).leftᵐᵒᵖ) := by
  obtain ⟨e⟩ := nonempty_iso_atSink_rightDualReflection_obj h hf hX k hk
  have he := (forall_lt_epi_rightDualReflection_obj_iff h hf hX k).mpr hk.le
  let N := rightDual^[k] M
  have hd := finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf
  let F := N.tensorFunctor (hd k).1
  let S := atSink F (of N.left N.left)
  have hz : IsZero S.left := by rw [atSink_left]; exact isZero_zero _
  have hb : Function.Bijective ((snd F (𝟭 _)).mapEndRingHom S) := by
    rw [Functor.mapEndRingHom_bijective_iff]
    exact snd_map_bijective_of_isInitial hz.isInitial (F.map_isZero hz).isInitial
  -- Use the zeroth dual as the source for typeclass inference on the endomorphism ring.
  let X₀ : Comma ((rightDual^[0] M).tensorFunctor (hd 0).1) (𝟭 _) := X
  refine ⟨(rightDualReflectionEndEquiv hd k X₀ he).trans (e.endRingEquiv.trans
    ((RingEquiv.ofBijective _ hb).trans ?_))⟩
  rw [snd_obj, atSink_right]
  -- The carrier of the regular object is the division ring itself.
  exact (FGModuleCat.endRingEquiv (of N.left N.left)).trans (RingEquiv.moduleEndSelf N.left).symm

/-- At the last position one obtains the original source division ring. -/
theorem nonempty_ringEquiv_right_left_rightDualIterate (k : ℕ)
    (hk : k + 1 = Nat.card (M.IndecomposableClasses h)) :
    Nonempty (M.right ≃+* (rightDual^[k] M).left) := by
  have hf := Nat.finite_of_card_ne_zero (hk.symm.trans_ne (Nat.succ_ne_zero _))
  let F := M.tensorFunctor h
  let X : Comma F (𝟭 _) := ⟨of M.right M.right, 0, 0⟩
  have hX : Indecomposable X :=
    indecomposable_of_epi_of_left_regular (F := F) (0 : F.obj (of M.right M.right) ⟶ 0)
  have hi := indecomposableIndexEquiv_add_one_eq_card_of_dimensionVector_eq_source h hf hX
    (by simp [X, Prod.ext_iff])
  obtain ⟨e⟩ := nonempty_ringEquiv_end_mulOpposite_left_rightDualIterate
    h hf hX k (Nat.succ.inj (hk.trans hi.symm))
  have hz : IsZero X.right := isZero_zero _
  have hb : Function.Bijective ((fst F (𝟭 _)).mapEndRingHom X) := by
    rw [Functor.mapEndRingHom_bijective_iff]
    exact fst_map_bijective_of_isTerminal hz.isTerminal hz.isTerminal
  -- Project the source simple to its regular left module.
  let a := (RingEquiv.moduleEndSelf M.right).trans
    (FGModuleCat.endRingEquiv (of M.right M.right)).symm
  exact ⟨RingEquiv.unop (a.trans ((RingEquiv.ofBijective _ hb).symm.trans e))⟩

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
