/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.RankTwo.Survival
import TauCeti.Algebra.Category.FGModuleCat.Vertex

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
  have hd := finiteLeft_and_finiteRight_rightDualIterate_of_finite_indecomposable h hf
  -- Use the zeroth dual as the source for typeclass inference on the endomorphism ring.
  let X₀ : Comma ((rightDual^[0] M).tensorFunctor (hd 0).1) (𝟭 _) := X
  exact ⟨(rightDualReflectionEndEquiv hd k X₀ he).trans
    (e.endRingEquiv.trans (sinkEnd ((rightDual^[k] M).tensorFunctor (hd k).1)).symm)⟩

/-- At the last position one obtains the original source division ring. -/
theorem nonempty_ringEquiv_right_left_rightDualIterate (k : ℕ)
    (hk : k + 1 = Nat.card (M.IndecomposableClasses h)) :
    Nonempty (M.right ≃+* (rightDual^[k] M).left) := by
  have hf := Nat.finite_of_card_ne_zero (hk.symm.trans_ne (Nat.succ_ne_zero _))
  have hX := indecomposable_regularAtSource (M.tensorFunctor h)
  have hi := indecomposableIndexEquiv_add_one_eq_card_of_dimensionVector_eq_source h hf hX
    (dimensionVector_regularAtSource (M.tensorFunctor h))
  obtain ⟨e⟩ := nonempty_ringEquiv_end_mulOpposite_left_rightDualIterate
    h hf hX k (Nat.succ.inj (hk.trans hi.symm))
  exact ⟨RingEquiv.unop ((sourceEnd (M.tensorFunctor h)).trans e)⟩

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
