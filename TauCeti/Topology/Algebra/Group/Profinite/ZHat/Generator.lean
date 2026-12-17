/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Basic

/-!
# Prescribing the image of the profinite generator

An identification with the profinite integers can be adjusted to send a prescribed
topological generator to `TauCeti.zHat.gen`. This lets computations with that generator
apply to a specified Frobenius element.
-/

public section

open TauCeti

universe u

/-- A continuous isomorphism with the profinite integers can be chosen to send
the standard generator to any given topological generator. -/
theorem ContinuousMulEquiv.exists_apply_gen_eq_of_dense_zpowers
    {G : Type*} [Group G] [TopologicalSpace G]
    (e : G ≃ₜ* zHat.{u}) {g : G} (hg : Dense (Subgroup.zpowers g : Set G)) :
    ∃ φ : zHat.{u} ≃ₜ* G, φ zHat.gen = g := by
  have hd : Dense (Subgroup.zpowers (e.toMonoidHom g) : Set zHat.{u}) := by
    rw [← MonoidHom.map_zpowers e.toMonoidHom, Subgroup.coe_map]
    exact e.surjective.denseRange.dense_image e.continuous hg
  have hs := zHat.lift_surjective.{u} (e g)
    (Subgroup.dense_iff_topologicalClosure_eq_top.mp hd)
  -- A preimage of the generator gives an inverse multiplier by commutativity.
  obtain ⟨b, hb⟩ := hs zHat.gen
  rw [zHat.lift_comm] at hb
  have hi : Function.LeftInverse (zHat.lift b) (zHat.lift (e g) : zHat.{u} →ₜ* zHat.{u}) := by
    intro x
    rw [zHat.map_lift, hb, zHat.lift_gen_apply]
  have h : Function.Bijective (zHat.lift (e g) : zHat.{u} →ₜ* zHat.{u}) := ⟨hi.injective, hs⟩
  refine ⟨(zHat.liftContinuousMulEquiv (e g) h).symm.trans e.symm, ?_⟩
  exact (congrArg e.symm ((zHat.liftContinuousMulEquiv_symm_apply (e g) h zHat.gen).trans
    (zHat.lift_gen _))).trans (e.symm_apply_apply g)
