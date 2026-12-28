/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Pullback
import Mathlib.Topology.DenseEmbedding

/-!
# Detecting continuous classes on a dense subgroup

A primitive for a crossed homomorphism is a single vector. If it works on a
dense subgroup, continuity carries the same identity to the whole monoid.
In degree two a primitive on the subgroup must additionally extend continuously.
-/

public noncomputable section

universe u v w

namespace TauCeti.ContCohomology

open _root_.groupCohomology

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] [T2Space M]
  {k H : Type w} [CommRing k] [Group H] {B : Rep k H}
  (f : H →* G) (p : M →+ B) (hp : ∀ h m, p (f h • m) = B.ρ h (p m))

theorem pullbackH1_injective (hf : DenseRange f) (hb : Function.Bijective p) :
    Function.Injective (pullbackH1 f p hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    rw [pullbackH1_mk, H1π_eq_zero_iff, H1pi_eq_zero_iff, mem_B1_iff]
    rintro ⟨b, e⟩
    obtain ⟨m, rfl⟩ := hb.surjective b
    refine ⟨m, ?_⟩
    have h : (fun g : G ↦ g • m - m) = z.val := by
      apply hf.equalizer ((continuous_id.smul continuous_const).sub continuous_const)
        (mem_Z1_iff.mp z.property).1
      funext g
      apply hb.injective
      change p (f g • m - m) = p (z.val (f g))
      rw [map_sub, hp]
      exact (congrFun e g).trans (pullbackZ1_apply f p hp z g)
    exact congrFun h

variable [ContinuousMul G]

/-- Vanishing can be checked on a dense image if the chosen primitive extends
continuously to the ambient monoid. -/
theorem H2pi_eq_zero_iff_on_dense (hf : DenseRange f) (z : Z2 G M) :
    (z : H2 G M) = 0 ↔ ∃ c : G → M, Continuous c ∧
      ∀ g h : H, f g • c (f h) - c (f (g * h)) + c (f g) = z.val (f g, f h) := by
  rw [H2pi_eq_zero_iff]
  constructor
  · intro hz
    obtain ⟨c, hc, e⟩ := mem_B2_iff'.mp hz
    exact ⟨c, hc, fun g h ↦ by rw [map_mul, e]⟩
  · rintro ⟨c, hc, e⟩
    refine mem_B2_iff.mpr ⟨c, hc, ?_⟩
    apply (hf.prodMap hf).equalizer (continuous_d1_apply hc) (mem_Z2_iff.mp z.property).1
    funext ⟨g, h⟩
    simpa only [Function.comp_apply, Prod.map_apply, d1_apply, map_mul] using e g h

end TauCeti.ContCohomology
