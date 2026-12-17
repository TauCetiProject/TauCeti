/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.SplitGrowth
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
public import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# The full contracting subgroup of a split element

The contraction group of `s` consists of the elements sent to the
identity by repeated conjugation by `s`. In split coordinates this is
the common zero set of the neutral and expanding coordinates.
-/

@[expose] public section

open Set Filter TauCeti.ContinuousAut MulAction
open scoped Topology

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Iterating conjugation is conjugation by the corresponding power. -/
theorem iterate_conj (s g : G) (n : ℕ) : (conj s)^[n] g = s ^ n * g * (s ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, conj_apply, pow_succ', mul_inv_rev]
    simp only [mul_assoc]

/-- The contracting horospherical subgroup of `s`. -/
def contractingSubgroup (s : G) : Subgroup G where
  carrier := {g | Tendsto (fun n ↦ (conj s)^[n] g) atTop (𝓝 1)}
  one_mem' := by
    -- Membership in the carrier means convergence under iterated conjugation.
    change Tendsto (fun n ↦ (conj s)^[n] 1) atTop (𝓝 1)
    simpa only [iterate_conj, mul_one, mul_inv_cancel] using
      (tendsto_const_nhds (x := (1 : G)) (f := (atTop : Filter ℕ)))
  mul_mem' := by
    intro x y hx hy
    change Tendsto (fun n ↦ (conj s)^[n] x) atTop (𝓝 1) at hx
    change Tendsto (fun n ↦ (conj s)^[n] y) atTop (𝓝 1) at hy
    have he (n : ℕ) : (conj s)^[n] (x * y) = (conj s)^[n] x * (conj s)^[n] y := by
      simp only [iterate_conj]
      group
    change Tendsto (fun n ↦ (conj s)^[n] (x * y)) atTop (𝓝 1)
    simpa only [he, one_mul] using hx.mul hy
  inv_mem' := by
    intro x hx
    change Tendsto (fun n ↦ (conj s)^[n] x) atTop (𝓝 1) at hx
    change Tendsto (fun n ↦ (conj s)^[n] x⁻¹) atTop (𝓝 1)
    simpa only [iterate_conj, mul_inv_rev, inv_inv, inv_one, mul_assoc] using hx.inv

theorem mem_contractingSubgroup_iff (s g : G) :
    g ∈ contractingSubgroup s ↔ Tendsto (fun n : ℕ ↦ s ^ n * g * (s ^ n)⁻¹) atTop (𝓝 1) := by
  -- Unfold the carrier before replacing each iterate by conjugation by a power.
  change Tendsto (fun n ↦ (conj s)^[n] g) atTop (𝓝 1) ↔ _
  simp_rw [iterate_conj]

theorem mem_normalizer_contractingSubgroup (s : G) :
    s ∈ Subgroup.normalizer (contractingSubgroup s : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro g
  rw [← conj_apply]
  -- The two carrier conditions differ by one iterate.
  change Tendsto (fun n ↦ (conj s)^[n] g) atTop (𝓝 1) ↔
    Tendsto (fun n ↦ (conj s)^[n] (conj s g)) atTop (𝓝 1)
  simpa only [Function.iterate_succ_apply] using
    (tendsto_add_atTop_iff_nat (f := fun n ↦ (conj s)^[n] g) (l := 𝓝 1) 1).symm

theorem iterate_normalizerConj {H : Subgroup G} (s : Subgroup.normalizer (H : Set G))
    (n : ℕ) (v : H) : ((H.normalizerConj s)^[n] v : G) = (conj (s : G))^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Subgroup.coe_normalizerConj_apply, ih, conj_apply, Subgroup.coe_inv]

variable {E ι : Type*} [NormedRing E] [NormedAlgebra ℝ E] [Fintype ι] {s : G}
  (C : SplitCoordinates (conj s) E ι)

include C in
/-- Split contraction groups are closed. -/
theorem isClosed_contractingSubgroup : IsClosed (contractingSubgroup s : Set G) := by
  have he : (contractingSubgroup s : Set G) =
      ⋂ i : ι, ⋂ (_ : 1 ≤ C.scale i), {g | C.coord g i = 0} := by
    ext g
    simp only [mem_iInter, mem_ofPred_eq]
    exact C.contracting_iff g
  rw [he]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_apply i).comp C.continuous_coord) continuous_const

/-- Split coordinates for the inverse element have reciprocal scales. -/
noncomputable def _root_.MulAction.SplitCoordinates.inverse : SplitCoordinates (conj s⁻¹) E ι where
  ρ := C.ρ
  embedding := C.embedding
  e := C.e
  scale i := (C.scale i)⁻¹
  positive i := inv_pos.mpr (C.positive i)
  diagonal g i := by
    have h := C.diagonal (conj s⁻¹ g) i
    rw [show conj s (conj s⁻¹ g) = g by simp only [conj_apply]; group] at h
    rw [h, inv_mul_cancel_left₀ (C.positive i).ne']

end Subgroup
