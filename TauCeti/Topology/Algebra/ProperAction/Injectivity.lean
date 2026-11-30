/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Injectivity near an orbit of a proper action

For a jointly continuous source action and a proper target action,
`ProperSMul.exists_isOpen_injOn_smul_of_le_stabilizer` promotes local injectivity of an
equivariant map continuous at the chosen point to injectivity on an invariant open neighbourhood
of its orbit, provided every element fixing the image fixes the point. The transporter control
`ProperSMul.mem_nhdsSet_stabilizer_iff` lets one apply local injectivity to points in the tube.

## References

* E. Meinrenken, *Group actions on manifolds*, lecture notes, 2003, proof of Theorem 1.25.
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace ProperSMul

/-- If the translates of `W` by a neighbourhood `V` of the stabilizer of `x` lie in
an injectivity set `N` for an equivariant map `f` into a proper action, there is a neighbourhood
`B` of `x` such that saturating the points of `W` mapping into `B` preserves injectivity. -/
@[to_additive /-- For an equivariant map `f` into a proper additive action, if the translates of
`W` by a neighbourhood `V` of the stabilizer of `x` lie in an injectivity set for `f`, then
the saturation of the points of `W` mapping into a small neighbourhood of `x` is injective. -/]
theorem exists_mem_nhds_injOn_smul_inter_preimage {G Y X : Type*} [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G Y] [MulAction G X] [ProperSMul G X]
    {f : Y → X} {x : X} {V : Set G} {W N : Set Y}
    (hequiv : ∀ (g : G) z, f (g • z) = g • f z)
    (hV : V ∈ 𝓝ˢ (MulAction.stabilizer G x : Set G)) (hVW : V • W ⊆ N)
    (hinj : InjOn f N) :
    ∃ B ∈ 𝓝 x, InjOn f ((univ : Set G) • (W ∩ f ⁻¹' B)) := by
  obtain ⟨B, hB, hmove⟩ := mem_nhdsSet_stabilizer_iff.mp hV
  have h1 : (1 : G) ∈ V :=
    mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hV) _ (Subgroup.one_mem _))
  refine ⟨B, hB, ?_⟩
  intro a ha b hb heq
  obtain ⟨g, -, z, hz, rfl⟩ := mem_smul.mp ha
  obtain ⟨g', -, z', hz', rfl⟩ := mem_smul.mp hb
  rw [hequiv, hequiv] at heq
  have h : (g'⁻¹ * g) • f z = f z' := by rw [mul_smul, heq, inv_smul_smul]
  have hgV : g'⁻¹ * g ∈ V := hmove ⟨f z', h ▸ smul_mem_smul_set hz.2, hz'.2⟩
  have hz'N : z' ∈ N := hVW (mem_smul.mpr ⟨1, h1, z', hz'.1, one_smul _ _⟩)
  have hz_eq : (g'⁻¹ * g) • z = z' :=
    hinj (hVW (smul_mem_smul hgV hz.1)) hz'N ((hequiv _ _).trans h)
  simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (g' • ·) hz_eq

/-- For a jointly continuous source action and a proper target action, an equivariant map
continuous at `y` and injective on a neighbourhood `N` of `y` is injective on the saturation
of a smaller open neighbourhood if every element fixing `f y` fixes `y`. -/
@[to_additive /-- For a jointly continuous additive source action and a proper target action,
an equivariant map continuous at `y` and injective on a neighbourhood of `y` is injective on
the saturation of a smaller open neighbourhood if every element fixing `f y` fixes `y`. -/]
theorem exists_isOpen_injOn_smul_of_le_stabilizer {G Y X : Type*} [Group G]
    [TopologicalSpace G] [TopologicalSpace Y] [TopologicalSpace X]
    [MulAction G Y] [MulAction G X] [ContinuousSMul G Y] [ProperSMul G X]
    {f : Y → X} {y : Y} (hf : ContinuousAt f y) (hequiv : ∀ (g : G) z, f (g • z) = g • f z)
    (hstab : MulAction.stabilizer G (f y) ≤ MulAction.stabilizer G y)
    {N : Set Y} (hN : N ∈ 𝓝 y) (hinj : InjOn f N) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ U ⊆ N ∧ InjOn f ((univ : Set G) • U) := by
  -- Compactness makes the local injectivity neighbourhood uniform over the stabilizer.
  have hprod : (MulAction.stabilizer G (f y) : Set G) ×ˢ {y} ⊆
      (fun p : G × Y ↦ p.1 • p.2) ⁻¹' interior N := by
    rintro ⟨g, z⟩ ⟨hg, hz⟩
    have hzy : z = y := mem_singleton_iff.mp hz
    have hgz : g • z ∈ interior N := by
      rw [hzy, MulAction.mem_stabilizer_iff.mp (hstab hg), mem_interior_iff_mem_nhds]
      exact hN
    exact hgz
  obtain ⟨V, W, hV, hW, hKV, hyW, hVW⟩ := generalized_tube_lemma
    (isCompact_stabilizer (f y)) isCompact_singleton
    (isOpen_interior.preimage continuous_smul) hprod
  have hVWN : V • W ⊆ N :=
    Set.smul_subset_iff.mpr fun g hg z hz ↦ interior_subset (hVW (mk_mem_prod hg hz))
  obtain ⟨B, hB, hinjB⟩ := exists_mem_nhds_injOn_smul_inter_preimage hequiv
    (hV.mem_nhdsSet.mpr hKV) hVWN hinj
  obtain ⟨U, hU, hopen, hy⟩ := mem_nhds_iff.mp
    (inter_mem hN (inter_mem (hW.mem_nhds (hyW (mem_singleton y))) (hf hB)))
  exact ⟨U, hopen, hy, hU.trans inter_subset_left,
    hinjB.mono (smul_subset_smul_left (hU.trans inter_subset_right))⟩

end ProperSMul
