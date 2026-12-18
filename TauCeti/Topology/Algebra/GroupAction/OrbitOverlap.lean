/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Distinct representatives in a diagonal orbit

Consider the orbit of `(x, p)` in `X × Y`. Each `z : X` has a set of representatives
in `Y`, namely the fiber of this orbit above `z`. Suppose the orbit of `p` under the
stabilizer of `x` is closed and discrete. We study distinct pairs of representatives
in a compact set `D` above points in a set `K` with a compact set of lifts.

Choose a compact set of lifts of `K`. Only finitely many elements of the stabilizer
orbit can enter `D` under these lifts. Each pair gives a relative translation in the
stabilizer. The resulting finite cover proves compactness of the set of triples
even after we exclude equal representatives. If the triples form the empty set,
the tube lemma gives a single open neighborhood of `D` on which uniqueness persists.

For a homogeneous space `G ⧸ Γ` take `x` to be the identity coset and `p` the class
of a top wedge up to sign. The relative translations then belong to `Γ`.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Proposition 2.26, pp. 26–27.
-/

public section

open MulAction Set Topology
open scoped Pointwise

namespace TauCeti

variable (G : Type*) {X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- Triples consisting of a base point in `K` and two distinct representatives in `D`
in the same fiber of the diagonal orbit of `(x, p)`. -/
def orbitOverlaps (x : X) (p : Y) (K : Set X) (D : Set Y) : Set (X × Y × Y) :=
  {q | q.1 ∈ K ∧ q.2.1 ∈ D ∧ q.2.2 ∈ D ∧ q.2.1 ≠ q.2.2 ∧
    (q.1, q.2.1) ∈ orbit G (x, p) ∧ (q.1, q.2.2) ∈ orbit G (x, p)}

@[simp] theorem mem_orbitOverlaps {G : Type*} [Group G] [MulAction G X] [MulAction G Y]
    {x : X} {p : Y} {K : Set X} {D : Set Y} {q : X × Y × Y} :
    q ∈ orbitOverlaps G x p K D ↔ q.1 ∈ K ∧ q.2.1 ∈ D ∧ q.2.2 ∈ D ∧ q.2.1 ≠ q.2.2 ∧
      (q.1, q.2.1) ∈ orbit G (x, p) ∧ (q.1, q.2.2) ∈ orbit G (x, p) := Iff.rfl

namespace orbitOverlaps

/-- The projection onto the base records exactly the fibers with at least two points in `D`. -/
theorem image_fst (x : X) (p : Y) (K : Set X) (D : Set Y) :
    Prod.fst '' orbitOverlaps G x p K D =
      {z ∈ K | (D ∩ Prod.mk z ⁻¹' orbit G (x, p)).Nontrivial} := by
  ext z
  constructor
  · rintro ⟨⟨w, u, v⟩, ⟨hw, hu, hv, hne, hu', hv'⟩, rfl⟩
    exact ⟨hw, u, ⟨hu, hu'⟩, v, ⟨hv, hv'⟩, hne⟩
  · rintro ⟨hz, u, ⟨hu, hu'⟩, v, ⟨hv, hv'⟩, hne⟩
    exact ⟨(z, u, v), ⟨hz, hu, hv, hne, hu', hv'⟩, rfl⟩

end orbitOverlaps

variable {G} {x : X} {p : Y} {K : Set X} {D : Set Y}
variable [TopologicalSpace G] [TopologicalSpace Y] [ContinuousSMul G Y]

/-- A finite set of stabilizer elements suffices for all fibers above a compact set
of lifts. The stabilizer itself need not be discrete. -/
theorem exists_finite_stabilizer_smul_of_isCompact [ContinuousInv G]
    (hc : IsClosed (orbit (stabilizer G x) p)) (hd : IsDiscrete (orbit (stabilizer G x) p))
    {C : Set G} (hC : IsCompact C) (hD : IsCompact D) :
    ∃ F : Set (stabilizer G x), F.Finite ∧ ∀ c ∈ C, ∀ v ∈ D, (c • x, v) ∈ orbit G (x, p) →
      ∃ γ ∈ F, c • γ • p = v := by
  have hfin := ((hC.inv.smul_set hD).inter_left hc).finite (hd.mono inter_subset_left)
  obtain ⟨F, -, hF, he⟩ := hfin.exists_subset_finite_image_eq
    (f := fun γ : stabilizer G x ↦ γ • p) (s := univ) (by
      rw [image_univ]
      exact inter_subset_left)
  refine ⟨F, hF, fun c hc' v hv horb ↦ ?_⟩
  obtain ⟨g, hg⟩ := horb
  have hx : g • x = c • x := congrArg Prod.fst hg
  have hy : g • p = v := congrArg Prod.snd hg
  have hstab : c⁻¹ * g ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, hx, inv_smul_smul]
  have hmem : c⁻¹ • v ∈ (fun γ : stabilizer G x ↦ γ • p) '' F := by
    rw [he]
    refine ⟨⟨⟨_, hstab⟩, ?_⟩, Set.mem_smul.mpr ⟨c⁻¹, Set.inv_mem_inv.mpr hc', v, hv, rfl⟩⟩
    exact (Subgroup.mk_smul _ _ _).trans ((mul_smul _ _ _).trans (congrArg (c⁻¹ • ·) hy))
  obtain ⟨γ, hγ, heq⟩ := hmem
  exact ⟨γ, hγ, by rw [← smul_inv_smul c v, ← heq]⟩

namespace orbitOverlaps

variable [IsTopologicalGroup G]
  (hlift : ∃ L : Set G, IsCompact L ∧ K ⊆ (fun g : G ↦ g • x) '' L)
  (hc : IsClosed (orbit (stabilizer G x) p)) (hd : IsDiscrete (orbit (stabilizer G x) p))

include hlift hc hd in
/-- Finitely many relative translations account for all distinct pairs. Each translation
fixes the base point `x` and moves `p`. The same compact set of lifts works for every pair. -/
theorem exists_isCompact_finite_cover (hD : IsCompact D) :
    ∃ C : Set G, IsCompact C ∧ ∃ F : Set (stabilizer G x), F.Finite ∧
      (∀ γ ∈ F, γ • p ≠ p) ∧ orbitOverlaps G x p K D = (K ×ˢ D ×ˢ D) ∩
        ⋃ γ ∈ F, (fun a : G ↦ (a • x, a • p, a • γ • p)) '' C := by
  obtain ⟨L, hL, hKL⟩ := hlift
  obtain ⟨S, hS, hrep⟩ := exists_finite_stabilizer_smul_of_isCompact hc hd hL hD
  let F := ((fun r : stabilizer G x × stabilizer G x ↦ r.1⁻¹ * r.2) '' (S ×ˢ S)) ∩
    {γ | γ • p ≠ p}
  have hF : F.Finite := ((hS.prod hS).image _).subset inter_subset_left
  refine ⟨L * (Subtype.val '' S), hL.mul (hS.image _).isCompact, F, hF,
    fun _ hγ ↦ hγ.2, ?_⟩
  ext ⟨z, v, w⟩
  constructor
  · rintro ⟨hz, hv, hw, hne, hv', hw'⟩
    obtain ⟨c, hcl, rfl⟩ := hKL hz
    obtain ⟨α, hα, rfl⟩ := hrep c hcl v hv hv'
    obtain ⟨β, hβ, rfl⟩ := hrep c hcl w hw hw'
    have hm : (c * α.val) • (α⁻¹ * β) • p = c • β • p := by
      rw [mul_smul, ← Subgroup.smul_def, ← mul_smul, mul_inv_cancel_left]
    have hn : (α⁻¹ * β) • p ≠ p := by
      intro h
      rw [h, mul_smul, ← Subgroup.smul_def] at hm
      exact hne hm
    refine ⟨⟨hz, hv, hw⟩, mem_iUnion₂.mpr ⟨α⁻¹ * β, ⟨⟨(α, β), ⟨hα, hβ⟩, rfl⟩, hn⟩,
      c * α.val, Set.mem_mul.mpr ⟨c, hcl, α.val, ⟨α, hα, rfl⟩, rfl⟩, ?_⟩⟩
    exact Prod.ext (by simp only [mul_smul, mem_stabilizer_iff.mp α.property])
      (Prod.ext (by simp only [mul_smul, Subgroup.smul_def]) hm)
  · rintro ⟨⟨hz, hv, hw⟩, ht⟩
    obtain ⟨γ, hγ, a, _, he⟩ := mem_iUnion₂.mp ht
    obtain ⟨rfl, htail⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj htail
    refine ⟨hz, hv, hw, fun h ↦ hγ.2 (smul_left_cancel a h.symm), ⟨a, rfl⟩, a * γ.val, ?_⟩
    exact Prod.ext (by simp only [Prod.smul_fst, mul_smul, mem_stabilizer_iff.mp γ.property])
      (by simp only [Prod.smul_snd, mul_smul, Subgroup.smul_def])

end orbitOverlaps

variable [IsTopologicalGroup G] [TopologicalSpace X]
  (hlift : ∃ L : Set G, IsCompact L ∧ K ⊆ (fun g : G ↦ g • x) '' L)
  (hc : IsClosed (orbit (stabilizer G x) p)) (hd : IsDiscrete (orbit (stabilizer G x) p))
  (hcont : Continuous fun g : G ↦ g • x)

include hlift hc hd hcont in
/-- Distinct pairs of representatives form a compact set above a closed base with compact lifts. -/
theorem orbitOverlaps.isCompact (hK : IsClosed K) (hD : IsCompact D) (hcl : IsClosed D) :
    IsCompact (orbitOverlaps G x p K D) := by
  obtain ⟨C, hC, F, hF, -, he⟩ := orbitOverlaps.exists_isCompact_finite_cover hlift hc hd hD
  rw [he]
  refine (hF.isCompact_biUnion fun γ _ ↦ hC.image ?_).inter_left
    (hK.prod (hcl.prod hcl))
  exact hcont.prodMk ((continuous_id.smul continuous_const).prodMk
    (continuous_id.smul continuous_const))

include hlift hc hd hcont in
/-- The points with two or more representatives in `D` form a compact subset of `K`. -/
theorem isCompact_nontrivial_orbit_fiber (hK : IsClosed K) (hD : IsCompact D)
    (hcl : IsClosed D) :
    IsCompact {z ∈ K | (D ∩ Prod.mk z ⁻¹' orbit G (x, p)).Nontrivial} := by
  rw [← orbitOverlaps.image_fst]
  exact (orbitOverlaps.isCompact hlift hc hd hcont hK hD hcl).image continuous_fst

include hlift hc hd hcont in
/-- If no fiber over `K` has two distinct representatives in `D`, uniqueness persists
on one relatively compact open neighborhood of `D` for all those fibers. -/
theorem exists_isOpen_subsingleton_orbit_fiber [T2Space Y] [WeaklyLocallyCompactSpace Y]
    (hK : IsClosed K)
    (hD : IsCompact D) (hu : ∀ z ∈ K, (D ∩ Prod.mk z ⁻¹' orbit G (x, p)).Subsingleton) :
    ∃ V : Set Y, IsOpen V ∧ D ⊆ V ∧ IsCompact (closure V) ∧
      ∀ z ∈ K, (V ∩ Prod.mk z ⁻¹' orbit G (x, p)).Subsingleton := by
  obtain ⟨B, hB, hDB⟩ := exists_compact_superset hD
  have hbad := (orbitOverlaps.isCompact hlift hc hd hcont hK hB hB.isClosed).image continuous_snd
  have hsep : D ×ˢ D ⊆ (Prod.snd '' orbitOverlaps G x p K B)ᶜ := by
    rintro _ huv ⟨⟨z, v, w⟩, ⟨hz, _, _, hne, hv, hw⟩, rfl⟩
    exact hne (hu z hz ⟨huv.1, hv⟩ ⟨huv.2, hw⟩)
  obtain ⟨U, W, hU, hW, hDU, hDW, hUW⟩ :=
    generalized_tube_lemma hD hD hbad.isClosed.isOpen_compl hsep
  refine ⟨interior B ∩ (U ∩ W), isOpen_interior.inter (hU.inter hW),
    subset_inter hDB (subset_inter hDU hDW), hB.closure_of_subset
      (inter_subset_left.trans interior_subset), ?_⟩
  rintro z hz v ⟨⟨hv, hvu, _⟩, hv'⟩ w ⟨⟨hw, _, hww⟩, hw'⟩
  by_contra hne
  exact hUW (Set.mk_mem_prod hvu hww)
    ⟨(z, v, w), ⟨hz, interior_subset hv, interior_subset hw, hne, hv', hw'⟩, rfl⟩

end TauCeti
