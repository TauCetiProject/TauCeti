/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Topology.PL.Map

import TauCeti.Topology.Instances.AddCircle.Arc
import TauCeti.Topology.Path.Map

/-!
# Cutting a periodic PL curve near a set

At a missed circle parameter, lift the closure of the set's parameter-circle preimage to the
open period. Closedness keeps the lift away from both ends of the period. The lift fits in the
interior of a real interval that projects injectively to the circle. The curve map is continuous,
hence closed by compactness of the circle and the Hausdorff hypothesis. The `Set.kernImage` of
the projected interior is an open neighborhood by `isClosedMap_iff_kernImage`.
The real segment `Path.segment u v` supplies the affine parameter of the PL path, whose
endpoints lie outside that neighborhood.

In Epstein's bigon argument (Lemma 2.5), when the closed bigon omits a point of the curve,
the cut keeps the same trace as the original curve near the bigon. The affine parameter
identifies the points of the cut path with their original curve parameters.

## Main result

* `TauCeti.exists_injective_pl_path_range_superset_inter` gives the neighborhood and
  injective path for a periodic curve of any positive real period.

## References

* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107.
  [DOI 10.1007/BF02392203](https://doi.org/10.1007/BF02392203)
-/

public section

open Set Function Topology
open scoped unitInterval

namespace TauCeti

/-- Let `f : AddCircle p → Y` be injective, where `Y` is a Hausdorff subspace of the ambient
module `E`. Assume the real parametrization `r ↦ (f (r : AddCircle p) : E)` is PL.
If the closure of the preimage of `K` in the parameter circle misses a point, there is
an injective PL path along the curve whose image contains the whole curve trace in an
open neighborhood of `K`. The path's endpoints lie outside the neighborhood, and its
original real parameter runs affinely from `u` to `v`. -/
theorem exists_injective_pl_path_range_superset_inter.{u}
    {p : ℝ} [Fact (0 < p)] {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {Y : Set E} [T2Space Y] (f : AddCircle p → Y) (hf : Injective f) {raw : ℝ → E}
    (hraw : IsPLOn raw univ) (hread : ∀ r : ℝ, raw r = (f (r : AddCircle p) : E))
    {K : Set Y} (hmiss : ∃ z, z ∉ closure (f ⁻¹' K)) :
    ∃ U : Set Y, IsOpen U ∧ K ⊆ U ∧ ∃ u v : ℝ, u < v ∧
      f (u : AddCircle p) ∉ U ∧ f (v : AddCircle p) ∉ U ∧
      ∃ α : Path (f (u : AddCircle p)) (f (v : AddCircle p)),
        Injective α ∧ IsPLOn (α.map continuous_subtypeVal).extend (Icc 0 1) ∧
        range α ⊆ range f ∧ range f ∩ U ⊆ range α ∧
        ∀ t : I, α t = f ((Path.segment u v t : ℝ) : AddCircle p) := by
  let c : ℝ → Y := f ∘ ((↑) : ℝ → AddCircle p)
  have hc : Continuous c :=
    IsInducing.subtypeVal.continuous_iff.mpr ((continuousOn_univ.mp hraw.continuousOn).congr hread)
  have hfc : Continuous f :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples p)).continuous_iff.mpr hc
  obtain ⟨u, v, huv, hi, U, hUo, hKU, huU, hvU, htrace⟩ :=
    AddCircle.exists_isOpen_superset_and_range_inter_subset_image_Icc f hfc.isClosedMap hmiss
  let α := (Path.segment u v).map hc
  have hαcoe : (α : I → Y) = c ∘ Path.segment u v := Path.map_coe _ hc
  have hseg : range (Path.segment u v) = Icc u v :=
    (Path.range_segment u v).trans (segment_eq_Icc huv.le)
  have hαrange : range α = c '' Icc u v := by
    rw [hαcoe, range_comp, hseg]
  have hα : Injective α := by
    rw [hαcoe]
    exact (Set.InjOn.injective_iff (Icc u v) (hf.comp_injOn hi) hseg.subset).2
      (Path.segment_injective_of_ne huv.ne)
  have hPL : IsPLOn (α.map continuous_subtypeVal).extend (Icc 0 1) := by
    have hsegment : IsPLOn (Path.segment u v).extend (Icc 0 1) := by
      refine (isPLOn_continuousAffineMap (ContinuousAffineMap.lineMap u v) _).congr ?_
      simpa only [ContinuousAffineMap.coe_lineMap_eq] using Path.eqOn_extend_segment u v
    refine (hraw.comp hsegment (fun _ _ ↦ mem_univ _)).congr ?_
    intro t _
    -- Unfold the mapped path so the endpoint types agree with those in `Path.extend_map`.
    dsimp only [α]
    rw [Path.extend_map, Path.extend_map]
    exact (hread _).symm
  refine ⟨U, hUo, hKU, u, v, huv, huU, hvU, α, hα, hPL, ?_, ?_, ?_⟩
  · simpa only [hαrange, c, image_comp] using
      image_subset_range f (((↑) : ℝ → AddCircle p) '' Icc u v)
  · simpa only [hαrange, c] using htrace
  · intro t
    simpa only [c, comp_apply] using congrFun hαcoe t

end TauCeti
