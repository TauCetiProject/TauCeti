/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Connected.LocallyConnected
public import TauCeti.Topology.Compactness.Iterate
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Frontier

/-!
# Connected neighborhoods and first exit under iteration

If a continuous map sends each point of a compact set back to its interior
at a positive time, a finite union of successive images is compact and stable.

Suppose every inverse orbit of a homeomorphism tends to a point `p`. In a weakly
locally compact, locally connected space, each compact set lies in the interior
of a compact connected neighborhood of `p` that is stable under the inverse.
The forward images of this neighborhood form a nested family. At the first
scale where their images under a continuous map leave a target set, they meet
its frontier.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362,
  Lemma 6.1, pp. 362–363, the condition before Lemma 6.7, p. 367, and Lemma 6.8,
  pp. 369–370. The rescaling argument motivates the first exit result.
  The proof here uses a finite cover by sets of points that return to a compact neighborhood.
-/

public section

open Filter Set
open scoped Topology

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
  [LocallyConnectedSpace X]

/-- Let `X` be weakly locally compact and locally connected. If every inverse orbit of `e`
tends to `p`, each compact set lies in the interior of a compact connected neighborhood
of `p` that the inverse maps into itself. -/
theorem exists_isCompact_isConnected_mapsTo_symm_subset_interior
    (e : X ≃ₜ X) {p : X} (he : ∀ x, Tendsto (fun n ↦ e.symm^[n] x) atTop (𝓝 p))
    {K : Set X} (hK : IsCompact K) :
    ∃ B : Set X, IsCompact B ∧ IsConnected B ∧ B ∈ 𝓝 p ∧
      MapsTo e.symm B B ∧ K ⊆ interior B := by
  obtain ⟨A, hA, hp⟩ := exists_compact_mem_nhds p
  obtain ⟨B, hb, hab, hs⟩ :=
    hA.exists_isCompact_superset_mapsTo_of_iterate_mem_interior e.symm.continuous
      fun x _ ↦ by
        obtain ⟨n, hn⟩ := ((he (e.symm x)).eventually
          (eventually_mem_set.mpr (interior_mem_nhds.mpr hp))).exists
        exact ⟨n, by rw [Function.iterate_succ_apply]; exact hn⟩
  have hbp : B ∈ 𝓝 p := mem_of_superset hp hab
  have hcp := connectedComponentIn_mem_nhds hbp
  have hstable : MapsTo e.symm (connectedComponentIn B p) (connectedComponentIn B p) := by
    -- Two successive points lie in the component even if limits are not unique.
    obtain ⟨n, hn⟩ := eventually_atTop.mp ((he p).eventually (eventually_mem_set.mpr hcp))
    have hx := hn n le_rfl
    have hy := hn (n + 1) (Nat.le_succ _)
    rw [Function.iterate_succ_apply'] at hy
    have hm := (e.symm.continuous.continuousOn.mapsTo_connectedComponentIn
      (connectedComponentIn_subset B p hx)).mono_right (connectedComponentIn_mono _ hs.image_subset)
    rwa [← connectedComponentIn_eq hx, ← connectedComponentIn_eq hy] at hm
  obtain ⟨n, hn⟩ := Function.LeftInverse.exists_subset_interior_image_iterate
    (f := e) (g := e.symm) e.apply_symm_apply e.symm.continuous hstable (hK.insert p)
      fun x _ ↦ ((he x).eventually (eventually_mem_set.mpr (interior_mem_nhds.mpr hcp))).exists
  have hc : IsConnected (connectedComponentIn B p) :=
    isConnected_connectedComponentIn_iff.mpr (mem_of_mem_nhds hbp)
  have hcomm : Function.Commute e e.symm := fun x ↦ by
    rw [e.apply_symm_apply, e.symm_apply_apply]
  exact ⟨_, (hb.connectedComponentIn p).image (e.continuous.iterate n),
    hc.image _ (e.continuous.iterate n).continuousOn,
    mem_interior_iff_mem_nhds.mp (hn (mem_insert ..)),
    Function.Semiconj.mapsTo_image (hcomm.iterate_left n) hstable, (subset_insert _ _).trans hn⟩

/-- Let `X` be weakly locally compact and locally connected. Suppose `K` is compact and
every inverse orbit of `e` tends to `p`. The maps `f i` are eventually continuous and
eventually send each compact set into `C`. For each neighborhood of `p`, suppose they
eventually escape on its iterates at each fixed distance from `j i`. Then there is a
compact connected neighborhood of `p` with `K` in its interior, stable under `e.symm`.
Eventually, its first exit gives a frontier value. Both the last index before exit and
the gap to `j i` tend to infinity. -/
theorem exists_isCompact_tendsto_atTop_and_mem_frontier
    {ι Y : Type*} [TopologicalSpace Y] {l : Filter ι} {f : ι → X → Y}
    {C : Set Y} {j : ι → ℕ} {K : Set X}
    (e : X ≃ₜ X) {p : X} (he : ∀ x, Tendsto (fun n ↦ e.symm^[n] x) atTop (𝓝 p))
    (hK : IsCompact K) (hf : ∀ᶠ i in l, Continuous (f i))
    (hcontrol : ∀ A : Set X, IsCompact A → ∀ᶠ i in l, MapsTo (f i) A C)
    (hexit : ∀ B ∈ 𝓝 p, ∀ m, ∀ᶠ i in l, ∃ x ∈ e^[j i - m] '' B, f i x ∉ C) :
    ∃ B : Set X, IsCompact B ∧ IsConnected B ∧ B ∈ 𝓝 p ∧
      MapsTo e.symm B B ∧ K ⊆ interior B ∧
      ∃ T : ι → ℕ, Tendsto T l atTop ∧ Tendsto (fun i ↦ j i - T i) l atTop ∧
        ∀ᶠ i in l, MapsTo (f i) (e^[T i] '' B) C ∧
          (∃ x ∈ e^[T i + 1] '' B, f i x ∉ C) ∧
          ∃ z ∈ B, f i (e^[T i + 1] z) ∈ frontier C := by
  obtain ⟨B, hb, hc, hp, hs, hk⟩ := e.exists_isCompact_isConnected_mapsTo_symm_subset_interior he hK
  refine ⟨B, hb, hc, hp, hs, hk, ?_⟩
  exact e.continuous.exists_tendsto_atTop_and_mem_frontier_of_subset_image
    (j := j) hb hc
    ((Function.LeftInverse.leftInvOn (f := e) (g := e.symm) e.apply_symm_apply B).surjOn hs)
    hf hcontrol (hexit B hp)

end Homeomorph
