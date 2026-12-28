/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Topology.Homotopy.Isotopy.Basic
import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Relative paths under an ambient isotopy correction

Let `f` fix a set `S` pointwise. Postcomposing `f` with the inverse final map of an ambient
isotopy whose final map fixes `S` preserves pointwise fixation on `S`. If the isotopy fixes
`S` at every time, a path with endpoints in `S` that is homotopic relative to its endpoints to
its image under `f` is also homotopic relative to its endpoints to its image under the
corrected map.

For the surface application, see D. B. A. Epstein, *Curves on 2-manifolds and isotopies*,
Acta Math. 115 (1966), 83–107, [proof of Theorem 6.3, pp. 99–101](https://doi.org/10.1007/BF02392203).

* `TauCeti.AmbientIsotopy.eqOn_id_symm_final_comp` gives pointwise fixation of the corrected map.
* `TauCeti.AmbientIsotopy.homotopic_map_symm_final_comp` gives the endpoint-fixed path homotopy.
-/

public section

open Set
open scoped unitInterval

namespace TauCeti.AmbientIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- If `f` and the final map of `Φ` fix `S` pointwise, so does their correction
`Φ.symm.final.comp f`. -/
theorem eqOn_id_symm_final_comp (Φ : AmbientIsotopy X) {f : C(X, X)} {S : Set X}
    (hf : EqOn f id S) (hFinal : EqOn Φ.final id S) :
    EqOn (Φ.symm.final.comp f) id S := by
  intro x hx
  rw [ContinuousMap.comp_apply, (hf hx).trans (hFinal hx).symm, symm_final_final, id_eq]

/-- If `f` fixes `S` and `Φ` fixes `S` throughout, a path with endpoints in `S` homotopic to
its image under `f` relative to its endpoints is also homotopic to its image under
`Φ.symm.final.comp f` relative to its endpoints. -/
theorem homotopic_map_symm_final_comp (Φ : AmbientIsotopy X) {f : C(X, X)} {S : Set X}
    (hf : EqOn f id S) (hΦ : ∀ t : I, EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id S)
    {a b : X} (α : Path a b) (ha : a ∈ S) (hb : b ∈ S)
    (hα : α.Homotopic ((α.map f.continuous).cast (hf ha).symm (hf hb).symm)) :
    α.Homotopic ((α.map (Φ.symm.final.comp f).continuous).cast
      (Φ.eqOn_id_symm_final_comp hf (fun x hx ↦ (Φ.final_apply x).trans (hΦ 1 hx)) ha).symm
      (Φ.eqOn_id_symm_final_comp hf (fun x hx ↦ (Φ.final_apply x).trans (hΦ 1 hx)) hb).symm) := by
  have hInv : (ContinuousMap.id X).HomotopicRel Φ.symm.final S :=
    ⟨{ toHomotopy := Φ.symm.toHomotopy
       prop' := fun t x hx ↦ by
         change Φ.symm.toHomotopy (t, x) = x
         rw [toHomotopy_apply]
         exact Φ.symm_apply_eq_self_iff.mpr (hΦ t hx) }⟩
  have hEndpoints : MapsTo α.toContinuousMap ({0, 1} : Set I) S := by
    rw [mapsTo_iff_subset_preimage, pair_subset_iff]
    simpa only [mem_preimage, Path.coe_toContinuousMap, α.source, α.target] using And.intro ha hb
  have hPath : α.toContinuousMap.HomotopicRel (f.comp α.toContinuousMap) {0, 1} := hα
  change α.toContinuousMap.HomotopicRel ((Φ.symm.final.comp f).comp α.toContinuousMap) {0, 1}
  simpa only [ContinuousMap.id_comp, ContinuousMap.comp_assoc] using hInv.comp hPath hEndpoints

end TauCeti.AmbientIsotopy
