/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Topology.Homotopy.Isotopy.Basic
import TauCeti.Topology.Homotopy.Homotopic.Path
import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# Relative paths under an ambient isotopy correction

Let `f` fix a set `S` pointwise and let an ambient isotopy `Φ` fix `S` at every time.
If a path with endpoints in `S` is homotopic relative to its endpoints to its image under `f`,
it is also homotopic relative to its endpoints to its image under `Φ.symm.final.comp f`.
The relative homotopy from the identity to `Φ.symm.final` gives a relative homotopy from `f`
to `Φ.symm.final.comp f` by precomposition.

For the surface application, see D. B. A. Epstein, *Curves on 2-manifolds and isotopies*,
Acta Math. 115 (1966), 83–107,
[proof of Theorem 6.3, pp. 99–101](https://doi.org/10.1007/BF02392203).

* `TauCeti.AmbientIsotopy.homotopic_map_symm_final_comp` gives the endpoint-fixed path homotopy.
-/

public section

open Set
open scoped unitInterval

namespace TauCeti.AmbientIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- If `f` fixes `S` and `Φ` fixes `S` throughout, a path with endpoints in `S` homotopic to
its image under `f` relative to its endpoints is also homotopic to its image under
`Φ.symm.final.comp f` relative to its endpoints. -/
theorem homotopic_map_symm_final_comp (Φ : AmbientIsotopy X) {f : C(X, X)} {S : Set X}
    (hf : EqOn f id S) (hΦ : ∀ t : I, EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id S)
    {a b : X} (α : Path a b) (ha : a ∈ S) (hb : b ∈ S)
    (hα : α.Homotopic ((α.map f.continuous).cast (hf ha).symm (hf hb).symm)) :
    α.Homotopic ((α.map (Φ.symm.final.comp f).continuous).cast
      (Φ.eqOn_id_symm_final_comp (hf.trans fun x hx ↦
        (hΦ 1 hx).symm.trans (Φ.final_apply x).symm) ha).symm
      (Φ.eqOn_id_symm_final_comp (hf.trans fun x hx ↦
        (hΦ 1 hx).symm.trans (Φ.final_apply x).symm) hb).symm) := by
  have hInv : (ContinuousMap.id X).HomotopicRel Φ.symm.final S :=
    Φ.symm.homotopicRel_id_final fun t _ hx ↦ Φ.symm_apply_eq_self_iff.2 (hΦ t hx)
  have hCorrection : f.HomotopicRel (Φ.symm.final.comp f) S := by
    simpa only [ContinuousMap.id_comp] using
      hInv.comp (ContinuousMap.HomotopicRel.refl f) (hf.mapsTo_iff.mpr (mapsTo_id S))
  exact hα.trans ((α.homotopic_map_of_homotopicRel hCorrection ha hb).pathCast
    (hf ha).symm (hf hb).symm)

end TauCeti.AmbientIsotopy
