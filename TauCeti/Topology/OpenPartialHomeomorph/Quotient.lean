/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Descending charts along open quotient maps

Let `π : X → Q` be an open quotient map, `χ` an open partial homeomorphism from `X` to `Y`, and
`p : Y → Z` a continuous open map. If `π` identifies two points of an open subset `D` of the source
of `χ` exactly when `p ∘ χ` does, then `p ∘ χ` descends to a homeomorphism from the open subset
`π(D)` of `Q` onto an open subset of `Z`.

For the power map `p w = w ^ m` on `ℂ` this gives the charts of a quotient of a Riemann surface at a
point near which the quotient map is `m`-to-one: the quotient by a finite group in
`TauCeti.Analysis.Complex.RiemannSurface.GroupAction.Quotient`, and the quotient by the
coincident-branch relation of a pseudoholomorphic curve in
`TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.RiemannSurface`.

## Main results

* `IsOpenQuotientMap.exists_openPartialHomeomorph_of_injOn`: a given function `f` on `Q` with
  `f ∘ π = p ∘ χ` on `D` is an open partial homeomorphism on `π(D)` if it is injective there.
* `IsOpenQuotientMap.exists_openPartialHomeomorph_of_forall_iff`: such a function exists if `π` and
  `p ∘ χ` identify the same points of `D`.
-/

public section

open Function Set Topology

namespace IsOpenQuotientMap

variable {X Q Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace Y]
  [TopologicalSpace Z] [Nonempty X] {π : X → Q} {χ : OpenPartialHomeomorph X Y} {D : Set X}
  {p : Y → Z}

/-- Let `π : X → Q` be an open quotient map, `D` an open subset of the source of a chart `χ` of
`X`, and `p` a continuous open map. A function `f` on `Q` that is injective on `π(D)` and satisfies
`f (π w) = p (χ w)` for `w ∈ D` restricts to a homeomorphism from `π(D)` onto an open set. -/
theorem exists_openPartialHomeomorph_of_injOn (hπ : IsOpenQuotientMap π) (hD : IsOpen D)
    (hDχ : D ⊆ χ.source) (hp : Continuous p) (hpo : IsOpenMap p) {f : Q → Z}
    (hf : EqOn (f ∘ π) (p ∘ χ) D) (hinj : InjOn f (π '' D)) :
    ∃ e : OpenPartialHomeomorph Q Z, e.source = π '' D ∧ ⇑e = f := by
  -- `f` is continuous on `π(D)`, since `π` is an open quotient map and `f ∘ π = p ∘ χ` on `D`.
  have hcont : ContinuousOn f (π '' D) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hπ.continuousAt_comp_iff.1 ((hp.continuousAt.comp (χ.continuousAt (hDχ hw))).congr
      (hf.symm.eventuallyEq_of_mem (hD.mem_nhds hw)))).continuousWithinAt
  -- `f` is open on `π(D)`: composed with the continuous surjection `D → π(D)` induced by `π`, it is
  -- the open map `p ∘ χ` on `D`.
  have hopen : IsOpenMap ((π '' D).domRestrict f) := by
    have hπD : Continuous (imageFactorization π D) :=
      (hπ.continuous.comp continuous_subtypeVal).subtype_mk _
    refine .of_comp hπD imageFactorization_surjective ?_
    have hcomp : (π '' D).domRestrict f ∘ imageFactorization π D = p ∘ χ ∘ Subtype.val :=
      funext fun w ↦ hf w.property
    rw [hcomp]
    refine hpo.comp fun U hU ↦ ?_
    rw [image_comp]
    exact χ.isOpen_image_of_subset_source (hD.isOpenMap_subtypeVal U hU)
      ((Subtype.coe_image_subset _ _).trans hDχ)
  have : Nonempty Q := ‹Nonempty X›.map π
  exact ⟨.ofContinuousOpenRestrict (hinj.toPartialEquiv f _) hcont hopen (hπ.isOpenMap D hD),
    rfl, rfl⟩

/-- **Descending a chart along an open quotient map.** Let `π : X → Q` be an open quotient map, `D`
an open subset of the source of a chart `χ` of `X`, and `p` a continuous open map. If `π z = π w`
exactly when `p (χ z) = p (χ w)`, for `z` and `w` in `D`, then `π w ↦ p (χ w)` is a homeomorphism
from `π(D)` onto an open set. -/
theorem exists_openPartialHomeomorph_of_forall_iff (hπ : IsOpenQuotientMap π) (hD : IsOpen D)
    (hDχ : D ⊆ χ.source) (hp : Continuous p) (hpo : IsOpenMap p)
    (hiff : ∀ z ∈ D, ∀ w ∈ D, π z = π w ↔ p (χ z) = p (χ w)) :
    ∃ e : OpenPartialHomeomorph Q Z, e.source = π '' D ∧ EqOn (e ∘ π) (p ∘ χ) D := by
  -- The function `π w ↦ p (χ w)` on `π(D)`, extended arbitrarily.
  have hf : EqOn ((p ∘ χ ∘ invFunOn π D) ∘ π) (p ∘ χ) D := fun z hz ↦
    (hiff _ (invFunOn_mem ⟨z, hz, rfl⟩) _ hz).1 (invFunOn_eq ⟨z, hz, rfl⟩)
  obtain ⟨e, he, hef⟩ := hπ.exists_openPartialHomeomorph_of_injOn hD hDχ hp hpo hf <| by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact (hiff z hz w hw).2 ((hf hz).symm.trans (h.trans (hf hw)))
  exact ⟨e, he, hef ▸ hf⟩

end IsOpenQuotientMap
