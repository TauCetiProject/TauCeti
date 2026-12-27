/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Connected components of product level bands

A homeomorphism from a subset `U` to a product with a set of values `V`, identifying the
second coordinate with a function `f`, implies that `U` is contained in `f ⁻¹' V` and that
`f` is continuous on `U`. If `U` is open, the cross-section is compact and connected, and `V`
is connected, then `U` is a connected component of any subset `S` with `U ⊆ S ⊆ f ⁻¹' V`
on which `f` is continuous, provided the ambient space is Hausdorff and `U` contains the
chosen point.
-/

public section

open Function Set TopologicalSpace

namespace Homeomorph

variable {P X M : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace M]
  {V : Set X} {S : Set M} {f : M → X}

/-- A homeomorphism to a product identifying its second coordinate with `f` on a subset `U`
forces the values of `f` on `U` to belong to the second factor `V`. -/
theorem domain_subset_preimage_of_levelBand {U : Set M} (e : U ≃ₜ P × V)
    (he : ∀ x : U, ((e x).2 : X) = f x) : U ⊆ f ⁻¹' V := by
  intro x hx
  simpa only [mem_preimage, he ⟨x, hx⟩] using (e ⟨x, hx⟩).2.property

/-- A homeomorphism to a product identifying its second coordinate with `f` on a subset `U`
makes `f` continuous on `U`. -/
theorem continuousOn_of_levelBand {U : Set M} (e : U ≃ₜ P × V)
    (he : ∀ x : U, ((e x).2 : X) = f x) : ContinuousOn f U :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtypeVal.comp (continuous_snd.comp e.continuous)).congr he)

variable {U : Opens M}

/-- The product parametrization has closed image relative to the intermediate subset. -/
private theorem isClopen_preimage_levelBand [CompactSpace P] [T2Space M]
    (e : U ≃ₜ P × V) (he : ∀ x : U, ((e x).2 : X) = f x)
    (hUS : (U : Set M) ⊆ S) (hSV : S ⊆ f ⁻¹' V) (hf : ContinuousOn f S) :
    IsClopen ((Subtype.val : S → M) ⁻¹' (U : Set M)) := by
  let value : S → V := fun x ↦ ⟨f x, hSV x.property⟩
  have hv : Continuous value := hf.domRestrict.subtype_mk _
  have hcomp : value ∘ Set.inclusion hUS = Prod.snd ∘ e := by
    funext x
    exact Subtype.ext (he x).symm
  have hproperComp : IsProperMap (value ∘ Set.inclusion hUS) := by
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp e.isProperMap
  have hproper := isProperMap_of_comp_of_t2 (continuous_inclusion hUS) hv hproperComp
  refine ⟨?_, U.isOpen.preimage continuous_subtypeVal⟩
  simpa only [Set.range_inclusion, Set.preimage] using hproper.isClosed_range

/-- If a homeomorphism from `U` to a product with compact connected cross-section and connected
value set `V` identifies the second coordinate with `f`, then `U` is the connected component
of a point of `U` in any `S` with `U ⊆ S ⊆ f ⁻¹' V` and `f` continuous on `S`. -/
theorem coe_domain_eq_connectedComponentIn_of_levelBand [CompactSpace P] [PreconnectedSpace P]
    [PreconnectedSpace V] [T2Space M] (e : U ≃ₜ P × V)
    (he : ∀ x : U, ((e x).2 : X) = f x) (hUS : (U : Set M) ⊆ S)
    (hSV : S ⊆ f ⁻¹' V) (hf : ContinuousOn f S) {x : M} (hx : x ∈ U) :
    (U : Set M) = connectedComponentIn S x := by
  have hc : IsPreconnected (U : Set M) := isPreconnected_iff_preconnectedSpace.mpr
    (e.symm.toEquiv.surjective.denseRange.preconnectedSpace e.symm.continuous)
  refine subset_antisymm (hc.subset_connectedComponentIn hx hUS) ?_
  rw [connectedComponentIn_eq_image (hUS hx)]
  have hclopen := e.isClopen_preimage_levelBand he hUS hSV hf
  rintro _ ⟨y, hy, rfl⟩
  exact hclopen.connectedComponent_subset (x := (⟨x, hUS hx⟩ : S)) hx hy

end Homeomorph
