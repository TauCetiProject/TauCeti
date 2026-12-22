/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Unipotent.Approximation
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# Strong approximation for the unipotent Bessel group

For the split form of `ϱ` hyperbolic planes and the middle block `diag(1_κ, -N)`, with `N` a
self-adjoint unit, an involution-preserving ring map `f : R → S` with dense range has dense range
on the unipotent Bessel groups `U = TauCeti.besselU`, if `2` is invertible in `S`. The split form
is the graded Gram matrix of a string of length `2ϱ + 1` read along `gradedSplitEquiv`, under which
`U` is the unipotent group of the grades
(`TauCeti.splitGramGrading_unitaryGroupEquiv_mem_gradedUnipotent_iff`); so this follows from
`TauCeti.denseRange_gradedUnipotent_map`, since the reordering is continuous.

## Main results

* `TauCeti.continuous_besselUEquivGradedUnipotent_symm`: the reordering
  `TauCeti.besselUEquivGradedUnipotent` from the graded unipotent group to `U` is continuous.
* `TauCeti.denseRange_besselU_map`: the density, for the change of coefficients
  `TauCeti.besselU.map`.

The density statement is `New.besselU_dense` in
`src/New/Spanning/Unfolding/BesselLevelStructure.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, which descends from
lsernau/grh-lean; the proof there generates `U` by Eichler transformations, while here it reduces
to the Cayley coordinates of the graded unipotent group.
-/

public noncomputable section

open Matrix Set Topology

namespace TauCeti

variable {R S : Type*} [CommRing R] [StarRing R] [CommRing S] [StarRing S] {ϱ : ℕ} {κ : Type*}
  [Fintype κ] [DecidableEq κ]

variable [TopologicalSpace S] [IsTopologicalRing S] [ContinuousStar S]

/-- Reading the graded unipotent group in the coordinates of the split form is continuous. -/
theorem continuous_besselUEquivGradedUnipotent_symm {N : S} (hN : IsUnit N) :
    Continuous (besselUEquivGradedUnipotent (X := κ) ϱ N).symm := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (((unitaryGroupOf.isInducing_val
    (isUnit_splitGram ϱ (isUnit_middleGram hN))).continuous_iff).2 ?_)
  simpa only [Function.comp_def, coe_besselUEquivGradedUnipotent_symm_apply,
    Grading.coe_unitaryGroupEquiv_symm] using
    (unitaryGroupOf.continuous_val.comp continuous_subtypeVal).matrix_submatrix _ _

/-- **Strong approximation for the unipotent Bessel group.** For the split form of
`diag(1_κ, -N)` with `N` a self-adjoint unit, an involution-preserving ring map `f` with dense range
has dense range on the unipotent Bessel groups, if `2` is invertible in the target. -/
theorem denseRange_besselU_map {N : R} (f : R →+* S) (hf : DenseRange f)
    (hfstar : ∀ a, f (star a) = star (f a)) (h2 : IsUnit (2 : S)) (hN : IsUnit N)
    (hNstar : star N = N) :
    DenseRange (besselU.map (ϱ := ϱ) f hfstar (map_middleGram (κ := κ) f N)) := by
  have hg := denseRange_gradedUnipotent_map (X := κ) (s := 2 * ϱ + 1) f hf hfstar h2 hN hNstar
  have h := (besselUEquivGradedUnipotent (X := κ) ϱ (f N)).symm.surjective.denseRange.comp hg
    (continuous_besselUEquivGradedUnipotent_symm (hN.map f))
  refine h.mono ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨(besselUEquivGradedUnipotent ϱ N).symm g,
    (besselUEquivGradedUnipotent ϱ (f N)).injective ?_⟩
  rw [besselUEquivGradedUnipotent_map, MulEquiv.apply_symm_apply, Function.comp_apply,
    MulEquiv.apply_symm_apply]

end TauCeti
