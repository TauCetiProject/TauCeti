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

## Main definitions and results

* `TauCeti.besselU.map`: change of coefficients in `U` along an involution-preserving ring map.
* `TauCeti.map_middleGram`: `(middleGram N).map f = middleGram (f N)`.
* `TauCeti.denseRange_besselU_map`: the density.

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

omit [StarRing R] [StarRing S] [Fintype κ] in
/-- Mapping `middleGram N` entrywise along a ring map gives `middleGram (f N)`. -/
theorem map_middleGram (f : R →+* S) (N : R) :
    (middleGram (κ := κ) N).map f = middleGram (f N) := by
  ext (i | u) (j | v) <;> simp [Matrix.one_apply, apply_ite f]

/-- Change coefficients in the unipotent Bessel group along an involution-preserving ring map `f`,
for middle blocks `T` and `T'` with `T.map f = T'`. -/
def besselU.map (f : R →+* S) (hf : ∀ a, f (star a) = star (f a))
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) S}
    (hT : T.map f = T') : besselU ϱ T →* besselU ϱ T' where
  toFun g := ⟨⟨GeneralLinearGroup.map f g.val.val, by
    simpa only [← hT, map_splitGram] using map_mem_unitaryGroupOf hf g.val.property⟩,
    (mem_besselU ϱ T').2 <| by
      rw [GeneralLinearGroup.val_map_apply]
      exact ((mem_besselU ϱ T).1 g.property).map f⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul _ _ _))

/-- On matrices, base change in the unipotent Bessel group acts entrywise. -/
@[simp]
theorem besselU.val_map_apply (f : R →+* S) (hf : ∀ a, f (star a) = star (f a))
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) S}
    (hT : T.map f = T') (g : besselU ϱ T) :
    ((besselU.map f hf hT g).val.val : Matrix _ _ S) = g.val.val.val.map f :=
  GeneralLinearGroup.val_map_apply _ _

/-- The unipotent Bessel group of the split form of `diag(1_κ, -N)` read in graded coordinates. -/
private def besselUToGraded (N : R) :
    besselU ϱ (middleGram (κ := κ) N) → gradedUnipotent κ (2 * ϱ + 1) N :=
  fun u ↦ ⟨(splitGramGrading κ ϱ N).unitaryGroupEquiv u,
    splitGramGrading_unitaryGroupEquiv_mem_gradedUnipotent_iff.2 u.property⟩

/-- The graded unipotent group read in the coordinates of the split form. -/
private def gradedToBesselU (N : R) :
    gradedUnipotent κ (2 * ϱ + 1) N → besselU ϱ (middleGram (κ := κ) N) :=
  fun g ↦ ⟨(splitGramGrading κ ϱ N).unitaryGroupEquiv.symm g,
    splitGramGrading_unitaryGroupEquiv_symm_mem_besselU_iff.2 g.property⟩

private theorem gradedToBesselU_surjective (N : R) :
    Function.Surjective (gradedToBesselU (ϱ := ϱ) (κ := κ) N) := fun u ↦
  ⟨besselUToGraded N u, Subtype.ext (MulEquiv.symm_apply_apply _ _)⟩

variable [TopologicalSpace S] [IsTopologicalRing S] [ContinuousStar S]

private theorem continuous_gradedToBesselU {N : S} (hN : IsUnit N) :
    Continuous (gradedToBesselU (ϱ := ϱ) (κ := κ) N) := by
  refine Continuous.subtype_mk (((unitaryGroupOf.isInducing_val
    (isUnit_splitGram ϱ (isUnit_middleGram hN))).continuous_iff).2 ?_) _
  simpa only [Function.comp_def, gradedToBesselU, Grading.coe_unitaryGroupEquiv_symm] using
    (unitaryGroupOf.continuous_val.comp continuous_subtypeVal).matrix_submatrix _ _

/-- **Strong approximation for the unipotent Bessel group.** For the split form of
`diag(1_κ, -N)` with `N` a self-adjoint unit, an involution-preserving ring map `f` with dense range
has dense range on the unipotent Bessel groups, if `2` is invertible in the target. -/
theorem denseRange_besselU_map {N : R} (f : R →+* S) (hf : DenseRange f)
    (hfstar : ∀ a, f (star a) = star (f a)) (h2 : IsUnit (2 : S)) (hN : IsUnit N)
    (hNstar : star N = N) :
    DenseRange (besselU.map (ϱ := ϱ) f hfstar (map_middleGram (κ := κ) f N)) := by
  have hg := denseRange_gradedUnipotent_map (X := κ) (s := 2 * ϱ + 1) f hf hfstar h2 hN hNstar
  have h := (gradedToBesselU_surjective (ϱ := ϱ) (κ := κ) (f N)).denseRange.comp hg
    (continuous_gradedToBesselU (hN.map f))
  refine h.mono ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨gradedToBesselU N g, Subtype.ext (unitaryGroupOf.ext ?_)⟩
  simp [gradedToBesselU, Matrix.submatrix_map]

end TauCeti
