/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.Twist
public import TauCeti.RepresentationTheory.GKModule.Globalization
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Essentially square-integrable globalizations

For a real reductive group take `Z` to be the connected real split centre,
`K` a maximal compact subgroup and `ι` the map to the complexified Lie algebra.
The condition asks for a Hilbert globalization of the compact-finite module
in the sense of `GKModule.IsGlobalization`. The identification has dense image,
the original action is jointly continuous, and the image vectors have smooth
orbits with the prescribed derivative. Some positive real twist must be unitary
and act on `Z` through a unitary character. The absolute values of its coefficients
for pairs of compact-finite vectors must descend to square-integrable functions on
the quotient, equipped with Haar measure on its Borel σ-algebra.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §§1 and 4.1, on globalizations and
  the module of compact-finite vectors.
* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, Proc. Sympos. Pure
  Math. 55, Part 2 (1994), 393–410, §§1–2, pp. 395–401, on twists and the classification
  of tempered representations.
-/

public noncomputable section

namespace TauCeti.GKModule

open _root_.MeasureTheory

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [Module ℝ 𝔤]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [IsTopologicalGroup G]
  {K : Subgroup G} {Ad : Representation ℂ K 𝔤} [Ad.IsLieAction]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- The given representation is a Hilbert globalization of the module and becomes
unitary after twisting by a continuous positive character. In the twist, `Z` acts
through a unitary character and the compact-finite matrix coefficients are
square-integrable modulo `Z`. The intertwiner and derivative test concern the
original action. -/
structure IsEssentiallySquareIntegrableGlobalization (M : GKModule Ad V)
    (ι : GroupLieAlgebra I G →ₗ[ℝ] 𝔤) (Z : Subgroup G) [Z.Normal]
    [LocallyCompactSpace (G ⧸ Z)] (π : ContRepresentation ℂ G W) : Prop where
  /-- The inner product space of the realization is complete. -/
  complete : CompleteSpace W
  /-- The module identifies with the compact-finite vectors of the original action
  restricted along the inclusion of `K` in `G`. -/
  exists_globalization : ∃ f, M.IsGlobalization (j := K.subtype) ι π f
  /-- Some continuous positive twist is unitary, restricts to a unitary character
  on `Z` and has square-integrable compact-finite coefficients for Haar measure
  on the quotient. -/
  twist :
    letI := borel (G ⧸ Z)
    letI : BorelSpace (G ⧸ Z) := ⟨rfl⟩
    π.IsEssentiallySquareIntegrableModOnKFinite Z K Measure.haar

variable {M : GKModule Ad V} {ι : GroupLieAlgebra I G →ₗ[ℝ] 𝔤} {Z : Subgroup G} [Z.Normal]
  [LocallyCompactSpace (G ⧸ Z)]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [LieRingModule 𝔤 U] [LieModule ℂ 𝔤 U]
  {N : GKModule Ad U} {π : ContRepresentation ℂ G W}

/-- The globalization condition can be tested using any Haar measure on the quotient
equipped with its Borel σ-algebra. Continuity of the coefficients allows a direct comparison
of their squared integrals without regularity of the measure. -/
theorem isEssentiallySquareIntegrableGlobalization_iff_of_isHaarMeasure
    [m : MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] (μ : Measure (G ⧸ Z))
    [μ.IsHaarMeasure] :
    M.IsEssentiallySquareIntegrableGlobalization ι Z π ↔
      CompleteSpace W ∧ (∃ f, M.IsGlobalization (j := K.subtype) ι π f) ∧
        π.IsEssentiallySquareIntegrableModOnKFinite Z K μ := by
  have hm : m = borel (G ⧸ Z) := BorelSpace.measurable_eq
  subst m
  let _ := borel (G ⧸ Z)
  suffices h : ∀ (ν ξ : Measure (G ⧸ Z)) [ν.IsHaarMeasure] [ξ.IsHaarMeasure],
      (∃ f, M.IsGlobalization (j := K.subtype) ι π f) →
      π.IsEssentiallySquareIntegrableModOnKFinite Z K ν →
      π.IsEssentiallySquareIntegrableModOnKFinite Z K ξ by
    exact ⟨fun a ↦ ⟨a.complete, a.exists_globalization,
      h Measure.haar μ a.exists_globalization a.twist⟩,
      fun ⟨hc, hg, ht⟩ ↦ ⟨hc, hg, h μ Measure.haar hg ht⟩⟩
  rintro ν ξ _ _ ⟨f, hf⟩ ht
  rw [ContRepresentation.isEssentiallySquareIntegrableModOnKFinite_iff_exists_charTwist] at ht ⊢
  obtain ⟨χ, hχ, hu, ψ, hψ⟩ := ht
  refine ⟨χ, hχ, hu, ψ, ?_⟩
  rw [ContRepresentation.hasLpKFiniteMatrixCoefficientsMod_iff] at hψ ⊢
  intro v w hv hw
  have hπ (x : W) : Continuous fun g ↦ π g x :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  have h := ψ.continuous_normCoeffMod (ContRepresentation.continuous_charTwist_apply hχ hπ) v w
  have h₂ : Continuous fun x ↦ ψ.normCoeffMod v w x ^ 2 := h.pow 2
  have hs (x : G ⧸ Z) : 0 ≤ ψ.normCoeffMod v w x ^ 2 := sq_nonneg _
  have hν := (hasFiniteIntegral_iff_ofReal (.of_forall hs)).mp (hψ v w hv hw).integrable_sq.2
  refine (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
    ⟨h₂.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hs)).mpr ?_⟩
  rw [Measure.lintegral_ofReal_eq_haarScalarFactor_mul_of_continuous ξ ν h₂]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hν

/-- Transport the globalization along a bijective morphism of compact-finite
modules, keeping the representation and character twist fixed. -/
theorem IsEssentiallySquareIntegrableGlobalization.comp
    (h : M.IsEssentiallySquareIntegrableGlobalization ι Z π)
    (e : N.Hom M) (he : Function.Bijective e) :
    N.IsEssentiallySquareIntegrableGlobalization ι Z π := by
  obtain ⟨hc, ⟨f, hf⟩, ht⟩ := h
  exact ⟨hc, ⟨_, hf.comp e he⟩, ht⟩

/-- Changing the Hilbert realization by an isometric representation equivalence
preserves and reflects essential square integrability of the globalization. -/
theorem isEssentiallySquareIntegrableGlobalization_iff_of_norm_map
    {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
    {ρ : ContRepresentation ℂ G W'} (e : π.Equiv ρ) (he : ∀ v, ‖e v‖ = ‖v‖) :
    M.IsEssentiallySquareIntegrableGlobalization ι Z π ↔
      M.IsEssentiallySquareIntegrableGlobalization ι Z ρ := by
  let := borel (G ⧸ Z)
  have : BorelSpace (G ⧸ Z) := ⟨rfl⟩
  let i : W ≃ₗᵢ[ℂ] W' := ⟨e.toContinuousLinearEquiv.toLinearEquiv, he⟩
  rw [isEssentiallySquareIntegrableGlobalization_iff_of_isHaarMeasure Measure.haar,
    isEssentiallySquareIntegrableGlobalization_iff_of_isHaarMeasure Measure.haar,
    e.isEssentiallySquareIntegrableModOnKFinite_iff_of_norm_map he,
    i.toIsometryEquiv.completeSpace_iff]
  exact and_congr_right' (and_congr_left' ⟨fun ⟨_, h⟩ ↦ ⟨_, h.postcomp e⟩,
    fun ⟨_, h⟩ ↦ ⟨_, h.postcomp e.symm⟩⟩)

end TauCeti.GKModule
