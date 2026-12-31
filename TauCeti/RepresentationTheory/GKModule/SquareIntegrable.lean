/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.Twist
public import TauCeti.RepresentationTheory.GKModule.Globalization
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Essentially square-integrable globalizations

For a real reductive group take `Z` to be the connected real split centre,
`K` a maximal compact subgroup and `ι` the map to the complexified Lie algebra.
The condition asks for a Hilbert globalization of the compact-finite module
on which a positive real twist is unitary, has a unitary character on `Z`
and has square-integrable compact-finite coefficients modulo `Z`. We use Haar
measure on the quotient with its Borel σ-algebra.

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
  [IsTopologicalGroup G] [LocallyCompactSpace G]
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
    (π : ContRepresentation ℂ G W) : Prop where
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
    π.HasSquareIntegrableKFiniteTwistMod Z K Measure.haar

variable {M : GKModule Ad V} {ι : GroupLieAlgebra I G →ₗ[ℝ] 𝔤} {Z : Subgroup G} [Z.Normal]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [LieRingModule 𝔤 U] [LieModule ℂ 𝔤 U]
  {N : GKModule Ad U} {π : ContRepresentation ℂ G W}

/-- The globalization condition can be tested using any regular Haar measure on the
quotient equipped with its Borel σ-algebra. -/
theorem isEssentiallySquareIntegrableGlobalization_iff
    [m : MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] (μ : Measure (G ⧸ Z))
    [μ.IsHaarMeasure] [μ.Regular] :
    M.IsEssentiallySquareIntegrableGlobalization ι Z π ↔
      CompleteSpace W ∧ (∃ f, M.IsGlobalization (j := K.subtype) ι π f) ∧
        π.HasSquareIntegrableKFiniteTwistMod Z K μ := by
  have hm : m = borel (G ⧸ Z) := BorelSpace.measurable_eq
  subst m
  let _ := borel (G ⧸ Z)
  rw [Measure.isMulLeftInvariant_eq_smul_of_regular μ Measure.haar,
    ContRepresentation.hasSquareIntegrableKFiniteTwistMod_smul_measure_nnreal_iff
      (Measure.haarScalarFactor_pos_of_isHaarMeasure μ Measure.haar).ne']
  exact ⟨fun h ↦ ⟨h.complete, h.exists_globalization, h.twist⟩,
    fun ⟨hc, hg, ht⟩ ↦ ⟨hc, hg, ht⟩⟩

/-- Transport the globalization along a bijective morphism of compact-finite
modules, keeping the representation and character twist fixed. -/
theorem IsEssentiallySquareIntegrableGlobalization.comp
    (h : M.IsEssentiallySquareIntegrableGlobalization ι Z π)
    (e : N.Hom M) (he : Function.Bijective e) :
    N.IsEssentiallySquareIntegrableGlobalization ι Z π := by
  obtain ⟨hc, ⟨f, hf⟩, ht⟩ := h
  exact ⟨hc, ⟨_, hf.comp e he⟩, ht⟩

end TauCeti.GKModule
