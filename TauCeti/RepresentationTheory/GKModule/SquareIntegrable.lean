/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.Twist
public import TauCeti.RepresentationTheory.GKModule.Globalization

/-!
# Essentially square-integrable globalizations

For a real reductive group take `Z` to be the connected real split centre,
`K` a maximal compact subgroup and `ι` the map to the complexified Lie algebra.
The condition asks for a Hilbert globalization of the compact-finite module
which is unitary and square-integrable after a positive real twist. We use Haar measure on the
quotient with its Borel σ-algebra.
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
unitary with square-integrable compact-finite matrix coefficients modulo `Z`
after twisting by a continuous positive character. Both the intertwiner and
the derivative test concern the original action. -/
structure IsEssentiallySquareIntegrableGlobalization (M : GKModule Ad V)
    (ι : GroupLieAlgebra I G →ₗ[ℝ] 𝔤) (Z : Subgroup G) [Z.Normal]
    (π : ContRepresentation ℂ G W) : Prop where
  /-- The inner product space of the realization is complete. -/
  complete : CompleteSpace W
  /-- The module identifies with the compact-finite vectors for the original action. -/
  exists_globalization : ∃ f, M.IsGlobalization ι π f
  /-- A continuous positive character makes the action unitary and the compact-finite
  coefficients square-integrable for Haar measure on the quotient. -/
  twist :
    letI := borel (G ⧸ Z)
    letI : BorelSpace (G ⧸ Z) := ⟨rfl⟩
    π.HasSquareIntegrableTwist Z K Measure.haar

variable {M : GKModule Ad V} {ι : GroupLieAlgebra I G →ₗ[ℝ] 𝔤} {Z : Subgroup G} [Z.Normal]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [LieRingModule 𝔤 U] [LieModule ℂ 𝔤 U]
  {N : GKModule Ad U} {π : ContRepresentation ℂ G W}

/-- Transport the globalization along a bijective morphism of compact-finite
modules, keeping the representation and character twist fixed. -/
theorem IsEssentiallySquareIntegrableGlobalization.comp
    (h : M.IsEssentiallySquareIntegrableGlobalization ι Z π)
    (e : N.Hom M) (he : Function.Bijective e) :
    N.IsEssentiallySquareIntegrableGlobalization ι Z π := by
  obtain ⟨hc, ⟨f, hf⟩, ht⟩ := h
  exact ⟨hc, ⟨_, hf.comp e he⟩, ht⟩

end TauCeti.GKModule
