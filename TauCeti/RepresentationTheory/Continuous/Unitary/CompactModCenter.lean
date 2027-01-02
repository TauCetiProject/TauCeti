/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.RepresentationTheory.CentralCharacter.Unitary
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Continuous.Unitary.UnitarilyEquivalent
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Normed.Algebra.RealField
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.RepresentationTheory.Continuous.Nonarchimedean
import TauCeti.RepresentationTheory.Continuous.Unitary.CentralCharacter
import TauCeti.RepresentationTheory.Continuous.Unitary.Equivalence
import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.FiniteDimensional
import TauCeti.RepresentationTheory.IotaBounded.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.Topology.Algebra.Group.Quotient.Periodic

/-!
# The unitary dual of a group that is compact modulo its centre

Let `G` be a topological group such that `G ⧸ Z(G)` is compact, for instance the unit group of a
finite-dimensional division algebra over a local field. Its strongly continuous irreducible unitary
representations are finite-dimensional
(`ContRepresentation.IsTopologicallyIrreducible.finiteDimensional_of_compactSpace_quotient`). This
file compares them with the algebraic irreducible representations:

* two of them are unitarily equivalent if and only if they are algebraically equivalent;
* an irreducible representation with continuous matrix coefficients occurs among them if and only if
  the centre of `G` acts by scalars of absolute value one. It is enough to check this on a central
  subgroup `Z` with `G ⧸ Z` compact.

If `G` is also nonarchimedean, then the finite-dimensional continuous representations are the smooth
ones. So passing to the underlying algebraic representation identifies the irreducible unitary
representations of `G` with the irreducible smooth representations with unitary central character.

## Main results

* `ContRepresentation.IsTopologicallyIrreducible.unitarilyEquivalent_iff_nonempty_equiv`: unitary
  and algebraic equivalence agree.
* `ContRepresentation.IsTopologicallyIrreducible.isSmooth_toRepresentation`: smoothness, for a
  nonarchimedean group.
* `Representation.IsIrreducible.finiteDimensional_of_forall_exists_norm_eq_one_apply_eq_smul`:
  an irreducible representation with continuous matrix coefficients is finite-dimensional if the
  group is compact modulo a subgroup acting by scalars of absolute value one.
* `Representation.IsIrreducible.exists_isUnitary_nonempty_equiv_iff`: the existence of a unitary
  model for an irreducible representation with continuous matrix coefficients.
* `Representation.IsIrreducible.exists_isUnitary_nonempty_equiv_iff_of_isSmooth`: the same for an
  irreducible smooth representation.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §54.
-/

public section

variable {G V : Type*} [Group G] [TopologicalSpace G] [CompactSpace (G ⧸ Subgroup.center G)]

namespace ContRepresentation.IsTopologicallyIrreducible

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ G V}

section

variable [IsTopologicalGroup G]

/-- **The representation of `G` underlying a strongly continuous, topologically irreducible unitary
representation** on a complex Hilbert space **is algebraically irreducible**, if `G` is compact
modulo its centre: it has no proper nonzero invariant subspace, closed or not. -/
theorem isIrreducible_toRepresentation (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) : π.toRepresentation.IsIrreducible := by
  have := hirr.finiteDimensional_of_compactSpace_quotient le_rfl hu hπ
  exact isTopologicallyIrreducible_iff_isIrreducible.1 hirr

/-- **Unitary and algebraic equivalence agree for irreducible unitary representations** of a group
that is compact modulo its centre. Only one of the two representations has to be irreducible and
strongly continuous. -/
theorem unitarilyEquivalent_iff_nonempty_equiv {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {ρ : ContRepresentation ℂ G W} (hirr : π.IsTopologicallyIrreducible)
    (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ρ.IsUnitary) :
    π.UnitarilyEquivalent ρ ↔ Nonempty (π.toRepresentation.Equiv ρ.toRepresentation) := by
  have := hirr.finiteDimensional_of_compactSpace_quotient le_rfl hu hπ
  refine ⟨fun h ↦ h.nonempty_equiv.map (·.toRepresentationEquiv), fun ⟨e⟩ ↦ ?_⟩
  have := e.toLinearEquiv.finiteDimensional
  exact unitarilyEquivalent_of_equiv hu hρ (hirr.isIrreducible_toRepresentation hu hπ)
    (equivOfEquiv e)

end

/-- **Irreducible unitary representations of a nonarchimedean group that is compact modulo its
centre are smooth**: every vector is fixed by an open subgroup. The representations are strongly
continuous and topologically irreducible, on a complex Hilbert space. -/
theorem isSmooth_toRepresentation [NonarchimedeanGroup G] (hirr : π.IsTopologicallyIrreducible)
    (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v) : π.toRepresentation.IsSmooth := by
  have := hirr.finiteDimensional_of_compactSpace_quotient le_rfl hu hπ
  exact π.isSmooth_toRepresentation_iff.2 hπ

end ContRepresentation.IsTopologicallyIrreducible

namespace Representation.IsIrreducible

omit [CompactSpace (G ⧸ Subgroup.center G)] in
/-- **An irreducible representation with continuous matrix coefficients of a group that is compact
modulo scalars of absolute value one is finite-dimensional.** Here `Z` is a subgroup with `G ⧸ Z`
compact whose elements act by scalars of absolute value one, and the matrix coefficients are those
of all linear forms on `V`. The coefficients are a normed field over `ℝ`, that is, `ℝ` or `ℂ`. -/
theorem finiteDimensional_of_forall_exists_norm_eq_one_apply_eq_smul {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [AddCommGroup V] [Module 𝕜 V] {ρ : Representation 𝕜 G V} (Z : Subgroup G)
    [CompactSpace (G ⧸ Z)] (hirr : ρ.IsIrreducible)
    (hρ : ∀ (φ : Module.Dual 𝕜 V) v, Continuous fun g ↦ φ (ρ g v))
    (h : ∀ z ∈ Z, ∃ c : 𝕜, ‖c‖ = 1 ∧ ∀ v, ρ z v = c • v) : FiniteDimensional 𝕜 V := by
  obtain ⟨ι, hι⟩ := NormedAlgebra.Real.exists_algHom_complex_norm_eq 𝕜
  -- The matrix coefficients are bounded, since `G ⧸ Z` is compact.
  have hb : ρ.IsIotaBounded (ι : 𝕜 →+* ℂ) := isIotaBounded_iff.2 fun φ v ↦ by
    have hper (g z : G) (hz : z ∈ Z) : ‖φ (ρ (g * z) v)‖ = ‖φ (ρ g v)‖ := by
      obtain ⟨c, hc, hcz⟩ := h z hz
      simp [hcz, hc]
    obtain ⟨C, hC⟩ := (isCompact_range
      (QuotientGroup.continuous_liftPeriodic (hρ φ v).norm hper)).bddAbove
    exact ⟨C, fun g ↦ (hι _).trans_le
      (hC ⟨(g : G ⧸ Z), QuotientGroup.liftPeriodic_mk Z _ hper g⟩)⟩
  have := hirr.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have := hb.finiteDimensional_cyclicSubrepresentation v
  rw [toSubmodule_cyclicSubrepresentation, hirr.span_range_apply_eq_top hv] at this
  exact Module.Finite.equiv Submodule.topEquiv

variable [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

omit [CompactSpace (G ⧸ Subgroup.center G)] in
/-- **The unitary representations among the irreducible ones.** Let `G` be compact modulo a central
subgroup `Z`, and let `ρ` be an irreducible representation of dimension `n` with continuous matrix
coefficients. Then `ρ` is equivalent to a continuous unitary representation on
`EuclideanSpace ℂ (Fin n)` if and only if `Z` acts through a unitary character. For the centre of
`G` this says that the central character of `ρ` is unitary.
If `V` is infinite-dimensional, then `n = 0` and both sides are false. -/
theorem exists_isUnitary_nonempty_equiv_iff {Z : Subgroup G} [CompactSpace (G ⧸ Z)]
    (hZ : Z ≤ Subgroup.center G) (hirr : ρ.IsIrreducible)
    (hρ : ∀ (φ : Module.Dual ℂ V) v, Continuous fun g ↦ φ (ρ g v)) {n : ℕ}
    (hn : Module.finrank ℂ V = n) :
    (∃ π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n)),
        Continuous π ∧ π.IsUnitary ∧ Nonempty (ρ.Equiv π.toRepresentation)) ↔
      HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ Z.subtype := by
  refine ⟨fun ⟨π, _, hu, ⟨e⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hirr' : π.IsTopologicallyIrreducible :=
      ContRepresentation.isTopologicallyIrreducible_iff_isIrreducible.2 (e.isIrreducible hirr)
    exact e.hasIotaUnitaryCentralCharacter_iff.2 <|
      ContRepresentation.hasUnitaryCentralCharacter_iff_toRepresentation.1 <|
        hirr'.hasUnitaryCentralCharacter hu hZ
  · have hc (z) (hz : z ∈ Z) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, ρ z v = c • v :=
      hasIotaUnitaryCentralCharacter_iff_forall_exists.1 h ⟨z, hz⟩
    have := hirr.finiteDimensional_of_forall_exists_norm_eq_one_apply_eq_smul _ hρ hc
    exact ρ.exists_isUnitary_nonempty_equiv _ hρ hc hn

omit [CompactSpace (G ⧸ Subgroup.center G)] in
/-- **The unitary representations among the irreducible smooth ones.** Let `G` be a group with
continuous left translations that is compact modulo a central subgroup `Z`, and let `ρ` be an
irreducible smooth representation of dimension `n`. Then `ρ` is equivalent to a continuous unitary
representation on `EuclideanSpace ℂ (Fin n)` if and only if `Z` acts through a unitary character.
If `V` is infinite-dimensional, then `n = 0` and both sides are false. -/
theorem exists_isUnitary_nonempty_equiv_iff_of_isSmooth [ContinuousConstSMul G G] [ρ.IsSmooth]
    {Z : Subgroup G} [CompactSpace (G ⧸ Z)] (hZ : Z ≤ Subgroup.center G) (hirr : ρ.IsIrreducible)
    {n : ℕ} (hn : Module.finrank ℂ V = n) :
    (∃ π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin n)),
        Continuous π ∧ π.IsUnitary ∧ Nonempty (ρ.Equiv π.toRepresentation)) ↔
      HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ Z.subtype :=
  exists_isUnitary_nonempty_equiv_iff hZ hirr
    (fun φ v ↦ ((ρ.isLocallyConstant_orbit v).comp φ).continuous) hn

end Representation.IsIrreducible
