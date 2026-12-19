/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.MeasureTheory.Measure.Haar.RestrictedProduct.Basic
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.LocalField.Units.Haar.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.BorelSpace
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units

/-!
# The normalized Haar measure on the finite ideles

Let `R` be a Dedekind domain with fraction field `K`, countably many places and finite residue
fields, for instance the ring of integers of a number field. The everywhere-integral finite ideles
`Ôˣ = ∏_v 𝒪_vˣ` (`IsDedekindDomain.FiniteAdeleRing.integralUnits`) are a compact open subgroup of
the finite idele group `𝔸ᶠˣ`, so there is exactly one Haar measure `d^×x_f` on `𝔸ᶠˣ` with
`d^×x_f(Ôˣ) = 1`, namely Mathlib's `MeasureTheory.Measure.haarMeasure` at `Ôˣ`. This file shows that
it is the restricted product of the local Haar measures `d^×x_v` on `K_vˣ` normalized by
`d^×x_v(𝒪_vˣ) = 1`, carried to `𝔸ᶠˣ` by the isomorphism of topological groups
`IsDedekindDomain.FiniteAdeleRing.unitsContinuousMulEquiv` between the finite ideles and the
restricted product of the `K_vˣ` with respect to the `𝒪_vˣ`. This is the finite part of the
normalized Haar measure on the ideles; it is the multiplicative counterpart of
`IsDedekindDomain.FiniteAdeleRing.addHaarMeasure_eq_restrictedAddHaar` for the finite adeles.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.integralUnitsPositiveCompacts`: the everywhere-integral finite
  ideles `Ôˣ` as a compact set with nonempty interior, at which `haarMeasure` is normalized.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.haarMeasure_integralUnits_eq_map_restrictedHaar`: the Haar
  measure on the finite ideles giving `Ôˣ` mass one is the restricted product of local Haar
  measures giving each `𝒪_vˣ` mass one.
* `IsDedekindDomain.HeightOneSpectrum.unitsHaar_units_adicCompletionIntegers`: the normalized
  local Haar measure gives `𝒪_vˣ` mass one.
* `TauCeti.FiniteAdeleRing.haarMeasure_preimage_box`: if `C v = 𝒪_vˣ` outside a finite set,
  the corresponding box of finite ideles has mass `∏ᶠ v, d^×x_v(C v)`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, Vol. 1,
  2nd ed., Cambridge University Press (2023), Lemma 3.63 and the measure construction following
  it, pp. 188–189.
-/

public section
noncomputable section

open MeasureTheory Measure RestrictedProduct TauCeti
open scoped RestrictedProduct

namespace IsDedekindDomain.FiniteAdeleRing

open HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

section PositiveCompacts

variable [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]

/-- The everywhere-integral finite ideles `Ôˣ = ∏_v 𝒪_vˣ`, as a compact set with nonempty interior:
they form a compact open subgroup of the finite ideles. Mathlib's
`MeasureTheory.Measure.haarMeasure` at this set is the Haar measure on the finite ideles giving
`Ôˣ` mass one. -/
def integralUnitsPositiveCompacts : TopologicalSpace.PositiveCompacts 𝔸ᶠ[R, K]ˣ where
  carrier := integralUnits R K
  isCompact' := isCompact_integralUnits R K
  interior_nonempty' := ⟨1, by
    rw [(isOpen_integralUnits R K).interior_eq]
    exact one_mem _⟩

/-- The compact set `integralUnitsPositiveCompacts R K` is the set of everywhere-integral finite
ideles. -/
@[simp]
theorem coe_integralUnitsPositiveCompacts :
    (integralUnitsPositiveCompacts R K : Set 𝔸ᶠ[R, K]ˣ) = integralUnits R K :=
  (rfl)

end PositiveCompacts

variable [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  [∀ v : HeightOneSpectrum R, MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum R, BorelSpace (v.adicCompletion K)]

/-- **The normalized Haar measure on the finite ideles is a restricted product.** The Haar measure
on the finite ideles giving the everywhere-integral finite ideles `Ôˣ` mass one is the restricted
product of local Haar measures `μ v` on `K_vˣ` with `μ v 𝒪_vˣ = 1`, carried to the finite ideles
by `unitsContinuousMulEquiv`. -/
theorem haarMeasure_integralUnits_eq_map_restrictedHaar
    (μ : ∀ v : HeightOneSpectrum R, Measure (v.adicCompletion K)ˣ) [∀ v, (μ v).IsHaarMeasure]
    (hμ : ∀ v, μ v (Submonoid.ofClass (v.adicCompletionIntegers K)).units = 1) :
    haarMeasure (integralUnitsPositiveCompacts R K) =
      (restrictedHaar (fun v : HeightOneSpectrum R ↦
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units) μ (.of_forall hμ)).map
          (unitsContinuousMulEquiv R K).symm := by
  refine (haarMeasure_eq_iff (integralUnitsPositiveCompacts R K) _).2 ?_
  rw [coe_integralUnitsPositiveCompacts,
    map_apply (map_continuous (unitsContinuousMulEquiv R K).symm).measurable
      (isOpen_integralUnits R K).measurableSet, ← preimage_unitsContinuousMulEquiv_box,
    ← Set.preimage_comp]
  simp [hμ]

end IsDedekindDomain.FiniteAdeleRing

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- At a place with finite residue field, the normalized multiplicative Haar measure gives
mass one to the units of the completed integer ring. -/
@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.unitsHaar_units_adicCompletionIntegers
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)]
    [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)] :
    unitsHaar (v.adicCompletion K) (Submonoid.ofClass (v.adicCompletionIntegers K)).units = 1 := by
  rw [v.units_adicCompletionIntegers_eq_unitFiltration_zero, unitsHaar_unitFiltration_zero]

namespace TauCeti.FiniteAdeleRing

variable (R K) [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  [∀ v : HeightOneSpectrum R, MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum R, BorelSpace (v.adicCompletion K)]

/-- The Haar measure on the finite ideles giving `Ôˣ` mass one assigns to any box whose
factors are `𝒪_vˣ` outside a finite set the product of the normalized local masses. -/
theorem haarMeasure_preimage_box {C : ∀ v : HeightOneSpectrum R, Set (v.adicCompletion K)ˣ}
    (hC : ∀ᶠ v in Filter.cofinite, C v = (Submonoid.ofClass (v.adicCompletionIntegers K)).units) :
    haarMeasure (integralUnitsPositiveCompacts R K) (unitsContinuousMulEquiv R K ⁻¹' box C) =
      ∏ᶠ v, unitsHaar (v.adicCompletion K) (C v) := by
  have he : MeasurableEmbedding (unitsContinuousMulEquiv R K).symm :=
    (unitsContinuousMulEquiv R K).symm.toHomeomorph.measurableEmbedding
  rw [haarMeasure_integralUnits_eq_map_restrictedHaar R K _
    (fun v ↦ v.unitsHaar_units_adicCompletionIntegers), he.map_apply,
    Function.LeftInverse.preimage_preimage (unitsContinuousMulEquiv R K).apply_symm_apply,
    restrictedHaar_box_eq_finprod _ _ _ hC]

end TauCeti.FiniteAdeleRing
