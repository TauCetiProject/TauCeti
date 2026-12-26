/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.Normed.Ring.CompatibleNorm
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Gauge

/-!
# The normed ring structure of the spectral gauge

Let `R` be a Hausdorff uniform Huber ring and `ϖ` a pseudouniformiser of `R` with compatible
`p`-power roots. Then the spectral gauge `|·|_ϖ` (`PseudoUniformizerRoots.gauge`) is a ring norm.
If `R` carries its additive group uniformity, this norm induces exactly the original uniformity.
We install it as an explicitly chosen `NormedCommRing` structure, retaining the original ring and
uniform space definitionally, so completeness transfers without a new completion.

This is the analogue for the spectral gauge of `TauCeti.Huber.tateNormedCommRing`, which installs
the gauge norm of a norm datum. The spectral gauge is moreover power-multiplicative. None of the
structures here are registered as global instances: different `ϖ` can give different norms.

## Main definitions

* `TauCeti.Perfectoid.PseudoUniformizerRoots.gaugeRingNorm`: the spectral gauge as a ring norm.
* `TauCeti.Perfectoid.PseudoUniformizerRoots.gaugeNormedCommRing`: the ring normed by the
  spectral gauge, with its original uniformity.

## Main results

* `TauCeti.Perfectoid.PseudoUniformizerRoots.uniformity_gaugeRingNorm`: the spectral gauge
  induces the original uniformity.
-/

public section

open TauCeti.Huber
open scoped Uniformity

namespace TauCeti.Perfectoid.PseudoUniformizerRoots

variable {p : ℕ} {R : Type*} [CommRing R]

section RingNorm

variable [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R] [IsUniform R] [T1Space R]
  (ϖ : PseudoUniformizerRoots p R)

/-- The spectral gauge of a Hausdorff ring, as a genuine ring norm. -/
noncomputable def gaugeRingNorm : RingNorm R :=
  { ϖ.gauge with eq_zero_of_map_eq_zero' := fun _ hx ↦ ϖ.gauge_eq_zero_iff.mp hx }

/-- The ring norm is the spectral gauge pointwise. -/
@[simp]
theorem gaugeRingNorm_apply (x : R) : ϖ.gaugeRingNorm x = ϖ.gauge x := (rfl)

end RingNorm

section Uniformity

variable [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsHuberRing R]
  [IsUniform R] [T2Space R] (ϖ : PseudoUniformizerRoots p R)

/-- The spectral gauge ring norm induces the original additive group uniformity. -/
theorem uniformity_gaugeRingNorm :
    𝓤 R = @uniformity R ϖ.gaugeRingNorm.toNormedRing.toUniformSpace :=
  ϖ.gaugeRingNorm.uniformity_eq_of_hasBasis_nhds_zero ϖ.gauge_hasBasis_nhds_zero

/-- The ring `R` normed by the spectral gauge, with the original uniformity and topology.
This is an abbreviation so that the inherited ring and uniform space remain definitionally
unchanged for consumers. It is not a global instance: different `ϖ` can give different norms. -/
noncomputable abbrev gaugeNormedCommRing : NormedCommRing R :=
  ϖ.gaugeRingNorm.toNormedCommRingOfUniformity ϖ.uniformity_gaugeRingNorm

/-- The compatible normed structure has the spectral gauge as its norm. -/
@[simp]
theorem norm_gaugeNormedCommRing (x : R) :
    @norm R ϖ.gaugeNormedCommRing.toNorm x = ϖ.gauge x := (rfl)

/-- The compatible normed structure retains the original commutative ring. -/
@[simp]
theorem commRing_gaugeNormedCommRing :
    ϖ.gaugeNormedCommRing.toCommRing = (inferInstance : CommRing R) := (rfl)

/-- The compatible normed structure retains the original uniform space. -/
@[simp]
theorem uniformSpace_gaugeNormedCommRing :
    ϖ.gaugeNormedCommRing.toUniformSpace = (inferInstance : UniformSpace R) := (rfl)

/-- The spectral gauge norm is ultrametric. -/
theorem isUltrametricDist_gaugeNormedCommRing :
    letI := ϖ.gaugeNormedCommRing
    IsUltrametricDist R := by
  let := ϖ.gaugeNormedCommRing
  exact IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm ϖ.isNonarchimedean_gauge

/-- The spectral gauge norm is normalized at one on a nonzero ring. -/
theorem normOneClass_gaugeNormedCommRing [Nontrivial R] :
    letI := ϖ.gaugeNormedCommRing
    NormOneClass R := by
  let := ϖ.gaugeNormedCommRing
  exact ⟨ϖ.gauge_one⟩

end Uniformity

end TauCeti.Perfectoid.PseudoUniformizerRoots
