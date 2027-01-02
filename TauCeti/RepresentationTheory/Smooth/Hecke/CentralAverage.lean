/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport.CentralAverage
public import TauCeti.RepresentationTheory.Smooth.Hecke.CentralCharacter

/-!
# The integrated action of an average over the centre

Let `Z` be a closed normal subgroup of a Hausdorff topological group `G`, for instance a closed
subgroup of the centre, and let `ρ` be a smooth representation of `G` over a commutative semiring on
which `Z` acts through a character `ω`. A test function `f` with compact support acts on `ρ` by an
integral over `G`. Its average

`f^ω(g) = ∫_Z ω(z) f(g z) dν(z)`

has central character `ω⁻¹` and compact support modulo `Z`, and acts on `ρ` by an integral over
`G ⧸ Z`. The two operators agree if the Haar measures on `Z`, `G ⧸ Z` and `G` satisfy Weil's
formula.

## Main results

* `TauCeti.HaarMeasureWithValues.integratedActionMod_averageMod`: `ρ(f^ω) = ρ(f)`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.4 and §4.2.
-/

public section

open Function LocallyConstant Representation

namespace TauCeti.HaarMeasureWithValues

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommMonoid V] [Module A V] {Z : Subgroup G} [Z.Normal] [IsClosed (Z : Set G)]
  {ω : Z →* Aˣ}

/-- **The average of `f` acts as `f`.** Let `Z` act on `ρ` through `ω`. The average of `f` against
`ω⁻¹` acts on `ρ`, by integration over `G ⧸ Z`, as `f` does by integration over `G`, if the Haar
measure on `G` is the one attached to those on `Z` and `G ⧸ Z`. -/
theorem integratedActionMod_averageMod
    (ν : HaarMeasureWithValues A Z) (μ : HaarMeasureWithValues A (G ⧸ Z))
    (ρ : Representation A G V) [ρ.IsSmooth] (hρ : ∀ (z : Z) v, ρ z v = ω z • v)
    (hω : IsSmoothCharacter ω) (f : compactlySupported A G A) :
    μ.integratedActionMod ρ hρ (averageMod hω.inv ν f) =
      (extension ν μ).integratedAction ρ f := by
  ext v
  rw [integratedActionMod_apply, integratedAction_apply, integral_extension]
  congr 1
  ext q
  induction q using QuotientGroup.induction_on with | H g =>
  rw [orbitIntegrandMod_apply_mk, averageMod_apply, cosetIntegral_apply_mk,
    ← LinearMap.toSpanSingleton_apply A V (ρ g v), ← CompactOpensAddContent.integral_comp_comm]
  congr 1
  ext z
  simp [hρ, Units.smul_def, mul_smul]

end TauCeti.HaarMeasureWithValues
