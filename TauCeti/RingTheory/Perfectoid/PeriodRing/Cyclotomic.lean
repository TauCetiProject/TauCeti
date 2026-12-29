/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Localization.PeriodLine
public import TauCeti.RingTheory.Perfectoid.PeriodRing.ACris.IntegralLogarithm
public import TauCeti.RingTheory.Perfectoid.PeriodRing.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The cyclotomic period line and the rings `B_cris` and `B_max`

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The logarithm
`ε ↦ log[ε]` is a `ℤ_p`-linear map from the Tate module `ℤ_p(1) = T_p(Rˣ)` to `A_cris`
(`ACris.tateLogarithm`). The image of its rationalization `ℚ_p(1) → B⁺_cris` is the period
line of `B⁺_cris`, and the image of that in `B⁺_max` is the period line of `B⁺_max`. The rings
`B_cris` and `B_max` are obtained by inverting all nonzero elements of these lines.

The definitions are made for every `R`. The lines have dimension one, and their nonzero elements
are nonzerodivisors, only under further hypotheses, such as `R = O_C` for a complete algebraically
closed extension `C` of `ℚ_p`. In general a nonzero period may be a zero divisor, and `B_cris` may
then be the zero ring. If `R` has no nontrivial compatible system of `p`-power roots of unity, the
lines are zero and nothing is inverted.

## Main definitions

* `rationalTateLogarithm p R`: the logarithm `ℚ_p(1) → B⁺_cris`.
* `BCrisPlus.periodLine p R`, `BMaxPlus.periodLine p R`: the period lines.
* `BCris p R`, `BMax p R`: the localizations at the submonoids `Submodule.nonzeroClosure` generated
  by the nonzero elements of these lines.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §2.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2.
-/

public noncomputable section

open scoped TauCeti.Perfectoid.ACris TensorProduct

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- The rational Tate logarithm `ℚ_p(1) → B⁺_cris`, the scalar extension of the logarithm
`ε ↦ log[ε]` on the whole Tate module.

Roadmap section: PadicPeriodRings §4.3. -/
def rationalTateLogarithm :
    ℚ_[p] ⊗[ℤ_[p]] TateModule p (Additive Rˣ) →ₗ[ℚ_[p]] BCrisPlus p R :=
  ((IsScalarTower.toAlgHom ℤ_[p] (ACris p R) (BCrisPlus p R)).toLinearMap.comp
    (ACris.tateLogarithm p R)).liftBaseChange ℚ_[p]

@[simp]
theorem rationalTateLogarithm_tmul (a : ℚ_[p]) (x : TateModule p (Additive Rˣ)) :
    rationalTateLogarithm p R (a ⊗ₜ x) =
      a • algebraMap (ACris p R) (BCrisPlus p R) (ACris.tateLogarithm p R x) := by
  simp [rationalTateLogarithm]

/-- The cyclotomic period line of `B⁺_cris`: the image of `ℚ_p(1)` under the logarithm.

Roadmap section: PadicPeriodRings §5.1. -/
def BCrisPlus.periodLine : Submodule ℚ_[p] (BCrisPlus p R) :=
  LinearMap.range (rationalTateLogarithm p R)

/-- The period line of `B⁺_cris` is the range of the rational Tate logarithm. -/
theorem BCrisPlus.periodLine_def :
    BCrisPlus.periodLine p R = LinearMap.range (rationalTateLogarithm p R) := (rfl)

variable {p R} in
/-- The elements of the period line of `B⁺_cris` are the values of the rational Tate logarithm. -/
theorem BCrisPlus.mem_periodLine_iff {x : BCrisPlus p R} :
    x ∈ BCrisPlus.periodLine p R ↔ ∃ y, rationalTateLogarithm p R y = x := by
  rw [BCrisPlus.periodLine_def, LinearMap.mem_range]

/-- The values of the rational Tate logarithm belong to the period line. -/
@[simp]
theorem rationalTateLogarithm_mem_periodLine (y : ℚ_[p] ⊗[ℤ_[p]] TateModule p (Additive Rˣ)) :
    rationalTateLogarithm p R y ∈ BCrisPlus.periodLine p R :=
  BCrisPlus.mem_periodLine_iff.mpr ⟨y, rfl⟩

/-- The crystalline period ring `B_cris` of `R`: the localization of `B⁺_cris` obtained by inverting
all nonzero elements of the cyclotomic period line. No period is chosen, and `R` is not assumed to
be a domain, since the construction does not use it.

Roadmap section: PadicPeriodRings §5.1. -/
abbrev BCris := Localization (BCrisPlus.periodLine p R).nonzeroClosure

/-- The cyclotomic period line of `B⁺_max`: the image of the period line of `B⁺_cris` under the
comparison map.

Roadmap section: PadicPeriodRings §5.2. -/
def BMaxPlus.periodLine : Submodule ℚ_[p] (BMaxPlus p R) :=
  (BCrisPlus.periodLine p R).map (toBMaxPlus p R).toLinearMap

/-- The period line of `B⁺_max` is the image of the period line of `B⁺_cris`. -/
theorem BMaxPlus.periodLine_def :
    BMaxPlus.periodLine p R = (BCrisPlus.periodLine p R).map (toBMaxPlus p R).toLinearMap := (rfl)

variable {p R} in
/-- The elements of the period line of `B⁺_max` are the images of those of the period line of
`B⁺_cris`. -/
theorem BMaxPlus.mem_periodLine_iff {y : BMaxPlus p R} :
    y ∈ BMaxPlus.periodLine p R ↔ ∃ x ∈ BCrisPlus.periodLine p R, toBMaxPlus p R x = y := by
  rw [BMaxPlus.periodLine_def, Submodule.mem_map]
  rfl

variable {p R} in
/-- The comparison map `B⁺_cris → B⁺_max` sends the period line to the period line. -/
theorem toBMaxPlus_mem_periodLine {x : BCrisPlus p R} (hx : x ∈ BCrisPlus.periodLine p R) :
    toBMaxPlus p R x ∈ BMaxPlus.periodLine p R :=
  BMaxPlus.mem_periodLine_iff.mpr ⟨x, hx, rfl⟩

/-- The maximal period ring `B_max` of `R`: the localization of `B⁺_max` obtained by inverting all
nonzero elements of the cyclotomic period line. No period is chosen, and `R` is not assumed to be a
domain, since the construction does not use it.

Roadmap section: PadicPeriodRings §5.2. -/
abbrev BMax := Localization (BMaxPlus.periodLine p R).nonzeroClosure

end TauCeti.Perfectoid
