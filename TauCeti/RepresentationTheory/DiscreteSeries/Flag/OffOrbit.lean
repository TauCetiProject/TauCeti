/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Accretive
public import TauCeti.RepresentationTheory.DiscreteSeries.Flag.Integral
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Order
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor.ParametricIntegral
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalMinorProd
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# The part of an integral over `U(n)` off the open orbit

Let `ε` be a sign vector, `J = diag ε`, `l : n → ℤ` an injective order, and `B` the group of
invertible matrices upper triangular for `l`. The integral of a density on flags over the indefinite
unitary group `U(ε)` is, up to the normalisation of the Haar measures, its integral over the part of
`U(n)` in the open orbit `U(ε) B`. It is therefore the integral over all of `U(n)` minus the
integral over the `u ∈ U(n)` outside `U(ε) B`.

The densities of interest are quotients of products of principal minors `m_w`
(`Matrix.principalMinorProd`), `y ↦ m_w(yᴴ M y) / m_w'(yᴴ A y)` with `w - w' = 2ρ`. For the
weights `w = -(λ - ρ)` and `w' = -(λ + ρ)` of a discrete series parameter `l = 2λ`, `M = J` and a
strictly accretive `A`, the integral outside the open orbit is
`TauCeti.DiscreteSeries.offOrbitIntegral ε l A`. The integral over `U(ε)` is an orbital integral of
the discrete series, the integral over `U(n)` a character value of `U(n)`, so this is the error
in comparing the two.

## Main definitions

* `TauCeti.DiscreteSeries.offOrbitIntegral`: the integral of
  `m_{-(λ - ρ)}(uᴴ J u) / m_{-(λ + ρ)}(uᴴ A u)` over the `u ∈ U(n)` outside `U(ε) B`.

## Main results

* `TauCeti.DiscreteSeries.offOrbitIntegral_one`: the integral vanishes for the sign vector `1`.
* `TauCeti.DiscreteSeries.offOrbitIntegral_one_right_of_lowestKType_eq_zero`: for `λ = ρ` and
  `A = 1` it is the Haar measure of the complement of the open orbit in `U(n)`.
* `TauCeti.DiscreteSeries.isFlagDensity_principalMinorProd_neg_lowestKType_div` and
  `TauCeti.DiscreteSeries.continuous_principalMinorProd_neg_lowestKType_div`: the integrand is a
  density on flags for `l` injective with entries of one parity, and continuous on `GL n ℂ` for `A`
  strictly accretive.
* `TauCeti.DiscreteSeries.integral_principalMinorProd_div_eq_smul_sub_offOrbitIntegral`: the
  difference formula for the density in `offOrbitIntegral`.
* `TauCeti.DiscreteSeries.analyticAt_offOrbitIntegral`: `offOrbitIntegral ε l` is complex analytic
  at strictly accretive matrices.

## Provenance

Adapted from `New.offOrbitIntegral`, `New.orbital_eq_char_sub_offOrbitIntegral` and
`New.analyticAt_offOrbitIntegral` in `src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). Here the
difference formula is deduced from the one for all densities on flags in `Flag/Integral.lean`.
-/

public section

open MeasureTheory Matrix Set
open scoped ComplexOrder

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {ε : n → ℤˣ} {l : n → ℤ}

/-- **The off-orbit integral.** For a sign vector `ε` with `J = diag ε`, a discrete series parameter
`l = 2λ` and a matrix `A`, the integral of `m_{-(λ - ρ)}(uᴴ J u) / m_{-(λ + ρ)}(uᴴ A u)` over the
`u ∈ U(n)` outside the open orbit `U(ε) B` of the flags of `l`, for the normalized Haar measure of
`U(n)`. Here `m_w` is `Matrix.principalMinorProd`, `λ + ρ` is `paramAddRho l`, and `λ - ρ` is
the lowest `K`-type `lowestKType 1 l` for the sign vector `1`, whose group `K` is `U(n)`. -/
noncomputable def offOrbitIntegral (ε : n → ℤˣ) (l : n → ℤ) (A : Matrix n n ℂ) : ℂ :=
  ∫ u in {u : Matrix.unitaryGroup n ℂ | (u : Matrix n n ℂ) ∈ openFlagOrbit ε l}ᶜ,
    ((u : Matrix n n ℂ)ᴴ * Fock.signMatrix ε * u).principalMinorProd (-lowestKType (1 : n → ℤˣ) l) /
      ((u : Matrix n n ℂ)ᴴ * A * u).principalMinorProd (-paramAddRho l)
    ∂haarProb (Matrix.unitaryGroup n ℂ)

/-- The definition of the off-orbit integral. -/
theorem offOrbitIntegral_def (ε : n → ℤˣ) (l : n → ℤ) (A : Matrix n n ℂ) :
    offOrbitIntegral ε l A =
      ∫ u in {u : Matrix.unitaryGroup n ℂ | (u : Matrix n n ℂ) ∈ openFlagOrbit ε l}ᶜ,
        ((u : Matrix n n ℂ)ᴴ * Fock.signMatrix ε * u).principalMinorProd
            (-lowestKType (1 : n → ℤˣ) l) /
          ((u : Matrix n n ℂ)ᴴ * A * u).principalMinorProd (-paramAddRho l)
        ∂haarProb (Matrix.unitaryGroup n ℂ) :=
  (rfl)

/-- For the sign vector `1`, the open orbit contains `U(n)` and the off-orbit integral is `0`. -/
@[simp]
theorem offOrbitIntegral_one (l : n → ℤ) (A : Matrix n n ℂ) : offOrbitIntegral 1 l A = 0 := by
  have h : {u : Matrix.unitaryGroup n ℂ | (u : Matrix n n ℂ) ∈ openFlagOrbit 1 l} = univ :=
    eq_univ_of_forall fun u ↦ coe_mem_openFlagOrbit_one l (Unitary.toUnits u)
  rw [offOrbitIntegral_def, h, compl_univ, setIntegral_empty]

/-- For a parameter `l = 2λ` with `λ = ρ`, the off-orbit integral at `A = 1` is the normalized Haar
measure of the set of the `u ∈ U(n)` outside the open orbit. -/
theorem offOrbitIntegral_one_right_of_lowestKType_eq_zero (ε : n → ℤˣ) {l : n → ℤ}
    (h : lowestKType (1 : n → ℤˣ) l = 0) :
    offOrbitIntegral ε l 1 = ((haarProb (Matrix.unitaryGroup n ℂ)).real
      {u : Matrix.unitaryGroup n ℂ | (u : Matrix n n ℂ) ∈ openFlagOrbit ε l}ᶜ : ℂ) := by
  have hu (u : Matrix.unitaryGroup n ℂ) : (u : Matrix n n ℂ)ᴴ * u = 1 := by
    rw [← star_eq_conjTranspose, UnitaryGroup.star_mul_self]
  simp only [offOrbitIntegral_def, hu, h, neg_zero, principalMinorProd_zero, principalMinorProd_one,
    div_one, setIntegral_const, Complex.real_smul, mul_one]

/-- Let `l = 2λ` be injective with entries of one parity. For all matrices `M` and `A`,
`y ↦ m_{-(λ - ρ)}(yᴴ M y) / m_{-(λ + ρ)}(yᴴ A y)` is a density on the flags of `l`. For
`M = diag ε` it is the integrand of `offOrbitIntegral ε l A`. -/
theorem isFlagDensity_principalMinorProd_neg_lowestKType_div (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) (M A : Matrix n n ℂ) :
    IsFlagDensity l fun y ↦ (yᴴ * M * y).principalMinorProd (-lowestKType (1 : n → ℤˣ) l) /
      (yᴴ * A * y).principalMinorProd (-paramAddRho l) :=
  isFlagDensity_principalMinorProd_div hl (isKDominant_neg_lowestKType 1 hl hpar)
    (isKDominant_neg_paramAddRho 1 l) (neg_lowestKType_one l) M A

/-- For `A` strictly accretive, the integrand `y ↦ m_{-(λ - ρ)}(yᴴ J y) / m_{-(λ + ρ)}(yᴴ A y)` of
`offOrbitIntegral ε l A`, with `J = diag ε` and `l = 2λ`, is continuous on the general linear
group. -/
theorem continuous_principalMinorProd_neg_lowestKType_div (ε : n → ℤˣ) (l : n → ℤ)
    {A : Matrix n n ℂ} (hA : A.IsStrictlyAccretive) :
    Continuous fun y : GL n ℂ ↦
      ((y : Matrix n n ℂ)ᴴ * Fock.signMatrix ε * y).principalMinorProd
          (-lowestKType (1 : n → ℤˣ) l) /
        ((y : Matrix n n ℂ)ᴴ * A * y).principalMinorProd (-paramAddRho l) :=
  (continuous_principalMinorProd_conjTranspose_mul_mul Fock.isUnit_signMatrix _).div
    (continuous_principalMinorProd_conjTranspose_mul_mul
      ((isUnit_iff_isUnit_det A).2 hA.det_ne_zero.isUnit) _)
    fun y ↦ (hA.conjTranspose_mul_mul_of_isUnit y.isUnit).principalMinorProd_ne_zero _

/-- **The off-orbit integral as a difference.** Let `l` be injective with entries of one parity,
`J = diag ε` and `A` strictly accretive. For the density
`F y = m_{-(λ - ρ)}(yᴴ J y) / m_{-(λ + ρ)}(yᴴ A y)` on flags, where `l = 2λ`, the integral over
`U(ε)` for a Cayley measure is `∫_{U(n)} F - offOrbitIntegral ε l A`, times the total mass of `U(n)`
for the Cayley measure built from the same additive Haar measure. -/
theorem integral_principalMinorProd_div_eq_smul_sub_offOrbitIntegral
    [MeasurableSpace (Fock.unitaryGroup ε)] [BorelSpace (Fock.unitaryGroup ε)]
    [MeasurableSpace (Fock.unitaryGroup (1 : n → ℤˣ))]
    [BorelSpace (Fock.unitaryGroup (1 : n → ℤˣ))]
    (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) [μ.IsAddHaarMeasure]
    (hl : l.Injective) (hpar : ∀ a b, Even (l a - l b)) {A : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) :
    ∫ g : Fock.unitaryGroup ε,
        (((g : GL n ℂ) : Matrix n n ℂ)ᴴ * Fock.signMatrix ε * (g : GL n ℂ)).principalMinorProd
            (-lowestKType (1 : n → ℤˣ) l) /
          (((g : GL n ℂ) : Matrix n n ℂ)ᴴ * A * (g : GL n ℂ)).principalMinorProd (-paramAddRho l)
        ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε) μ =
      (unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ).real univ •
        (∫ u : Matrix.unitaryGroup n ℂ,
            ((u : Matrix n n ℂ)ᴴ * Fock.signMatrix ε * u).principalMinorProd
                (-lowestKType (1 : n → ℤˣ) l) /
              ((u : Matrix n n ℂ)ᴴ * A * u).principalMinorProd (-paramAddRho l)
            ∂haarProb (Matrix.unitaryGroup n ℂ) - offOrbitIntegral ε l A) := by
  exact (isFlagDensity_principalMinorProd_neg_lowestKType_div hl hpar (Fock.signMatrix ε)
    A).integral_eq_smul_integral_haarProb_sub μ
      (continuous_principalMinorProd_neg_lowestKType_div ε l hA)

/-- **Analyticity of the off-orbit integral.** If the entries of `f` are complex analytic at `x` and
`f x` is strictly accretive, then `y ↦ offOrbitIntegral ε l (f y)` is complex analytic at `x`. -/
theorem analyticAt_offOrbitIntegral (ε : n → ℤˣ) (l : n → ℤ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → Matrix n n ℂ} {x : E}
    (hf : ∀ a c, AnalyticAt ℂ (fun y ↦ f y a c) x) (hx : (f x).IsStrictlyAccretive) :
    AnalyticAt ℂ (fun y ↦ offOrbitIntegral ε l (f y)) x := by
  -- The numerator is continuous on the compact group `U(n)`, hence integrable.
  have hc := (continuous_principalMinorProd_conjTranspose_mul_mul
    (Fock.isUnit_signMatrix (ε := ε)) (-lowestKType (1 : n → ℤˣ) l)).comp
      Unitary.continuous_toUnits
  have hint := hc.integrable_of_hasCompactSupport (μ := haarProb (Matrix.unitaryGroup n ℂ))
    (.of_compactSpace _)
  simp only [offOrbitIntegral_def, div_eq_mul_inv]
  exact analyticAt_integral_mul_inv_principalMinorProd _ hint.restrict _ hf hx

end TauCeti.DiscreteSeries
