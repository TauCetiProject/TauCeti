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
import TauCeti.MeasureTheory.Measure.Haar.Unique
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

* `TauCeti.DiscreteSeries.IsFlagDensity.integral_eq_smul_integral_haarProb_sub`: the integral of a
  density on flags over `U(ε)` as a difference of integrals over `U(n)`.
* `TauCeti.DiscreteSeries.isFlagDensity_principalMinorProd_div`: quotients of products of principal
  minors that are densities on flags. The equivariance behind it is
  `TauCeti.DiscreteSeries.principalMinorProd_conjTranspose_mul_mul_of_mem_blockTriangularGroup`.
* `TauCeti.DiscreteSeries.offOrbitIntegral_one`: the integral vanishes for the sign vector `1`.
* `TauCeti.DiscreteSeries.offOrbitIntegral_one_right_of_lowestKType_eq_zero`: for `λ = ρ` and
  `A = 1` it is the Haar measure of the complement of the open orbit in `U(n)`.
* `TauCeti.DiscreteSeries.integral_principalMinorProd_div_eq_smul_sub_offOrbitIntegral`: the
  difference formula for the density in `offOrbitIntegral`.
* `TauCeti.DiscreteSeries.analyticAt_offOrbitIntegral`: `offOrbitIntegral ε l` is complex analytic
  at strictly accretive matrices.

## Provenance

Adapted from `New.offOrbitIntegral`, `New.weightMinors_conjTranspose_mul_mul_borel`,
`New.diagChar_div_diagChar_eq_twoRho`, `New.orbital_eq_char_sub_offOrbitIntegral` and
`New.analyticAt_offOrbitIntegral` in `src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). Here the
difference formula is for all densities on flags, and the quotients have general weights.
-/

public section

open MeasureTheory Matrix Set
open scoped ComplexOrder

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrices of `U(n)` in the open orbit `U(ε) B` form a measurable set. -/
private theorem measurableSet_coe_mem_openFlagOrbit (ε : n → ℤˣ) (o : n → ℤ) :
    MeasurableSet {u : Matrix.unitaryGroup n ℂ | (u : Matrix n n ℂ) ∈ openFlagOrbit ε o} :=
  ((isOpen_openFlagOrbit ε o).preimage continuous_subtypeVal).measurableSet

section Difference

variable {o : n → ℤ} {ε : n → ℤˣ}
  [MeasurableSpace (Fock.unitaryGroup ε)] [BorelSpace (Fock.unitaryGroup ε)]
  [MeasurableSpace (Fock.unitaryGroup (1 : n → ℤˣ))]
  [BorelSpace (Fock.unitaryGroup (1 : n → ℤˣ))]
  (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) [μ.IsAddHaarMeasure]

/-- The identification of `U(diag 1)` with `U(n)` carries a Cayley measure to its total mass times
the normalized Haar measure. -/
private theorem map_cayleyMeasure_one :
    (unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ).map
        (unitaryEquivOfEq (Fock.unitaryGroup_one (ι := n))) =
      unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ univ •
        haarProb (Matrix.unitaryGroup n ℂ) := by
  let ν := unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ
  have : ν.IsHaarMeasure := unitaryGroupOf.isHaarMeasure_cayleyMeasure _
    (by simp [Fock.signMatrix_one]) (by simp [Fock.signMatrix_one])
  let g := unitaryEquivOfEq (Fock.unitaryGroup_one (ι := n))
  have hg : Continuous g := continuous_unitaryEquivOfEq _
  have : (ν.map g).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure ν g.toMonoidHom hg g.surjective
  -- Both sides are left-invariant with the same total mass.
  have : (ν univ • haarProb (Matrix.unitaryGroup n ℂ)).IsHaarMeasure :=
    .smul _ (NeZero.ne _) (measure_ne_top _ _)
  have : IsFiniteMeasure (ν univ • haarProb (Matrix.unitaryGroup n ℂ)) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq (ν.map g) _ ?_
  simp [ν, Measure.map_apply hg.measurable .univ]

/-- **Integrals of densities on flags and the complement of the open orbit.** Let `F` be a density
on the flags of `o` with values in a real normed space, continuous on `GL n ℂ`. Its integral over
`U(ε)` for a Cayley measure is its integral over `U(n)` minus the integral over the `u ∈ U(n)`
outside the open orbit `U(ε) B`, times the total mass of `U(n)` for the Cayley measure built from
the same additive Haar measure. The integrals over `U(n)` are for the normalized Haar measure. -/
theorem IsFlagDensity.integral_eq_smul_integral_haarProb_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F)
    (hFc : Continuous fun y : GL n ℂ ↦ F y) :
    ∫ g : Fock.unitaryGroup ε, F ((g : GL n ℂ) : Matrix n n ℂ)
        ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε) μ =
      (unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ).real univ •
        (∫ u : Matrix.unitaryGroup n ℂ, F u ∂haarProb (Matrix.unitaryGroup n ℂ) -
          ∫ u in {u : Matrix.unitaryGroup n ℂ | (u : Matrix n n ℂ) ∈ openFlagOrbit ε o}ᶜ,
            F u ∂haarProb (Matrix.unitaryGroup n ℂ)) := by
  let g := unitaryEquivOfEq (Fock.unitaryGroup_one (ι := n))
  have hg : Continuous g := continuous_unitaryEquivOfEq _
  have hge := (hg.isClosedEmbedding g.injective).measurableEmbedding
  have hFu : Continuous fun u : Matrix.unitaryGroup n ℂ ↦ F u :=
    hFc.comp Unitary.continuous_toUnits
  have hint : Integrable (fun u : Matrix.unitaryGroup n ℂ ↦ F u)
      (haarProb (Matrix.unitaryGroup n ℂ)) :=
    hFu.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← eq_sub_of_add_eq (integral_add_compl (measurableSet_coe_mem_openFlagOrbit ε o) hint),
    measureReal_def, ← integral_smul_measure, ← Measure.restrict_smul, ← map_cayleyMeasure_one μ,
    hge.setIntegral_map]
  simpa [g] using hF.integral_mul_left_eq_setIntegral (ε := ε) μ hFc 1

end Difference

section PrincipalMinors

variable {l w w' : n → ℤ}

/-- For `b` upper triangular for the injective order `l` and a weight `w` antitone along `l`,
`m_w((y b)ᴴ M (y b)) = |∏ i, b i i ^ w i| ^ 2 * m_w(yᴴ M y)`. -/
theorem principalMinorProd_conjTranspose_mul_mul_of_mem_blockTriangularGroup (hl : l.Injective)
    (hw : IsKDominant (1 : n → ℤˣ) l w) (M y : Matrix n n ℂ) {b : GL n ℂ}
    (hb : b ∈ blockTriangularGroup ℂ l) :
    ((y * (b : Matrix n n ℂ))ᴴ * M * (y * (b : Matrix n n ℂ))).principalMinorProd w =
      (‖diagChar w (b : Matrix n n ℂ)‖ ^ 2 : ℝ) * (yᴴ * M * y).principalMinorProd w := by
  have hd := apply_self_ne_zero_of_mem_blockTriangularGroup ℂ hb hl
  have hbt : (b : Matrix n n ℂ).BlockTriangular l := mem_blockTriangularGroup_iff.1 hb
  have hstar : diagChar w (b : Matrix n n ℂ)ᴴ = star (diagChar w (b : Matrix n n ℂ)) := by
    simp [diagChar_def]
  have h : (y * (b : Matrix n n ℂ))ᴴ * M * (y * (b : Matrix n n ℂ)) =
      (b : Matrix n n ℂ)ᴴ * (yᴴ * M * y * (b : Matrix n n ℂ)) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, hw.principalMinorProd_mul_left hl (by simp) hbt.conjTranspose (by simpa using hd),
    hw.principalMinorProd_mul_right hl (by simp) hbt hd, hstar, mul_left_comm, Complex.star_def,
    Complex.conj_mul', mul_comm]
  simp

/-- **Quotients of principal minors as densities on flags.** Let `l` be injective and `w`, `w'`
weights antitone along `l` whose difference is the sum `2ρ` of the positive roots for `l`. For all
matrices `M` and `A`, `y ↦ m_w(yᴴ M y) / m_w'(yᴴ A y)` is a density on the flags of `l`. -/
theorem isFlagDensity_principalMinorProd_div (hl : l.Injective)
    (hw : IsKDominant (1 : n → ℤˣ) l w) (hw' : IsKDominant (1 : n → ℤˣ) l w')
    (hρ : w = w' + twoRhoOn l fun _ _ ↦ True) (M A : Matrix n n ℂ) :
    IsFlagDensity l fun y ↦
      (yᴴ * M * y).principalMinorProd w / (yᴴ * A * y).principalMinorProd w' := by
  refine isFlagDensity_def.2 ⟨hl, fun y b hb ↦ ?_⟩
  have hd := apply_self_ne_zero_of_mem_blockTriangularGroup ℂ hb hl
  have h0 : ‖diagChar w' (b : Matrix n n ℂ)‖ ≠ 0 := by
    simpa [diagChar_def, Finset.prod_eq_zero_iff] using fun i ↦ zpow_ne_zero _ (hd i)
  have hadd : ‖diagChar w (b : Matrix n n ℂ)‖ = ‖diagChar w' (b : Matrix n n ℂ)‖ *
      ‖diagChar (twoRhoOn l fun _ _ ↦ True) (b : Matrix n n ℂ)‖ := by
    rw [hρ, diagChar_add hd, norm_mul]
  rw [Units.val_mul,
    principalMinorProd_conjTranspose_mul_mul_of_mem_blockTriangularGroup hl hw M _ hb,
    principalMinorProd_conjTranspose_mul_mul_of_mem_blockTriangularGroup hl hw' A _ hb,
    mul_div_mul_comm, ← Complex.ofReal_div, hadd, mul_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 h0), Complex.real_smul]

end PrincipalMinors

section OffOrbit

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
  have hw : IsKDominant (1 : n → ℤˣ) l (-lowestKType (1 : n → ℤˣ) l) :=
    isKDominant_iff.2 fun a b _ hab ↦ neg_le_neg <|
      isKDominant_iff.1 (isKDominant_lowestKType (1 : n → ℤˣ) hl hpar) b a rfl (neg_lt_neg hab)
  have hρ : -lowestKType (1 : n → ℤˣ) l = -paramAddRho l + twoRhoOn l fun _ _ ↦ True := by
    ext a
    simp [lowestKType_def, sub_eq_neg_add, add_comm]
  exact (isFlagDensity_principalMinorProd_div hl hw (isKDominant_neg_paramAddRho 1 l) hρ
    (Fock.signMatrix ε) A).integral_eq_smul_integral_haarProb_sub μ
    ((continuous_principalMinorProd_conjTranspose_mul_mul Fock.isUnit_signMatrix _).div
      (continuous_principalMinorProd_conjTranspose_mul_mul
        ((isUnit_iff_isUnit_det A).2 hA.det_ne_zero.isUnit) _)
      fun y ↦ (hA.conjTranspose_mul_mul_same
        (mulVec_injective_of_isUnit y.isUnit)).principalMinorProd_ne_zero _)

/-- **Analyticity of the off-orbit integral.** If the entries of `f` are complex analytic at `x` and
`f x` is strictly accretive, then `y ↦ offOrbitIntegral ε l (f y)` is complex analytic at `x`. -/
theorem analyticAt_offOrbitIntegral (ε : n → ℤˣ) (l : n → ℤ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → Matrix n n ℂ} {x : E}
    (hf : ∀ a c, AnalyticAt ℂ (fun y ↦ f y a c) x) (hx : (f x).IsStrictlyAccretive) :
    AnalyticAt ℂ (fun y ↦ offOrbitIntegral ε l (f y)) x := by
  simp only [offOrbitIntegral_def, div_eq_mul_inv]
  exact analyticAt_integral_mul_inv_principalMinorProd _
    ((continuous_principalMinorProd_conjTranspose_mul_mul Fock.isUnit_signMatrix _).comp
      (Unitary.continuous_toUnits)) _ hf hx

end OffOrbit

end TauCeti.DiscreteSeries
