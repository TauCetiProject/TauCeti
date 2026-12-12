/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.DistribChar
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.RestrictedProduct
public import TauCeti.NumberTheory.LocalField.Haar.Character
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.BorelSpace
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.MeasureTheory.Measure.Haar.ResidueClass
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.RingTheory.FractionalIdeal.Norm

/-!
# The normalized Haar measure on the finite adeles

Let `R` be a Dedekind domain with fraction field `K`, countably many places and finite residue
fields, for instance the ring of integers of a number field. The integral finite adeles
`Ô = ∏_v 𝒪_v` are a compact open subring of the finite adele ring `𝔸ᶠ = FiniteAdeleRing R K`, so
there is exactly one additive Haar measure `μ_f` on `𝔸ᶠ` with `μ_f(Ô) = 1`, namely Mathlib's
`MeasureTheory.Measure.addHaarMeasure` at `Ô`. This file shows that it is the restricted product
of the local Haar measures `μ_v` normalized by `μ_v(𝒪_v) = 1`, and computes how it scales under
multiplication by a finite idele.

For a finite idele `a`, the set `a • Ô` is the coordinate box with factors `a_v • 𝒪_v`, which
equal `𝒪_v` at all but finitely many places. Evaluating the restricted product of the `μ_v` on this
box, each factor contributes the normalized absolute value `|a_v|_v` of the local field, so the
Haar character of `a` on the additive group of `𝔸ᶠ` is the finite product `∏ᶠ v, |a_v|_v`, and
multiplication by `a` pushes every additive Haar measure `μ` on `𝔸ᶠ` forward to
`(∏ᶠ v, |a_v|_v)⁻¹ • μ`. At a finite place of a number field, `|·|_v` is the usual norm
`(N v) ^ (-v(·))`
(`IsDedekindDomain.HeightOneSpectrum.normalizedAbsoluteValue_adicCompletion_eq_nnnorm`).

The same computation, factor by factor, handles column vectors. An invertible matrix `g` over
`𝔸ᶠ` lies in `GL_n(𝒪_v)` at almost every place, and at each place it scales the measure of
image sets in `K_vⁿ` by `|det g_v|_v`
(`MeasureTheory.distribHaarChar_eq_normalizedAbsoluteValue_det`). So the measure of image sets in
`(𝔸ᶠ)ⁿ` is multiplied by the module `∏ᶠ v, |(det g)_v|_v` of its determinant
(`Matrix.GeneralLinearGroup.distribHaarChar_pi_restrictedProduct_eq_finprod`).

Two consequences fix the normalization. For a nonzero ideal `N` of `R` with `R ⧸ N` finite, the
completion `NÔ` of `N` in `Ô` has index `#(R ⧸ N)` in `Ô`, so it has measure `#(R ⧸ N)⁻¹`; for the
ring of integers of a number field `#(R ⧸ N)` is the absolute norm of `N`. And when `R` has a
place, `μ_f` is not finite: multiplication by a uniformizer at one place scales it by
`q_v⁻¹ ≠ 1` while preserving the whole space.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.integralAdelesPositiveCompacts`: the integral finite adeles
  `Ô` as a compact set with nonempty interior, at which `addHaarMeasure` is normalized.
* `IsDedekindDomain.FiniteAdeleRing.finiteVectorMeasure`: the additive Haar measure on `(𝔸ᶠ)ⁿ`
  giving `Ôⁿ` mass one (`IsDedekindDomain.FiniteAdeleRing.finiteVectorMeasure_integral`).

## Main results

* `IsDedekindDomain.FiniteAdeleRing.coe_integralAdeles_eq_box`,
  `IsDedekindDomain.FiniteAdeleRing.smul_integralAdeles`: `Ô` and its translate `a • Ô` by a
  finite idele are the coordinate boxes with factors `𝒪_v` and `a_v • 𝒪_v`.
* `IsDedekindDomain.FiniteAdeleRing.addHaarMeasure_eq_restrictedAddHaar`: the Haar measure giving
  `Ô` mass one is the restricted product of local additive Haar measures giving each `𝒪_v` mass
  one.
* `IsDedekindDomain.FiniteAdeleRing.distribHaarChar_eq_finprod`: the Haar character of a finite
  idele `a` is `∏ᶠ v, |a_v|_v`; for the idele concentrated at one place it is the local Haar
  character (`IsDedekindDomain.FiniteAdeleRing.distribHaarChar_unitsOfAdicCompletion`).
* `IsDedekindDomain.FiniteAdeleRing.map_mul_left_eq_inv_finprod_smul`: multiplication by a finite
  idele `a` pushes an additive Haar measure `μ` forward to `(∏ᶠ v, |a_v|_v)⁻¹ • μ`.
* `Matrix.GeneralLinearGroup.distribHaarChar_pi_finiteAdeleRing_eq_distribHaarChar_det`,
  `MeasureTheory.Measure.addHaar_smul_finiteAdeleRing_eq_finprod_mul`: an invertible matrix `g` over
  the finite adeles multiplies the measure of image sets in `(𝔸ᶠ)ⁿ` by the same factor as
  multiplication by `det g` on `𝔸ᶠ`, that is, by `∏ᶠ v, |(det g)_v|_v`.
* `IsDedekindDomain.FiniteAdeleRing.cardQuot_mul_measure_image_ideal`,
  `IsDedekindDomain.FiniteAdeleRing.natCard_mul_measure_image_completedIdeal`,
  `IsDedekindDomain.FiniteAdeleRing.addHaarMeasure_image_completedIdeal`: an open finite-index
  ideal `I` of `Ô` has `[Ô : I]⁻¹` times the measure of `Ô`; in particular the completion `NÔ` of a
  nonzero ideal `N` has `#(R ⧸ N)⁻¹` times the measure of `Ô`, hence mass `#(R ⧸ N)⁻¹`.
* `IsDedekindDomain.FiniteAdeleRing.addHaar_univ_eq_top`: an additive Haar measure on the finite
  adele ring is infinite as soon as `R` has a place.
* `IsDedekindDomain.FiniteAdeleRing.coe_distribHaarChar_eq_inv_absNorm`: for a number field, the
  Haar character of a finite idele, its idele norm, is the inverse of the absolute norm of its
  fractional ideal.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, Vol. 1,
  2nd ed., Cambridge University Press (2023), §3.5, pp. 186–189 (the modulus of an automorphism
  and Lemma 3.63 with the restricted product of Haar measures following it).
* A. V. Sutherland, *Number Theory I*, MIT 18.785 lecture notes, Lecture 23, §23.3, p. 6.
* A. Weil, *Basic Number Theory*, Chapter I, §2 (the module of an automorphism of a
  finite-dimensional vector space is the module of its determinant).
* grh-lean states the scaling of Haar measure on `(𝔸ᶠ)ⁿ` by `GL_n` as
  `New.map_mulVec_haar_finAdele` (`src/Lib/Adelic/Adeles/IdeleModulus.lean`;
  https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); no code of
  that file is used here.
-/

public section
noncomputable section

open MeasureTheory Measure RestrictedProduct TauCeti
open scoped NNReal ENNReal Pointwise

namespace IsDedekindDomain.FiniteAdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

section PositiveCompacts

variable [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]

/-- The integral finite adeles `Ô = ∏_v 𝒪_v`, as a compact set with nonempty interior: they are
compact since every `𝒪_v` is, and open. Mathlib's `MeasureTheory.Measure.addHaarMeasure` at this
set is the additive Haar measure on the finite adele ring giving `Ô` mass one. -/
def integralAdelesPositiveCompacts : TopologicalSpace.PositiveCompacts (FiniteAdeleRing R K) where
  carrier := integralAdeles R K
  isCompact' := isCompact_integralAdeles
  interior_nonempty' := ⟨0, by
    rw [(isOpen_integralAdeles R K).interior_eq]
    exact zero_mem _⟩

/-- The compact set `integralAdelesPositiveCompacts R K` is the set of integral finite adeles. -/
@[simp]
theorem coe_integralAdelesPositiveCompacts :
    (integralAdelesPositiveCompacts R K : Set (FiniteAdeleRing R K)) = integralAdeles R K :=
  (rfl)

end PositiveCompacts

/-! ### Finite adelic vectors -/

section Vector

variable [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
variable (n : Type*) [Fintype n]

/-- The additive Haar measure on the finite adelic vectors `(𝔸ᶠ)ⁿ` giving the integral vectors
`Ôⁿ` mass one: the product of copies of the Haar measure on `𝔸ᶠ` giving `Ô` mass one. -/
def finiteVectorMeasure : Measure (n → FiniteAdeleRing R K) :=
  Measure.pi fun _ : n ↦ addHaarMeasure (integralAdelesPositiveCompacts R K)

/-- `finiteVectorMeasure` is an additive Haar measure. -/
instance isAddHaarMeasure_finiteVectorMeasure : (finiteVectorMeasure R K n).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure _

/-- The integral finite adelic vectors `Ôⁿ` have mass one. -/
@[simp]
theorem finiteVectorMeasure_integral :
    finiteVectorMeasure R K n (Set.univ.pi fun _ : n ↦ (integralAdeles R K : Set _)) = 1 := by
  simp only [finiteVectorMeasure, Measure.pi_pi,
    ← coe_integralAdelesPositiveCompacts, addHaarMeasure_self, Finset.prod_const_one]

end Vector

/-- The integral finite adeles are the coordinate box with factors the local integer rings. -/
theorem coe_integralAdeles_eq_box :
    (integralAdeles R K : Set (FiniteAdeleRing R K)) =
      box fun v : HeightOneSpectrum R ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  -- Both sides read the coordinates of a finite adele, through the coercions of
  -- `FiniteAdeleRing R K` and of the underlying restricted product, which agree by definition.
  Set.ext fun _ ↦ mem_integralAdeles.trans mem_box.symm

variable {R K} in
/-- Multiplying the integral finite adeles by a finite idele `a` gives the coordinate box with
factors `a_v • 𝒪_v`. -/
theorem smul_integralAdeles (a : (FiniteAdeleRing R K)ˣ) :
    a • (integralAdeles R K : Set (FiniteAdeleRing R K)) =
      box fun v : HeightOneSpectrum R ↦
        (a : FiniteAdeleRing R K) v • (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, mem_integralAdeles, Units.smul_def,
    smul_eq_mul]
  simp_rw [mul_apply, coe_units_inv_apply]
  refine Iff.trans (forall_congr' fun v ↦ ?_) mem_box.symm
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (coe_units_apply_ne_zero a v), smul_eq_mul]
  -- The two sides differ only in the coercion through which the coordinate `x v` is read, that of
  -- `FiniteAdeleRing R K` or that of the underlying restricted product; they agree by definition.
  exact Iff.rfl

/-! ### The restricted product of the local Haar measures -/

section Restricted

variable [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]

/-- **The normalized Haar measure on the finite adeles is a restricted product.** The additive
Haar measure on the finite adele ring giving the integral finite adeles `Ô` mass one is the
restricted product of local additive Haar measures `μ v` with `μ v 𝒪_v = 1`. -/
theorem addHaarMeasure_eq_restrictedAddHaar
    [∀ v : HeightOneSpectrum R, MeasurableSpace (v.adicCompletion K)]
    [∀ v : HeightOneSpectrum R, BorelSpace (v.adicCompletion K)]
    (μ : ∀ v : HeightOneSpectrum R, Measure (v.adicCompletion K))
    [∀ v, (μ v).IsAddHaarMeasure] (hμ : ∀ v, μ v (v.adicCompletionIntegers K) = 1) :
    addHaarMeasure (integralAdelesPositiveCompacts R K) =
      restrictedAddHaar (fun v : HeightOneSpectrum R ↦ v.adicCompletionIntegers K) μ
        (.of_forall hμ) := by
  -- `FiniteAdeleRing R K` is the restricted product, but instance search does not see through
  -- that definition, so the restricted product measure is named at the type of finite adeles.
  let ν : Measure (FiniteAdeleRing R K) :=
    restrictedAddHaar (fun v : HeightOneSpectrum R ↦ v.adicCompletionIntegers K) μ (.of_forall hμ)
  have : ν.IsAddHaarMeasure := isAddHaarMeasure_restrictedAddHaar _ _ _
  refine (addHaarMeasure_eq_iff (integralAdelesPositiveCompacts R K) ν).2 ?_
  rw [coe_integralAdelesPositiveCompacts, coe_integralAdeles_eq_box]
  exact (restrictedAddHaar_box_self _ _ _).trans (by simp [hμ])

variable {R K}

/-- **The Haar character of a finite idele.** Multiplication by a finite idele `a` scales additive
Haar measure on the finite adele ring by `∏ᶠ v, |a_v|_v`, the finite product of the normalized
absolute values of its components. -/
@[simp]
theorem distribHaarChar_eq_finprod (a : (FiniteAdeleRing R K)ˣ) :
    distribHaarChar (FiniteAdeleRing R K) a =
      ∏ᶠ v : HeightOneSpectrum R,
        (normalizedAbsoluteValue (v.adicCompletion K) ((a : FiniteAdeleRing R K) v) : ℝ≥0) := by
  let B (v : HeightOneSpectrum R) := AddSubgroup.ofClass (v.adicCompletionIntegers K)
  have _ : Fact (∀ v, IsOpen (B v : Set (v.adicCompletion K))) :=
    ⟨fun v ↦ Valued.isOpen_valuationSubring _⟩
  have hBc (v : HeightOneSpectrum R) : IsCompact (B v : Set (v.adicCompletion K)) :=
    isCompact_iff_compactSpace.2 (v.compactSpace_adicCompletionIntegers (K := K))
  let a' (v : HeightOneSpectrum R) := unitsProj K v a
  have ha' : ∀ᶠ v in Filter.cofinite, a' v • (B v : Set (v.adicCompletion K)) = B v := by
    simpa only [a', Units.smul_def, coe_unitsProj_apply, B, AddSubgroup.coe_ofClass] using
      eventually_smul_adicCompletionIntegers a
  have hcoord (x : FiniteAdeleRing R K) (v : HeightOneSpectrum R) :
      (a • x) v = a' v • x v := by
    simp only [Units.smul_def, smul_eq_mul, mul_apply, a', coe_unitsProj_apply]
  refine (ContinuousAddEquiv.distribHaarChar_eq_finprod_of_restrictedProduct
    (B := B) (ContinuousAddEquiv.refl (FiniteAdeleRing R K)) hBc a a' ha' hcoord).trans ?_
  exact finprod_congr fun v ↦ by
    simp only [distribHaarChar_eq_normalizedAbsoluteValue, a', coe_unitsProj_apply]

/-- **Scaling of Haar measure on the finite adeles.** Multiplication by a finite idele `a` pushes
every additive Haar measure `μ` on the finite adele ring forward to `(∏ᶠ v, |a_v|_v)⁻¹ • μ`. -/
theorem map_mul_left_eq_inv_finprod_smul (μ : Measure (FiniteAdeleRing R K))
    [μ.IsAddHaarMeasure] (a : (FiniteAdeleRing R K)ˣ) :
    μ.map ((a : FiniteAdeleRing R K) * ·) =
      (∏ᶠ v : HeightOneSpectrum R,
        (normalizedAbsoluteValue (v.adicCompletion K) ((a : FiniteAdeleRing R K) v) : ℝ≥0))⁻¹ •
        μ := by
  rw [← distribHaarChar_eq_finprod, ← map_smul_eq_inv_distribHaarChar_smul]
  simp only [Units.smul_def, smul_eq_mul]

/-- The finite idele concentrated at a place `v` with component `u` scales additive Haar measure
on the finite adele ring by the Haar character of `u` on the completion `K_v`. -/
theorem distribHaarChar_unitsOfAdicCompletion (v : HeightOneSpectrum R)
    (u : (v.adicCompletion K)ˣ) :
    distribHaarChar (FiniteAdeleRing R K) (unitsOfAdicCompletion K v u) =
      distribHaarChar (v.adicCompletion K) u := by
  classical
  rw [distribHaarChar_eq_finprod, finprod_eq_single _ v fun w hw ↦ by
      rw [coe_unitsOfAdicCompletion_apply, ofAdicCompletion_apply_of_ne K hw, map_one,
        NNRat.cast_one],
    coe_unitsOfAdicCompletion_apply, ofAdicCompletion_apply_self,
    distribHaarChar_eq_normalizedAbsoluteValue]

/-- **The finite adeles have infinite Haar measure.** When `R` has a place `v`, every additive
Haar measure on the finite adele ring gives it infinite mass: multiplication by a uniformizer at
`v` scales the measure by `q_v⁻¹ ≠ 1` but preserves the whole space. -/
theorem addHaar_univ_eq_top [Nonempty (HeightOneSpectrum R)] (μ : Measure (FiniteAdeleRing R K))
    [μ.IsAddHaarMeasure] : μ Set.univ = ∞ := by
  obtain ⟨v⟩ := ‹Nonempty (HeightOneSpectrum R)›
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := v.adicCompletion K)
  have hchar : distribHaarChar (FiniteAdeleRing R K) (unitsOfAdicCompletion K v π) ≠ 1 := by
    rw [distribHaarChar_unitsOfAdicCompletion, distribHaarChar_of_isUniformizer hπ, ne_eq,
      inv_eq_one]
    exact_mod_cast Finite.one_lt_card.ne'
  have h := distribHaarChar_mul μ (unitsOfAdicCompletion K v π) Set.univ
  rw [Set.smul_set_univ] at h
  by_contra htop
  have h0 : μ Set.univ ≠ 0 := (isOpen_univ.measure_pos μ ⟨0, Set.mem_univ _⟩).ne'
  exact hchar (by exact_mod_cast (ENNReal.mul_eq_right h0 htop).1 h)

end Restricted

/-! ### The Haar character of the general linear group -/

section GeneralLinearGroup

variable [Countable (HeightOneSpectrum R)] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {R K}

/-- **The Haar character of `GL_n` over the finite adeles.** An invertible matrix `g` over the
finite adele ring multiplies the measure of image sets in the column vectors `ι → 𝔸ᶠ` by the
same factor as multiplication by its determinant on `𝔸ᶠ`, that is, by
`∏ᶠ v, |(det g)_v|_v` (`IsDedekindDomain.FiniteAdeleRing.distribHaarChar_eq_finprod`). -/
@[simp]
theorem _root_.Matrix.GeneralLinearGroup.distribHaarChar_pi_finiteAdeleRing_eq_distribHaarChar_det
    (g : GL ι (FiniteAdeleRing R K)) :
    distribHaarChar (ι → FiniteAdeleRing R K) g =
      distribHaarChar (FiniteAdeleRing R K) (Matrix.GeneralLinearGroup.det g) := by
  -- Compute both sides factorwise; at each place, use the local formula for `GL_n`.
  rw [distribHaarChar_eq_finprod]
  refine (g.distribHaarChar_pi_restrictedProduct_eq_finprod
    (R := fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
    (O := fun v ↦ v.adicCompletionIntegers K)).trans (finprod_congr fun v ↦ ?_)
  -- The determinant commutes with the evaluation at `v`, which reads off the coordinate at `v`
  -- of a finite adele.
  let f : FiniteAdeleRing R K →+* v.adicCompletion K :=
    evalRingHom (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
      (B := fun v ↦ v.adicCompletionIntegers K) (𝓕 := Filter.cofinite) v
  have hf (x : FiniteAdeleRing R K) : f x = x v := evalRingHom_apply _ x v
  have hdet : (Matrix.GeneralLinearGroup.map f g).val.det =
      (Matrix.GeneralLinearGroup.det g : FiniteAdeleRing R K) v := by
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, hf,
      Matrix.GeneralLinearGroup.val_det_apply] using
        congrArg Units.val (Matrix.GeneralLinearGroup.map_det f g)
  rw [distribHaarChar_eq_normalizedAbsoluteValue_det]
  exact congrArg (fun x ↦ (normalizedAbsoluteValue (v.adicCompletion K) x : ℝ≥0)) hdet

omit [Countable (HeightOneSpectrum R)] in
/-- The determinant moduli of a finite adelic matrix have finite multiplicative support, so the
finitary product in the image-set Haar scaling formula can be evaluated as a finite product. -/
theorem _root_.Matrix.GeneralLinearGroup.hasFiniteMulSupport_normalizedAbsoluteValue_det
    (g : GL ι (FiniteAdeleRing R K)) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum R ↦
      (normalizedAbsoluteValue (v.adicCompletion K)
        ((g : Matrix ι ι (FiniteAdeleRing R K)).det v) : ℝ≥0) := by
  have h := hasFiniteMulSupport_distribHaarChar
    (fun v : HeightOneSpectrum R ↦ AddSubgroup.ofClass (v.adicCompletionIntegers K))
    (fun _ ↦ Valued.isOpen_valuationSubring _)
    (fun v ↦ isCompact_iff_compactSpace.2 (v.compactSpace_adicCompletionIntegers (K := K)))
    (fun v ↦ unitsProj K v (Matrix.GeneralLinearGroup.det g)) (by
      simpa only [Units.smul_def, coe_unitsProj_apply, AddSubgroup.coe_ofClass] using
        eventually_smul_adicCompletionIntegers (Matrix.GeneralLinearGroup.det g))
  simpa only [distribHaarChar_eq_normalizedAbsoluteValue, coe_unitsProj_apply,
    Matrix.GeneralLinearGroup.val_det_apply] using h

/-- **Scaling of Haar measure on finite adelic vectors by `GL_n`.** For every additive Haar measure
`μ` on the column vectors `ι → 𝔸ᶠ`, every invertible matrix `g` over the finite adele ring and
every set `s`, `μ (g • s) = |det g|_f * μ s`, where `|a|_f = ∏ᶠ v, |a_v|_v` is the module of the
finite idele `a`. -/
theorem _root_.MeasureTheory.Measure.addHaar_smul_finiteAdeleRing_eq_finprod_mul
    (μ : Measure (ι → FiniteAdeleRing R K)) [μ.IsAddHaarMeasure]
    (g : GL ι (FiniteAdeleRing R K)) (s : Set (ι → FiniteAdeleRing R K)) :
    μ (g • s) = (∏ᶠ v : HeightOneSpectrum R, (normalizedAbsoluteValue (v.adicCompletion K)
      ((g : Matrix ι ι (FiniteAdeleRing R K)).det v) : ℝ≥0)) * μ s := by
  rw [← distribHaarChar_mul, g.distribHaarChar_pi_finiteAdeleRing_eq_distribHaarChar_det,
    distribHaarChar_eq_finprod]
  simp_rw [Matrix.GeneralLinearGroup.val_det_apply]

end GeneralLinearGroup

/-! ### The normalization on completed ideals -/

section CompletedIdeal

variable {R K}

/-- **The measure of a measurable finite-index ideal in `Ô`.** Any measurable ideal `I` of
`integralAdeles R K` with finite index (`I.cardQuot ≠ 0`) satisfies
`I.cardQuot * μ (↑ '' I) = μ Ô` for every additively left-invariant measure `μ` on the finite
adele ring. This is `Subring.cardQuot_mul_measure_image_ideal` for the open subring `Ô`. -/
theorem cardQuot_mul_measure_image_ideal (μ : Measure (FiniteAdeleRing R K))
    [μ.IsAddLeftInvariant] {I : Ideal (integralAdeles R K)}
    (hI_meas : MeasurableSet (I : Set (integralAdeles R K))) (hI : I.cardQuot ≠ 0) :
    (I.cardQuot : ℝ≥0∞) * μ (((↑) : integralAdeles R K → FiniteAdeleRing R K) ''
      (I : Set (integralAdeles R K))) = μ (integralAdeles R K) :=
  (integralAdeles R K).toSubring.cardQuot_mul_measure_image_ideal
    (isOpen_integralAdeles R K).measurableSet μ hI_meas hI

/-- **The measure of a completed ideal.** For a nonzero ideal `N` of `R` with `R ⧸ N` finite, the
completion `NÔ` of `N` in the integral finite adeles has `#(R ⧸ N)` times smaller measure than `Ô`
for every additively left-invariant measure on the finite adele ring: it has index `#(R ⧸ N)` in
`Ô`. -/
theorem natCard_mul_measure_image_completedIdeal (μ : Measure (FiniteAdeleRing R K))
    [μ.IsAddLeftInvariant] {N : Ideal R} (hN : N ≠ ⊥) [Finite (R ⧸ N)] :
    Nat.card (R ⧸ N) * μ (((↑) : integralAdeles R K → FiniteAdeleRing R K) ''
      (completedIdeal K N : Set (integralAdeles R K))) = μ (integralAdeles R K) := by
  have hcard : (completedIdeal K N).cardQuot = Nat.card (R ⧸ N) := by
    rw [cardQuot_completedIdeal K hN, Submodule.cardQuot_apply]
  rw [← hcard]
  exact cardQuot_mul_measure_image_ideal μ (isOpen_completedIdeal K hN).measurableSet
    (hcard ▸ Nat.card_pos.ne')

/-- **The normalization on completed ideals.** For a nonzero ideal `N` of `R` with `R ⧸ N` finite,
the completion `NÔ` of `N` in the integral finite adeles has mass `#(R ⧸ N)⁻¹` for the additive
Haar measure giving `Ô` mass one. Over the ring of integers of a number field, `#(R ⧸ N)` is the
absolute norm `Ideal.absNorm N`. -/
theorem addHaarMeasure_image_completedIdeal [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    {N : Ideal R} (hN : N ≠ ⊥) [Finite (R ⧸ N)] :
    addHaarMeasure (integralAdelesPositiveCompacts R K)
        (((↑) : integralAdeles R K → FiniteAdeleRing R K) ''
          (completedIdeal K N : Set (integralAdeles R K))) =
      (Nat.card (R ⧸ N) : ℝ≥0∞)⁻¹ := by
  have h := natCard_mul_measure_image_completedIdeal
    (addHaarMeasure (integralAdelesPositiveCompacts R K)) hN
  rw [← coe_integralAdelesPositiveCompacts, addHaarMeasure_self, mul_comm] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left h

end CompletedIdeal

/-! ### The idele norm of a finite idele of a number field -/

section NumberField

open NumberField
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- **The idele norm of a finite idele is the inverse norm of its ideal.** Multiplication by a
finite idele `x` of a number field scales additive Haar measure on the finite adeles by
`|x| = ∏_v |x_v|_v = N(x)⁻¹`, where `N(x)` is the absolute norm of the fractional ideal of `x`. -/
theorem coe_distribHaarChar_eq_inv_absNorm (x : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (distribHaarChar (FiniteAdeleRing (𝓞 K) K) x : ℝ) =
      (FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ := by
  -- the component of `x` at `v` has normalized absolute value `N(v) ^ (-ord_v(x))`
  have hnorm (v : HeightOneSpectrum (𝓞 K)) :
      normalizedAbsoluteValue (v.adicCompletion K) ((x : FiniteAdeleRing (𝓞 K) K) v) =
        (Ideal.absNorm v.asIdeal : ℚ≥0) ^ (-adicOrd x v) := by
    have hx := coe_units_apply_ne_zero x v
    have h := normalizedValuationWithZero_coe (Units.mk0 _ hx)
    rw [Units.val_mk0, v.normalizedValuationWithZero_adicCompletion] at h
    rw [normalizedAbsoluteValue_apply_ne_zero _ hx,
      v.natCard_residueField_adicCompletion_eq_absNorm, adicOrd_def, ← WithZero.log_inv, h]
    rfl
  have hQ (f : HeightOneSpectrum (𝓞 K) → ℚ) : ((∏ᶠ v, f v : ℚ) : ℝ) = ∏ᶠ v, (f v : ℝ) :=
    (Rat.castHom ℝ : ℚ →* ℝ).map_finprod_of_injective Rat.cast_injective f
  have hN (f : HeightOneSpectrum (𝓞 K) → NNReal) :
      ((∏ᶠ v, f v : NNReal) : ℝ) = ∏ᶠ v, (f v : ℝ) :=
    (NNReal.toRealHom : NNReal →* ℝ).map_finprod_of_injective NNReal.coe_injective f
  rw [distribHaarChar_eq_finprod, ← FractionalIdeal.finprod_zpow_count_units_eq_absNorm, hQ, hN,
    ← finprod_inv_distrib]
  refine finprod_congr fun v ↦ ?_
  rw [count_coe_toFractionalIdeal, Rat.cast_zpow, Rat.cast_natCast, ← zpow_neg,
    ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hnorm]
  simp

end NumberField

end IsDedekindDomain.FiniteAdeleRing
