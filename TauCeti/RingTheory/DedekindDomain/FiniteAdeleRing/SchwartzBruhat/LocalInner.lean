/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local inner products of Schwartz–Bruhat functions

This file defines the local inner product `IsDedekindDomain.FiniteAdeleRing.localInner` of
complex-valued functions on a finite power of the finite adeles above a set `S` of finite places.
This pairing supplies the local Gram factor for data indexed by Schwartz–Bruhat functions in the
Schrödinger model.

A Schwartz–Bruhat function above `S` need not have compact support on the whole finite adele
space. When the local integer rings are compact, restricting it to the box `integralBox Sᶜ` of
vectors integral outside `S` has compact support
(`IsSchwartzBruhatAbove.hasCompactSupport_indicator_integralBox_compl_places`). Consequently, for
any measure with open sets measurable (in particular any Borel measure), multiplying a
Schwartz–Bruhat function by a locally integrable function gives an integrable function on
`integralBox Sᶜ` (`IsSchwartzBruhatAbove.integrableOn_integralBox_compl_places_mul_left`), and
when the measure is finite on compact sets every Schwartz–Bruhat function is itself integrable on
`integralBox Sᶜ`.

The local inner product integrates `conj f * g` over `integralBox Sᶜ`. It is conjugate symmetric,
sesquilinear on integrable pairs (and on finite sums of Schwartz–Bruhat functions against a
continuous opposite argument), and positive definite on Schwartz–Bruhat functions when the local
integer rings are compact and the measure has open sets measurable, is finite on compact sets, and
assigns positive measure to nonempty open sets. On the indicator of `integralBox S`, the local
squared norm equals `(μ.real (piIntegralAdeles R K ι) : ℂ)`, which agrees with the measure of the
integral lattice when finite (in particular `1` for Haar measure normalized by that lattice) and
is `0` when that lattice has infinite measure.

## Provenance

Adapted from `New.localInner`, `New.IsSchwartzBruhat.integrableOn_mul`, and
`New.integralBox_compl_inter` in [ShortProof], grh-lean
(https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207`,
`src/Lib/Weil/MixedModel/SchwartzBruhat.lean` (Apache 2.0). No source code is copied.
-/

public section
noncomputable section

open Function Set MeasureTheory
open scoped ComplexConjugate

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Finite ι]
  {S : Set (HeightOneSpectrum R)} {f g : (ι → FiniteAdeleRing R K) → ℂ}

namespace IsSchwartzBruhatAbove

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
  [MeasurableSpace (ι → FiniteAdeleRing R K)] [OpensMeasurableSpace (ι → FiniteAdeleRing R K)]

/-- For compact local integer rings and a measure with open sets measurable (e.g. a Borel measure),
multiplying a Schwartz–Bruhat function above `S` on the left by a locally integrable function gives
an integrable function on the complementary integral box `integralBox Sᶜ`. -/
theorem integrableOn_integralBox_compl_places_mul_left (hg : IsSchwartzBruhatAbove S g)
    {μ : Measure (ι → FiniteAdeleRing R K)} (hf : LocallyIntegrable f μ) :
    IntegrableOn (fun x ↦ f x * g x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ := by
  rw [← integrable_indicator_iff (integralBox (K := K) (ι := ι) Sᶜ).isOpen.measurableSet]
  have heq : (integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator (fun x ↦ f x * g x) =
      fun x ↦ f x • (integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator g x :=
    funext fun _ ↦ by simp only [indicator_mul_right, smul_eq_mul]
  rw [heq]
  exact hf.integrable_smul_right_of_hasCompactSupport
    ((integralBox Sᶜ).isClopen.continuous_indicator hg.isLocallyConstant.continuous)
    hg.hasCompactSupport_indicator_integralBox_compl_places

/-- For compact local integer rings and a measure with open sets measurable that is finite on
compact sets (e.g. a Borel measure finite on compact sets), every Schwartz–Bruhat function above
`S` is integrable on the complementary integral box `integralBox Sᶜ`. -/
theorem integrableOn_integralBox_compl_places (hf : IsSchwartzBruhatAbove S f)
    (μ : Measure (ι → FiniteAdeleRing R K)) [IsFiniteMeasureOnCompacts μ] :
    IntegrableOn f (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ := by
  rw [← integrable_indicator_iff (integralBox (K := K) (ι := ι) Sᶜ).isOpen.measurableSet]
  exact ((integralBox Sᶜ).isClopen.continuous_indicator
    hf.isLocallyConstant.continuous).integrable_of_hasCompactSupport
    hf.hasCompactSupport_indicator_integralBox_compl_places

end IsSchwartzBruhatAbove

variable [MeasurableSpace (ι → FiniteAdeleRing R K)]

/-- The local inner product above `S`, with respect to `μ`: integrate `conj f * g` over the
vectors integral outside `S`. With Haar measure normalized by the integral vectors this is
the usual local pairing. -/
def localInner (S : Set (HeightOneSpectrum R)) (μ : Measure (ι → FiniteAdeleRing R K))
    (f g : (ι → FiniteAdeleRing R K) → ℂ) : ℂ :=
  ∫ x in (integralBox (K := K) (ι := ι) Sᶜ : Set _), conj (f x) * g x ∂μ

/-- The defining integral of the local pairing. -/
theorem localInner_def (S : Set (HeightOneSpectrum R))
    (μ : Measure (ι → FiniteAdeleRing R K)) (f g : (ι → FiniteAdeleRing R K) → ℂ) :
    localInner S μ f g =
      ∫ x in (integralBox (K := K) (ι := ι) Sᶜ : Set _), conj (f x) * g x ∂μ := (rfl)

variable (S) (μ : Measure (ι → FiniteAdeleRing R K))

/-- The local pairing vanishes when its first argument is zero. -/
@[simp]
theorem localInner_zero_left : localInner S μ 0 g = 0 := by simp [localInner]

/-- The local pairing vanishes when its second argument is zero. -/
@[simp]
theorem localInner_zero_right : localInner S μ f 0 = 0 := by simp [localInner]

/-- The local pairing is conjugate symmetric. -/
@[simp]
theorem localInner_conj_symm : conj (localInner S μ g f) = localInner S μ f g := by
  rw [localInner, ← integral_conj, localInner]
  congr 1
  ext x
  simp [mul_comm]

/-- Scalar multiplication in the second argument of the local pairing. -/
@[simp]
theorem localInner_smul_right (c : ℂ) : localInner S μ f (c • g) = c * localInner S μ f g := by
  simp only [localInner, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- Scalar multiplication in the first argument conjugates the scalar. -/
@[simp]
theorem localInner_smul_left (c : ℂ) :
    localInner S μ (c • f) g = conj c * localInner S μ f g := by
  rw [← localInner_conj_symm, localInner_smul_right, map_mul, localInner_conj_symm]

/-- Additivity of the local pairing in the second argument for pairs with integrable integrands on
`integralBox Sᶜ`. -/
theorem localInner_add_right {h : (ι → FiniteAdeleRing R K) → ℂ}
    (hg : IntegrableOn (fun x ↦ conj (f x) * g x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ)
    (hh : IntegrableOn (fun x ↦ conj (f x) * h x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ) :
    localInner S μ f (g + h) = localInner S μ f g + localInner S μ f h := by
  simp only [localInner, Pi.add_apply, mul_add]
  exact integral_add hg hh

/-- Additivity of the local pairing in the first argument for pairs with integrable integrands on
`integralBox Sᶜ`. -/
theorem localInner_add_left {h : (ι → FiniteAdeleRing R K) → ℂ}
    (hf : IntegrableOn (fun x ↦ conj (f x) * h x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ)
    (hg : IntegrableOn (fun x ↦ conj (g x) * h x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ) :
    localInner S μ (f + g) h = localInner S μ f h + localInner S μ g h := by
  simp only [localInner, Pi.add_apply, map_add, add_mul]
  exact integral_add hf hg

/-- The value of the local pairing on the diagonal is the integral of the squared norm. -/
theorem localInner_self : localInner S μ f f =
    ((∫ x in (integralBox (K := K) (ι := ι) Sᶜ : Set _), ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  simp only [localInner, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal]

/-- Diagonal values of the local pairing have zero imaginary part. -/
@[simp]
theorem localInner_self_im : (localInner S μ f f).im = 0 := by
  rw [localInner_self, Complex.ofReal_im]

/-- Diagonal values of the local pairing have nonnegative real part. -/
theorem localInner_self_re_nonneg : 0 ≤ (localInner S μ f f).re := by
  rw [localInner_self, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ sq_nonneg _

section Normalization

variable [OpensMeasurableSpace (ι → FiniteAdeleRing R K)]

/-- The local squared norm of the `integralBox S` indicator is the real-valued mass
`μ.real (piIntegralAdeles R K ι)` (as a complex number). This agrees with the measure of the
integral lattice when finite—in particular it is `1` for Haar measure normalized by that
lattice—and equals `0` when the integral lattice has infinite measure. -/
theorem localInner_integralBox :
    localInner S μ ((integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ 1))
      ((integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ 1)) =
      (μ.real (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) : ℂ) := by
  rw [localInner_self]
  congr 1
  have hcomp :
      (fun x ↦ ‖(integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) =
        (↑(integralBox (K := K) (ι := ι) S) : Set (ι → FiniteAdeleRing R K)).indicator
          (fun _ ↦ (1 : ℝ)) := by
    have h0 := (Set.indicator_comp_of_zero (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)
      (s := (↑(integralBox (K := K) (ι := ι) S) : Set (ι → FiniteAdeleRing R K)))
      (f := fun _ ↦ (1 : ℂ))).symm
    exact h0.trans (by congr 1; ext; simp)
  rw [hcomp, setIntegral_indicator (integralBox (K := K) (ι := ι) S).isOpen.measurableSet,
    Set.inter_comm, integralBox_inter_integralBox_compl, setIntegral_const, smul_eq_mul, mul_one]

end Normalization

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
  [OpensMeasurableSpace (ι → FiniteAdeleRing R K)] [IsFiniteMeasureOnCompacts μ]

/-- Finite-sum additivity of the local pairing in the second argument for Schwartz–Bruhat summands
against a continuous first argument, when local integer rings are compact and `μ` has open sets
measurable and is finite on compact sets. -/
theorem localInner_sum_right {κ : Type*} (s : Finset κ)
    (hf : Continuous f) {g : κ → (ι → FiniteAdeleRing R K) → ℂ}
    (hg : ∀ i ∈ s, IsSchwartzBruhatAbove S (g i)) :
    localInner S μ f (∑ i ∈ s, g i) = ∑ i ∈ s, localInner S μ f (g i) := by
  classical
  have hint : ∀ h, IsSchwartzBruhatAbove S h →
      IntegrableOn (fun x ↦ conj (f x) * h x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ := by
    intro h hh
    rw [← integrable_indicator_iff (integralBox (K := K) (ι := ι) Sᶜ).isOpen.measurableSet]
    have heq : (integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator (fun x ↦ conj (f x) * h x) =
        fun x ↦ conj (f x) * (integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator h x :=
      funext fun _ ↦ indicator_mul_right _ _ _
    rw [heq]
    exact ((Complex.continuous_conj.comp hf).mul ((integralBox Sᶜ).isClopen.continuous_indicator
      hh.isLocallyConstant.continuous)).integrable_of_hasCompactSupport
      (by simpa only [Pi.mul_def] using
        hh.hasCompactSupport_indicator_integralBox_compl_places.mul_left)
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hga : IsSchwartzBruhatAbove S (g a) := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, IsSchwartzBruhatAbove S (g i) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : IsSchwartzBruhatAbove S (∑ i ∈ s, g i) :=
      Finset.sum_induction g (IsSchwartzBruhatAbove S) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        IsSchwartzBruhatAbove.zero hgs
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      localInner_add_right S μ (hint _ hga) (hint _ hsum), ih hgs]

/-- Finite-sum additivity of the local pairing in the first argument for Schwartz–Bruhat summands
against a continuous second argument, when local integer rings are compact and `μ` has open sets
measurable and is finite on compact sets. -/
theorem localInner_sum_left {κ : Type*} (s : Finset κ)
    {f : κ → (ι → FiniteAdeleRing R K) → ℂ} (hf : ∀ i ∈ s, IsSchwartzBruhatAbove S (f i))
    (hg : Continuous g) :
    localInner S μ (∑ i ∈ s, f i) g = ∑ i ∈ s, localInner S μ (f i) g := by
  rw [← localInner_conj_symm, localInner_sum_right S μ s hg hf, map_sum]
  simp

/-- A nonzero Schwartz–Bruhat function above `S` has strictly positive local squared norm when
local integer rings are compact and `μ` has open sets measurable (e.g. a Borel measure), is finite
on compact sets, and assigns positive measure to nonempty open sets. -/
theorem localInner_self_re_pos [μ.IsOpenPosMeasure] (hf : IsSchwartzBruhatAbove S f)
    (hne : f ≠ 0) : 0 < (localInner S μ f f).re := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  let F := (integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator f
  have hcont : Continuous F :=
    (integralBox Sᶜ).isClopen.continuous_indicator hf.isLocallyConstant.continuous
  have hcomp : HasCompactSupport (fun x ↦ ‖F x‖ ^ 2) := by
    simpa only [F, pow_two, Pi.mul_def] using
      (hf.hasCompactSupport_indicator_integralBox_compl_places.norm.mul_right
        (f' := fun x ↦ ‖F x‖))
  have hval : F (projectPlaces S x) = f x := by
    simp only [F, indicator_of_mem (projectPlaces_mem_integralBox_compl_places S x), hf.project_eq]
  have hpos := (hcont.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := μ) hcomp (fun _ ↦ sq_nonneg _) (x := projectPlaces S x)
    (by simpa only [Pi.pow_apply, hval, ne_eq, sq_eq_zero_iff, norm_eq_zero, Pi.zero_apply]
      using hx)
  rw [localInner_self, Complex.ofReal_re]
  convert hpos using 1
  rw [← integral_indicator (integralBox (K := K) (ι := ι) Sᶜ).isOpen.measurableSet]
  congr 1
  simpa only [F, Function.comp_def, Pi.pow_apply] using
    Set.indicator_comp_of_zero (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)
      (s := (↑(integralBox (K := K) (ι := ι) Sᶜ) : Set (ι → FiniteAdeleRing R K))) (f := f)

/-- The local pairing is positive definite on Schwartz–Bruhat functions above `S` when local
integer rings are compact and `μ` has open sets measurable (e.g. a Borel measure), is finite on
compact sets, and assigns positive measure to nonempty open sets. -/
@[simp]
theorem localInner_self_eq_zero_iff [μ.IsOpenPosMeasure] (hf : IsSchwartzBruhatAbove S f) :
    localInner S μ f f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hpos := localInner_self_re_pos S μ hf hne
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end IsDedekindDomain.FiniteAdeleRing
