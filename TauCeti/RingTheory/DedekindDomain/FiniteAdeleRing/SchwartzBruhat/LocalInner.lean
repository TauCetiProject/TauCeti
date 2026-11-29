/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.BorelSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local inner products of Schwartz–Bruhat functions

A Schwartz–Bruhat function above `S` need not have compact support on the whole finite adele
space. When the local integer rings are compact, restricting it to the box of vectors integral
outside `S` does have compact support. Consequently products of two such functions are integrable
on this box for any Borel measure finite on compact sets. Their local inner product is the
integral of `conj f * g` on the box. It is positive definite when nonempty open sets have positive
measure. The squared norm of the box indicator is one when the integral vectors have mass one.

The pairing follows `New.localInner` in [ShortProof], grh-lean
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

/-- The two complementary integral boxes intersect in the integral vectors. -/
theorem integralBox_inter_compl (S : Set (HeightOneSpectrum R)) :
    (integralBox (K := K) (ι := ι) S : Set _) ∩ integralBox (K := K) (ι := ι) Sᶜ =
      Set.univ.pi (fun _ : ι ↦ (integralAdeles R K : Set (FiniteAdeleRing R K))) := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hy⟩ i _
    simp only [SetLike.mem_coe, mem_integralBox_iff] at hx hy
    apply mem_integralAdeles.mpr
    intro v
    by_cases hv : v ∈ S
    · simpa [hv] using mem_integralAdeles.mp (hx i) v
    · simpa [hv] using mem_integralAdeles.mp (hy i) v
  · intro hx
    constructor <;> simp only [SetLike.mem_coe, mem_integralBox_iff] <;>
      intro i <;> rw [mem_integralAdeles] <;> intro v
    all_goals
      by_cases hv : v ∈ S <;> simp [hv, mem_integralAdeles.mp (hx i (mem_univ i)) v]

namespace IsSchwartzBruhatAbove

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]

/-- Cutting a Schwartz–Bruhat function above `S` to the integral box outside `S` gives a
compactly supported function on the whole adelic vector space. -/
theorem hasCompactSupport_indicator_integralBox_compl (hf : IsSchwartzBruhatAbove S f) :
    HasCompactSupport ((integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator f) := by
  let C := projectPlaces S '' support f
  let B := Set.univ.pi (fun _ : ι ↦ (integralAdeles R K : Set (FiniteAdeleRing R K)))
  have hC : IsCompact C := hf.isCompact_image_support
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_integralAdeles
  refine HasCompactSupport.intro (hC.add hB) ?_
  intro x hx
  by_contra hxne
  have hx' : x ∈ support ((integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator f) := hxne
  rw [support_indicator] at hx'
  apply hx
  refine ⟨projectPlaces S x, ⟨x, hx'.2, rfl⟩, projectPlaces Sᶜ x,
    fun i _ ↦ (mem_integralBox_iff _ _).mp hx'.1 i, ?_⟩
  simp only [projectPlaces_eq_smul, ← add_smul, ← one_sub_indicatorOne,
    add_sub_cancel, one_smul]

variable [BorelSpace (ι → FiniteAdeleRing R K)]

/-- Multiplying a Schwartz–Bruhat function by a continuous function gives an integrable
function on the complementary integral box. -/
theorem integrableOn_mul_left (hg : IsSchwartzBruhatAbove S g)
    (hf : Continuous f) (μ : Measure (ι → FiniteAdeleRing R K))
    [IsFiniteMeasureOnCompacts μ] :
    IntegrableOn (fun x ↦ f x * g x) (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ := by
  rw [← integrable_indicator_iff (integralBox (K := K) (ι := ι) Sᶜ).isOpen.measurableSet]
  have heq : (integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator (fun x ↦ f x * g x) =
      fun x ↦ f x * (integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator g x :=
    funext fun _ ↦ indicator_mul_right _ _ _
  rw [heq]
  apply (hf.mul ((integralBox Sᶜ).isClopen.continuous_indicator
    hg.isLocallyConstant.continuous)).integrable_of_hasCompactSupport
  simpa only [Pi.mul_def] using
    (hg.hasCompactSupport_indicator_integralBox_compl.mul_left (f := f))

/-- Schwartz–Bruhat functions are integrable on the box integral outside their places. -/
theorem integrableOn_integralBox_compl (hf : IsSchwartzBruhatAbove S f)
    (μ : Measure (ι → FiniteAdeleRing R K)) [IsFiniteMeasureOnCompacts μ] :
    IntegrableOn f (integralBox (K := K) (ι := ι) Sᶜ : Set _) μ := by
  simpa only [one_mul] using
    hf.integrableOn_mul_left (f := fun _ ↦ (1 : ℂ)) continuous_const μ

end IsSchwartzBruhatAbove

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

variable [BorelSpace (ι → FiniteAdeleRing R K)]

/-- The local squared norm of the box indicator is the measure of the integral vectors.
In particular it is one for Haar measure normalized by that lattice. -/
theorem localInner_integralBox :
    localInner S μ ((integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ 1))
      ((integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ 1)) =
      (μ.real (Set.univ.pi (fun _ : ι ↦
        (integralAdeles R K : Set (FiniteAdeleRing R K)))) : ℂ) := by
  classical
  rw [localInner_self, ← integral_indicator (integralBox (K := K) (ι := ι) Sᶜ).isOpen.measurableSet]
  have hfun : (integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator
      (fun x ↦ ‖(integralBox (K := K) (ι := ι) S : Set _).indicator (fun _ ↦ (1 : ℂ)) x‖ ^ 2) =
      ((integralBox (K := K) (ι := ι) S : Set _) ∩
        (integralBox (K := K) (ι := ι) Sᶜ : Set (ι → FiniteAdeleRing R K))).indicator
        (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ integralBox (K := K) (ι := ι) S <;>
      by_cases hy : x ∈ integralBox (K := K) (ι := ι) Sᶜ <;> simp [hx, hy]
  rw [hfun, integral_indicator_const _
    ((integralBox (K := K) (ι := ι) S).isOpen.measurableSet.inter
      (integralBox (K := K) (ι := ι) Sᶜ).isOpen.measurableSet),
    integralBox_inter_compl, smul_eq_mul, mul_one]

end Normalization

variable [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
  [BorelSpace (ι → FiniteAdeleRing R K)] [IsFiniteMeasureOnCompacts μ]

/-- The local pairing is additive in Schwartz–Bruhat second arguments against a continuous
first argument. -/
theorem localInner_add_right (hf : Continuous f)
    (hg : IsSchwartzBruhatAbove S g) {h : (ι → FiniteAdeleRing R K) → ℂ}
    (hh : IsSchwartzBruhatAbove S h) :
    localInner S μ f (g + h) = localInner S μ f g + localInner S μ f h := by
  simp only [localInner, Pi.add_apply, mul_add]
  exact integral_add (hg.integrableOn_mul_left (Complex.continuous_conj.comp hf) μ)
    (hh.integrableOn_mul_left (Complex.continuous_conj.comp hf) μ)

/-- The local pairing is additive in Schwartz–Bruhat first arguments against a continuous
second argument. -/
theorem localInner_add_left (hf : IsSchwartzBruhatAbove S f)
    (hg : IsSchwartzBruhatAbove S g) {h : (ι → FiniteAdeleRing R K) → ℂ}
    (hh : Continuous h) :
    localInner S μ (f + g) h = localInner S μ f h + localInner S μ g h := by
  rw [← localInner_conj_symm, localInner_add_right S μ hh hf hg, map_add,
    localInner_conj_symm, localInner_conj_symm]

/-- A nonzero Schwartz–Bruhat function has strictly positive local squared norm when
nonempty open sets have positive measure. -/
theorem localInner_self_re_pos [μ.IsOpenPosMeasure] (hf : IsSchwartzBruhatAbove S f)
    (hne : f ≠ 0) : 0 < (localInner S μ f f).re := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  let F := (integralBox (K := K) (ι := ι) Sᶜ : Set _).indicator f
  have hcont : Continuous F :=
    (integralBox Sᶜ).isClopen.continuous_indicator hf.isLocallyConstant.continuous
  have hcomp : HasCompactSupport (fun x ↦ ‖F x‖ ^ 2) := by
    simpa only [F, pow_two, Pi.mul_def] using
      (hf.hasCompactSupport_indicator_integralBox_compl.norm.mul_right
        (f' := fun x ↦ ‖F x‖))
  have hmem : projectPlaces S x ∈ integralBox (K := K) (ι := ι) Sᶜ := by
    rw [mem_integralBox_iff]
    intro i
    rw [mem_integralAdeles]
    intro v
    classical
    by_cases hv : v ∈ S <;> simp [hv]
  have hval : F (projectPlaces S x) = f x := by
    simp only [F, indicator_of_mem hmem, hf.project_eq]
  have hpos := (hcont.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := μ) hcomp (fun _ ↦ sq_nonneg _) (x := projectPlaces S x)
    (by simpa only [Pi.pow_apply, hval, ne_eq, sq_eq_zero_iff, norm_eq_zero, Pi.zero_apply]
      using hx)
  rw [localInner_self, Complex.ofReal_re]
  convert hpos using 1
  rw [← integral_indicator (integralBox (K := K) (ι := ι) Sᶜ).isOpen.measurableSet]
  congr 1
  ext y
  classical
  by_cases hy : y ∈ integralBox (K := K) (ι := ι) Sᶜ <;> simp [F, hy]

/-- The local pairing is positive definite on Schwartz–Bruhat functions when nonempty open
sets have positive measure. -/
@[simp]
theorem localInner_self_eq_zero_iff [μ.IsOpenPosMeasure] (hf : IsSchwartzBruhatAbove S f) :
    localInner S μ f f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hpos := localInner_self_re_pos S μ hf hne
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end IsDedekindDomain.FiniteAdeleRing
