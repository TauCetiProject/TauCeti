/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.CondDistrib
public import TauCeti.MeasureTheory.Measure.ProductKernel
public import TauCeti.Probability.Independence.IdenticallyDistributed
public import TauCeti.Probability.PopulationSampling.Finite

/-!
# The nonparametric bootstrap: the resampling kernel

Given a sample `x : Fin n → E` of size `n > 0`, Efron's nonparametric bootstrap draws a resample
`y : Fin m → E` of `m` independent values from the empirical distribution of `x`, that is, with
replacement and uniformly from the sample points. The resampling kernel `bootstrapKernel n m` is
this law as a kernel from the sample space `Fin n → E` to the resample space `Fin m → E`: the
composite of the empirical measure `x ↦ empiricalMeasureOfFintype x` with the i.i.d. block kernel
`P ↦ P^{⊗m}`. For `n = 0` there is no sample point to draw from, and the kernel is `0`.

The bootstrap law of a statistic `R x y` of the sample and the resample is the image
`bootstrapLaw n m R x = (bootstrapKernel n m x).map (R x)`. Since the resampling law is carried by
the `nᵐ` points `x ∘ k`, `k : Fin m → Fin n`, every map is almost everywhere measurable for it
when `E` has measurable singletons, and then the bootstrap law is a finite average of Dirac masses
over the index maps `k`, with no measurability hypothesis on `R`. When the value space `Y` of `R`
also has measurable singletons, integrals against the bootstrap law are the corresponding finite
averages.

Under the joint law `Pⁿ ⊗ₘ bootstrapKernel n m` of the sample and the resample, for `n > 0`, a
finite measure `P` and a nonempty standard Borel space `E`, the conditional distribution of the
resample given the sample is the resampling kernel. This is a statement about the resample alone.
For a statistic `R x y` with values in a nonempty standard Borel space, joint measurability of `R`
in `(x, y)` is sufficient, though not necessary, to read `x ↦ bootstrapLaw n m R x` as the
conditional law of the statistic given the sample; that consequence is not stated here.

## Main definitions

* `TauCeti.bootstrapKernel n m`: the resampling kernel `(Fin n → E) → (Fin m → E)`.
* `TauCeti.bootstrapLaw n m R x`: the bootstrap law of the statistic `R` at the sample `x`.

## Main results

* `TauCeti.bootstrapKernel_apply`, `TauCeti.bootstrapKernel_zero`: the kernel at a sample is the
  product of `m` copies of the empirical measure of the sample; for `n = 0` it is `0`.
* `TauCeti.isMarkovKernel_bootstrapKernel`: the resampling kernel is a Markov kernel for `n ≠ 0`.
* `TauCeti.bootstrapKernel_eq_map_uniformOn` and
  `TauCeti.bootstrapKernel_eq_empiricalMeasureOfFintype`: the index form, the image of the
  uniform law on `Fin m → Fin n` under `k ↦ x ∘ k`, which is the empirical measure of the `nᵐ`
  resamples `x ∘ k`.
* `TauCeti.bootstrapKernel_const`, `TauCeti.bootstrapLaw_const`: a nonempty constant sample
  gives a constant resample and a Dirac law for every statistic.
* `TauCeti.aemeasurable_bootstrapKernel`, `TauCeti.memLp_bootstrapKernel`: every map of the
  resample is almost everywhere measurable, and every function of it is in every `Lᵖ` space, when
  `E` has measurable singletons.
* `TauCeti.isIndependentIdenticallyDistributed_eval_bootstrapKernel` and
  `TauCeti.integral_eval_bootstrapKernel`: the draws of the resample are i.i.d. with law the
  empirical measure of the sample, and the mean of a function of one draw is its sample average.
* `TauCeti.bootstrapLaw_eq_empiricalMeasureOfFintype`, `TauCeti.bootstrapLaw_eq_sum_dirac`,
  `TauCeti.integral_bootstrapLaw`, `TauCeti.isProbabilityMeasure_bootstrapLaw`: the bootstrap law
  is the average `n^{-m} ∑_k δ_{R x (x ∘ k)}`, a probability measure, and, when `Y` has measurable
  singletons, integrals against it are the corresponding finite averages.
* `TauCeti.bootstrapKernel_index_form`: the index form together with these formulas.
* `TauCeti.condDistrib_snd_fst_bootstrap`: the conditional distribution of the resample given
  the sample under `Pⁿ ⊗ₘ bootstrapKernel n m` is the resampling kernel, `Pⁿ`-almost everywhere.

## References

* B. Efron, *Bootstrap methods: another look at the jackknife*, Ann. Statist. 7 (1979), 1–26.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §23.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti

variable {E Y : Type*} [MeasurableSpace E]

/-- The nonparametric resampling kernel: at a sample `x : Fin n → E` of size `n > 0`, the law of
`m` independent draws from the empirical distribution of `x`, that is, the product of `m` copies
of `empiricalMeasureOfFintype x`. For `n = 0` it is the zero kernel. -/
def bootstrapKernel (n m : ℕ) : Kernel (Fin n → E) (Fin m → E) :=
  if h : n = 0 then 0 else
    have : NeZero n := ⟨h⟩
    (TauCeti.MeasureTheory.iidBlockKernel (Fin m)).comap empiricalMeasureOfFintype
      measurable_empiricalMeasureOfFintype

/-- For an empty sample the resampling kernel is `0`. -/
@[simp]
theorem bootstrapKernel_zero (m : ℕ) : bootstrapKernel (E := E) 0 m = 0 := by
  simp [bootstrapKernel]

/-- At a sample `x` of size `n ≠ 0`, the resampling kernel is the product of `m` copies of the
empirical measure of `x`. -/
theorem bootstrapKernel_apply {n : ℕ} [NeZero n] (m : ℕ) (x : Fin n → E) :
    bootstrapKernel n m x =
      (ProbabilityMeasure.pi fun _ : Fin m ↦ empiricalMeasureOfFintype x).toMeasure := by
  rw [bootstrapKernel, dite_eq_right (NeZero.ne n), Kernel.comap_apply,
    TauCeti.MeasureTheory.iidBlockKernel_apply]

/-- The resampling kernel of a nonempty sample is a Markov kernel. -/
instance {n : ℕ} [NeZero n] (m : ℕ) : IsMarkovKernel (bootstrapKernel (E := E) n m) :=
  ⟨fun x ↦ by rw [bootstrapKernel_apply]; infer_instance⟩

/-- The resampling kernel is `0` for an empty sample and a Markov kernel otherwise. -/
instance (n m : ℕ) : IsZeroOrMarkovKernel (bootstrapKernel (E := E) n m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [bootstrapKernel_zero]
    infer_instance
  · have : NeZero n := ⟨hn.ne'⟩
    infer_instance

/-- The resampling kernel is a Markov kernel for samples of size `n ≠ 0`; for `n = 0` it is the
zero kernel (`bootstrapKernel_zero`). -/
theorem isMarkovKernel_bootstrapKernel (n m : ℕ) (hn : n ≠ 0) :
    IsMarkovKernel (bootstrapKernel (E := E) n m) :=
  have : NeZero n := ⟨hn⟩
  inferInstance

/-- **Index form** of the resampling kernel: for a sample `x` of size `n ≠ 0`, it is the image of
the uniform law on the index maps `k : Fin m → Fin n` under `k ↦ x ∘ k`. -/
theorem bootstrapKernel_eq_map_uniformOn {n : ℕ} [NeZero n] (m : ℕ) (x : Fin n → E) :
    bootstrapKernel n m x = (uniformOn (Set.univ : Set (Fin m → Fin n))).map (fun k ↦ x ∘ k) := by
  rw [bootstrapKernel_apply, pi_empiricalMeasureOfFintype_eq_map_uniformOn]
  simp only [Function.comp_def]

/-- Resampling a nonempty constant sample gives the constant resample of any size. -/
@[simp]
theorem bootstrapKernel_const {n : ℕ} [NeZero n] (m : ℕ) (c : E) :
    bootstrapKernel n m (fun _ ↦ c) = Measure.dirac (fun _ ↦ c) := by
  rw [bootstrapKernel_eq_map_uniformOn]
  simpa only [sampleWithReplacement_dirac, Function.comp_def] using
    sampleWithReplacement_dirac_const (ι := Fin m) (κ := Fin n) c

/-- For a sample `x` of size `n ≠ 0`, the resampling kernel at `x` is the empirical measure of
the `nᵐ` resamples `x ∘ k`, `k : Fin m → Fin n`, counted with multiplicity. -/
theorem bootstrapKernel_eq_empiricalMeasureOfFintype {n : ℕ} [NeZero n] (m : ℕ) (x : Fin n → E) :
    bootstrapKernel n m x = empiricalMeasureOfFintype fun k : Fin m → Fin n ↦ x ∘ k := by
  rw [bootstrapKernel_eq_map_uniformOn, empiricalMeasureOfFintype_eq_map_uniformOn]

/-- When `E` has measurable singletons, every map of the resample is almost everywhere measurable
for the resampling law, which is carried by finitely many points. -/
@[fun_prop]
theorem aemeasurable_bootstrapKernel [MeasurableSingletonClass E] [MeasurableSpace Y] (n m : ℕ)
    (x : Fin n → E) (F : (Fin m → E) → Y) : AEMeasurable F (bootstrapKernel n m x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    rw [bootstrapKernel_eq_empiricalMeasureOfFintype]
    exact aemeasurable_empiricalMeasureOfFintype _ F

/-- When `E` has measurable singletons, every function of the resample is in every `Lᵖ` space for
the resampling law, which is carried by finitely many points. -/
theorem memLp_bootstrapKernel [MeasurableSingletonClass E] {G : Type*} [NormedAddCommGroup G]
    {n m : ℕ} (x : Fin n → E) (F : (Fin m → E) → G) (p : ℝ≥0∞) :
    MemLp F p (bootstrapKernel n m x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  rw [bootstrapKernel_eq_empiricalMeasureOfFintype]
  exact memLp_empiricalMeasureOfFintype _ F p

/-- For a sample `x` of size `n ≠ 0`, the `m` draws of the resample are independent and identically
distributed, with the empirical measure of `x` as their common law. -/
theorem isIndependentIdenticallyDistributed_eval_bootstrapKernel {n : ℕ} [NeZero n] (m : ℕ)
    (x : Fin n → E) :
    IsIndependentIdenticallyDistributed (bootstrapKernel n m x) (fun (i : Fin m) y ↦ y i)
      (empiricalMeasureOfFintype x) := by
  rw [bootstrapKernel_apply, ProbabilityMeasure.toMeasure_pi]
  exact Measure.isIndependentIdenticallyDistributed_eval_pi _

/-- When `E` has measurable singletons, the mean of a function `f` of one draw of the resample is
the average of `f` over the sample; no measurability of `f` is needed. For an empty sample both
sides are `0`. -/
theorem integral_eval_bootstrapKernel [MeasurableSingletonClass E] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {n m : ℕ} (x : Fin n → E)
    (i : Fin m) (f : E → G) :
    ∫ y, f (y i) ∂(bootstrapKernel n m x) = (n : ℝ)⁻¹ • ∑ j, f (x j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : NeZero n := ⟨hn.ne'⟩
  have hf : Integrable f (empiricalMeasureOfFintype x : Measure E) := by
    rw [empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure]
    exact integrable_empiricalFiniteMeasure f
  refine (((isIndependentIdenticallyDistributed_eval_bootstrapKernel m x).hasLaw i).integral_comp
    hf.aestronglyMeasurable).trans ?_
  rw [integral_empiricalMeasureOfFintype_of_measurableSingletonClass, Fintype.card_fin]

/-- The bootstrap law of a statistic `R x y` of the sample `x` and the resample `y`: the image of
the resampling law at `x` under `R x`. As a `Measure.map`, it is `0` when `R x` is not almost
everywhere measurable for the resampling law, which cannot happen when `E` has measurable
singletons (`aemeasurable_bootstrapKernel`). -/
def bootstrapLaw [MeasurableSpace Y] (n m : ℕ) (R : (Fin n → E) → (Fin m → E) → Y)
    (x : Fin n → E) : Measure Y :=
  (bootstrapKernel n m x).map (R x)

/-- The defining formula of `TauCeti.bootstrapLaw`. -/
theorem bootstrapLaw_def [MeasurableSpace Y] (n m : ℕ) (R : (Fin n → E) → (Fin m → E) → Y)
    (x : Fin n → E) : bootstrapLaw n m R x = (bootstrapKernel n m x).map (R x) :=
  (rfl)

section MeasurableSingletonClass

variable [MeasurableSingletonClass E] [MeasurableSpace Y]

/-- At a nonempty constant sample, the bootstrap law is the Dirac mass at the statistic
evaluated on the constant sample and constant resample. -/
@[simp]
theorem bootstrapLaw_const {n : ℕ} [NeZero n] (m : ℕ)
    (R : (Fin n → E) → (Fin m → E) → Y) (c : E) :
    bootstrapLaw n m R (fun _ ↦ c) = Measure.dirac (R (fun _ ↦ c) (fun _ ↦ c)) := by
  rw [bootstrapLaw_def, bootstrapKernel_const, Measure.map_dirac]

/-- When `E` has measurable singletons, the bootstrap law at a sample of size `n ≠ 0` is the
empirical measure of the `nᵐ` values `R x (x ∘ k)`, `k : Fin m → Fin n`, for every statistic
`R`. -/
theorem bootstrapLaw_eq_empiricalMeasureOfFintype {n : ℕ} [NeZero n] (m : ℕ)
    (R : (Fin n → E) → (Fin m → E) → Y) (x : Fin n → E) :
    bootstrapLaw n m R x = empiricalMeasureOfFintype fun k : Fin m → Fin n ↦ R x (x ∘ k) := by
  rw [bootstrapLaw_def, bootstrapKernel_eq_empiricalMeasureOfFintype,
    map_empiricalMeasureOfFintype_of_measurableSingletonClass]
  simp only [Function.comp_def]

/-- When `E` has measurable singletons, the bootstrap law of every statistic at a sample of size
`n ≠ 0` is a probability measure. -/
instance isProbabilityMeasure_bootstrapLaw {n : ℕ} [NeZero n] (m : ℕ)
    (R : (Fin n → E) → (Fin m → E) → Y) (x : Fin n → E) :
    IsProbabilityMeasure (bootstrapLaw n m R x) := by
  rw [bootstrapLaw_eq_empiricalMeasureOfFintype]
  infer_instance

/-- When `E` has measurable singletons, the bootstrap law at a sample of size `n ≠ 0` is the
average `n^{-m} ∑_k δ_{R x (x ∘ k)}` of the Dirac masses at the `nᵐ` resampled values. For
`n = m = 0` the left side is `0` and the right side is a Dirac mass. -/
theorem bootstrapLaw_eq_sum_dirac {n : ℕ} (hn : n ≠ 0) (m : ℕ)
    (R : (Fin n → E) → (Fin m → E) → Y) (x : Fin n → E) :
    bootstrapLaw n m R x =
      ((n : ℝ≥0∞) ^ m)⁻¹ • ∑ k : Fin m → Fin n, Measure.dirac (R x (x ∘ k)) := by
  have : NeZero n := ⟨hn⟩
  rw [bootstrapLaw_eq_empiricalMeasureOfFintype, empiricalMeasureOfFintype_toMeasure,
    Finset.smul_sum]
  simp

/-- When `E` and `Y` have measurable singletons, the integral of any function `h` against the
bootstrap law at a sample of size `n ≠ 0` is the finite average `n^{-m} ∑_k h (R x (x ∘ k))`; no
measurability of `h` or `R` is needed. -/
theorem integral_bootstrapLaw [MeasurableSingletonClass Y] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {n : ℕ} (hn : n ≠ 0) (m : ℕ)
    (R : (Fin n → E) → (Fin m → E) → Y) (x : Fin n → E) (h : Y → G) :
    ∫ z, h z ∂(bootstrapLaw n m R x) = ((n : ℝ) ^ m)⁻¹ • ∑ k : Fin m → Fin n, h (R x (x ∘ k)) := by
  have : NeZero n := ⟨hn⟩
  rw [bootstrapLaw_eq_empiricalMeasureOfFintype,
    empiricalMeasureOfFintype_toMeasure_eq_empiricalFiniteMeasure,
    integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp

/-- **Index form and resampling formulas.** For a sample `x` of size `n ≠ 0`, the resampling law
at `x` is the image of the uniform law on the index maps `Fin m → Fin n` under `k ↦ x ∘ k`. When
`E` and `Y` have measurable singletons, moreover every map of the resample is almost everywhere
measurable for it, the bootstrap law of a statistic `R` is the average of the Dirac masses at
the `nᵐ` resampled values `R x (x ∘ k)`, and real integrals against it are the corresponding
finite averages; none of this needs a measurability hypothesis on `R`. -/
theorem bootstrapKernel_index_form [MeasurableSingletonClass Y] (n m : ℕ) (hn : n ≠ 0)
    (R : (Fin n → E) → (Fin m → E) → Y) (x : Fin n → E) :
    bootstrapKernel n m x = (uniformOn (Set.univ : Set (Fin m → Fin n))).map (fun k ↦ x ∘ k) ∧
    (∀ F : (Fin m → E) → Y, AEMeasurable F (bootstrapKernel n m x)) ∧
    bootstrapLaw n m R x =
      ((n : ℝ≥0∞) ^ m)⁻¹ • ∑ k : Fin m → Fin n, Measure.dirac (R x (x ∘ k)) ∧
    ∀ h : Y → ℝ, ∫ z, h z ∂(bootstrapLaw n m R x) =
      ((n : ℝ) ^ m)⁻¹ * ∑ k : Fin m → Fin n, h (R x (x ∘ k)) := by
  have : NeZero n := ⟨hn⟩
  exact ⟨bootstrapKernel_eq_map_uniformOn m x, aemeasurable_bootstrapKernel n m x,
    bootstrapLaw_eq_sum_dirac hn m R x, fun h ↦ integral_bootstrapLaw hn m R x h⟩

end MeasurableSingletonClass

/-- **The resampling law is a conditional law.** For a nonempty standard Borel space `E` and a
finite measure `P` on `E`, under the joint law `Pⁿ ⊗ₘ bootstrapKernel n m` of the sample and the
resample, the conditional distribution of the resample given the sample is the resampling kernel,
`Pⁿ`-almost everywhere. The Markov instance holds exactly for `n ≠ 0`
(`isMarkovKernel_bootstrapKernel`). -/
theorem condDistrib_snd_fst_bootstrap [StandardBorelSpace E] [Nonempty E] (n m : ℕ)
    [IsMarkovKernel (bootstrapKernel (E := E) n m)] (P : Measure E) [IsFiniteMeasure P] :
    let J := (Measure.pi fun _ : Fin n ↦ P) ⊗ₘ bootstrapKernel n m
    condDistrib Prod.snd Prod.fst J =ᵐ[Measure.pi fun _ : Fin n ↦ P] bootstrapKernel n m :=
  condDistrib_snd_fst_compProd (Measure.pi fun _ : Fin n ↦ P) (bootstrapKernel n m)

end TauCeti
