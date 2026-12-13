/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Statistics.Samples.UStatistic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.Enumerative.FinInjection
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.PiSlice

/-!
# The Hájek projection of a U-statistic

Let `h` be a symmetric kernel of order `m + 1`, square integrable under `Pᵐ⁺¹`, with mean
`θ = ∫ h d(Pᵐ⁺¹)` and first projection `g(a) = ∫ h(a, y) dPᵐ(y) - θ`. For a sample of size `n`
from `P`, the remainder `Uₙ - θ - ((m + 1)/n) ∑ᵢ g(xᵢ)` of the Hájek projection of the
U-statistic `Uₙ` has second moment `O(n⁻²)` under `Pⁿ`; in particular
`√n (Uₙ - θ - ((m + 1)/n) ∑ᵢ g(xᵢ)) → 0` in `L²`.

The remainder is the U-statistic of the kernel `r(z) = h(z) - θ - ∑ⱼ g(zⱼ)`, all of whose
one-coordinate conditional means vanish (`r` is *degenerate*). Two terms `r(x ∘ f)` and
`r(x ∘ f')` whose index sets share at most one index are orthogonal: integrate out the
coordinates of `f` other than the shared one. At most `(n)ₖ k³ (k - 1) n^(k - 2)` ordered pairs of
injections share two indices (`Fin.card_filter_exists_ne_apply_mem_range_le`), which gives the
bound.

## Main results

* `TauCeti.measurable_integral_finCons`, `TauCeti.memLp_integral_finCons`,
  `TauCeti.integral_integral_finCons`: the partial integral `a ↦ ∫ h(a, y) dPᵐ(y)` of a
  square-integrable kernel is measurable, square integrable, and has mean `∫ h d(Pᵐ⁺¹)`;
  `TauCeti.integral_finCons_eq_integral_update` writes it as an integral over `Pᵐ⁺¹`, and
  `TauCeti.ae_integrable_finCons` gives the integrability of almost every section.
* `TauCeti.integral_comp_mul_comp_eq_zero_of_degenerate`: orthogonality of the terms of a
  degenerate kernel whose index sets share at most one index;
  `TauCeti.integral_comp_mul_comp_le_of_degenerate` bounds every product term, and
  `TauCeti.integral_sq_sum_comp_le_of_degenerate` the second moment of their sum.
* `TauCeti.memLp_and_degenerate_uStatistic_kernel`: `r` is square integrable and degenerate.
* `TauCeti.uStatistic_sub_projection_eq`: the remainder is the U-statistic of `r`.
* `TauCeti.memLp_uStatistic_sub_projection`: the remainder is square integrable.
* `TauCeti.exists_integral_sq_uStatistic_sub_projection_le`: its second moment is at most `C/n²`
  for `n ≥ 2 (m + 1)`.
* `TauCeti.tendsto_integral_sq_sqrt_mul_uStatistic_sub_projection`:
  `√n (Uₙ - θ - ((m + 1)/n) ∑ᵢ g(xᵢ)) → 0` in `L²`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §12.1,
  Theorem 12.3, p. 162.
* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Ann. Math.
  Statist. 19 (1948), 293–325.

The proofs are adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Asymptotics/UStatistics/Projection.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E]

/-! ### The first projection of a kernel -/

/-- The partial integral `a ↦ ∫ h(a, y) dPᵐ(y)` of a measurable kernel is measurable. -/
theorem measurable_integral_finCons (P : Measure E) [SigmaFinite P] {m : ℕ}
    {h : (Fin (m + 1) → E) → ℝ} (hmeas : Measurable h) :
    Measurable fun a ↦ ∫ y, h (Fin.cons a y) ∂(Measure.pi fun _ : Fin m ↦ P) := by
  have hmp : MeasurePreserving (fun p : E × (Fin m → E) ↦ (Fin.cons p.1 p.2 : Fin (m + 1) → E))
      (P.prod (Measure.pi fun _ ↦ P)) (Measure.pi fun _ ↦ P) := by
    have hc : (Fin.cons P fun _ ↦ P : Fin (m + 1) → Measure E) = fun _ ↦ P :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    simpa only [hc] using Measure.measurePreserving_finCons (α := fun _ ↦ E) P fun _ : Fin m ↦ P
  exact (hmeas.comp hmp.measurable).stronglyMeasurable.integral_prod_right'.measurable

/-- The partial integral `a ↦ ∫ h(a, y) dPᵐ(y)` of a kernel is the partial integral
`a ↦ ∫ h(update y 0 a) dPᵐ⁺¹(y)` of the Hájek projection. -/
theorem integral_finCons_eq_integral_update (P : Measure E) [IsProbabilityMeasure P] {m : ℕ}
    {h : (Fin (m + 1) → E) → ℝ} (hmeas : Measurable h) (a : E) :
    ∫ y, h (Fin.cons a y) ∂(Measure.pi fun _ : Fin m ↦ P) =
      ∫ y, h (update y 0 a) ∂(Measure.pi fun _ : Fin (m + 1) ↦ P) := by
  have hmp : MeasurePreserving (Fin.tail : (Fin (m + 1) → E) → Fin m → E)
      (Measure.pi fun _ ↦ P) (Measure.pi fun _ ↦ P) :=
    measurePreserving_pi_comp_embedding (fun _ : Fin (m + 1) ↦ P) (Fin.succEmb m)
  have hcm : Measurable fun y : Fin m → E ↦ (Fin.cons a y : Fin (m + 1) → E) :=
    measurable_pi_iff.2 fun j ↦ Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) j
  rw [← hmp.map_eq, integral_map (f := fun y ↦ h (Fin.cons a y)) hmp.measurable.aemeasurable
    (hmeas.comp hcm).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun y ↦ congrArg h ?_)
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [Fin.tail]

/-- The partial integral `a ↦ ∫ h(a, y) dPᵐ(y)` of a square-integrable kernel is square
integrable. -/
theorem memLp_integral_finCons (P : Measure E) [IsProbabilityMeasure P] {m : ℕ}
    {h : (Fin (m + 1) → E) → ℝ} (hmeas : Measurable h)
    (h2 : MemLp h 2 (Measure.pi fun _ : Fin (m + 1) ↦ P)) :
    MemLp (fun a ↦ ∫ y, h (Fin.cons a y) ∂(Measure.pi fun _ : Fin m ↦ P)) 2 P := by
  simp_rw [integral_finCons_eq_integral_update P hmeas]
  exact memLp_integral_update (fun _ ↦ P) one_le_two h2 0

/-- The partial integral `a ↦ ∫ h(a, y) dPᵐ(y)` of an integrable kernel has mean
`∫ h d(Pᵐ⁺¹)`. -/
theorem integral_integral_finCons (P : Measure E) [IsProbabilityMeasure P] {m : ℕ}
    {h : (Fin (m + 1) → E) → ℝ} (hint : Integrable h (Measure.pi fun _ : Fin (m + 1) ↦ P)) :
    ∫ a, ∫ y, h (Fin.cons a y) ∂(Measure.pi fun _ : Fin m ↦ P) ∂P =
      ∫ x, h x ∂(Measure.pi fun _ : Fin (m + 1) ↦ P) := by
  have hmp : MeasurePreserving (fun p : E × (Fin m → E) ↦ (Fin.cons p.1 p.2 : Fin (m + 1) → E))
      (P.prod (Measure.pi fun _ ↦ P)) (Measure.pi fun _ ↦ P) := by
    have hc : (Fin.cons P fun _ ↦ P : Fin (m + 1) → Measure E) = fun _ ↦ P :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    simpa only [hc] using Measure.measurePreserving_finCons (α := fun _ ↦ E) P fun _ : Fin m ↦ P
  rw [← hmp.map_eq] at hint ⊢
  rw [integral_map hmp.measurable.aemeasurable hint.1]
  exact (integral_prod (f := fun x : E × (Fin m → E) ↦ h (Fin.cons x.1 x.2))
    (hint.comp_measurable hmp.measurable)).symm

/-- For almost every `a`, the section `y ↦ h(a, y)` of an integrable kernel is integrable. -/
theorem ae_integrable_finCons (P : Measure E) [IsProbabilityMeasure P] {m : ℕ}
    {h : (Fin (m + 1) → E) → ℝ} (hint : Integrable h (Measure.pi fun _ : Fin (m + 1) ↦ P)) :
    ∀ᵐ a ∂P, Integrable (fun y ↦ h (Fin.cons a y)) (Measure.pi fun _ : Fin m ↦ P) := by
  have hmp : MeasurePreserving (fun p : E × (Fin m → E) ↦ (Fin.cons p.1 p.2 : Fin (m + 1) → E))
      (P.prod (Measure.pi fun _ ↦ P)) (Measure.pi fun _ ↦ P) := by
    have hc : (Fin.cons P fun _ ↦ P : Fin (m + 1) → Measure E) = fun _ ↦ P :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    simpa only [hc] using Measure.measurePreserving_finCons (α := fun _ ↦ E) P fun _ : Fin m ↦ P
  exact (hmp.integrable_comp_of_integrable hint).prod_right_ae

/-! ### Orthogonality of the terms of a degenerate kernel -/

/-- Terms `r(x ∘ f)` and `r(x ∘ f')` of a degenerate kernel `r` (all of whose one-coordinate
partial integrals vanish almost everywhere) are orthogonal under `Pⁿ` when the injections `f` and
`f'` share at most one index: integrate out the other coordinates of `f`. -/
theorem integral_comp_mul_comp_eq_zero_of_degenerate (P : Measure E) [IsProbabilityMeasure P]
    {m n : ℕ} (r : (Fin (m + 1) → E) → ℝ) (hr : MemLp r 2 (Measure.pi fun _ ↦ P))
    (hdeg : ∀ j₀ : Fin (m + 1), ∀ᵐ a ∂P,
      ∫ z, r (j₀.insertNth a z) ∂(Measure.pi fun _ : Fin m ↦ P) = 0)
    {f f' : Fin (m + 1) → Fin n} (hf : Injective f) (hf' : Injective f')
    (hov : ∀ a b, f' a ∈ Set.range f → f' b ∈ Set.range f → a = b) :
    ∫ x, r (x ∘ f) * r (x ∘ f') ∂(Measure.pi fun _ ↦ P) = 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ j, f' j ∈ Set.range f → f' j = f j₀ := by
    by_cases hex : ∃ a, f' a ∈ Set.range f
    · obtain ⟨a, j₀, hj₀⟩ := hex
      exact ⟨j₀, fun j hj ↦ by rw [hov j a hj ⟨j₀, hj₀⟩, hj₀]⟩
    · push Not at hex
      exact ⟨0, fun j hj ↦ (hex j hj).elim⟩
  set p : Fin n → Prop := fun l ↦ ∃ j', f (j₀.succAbove j') = l
  have hnp : ¬ p (f j₀) := fun ⟨j', hj'⟩ ↦ Fin.succAbove_ne j₀ j' (hf hj')
  have hlaw := measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P) ⟨f, hf⟩
  have hlaw' := measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P) ⟨f', hf'⟩
  refine integral_mul_eq_zero_of_integral_piEquivPiSubtypeProd_symm_eq_zero (fun _ ↦ P) p _ _
    ((hr.comp_measurePreserving hlaw).integrable_mul (hr.comp_measurePreserving hlaw'))
    (fun x y hxy ↦ ?_) ?_
  · congr 1
    funext j
    refine hxy _ fun ⟨j', hj'⟩ ↦ Fin.succAbove_ne j₀ j' (hf ?_)
    rw [hj', hj₀ j ⟨_, hj'⟩]
  -- The integral over the coordinates of `f` other than `f j₀` vanishes.
  set τ : Fin m ≃ {l // p l} := Equiv.ofBijective (fun j' ↦ ⟨f (j₀.succAbove j'), j', rfl⟩)
    ⟨fun a b hab ↦ Fin.succAbove_right_injective (hf (congrArg Subtype.val hab)),
      fun ⟨l, j', hj'⟩ ↦ ⟨j', Subtype.ext hj'⟩⟩
  have hτp := measurePreserving_piCongrLeft (fun _ : {l // p l} ↦ P) τ
  have hev := (measurePreserving_eval (fun _ : {l // ¬ p l} ↦ P)
    ⟨f j₀, hnp⟩).quasiMeasurePreserving.ae (hdeg j₀)
  filter_upwards [hev] with w hw
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ E) p
  have hcomp (u : {l // p l} → E) :
      (e.symm (u, w)) ∘ f = j₀.insertNth (w ⟨f j₀, hnp⟩) (fun j' ↦ u (τ j')) := by
    funext j
    refine Fin.succAboveCases j₀ ?_ (fun j' ↦ ?_) j
    · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hnp]
    · have hpj : p (f (j₀.succAbove j')) := ⟨j', rfl⟩
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hpj]
      rfl
  simp_rw [hcomp]
  rw [← hτp.integral_comp' (fun u ↦ r (j₀.insertNth (w ⟨f j₀, hnp⟩) (fun j' ↦ u (τ j'))))]
  convert hw using 3 with z
  congr 1
  funext j'
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- The kernel `r(z) = h(z) - θ - ∑ⱼ g(zⱼ)` of a symmetric square-integrable kernel `h`, with
`θ = ∫ h` and `g(a) = ∫ h(a, y) dPᵐ(y) - θ`, is square integrable and degenerate: integrating out
all coordinates but any one gives `0` almost everywhere. -/
theorem memLp_and_degenerate_uStatistic_kernel (P : Measure E) [IsProbabilityMeasure P] {m : ℕ}
    (h : (Fin (m + 1) → E) → ℝ) (hmeas : Measurable h)
    (hsym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, h (x ∘ σ) = h x)
    (h2 : MemLp h 2 (Measure.pi fun _ : Fin (m + 1) ↦ P)) (θ : ℝ)
    (hθ : θ = ∫ x, h x ∂(Measure.pi fun _ : Fin (m + 1) ↦ P)) (g : E → ℝ)
    (hg : ∀ a, g a = (∫ y, h (Fin.cons a y) ∂(Measure.pi fun _ : Fin m ↦ P)) - θ) :
    MemLp (fun z ↦ h z - θ - ∑ j, g (z j)) 2 (Measure.pi fun _ : Fin (m + 1) ↦ P) ∧
      ∀ j₀ : Fin (m + 1), ∀ᵐ a ∂P,
        ∫ z, (h (j₀.insertNth a z) - θ - ∑ j, g ((j₀.insertNth a z : Fin (m + 1) → E) j))
          ∂(Measure.pi fun _ : Fin m ↦ P) = 0 := by
  have hgeq : g = fun a ↦ (∫ y, h (Fin.cons a y) ∂(Measure.pi fun _ : Fin m ↦ P)) - θ :=
    funext hg
  have hgm : Measurable g := hgeq ▸ (measurable_integral_finCons P hmeas).sub_const θ
  have hg2 : MemLp g 2 P := hgeq ▸ (memLp_integral_finCons P hmeas h2).sub (memLp_const θ)
  have hhi := h2.integrable one_le_two
  have hg0 : ∫ a, g a ∂P = 0 := by
    rw [hgeq, integral_sub ((memLp_integral_finCons P hmeas h2).integrable one_le_two)
      (integrable_const θ), integral_integral_finCons P hhi, ← hθ]
    simp
  refine ⟨(h2.sub (memLp_const θ)).sub (memLp_finsetSum _ fun j _ ↦
    hg2.comp_measurePreserving (measurePreserving_eval _ j)), fun j₀ ↦ ?_⟩
  filter_upwards [ae_integrable_finCons P hhi] with a ha
  have hgi (j' : Fin m) : Integrable (fun z : Fin m → E ↦ g (z j'))
      (Measure.pi fun _ : Fin m ↦ P) :=
    (hg2.comp_measurePreserving (measurePreserving_eval _ j')).integrable one_le_two
  have hgz (j' : Fin m) : ∫ z, g (z j') ∂(Measure.pi fun _ : Fin m ↦ P) = 0 := by
    have hmap := integral_map (μ := Measure.pi fun _ : Fin m ↦ P)
      (measurable_pi_apply j').aemeasurable (f := g)
      (by rw [(measurePreserving_eval (fun _ : Fin m ↦ P) j').map_eq]
          exact hgm.aestronglyMeasurable)
    rw [(measurePreserving_eval (fun _ : Fin m ↦ P) j').map_eq, hg0] at hmap
    exact hmap.symm
  have hpt (z : Fin m → E) : h (j₀.insertNth a z) - θ -
      ∑ j, g ((j₀.insertNth a z : Fin (m + 1) → E) j) =
      (h (Fin.cons a z) - θ - g a) - ∑ j', g (z j') := by
    rw [← Fin.insertNth_comp_cycleRange_symm j₀ a z, hsym, Fin.sum_univ_succAbove _ j₀]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  simp_rw [hpt]
  rw [integral_sub (f := fun z ↦ h (Fin.cons a z) - θ - g a)
      ((ha.sub (integrable_const θ)).sub (integrable_const _))
      (integrable_finsetSum _ fun j' _ ↦ hgi j'), integral_finsetSum _ fun j' _ ↦ hgi j',
    sum_eq_zero fun j' _ ↦ hgz j', integral_sub (f := fun z ↦ h (Fin.cons a z) - θ)
      (ha.sub (integrable_const θ)) (integrable_const _),
    integral_sub ha (integrable_const θ), hg a]
  simp

/-! ### The second moment of the remainder -/

omit [MeasurableSpace E] in
/-- The remainder of the Hájek projection of a U-statistic is the U-statistic of the kernel
`h(z) - θ - ∑ⱼ g(zⱼ)`. -/
theorem uStatistic_sub_projection_eq {k n : ℕ} (hkn : k ≤ n)
    (h : (Fin k → E) → ℝ) (θ : ℝ) (g : E → ℝ) (x : Fin n → E) :
    uStatistic k n h x - θ - (k / n : ℝ) * ∑ i, g (x i) =
      uStatistic k n (fun z ↦ h z - θ - ∑ j, g (z j)) x := by
  have hD : ((n.descFactorial k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 hkn))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : k = 0 := by omega
    simp [uStatistic_def, Finset.filter_true_of_mem, Function.injective_of_subsingleton]
  have hn : (n : ℝ) ≠ 0 := by positivity
  have hS := Fin.natCast_mul_sum_filter_injective_sum_apply (R := ℝ) k n (fun i ↦ g (x i))
  rw [uStatistic_def, uStatistic_def, sum_sub_distrib, sum_sub_distrib, sum_const,
    Fin.card_filter_injective, nsmul_eq_mul]
  simp only [comp_apply]
  field_simp
  linear_combination hS

/-- A product of two terms of a degenerate kernel `r` over injections `f`, `f'` has integral at
most `∫ r²`, and `0` unless `f'` takes two distinct values in the range of `f`. -/
theorem integral_comp_mul_comp_le_of_degenerate (P : Measure E) [IsProbabilityMeasure P]
    {m n : ℕ} (r : (Fin (m + 1) → E) → ℝ) (hr : MemLp r 2 (Measure.pi fun _ ↦ P))
    (hdeg : ∀ j₀ : Fin (m + 1), ∀ᵐ a ∂P,
      ∫ z, r (j₀.insertNth a z) ∂(Measure.pi fun _ : Fin m ↦ P) = 0)
    {f f' : Fin (m + 1) → Fin n} (hf : Injective f) (hf' : Injective f') :
    ∫ x, r (x ∘ f) * r (x ∘ f') ∂(Measure.pi fun _ ↦ P) ≤
      if ∃ a b, a ≠ b ∧ f' a ∈ Set.range f ∧ f' b ∈ Set.range f then
        ∫ z, r z ^ 2 ∂(Measure.pi fun _ ↦ P) else 0 := by
  have hmp (f : Fin (m + 1) → Fin n) (hf : Injective f) :=
    measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P) ⟨f, hf⟩
  have hL2 (f : Fin (m + 1) → Fin n) (hf : Injective f) : MemLp (fun x : Fin n → E ↦ r (x ∘ f)) 2
      (Measure.pi fun _ ↦ P) :=
    hr.comp_measurePreserving (hmp f hf)
  have hsq (f : Fin (m + 1) → Fin n) (hf : Injective f) :
      ∫ x, r (x ∘ f) ^ 2 ∂(Measure.pi fun _ ↦ P) = ∫ z, r z ^ 2 ∂(Measure.pi fun _ ↦ P) := by
    have := integral_map (μ := Measure.pi fun _ : Fin n ↦ P) (hmp f hf).measurable.aemeasurable
      (f := fun z ↦ r z ^ 2) (by rw [(hmp f hf).map_eq]; exact hr.aestronglyMeasurable.pow 2)
    rw [(hmp f hf).map_eq] at this
    exact this.symm
  split_ifs with hb
  · calc ∫ x, r (x ∘ f) * r (x ∘ f') ∂(Measure.pi fun _ ↦ P)
        ≤ ∫ x, (r (x ∘ f) ^ 2 + r (x ∘ f') ^ 2) / 2 ∂(Measure.pi fun _ ↦ P) :=
          integral_mono ((hL2 f hf).integrable_mul (hL2 f' hf'))
            (((hL2 f hf).integrable_sq.add (hL2 f' hf').integrable_sq).div_const 2)
            fun x ↦ by nlinarith [sq_nonneg (r (x ∘ f) - r (x ∘ f'))]
      _ = _ := by
          rw [integral_div, integral_add (hL2 f hf).integrable_sq (hL2 f' hf').integrable_sq,
            hsq f hf, hsq f' hf']
          ring
  · refine le_of_eq (integral_comp_mul_comp_eq_zero_of_degenerate P r hr hdeg hf hf'
      fun a b ha hb' ↦ ?_)
    by_contra hab
    exact hb ⟨a, b, hab, ha, hb'⟩

/-- The second moment of a sum of degenerate kernel terms over the injections: only the pairs of
injections sharing at least two indices contribute, each at most `∫ r²`. -/
theorem integral_sq_sum_comp_le_of_degenerate (P : Measure E) [IsProbabilityMeasure P] {m n : ℕ}
    (r : (Fin (m + 1) → E) → ℝ) (hr : MemLp r 2 (Measure.pi fun _ ↦ P))
    (hdeg : ∀ j₀ : Fin (m + 1), ∀ᵐ a ∂P,
      ∫ z, r (j₀.insertNth a z) ∂(Measure.pi fun _ : Fin m ↦ P) = 0) :
    ∫ x, (∑ f : Fin (m + 1) → Fin n with Injective f, r (x ∘ f)) ^ 2
        ∂(Measure.pi fun _ ↦ P) ≤
      n.descFactorial (m + 1) * ((m + 1) ^ 3 * m * n ^ (m + 1 - 2)) *
        ∫ z, r z ^ 2 ∂(Measure.pi fun _ ↦ P) := by
  classical
  set I : Finset (Fin (m + 1) → Fin n) := {f | Injective f}
  set V := ∫ z, r z ^ 2 ∂(Measure.pi fun _ : Fin (m + 1) ↦ P)
  have hV : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  have hinj : ∀ f ∈ I, Injective f := fun f hf ↦ (mem_filter.1 hf).2
  have hL2 (f) (hf : f ∈ I) : MemLp (fun x : Fin n → E ↦ r (x ∘ f)) 2 (Measure.pi fun _ ↦ P) :=
    hr.comp_measurePreserving (measurePreserving_pi_comp_embedding _ ⟨f, hinj f hf⟩)
  have hprod (f) (hf : f ∈ I) (f') (hf' : f' ∈ I) :
      Integrable (fun x : Fin n → E ↦ r (x ∘ f) * r (x ∘ f')) (Measure.pi fun _ ↦ P) :=
    (hL2 f hf).integrable_mul (hL2 f' hf')
  set bad : (Fin (m + 1) → Fin n) → (Fin (m + 1) → Fin n) → Prop :=
    fun f f' ↦ ∃ a b, a ≠ b ∧ f' a ∈ Set.range f ∧ f' b ∈ Set.range f
  have hterm (f) (hf : f ∈ I) (f') (hf' : f' ∈ I) :
      ∫ x, r (x ∘ f) * r (x ∘ f') ∂(Measure.pi fun _ ↦ P) ≤ if bad f f' then V else 0 :=
    integral_comp_mul_comp_le_of_degenerate P r hr hdeg (hinj f hf) (hinj f' hf')
  simp_rw [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun f hf ↦ integrable_finsetSum _ fun f' hf' ↦ hprod f hf f' hf']
  have hcount (f) (_ : f ∈ I) : ∑ f' ∈ I, (if bad f f' then V else 0) ≤
      ((m + 1) ^ 3 * m * n ^ (m + 1 - 2) : ℕ) * V := by
    calc ∑ f' ∈ I, (if bad f f' then V else 0)
        ≤ ∑ f' : Fin (m + 1) → Fin n, (if bad f f' then V else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by split_ifs <;> simp [hV]
      _ = #{f' : Fin (m + 1) → Fin n | bad f f'} * V := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hV
          have := Fin.card_filter_exists_ne_apply_mem_range_le (k := m + 1) (n := n) f
          simp only [add_tsub_cancel_right] at this
          exact_mod_cast this
  calc ∑ f ∈ I, ∫ x, ∑ f' ∈ I, r (x ∘ f) * r (x ∘ f') ∂(Measure.pi fun _ ↦ P)
      = ∑ f ∈ I, ∑ f' ∈ I, ∫ x, r (x ∘ f) * r (x ∘ f') ∂(Measure.pi fun _ ↦ P) :=
        sum_congr rfl fun f hf ↦ integral_finsetSum _ fun f' hf' ↦ hprod f hf f' hf'
    _ ≤ ∑ f ∈ I, ∑ f' ∈ I, (if bad f f' then V else 0) :=
        sum_le_sum fun f hf ↦ sum_le_sum fun f' hf' ↦ hterm f hf f' hf'
    _ ≤ ∑ _f ∈ I, ((m + 1) ^ 3 * m * n ^ (m + 1 - 2) : ℕ) * V := sum_le_sum hcount
    _ = _ := by
        rw [sum_const, Fin.card_filter_injective, nsmul_eq_mul]
        push_cast
        ring

/-- The remainder `Uₙ - θ - ((m + 1)/n) ∑ᵢ g(xᵢ)` of the Hájek projection is square integrable
for every sample size. -/
theorem memLp_uStatistic_sub_projection (P : Measure E) [IsProbabilityMeasure P] {m : ℕ}
    {h : (Fin (m + 1) → E) → ℝ} (h2 : MemLp h 2 (Measure.pi fun _ : Fin (m + 1) ↦ P)) (θ : ℝ)
    {g : E → ℝ} (hg2 : MemLp g 2 P) (n : ℕ) :
    MemLp (fun x : Fin n → E ↦ uStatistic (m + 1) n h x - θ -
      ((m + 1 : ℕ) / n : ℝ) * ∑ i, g (x i)) 2 (Measure.pi fun _ ↦ P) := by
  refine ((?_ : MemLp (fun x ↦ uStatistic (m + 1) n h x) 2 _).sub (memLp_const θ)).sub
    ((memLp_finsetSum _ fun i _ ↦
      hg2.comp_measurePreserving (measurePreserving_eval _ i)).const_mul _)
  simp only [uStatistic_def]
  exact (memLp_finsetSum _ fun f hf ↦ h2.comp_measurePreserving
    (measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P)
      ⟨f, (mem_filter.1 hf).2⟩)).const_mul _

/-- **The Hájek projection of a U-statistic.** For a symmetric square-integrable kernel `h` of
order `m + 1` under `P`, with mean `θ` and first projection `g(a) = ∫ h(a, y) dPᵐ(y) - θ`, the
remainder `Uₙ - θ - ((m + 1)/n) ∑ᵢ g(xᵢ)` has second moment at most `C / n²` under `Pⁿ` for
`n ≥ 2 (m + 1)`. -/
theorem exists_integral_sq_uStatistic_sub_projection_le (P : Measure E) [IsProbabilityMeasure P]
    {m : ℕ} (h : (Fin (m + 1) → E) → ℝ) (hmeas : Measurable h)
    (hsym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, h (x ∘ σ) = h x)
    (h2 : MemLp h 2 (Measure.pi fun _ : Fin (m + 1) ↦ P)) :
    ∃ C, ∀ n, 2 * (m + 1) ≤ n →
      ∫ x, (uStatistic (m + 1) n h x - ∫ y, h y ∂(Measure.pi fun _ ↦ P) -
          ((m + 1 : ℕ) / n : ℝ) * ∑ i, ((∫ y, h (Fin.cons (x i) y) ∂(Measure.pi fun _ ↦ P)) -
            ∫ y, h y ∂(Measure.pi fun _ ↦ P))) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤ C / (n : ℝ) ^ 2 := by
  set θ := ∫ y, h y ∂(Measure.pi fun _ : Fin (m + 1) ↦ P)
  set g : E → ℝ := fun a ↦ (∫ y, h (Fin.cons a y) ∂(Measure.pi fun _ : Fin m ↦ P)) - θ
  obtain ⟨hr, hdeg⟩ := memLp_and_degenerate_uStatistic_kernel P h hmeas hsym h2 θ rfl g
    fun _ ↦ rfl
  set r := fun z : Fin (m + 1) → E ↦ h z - θ - ∑ j, g (z j)
  set V := ∫ z, r z ^ 2 ∂(Measure.pi fun _ : Fin (m + 1) ↦ P)
  refine ⟨((m + 1 : ℕ) : ℝ) ^ 3 * V * (m * 2 ^ (m + 1)), fun n hn ↦ ?_⟩
  have hkn : m + 1 ≤ n := by omega
  set D : ℝ := ((n.descFactorial (m + 1) : ℕ) : ℝ)
  have hD : 0 < D := by
    have := Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 hkn)
    positivity
  have heq (x : Fin n → E) : uStatistic (m + 1) n h x - θ - ((m + 1 : ℕ) / n : ℝ) *
      ∑ i, ((∫ y, h (Fin.cons (x i) y) ∂(Measure.pi fun _ ↦ P)) - θ) =
        D⁻¹ * ∑ f : Fin (m + 1) → Fin n with Injective f, r (x ∘ f) := by
    exact (uStatistic_sub_projection_eq hkn h θ g x).trans
      (uStatistic_def _ _ _ _)
  simp_rw [heq, mul_pow]
  rw [integral_const_mul]
  have hb := integral_sq_sum_comp_le_of_degenerate P r hr hdeg (n := n)
  have hnat : ((m * n ^ (m + 1 - 2) * n ^ 2 : ℕ) : ℝ) ≤
      ((m * 2 ^ (m + 1) * n.descFactorial (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pow_sub_two_mul_sq_le_descFactorial hn
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnat
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc D⁻¹ ^ 2 * ∫ x, (∑ f : Fin (m + 1) → Fin n with Injective f, r (x ∘ f)) ^ 2
          ∂(Measure.pi fun _ ↦ P)
      ≤ D⁻¹ ^ 2 * (D * ((m + 1) ^ 3 * m * n ^ (m + 1 - 2)) * V) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((m + 1 : ℕ) : ℝ) ^ 3 * V * (m * n ^ (m + 1 - 2) * n ^ 2) / (D * n ^ 2) := by
        push_cast
        field_simp
    _ ≤ ((m + 1 : ℕ) : ℝ) ^ 3 * V * (m * 2 ^ (m + 1) * D) / (D * n ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnat (by positivity))
          (by positivity)
    _ = _ := by
        field_simp

/-- **The remainder of the Hájek projection tends to `0` in `L²`**: for a symmetric
square-integrable kernel `h` of order `m + 1`, with mean `θ` and first projection
`g(a) = ∫ h(a, y) dPᵐ(y) - θ`, `√n (Uₙ - θ - ((m + 1)/n) ∑ᵢ g(xᵢ)) → 0` in `L²(Pⁿ)`. -/
theorem tendsto_integral_sq_sqrt_mul_uStatistic_sub_projection (P : Measure E)
    [IsProbabilityMeasure P] {m : ℕ} (h : (Fin (m + 1) → E) → ℝ) (hmeas : Measurable h)
    (hsym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, h (x ∘ σ) = h x)
    (h2 : MemLp h 2 (Measure.pi fun _ : Fin (m + 1) ↦ P)) :
    Tendsto (fun n : ℕ ↦ ∫ x, (Real.sqrt n * (uStatistic (m + 1) n h x -
        ∫ y, h y ∂(Measure.pi fun _ ↦ P) - ((m + 1 : ℕ) / n : ℝ) *
          ∑ i, ((∫ y, h (Fin.cons (x i) y) ∂(Measure.pi fun _ ↦ P)) -
            ∫ y, h y ∂(Measure.pi fun _ ↦ P)))) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_integral_sq_uStatistic_sub_projection_le P h hmeas hsym h2
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((eventually_ge_atTop (2 * (m + 1))).mono fun n hn ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat C)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp_rw [mul_pow, Real.sq_sqrt hn0.le]
  rw [integral_const_mul]
  calc (n : ℝ) * _ ≤ n * (C / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hC n hn) hn0.le
    _ = C / n := by field_simp

end TauCeti
