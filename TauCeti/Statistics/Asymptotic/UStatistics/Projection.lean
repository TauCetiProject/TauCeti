/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Statistics.Asymptotic.Projections.Hajek
public import TauCeti.Statistics.Samples.UStatistic
import Mathlib.Probability.HasLaw
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Pi
import TauCeti.MeasureTheory.Integral.Pi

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
injections share two indices (`TauCeti.card_filter_exists_ne_apply_mem_range_le`), which gives the
bound. The general facts about the partial integral `a ↦ ∫ h(a, y) dPᵐ(y)` of a square-integrable
kernel are `TauCeti.memLp_integral_finCons`, `TauCeti.integral_integral_finCons` and
`TauCeti.ae_integrable_finCons`.

## Main results

* `MeasureTheory.Measure.integral_comp_mul_comp_eq_zero_of_degenerate`: orthogonality of the terms
  of a degenerate kernel whose index sets share at most one index;
  `MeasureTheory.Measure.integral_comp_mul_comp_le_of_degenerate` bounds every product term, and
  `MeasureTheory.Measure.integral_sq_sum_comp_le_of_degenerate` the second moment of their sum.
* `MeasureTheory.Measure.integral_sq_uStatistic_le_of_degenerate`: the second moment bound
  after normalization by the number of injections.
* `MeasureTheory.Measure.eLpNorm_natCast_mul_uStatistic_two_le_of_degenerate`: for a degenerate
  kernel `r` of order two, `‖n Uₙ‖₂ ≤ 4 ‖r‖₂` for every `n`.
* `MeasureTheory.Measure.memLp_and_degenerate_uStatistic_kernel`: `r` is square integrable and
  degenerate.
* `MeasureTheory.Measure.hajekProjection_uStatistic_sub_integral_ae_eq`: for `n ≥ m + 1`,
  `((m + 1)/n) ∑ᵢ g(xᵢ)` is the Hájek projection `TauCeti.hajekProjection` of `Uₙ - θ`, almost
  everywhere; here `h` need only be integrable.
* `MeasureTheory.Measure.exists_integral_sq_uStatistic_sub_sub_mul_sum_integral_finCons_le`: the
  second moment of the remainder is at most `C/n²` for `n ≥ 2 (m + 1)`.
* `MeasureTheory.Measure.tendsto_integral_sq_sqrt_mul_uStatistic_sub_sub_mul_sum_integral_finCons`:
  `√n (Uₙ - θ - ((m + 1)/n) ∑ᵢ g(xᵢ)) → 0` in `L²`.

That the remainder is the U-statistic of `r`, and square integrable for every `n`, is
`TauCeti.uStatistic_sub_sub_mul_sum_eq_uStatistic` and
`TauCeti.memLp_uStatistic_sub_sub_mul_sum`.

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

open TauCeti MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E : Type*} [MeasurableSpace E]

/-! ### Orthogonality of the terms of a degenerate kernel -/

/-- Terms `r(x ∘ f)` and `r(x ∘ f')` of a degenerate kernel `r` (all of whose one-coordinate
partial integrals vanish almost everywhere) are orthogonal under `Pⁿ` when `f` is injective and
at most one coordinate of `f'` takes a value in the range of `f`. No integrability of `r` is
assumed: if the product is not integrable, its Bochner integral is `0` by definition. -/
theorem integral_comp_mul_comp_eq_zero_of_degenerate
    (P : Measure E) [IsProbabilityMeasure P] {m n : ℕ} (r : (Fin (m + 1) → E) → ℝ)
    (hdeg : ∀ j₀ : Fin (m + 1), ∀ᵐ a ∂P,
      ∫ z, r (j₀.insertNth a z) ∂(Measure.pi fun _ : Fin m ↦ P) = 0)
    {f f' : Fin (m + 1) → Fin n} (hf : Injective f)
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
  refine integral_mul_eq_zero_of_integral_piEquivPiSubtypeProd_symm_eq_zero (fun _ ↦ P) p _ _
    (fun x y hxy ↦ ?_) ?_
  · congr 1
    funext j
    refine hxy _ fun ⟨j', hj'⟩ ↦ Fin.succAbove_ne j₀ j' (hf ?_)
    rw [hj', hj₀ j ⟨_, hj'⟩]
  -- The integral over the coordinates of `f` other than `f j₀` vanishes.
  set τ : Fin m ≃ {l // p l} := Equiv.ofBijective (fun j' ↦ ⟨f (j₀.succAbove j'), j', rfl⟩)
    ⟨fun a b hab ↦ Fin.succAbove_right_injective (hf (congrArg Subtype.val hab)),
      fun ⟨l, j', hj'⟩ ↦ ⟨j', Subtype.ext hj'⟩⟩
  have hτ (j' : Fin m) : τ j' = ⟨f (j₀.succAbove j'), j', rfl⟩ := Equiv.ofBijective_apply _ _ _
  have hτp := measurePreserving_piCongrLeft (fun _ : {l // p l} ↦ P) τ
  have hev := (measurePreserving_eval (fun _ : {l // ¬ p l} ↦ P)
    ⟨f j₀, hnp⟩).quasiMeasurePreserving.ae (hdeg j₀)
  filter_upwards [hev] with w hw
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ E) p
  have hcomp (u : {l // p l} → E) :
      (e.symm (u, w)) ∘ f = j₀.insertNth (w ⟨f j₀, hnp⟩) (fun j' ↦ u (τ j')) := by
    funext j
    refine Fin.succAboveCases j₀ ?_ (fun j' ↦ ?_) j
    · simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hnp]
    · have hpj : p (f (j₀.succAbove j')) := ⟨j', rfl⟩
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hpj, hτ]
  simp_rw [hcomp]
  rw [← hτp.integral_comp' (fun u ↦ r (j₀.insertNth (w ⟨f j₀, hnp⟩) (fun j' ↦ u (τ j'))))]
  convert hw using 3 with z
  congr 2
  funext j'
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ E) τ z j'

/-- The kernel `r(z) = h(z) - θ - ∑ⱼ g(zⱼ)` of a symmetric square-integrable kernel `h`, with
`θ = ∫ h` and `g(a) = ∫ h(a, y) dPᵐ(y) - θ`, is square integrable and degenerate: integrating out
all coordinates but any one gives `0` almost everywhere. -/
theorem memLp_and_degenerate_uStatistic_kernel (P : Measure E)
    [IsProbabilityMeasure P] {m : ℕ} (h : (Fin (m + 1) → E) → ℝ)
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
  have hp2 := memLp_integral_finCons (fun _ ↦ P) one_le_two h2
  have hg2 : MemLp g 2 P := hgeq ▸ hp2.sub (memLp_const θ)
  have hhi := h2.integrable one_le_two
  have hg0 : ∫ a, g a ∂P = 0 := by
    rw [hgeq, integral_sub (hp2.integrable one_le_two) (integrable_const θ),
      integral_integral_finCons (fun _ ↦ P) hhi, ← hθ]
    simp
  refine ⟨(h2.sub (memLp_const θ)).sub (memLp_finsetSum _ fun j _ ↦
    hg2.comp_measurePreserving (measurePreserving_eval _ j)), fun j₀ ↦ ?_⟩
  filter_upwards [ae_integrable_finCons (fun _ ↦ P) hhi] with a ha
  have hgi (j' : Fin m) : Integrable (fun z : Fin m → E ↦ g (z j'))
      (Measure.pi fun _ : Fin m ↦ P) :=
    (hg2.comp_measurePreserving (measurePreserving_eval _ j')).integrable one_le_two
  have hgz (j' : Fin m) : ∫ z, g (z j') ∂(Measure.pi fun _ : Fin m ↦ P) = 0 :=
    ((measurePreserving_eval (fun _ : Fin m ↦ P) j').hasLaw.integral_comp
      hg2.aestronglyMeasurable).trans hg0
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
    Finset.sum_eq_zero fun j' _ ↦ hgz j', integral_sub (f := fun z ↦ h (Fin.cons a z) - θ)
      (ha.sub (integrable_const θ)) (integrable_const _),
    integral_sub ha (integrable_const θ), hg a]
  simp

/-! ### The Hájek projection -/

/-- For a symmetric kernel `h` of order `m + 1`, an embedding `f` and a point `a` at which the
partial integral `∫ h(a, y) dPᵐ(y)` exists, integrate `h(x ∘ f)` over the sample with the `i`-th
observation fixed to `a`. This gives `∫ h`, corrected by `∫ h(a, y) dPᵐ(y) - ∫ h` when `i` is in
the range of `f`. -/
private theorem integrable_and_integral_comp_update_embedding (P : Measure E)
    [IsProbabilityMeasure P] {m n : ℕ} {h : (Fin (m + 1) → E) → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, h (x ∘ σ) = h x)
    (hh : Integrable h (Measure.pi fun _ : Fin (m + 1) ↦ P)) (f : Fin (m + 1) ↪ Fin n) (i : Fin n)
    {a : E} (ha : Integrable (fun y ↦ h (Fin.cons a y)) (Measure.pi fun _ : Fin m ↦ P)) :
    Integrable (fun y : Fin n → E ↦ h (update y i a ∘ f)) (Measure.pi fun _ ↦ P) ∧
      ∫ y, h (update y i a ∘ f) ∂(Measure.pi fun _ : Fin n ↦ P) =
        ∫ z, h z ∂(Measure.pi fun _ ↦ P) + ∑ j, if f j = i then
          (∫ y, h (Fin.cons a y) ∂(Measure.pi fun _ : Fin m ↦ P)) -
            ∫ z, h z ∂(Measure.pi fun _ ↦ P) else 0 := by
  by_cases hi : ∃ j₀, f j₀ = i
  · obtain ⟨j₀, rfl⟩ := hi
    have hpt (y : Fin n → E) : h (update y (f j₀) a ∘ f) =
        h (Fin.cons a fun j ↦ y (f (j₀.succAbove j))) := by
      rw [update_comp_eq_of_injective y f.injective, ← Fin.insertNth_comp_cycleRange_symm j₀ a,
        hsym]
      congr 1
      ext j
      refine Fin.succAboveCases j₀ ?_ (fun j' ↦ ?_) j
      · simp
      · simp [Fin.succAbove_ne]
    have hmp := measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P)
      ((Fin.succAboveEmb j₀).trans f)
    simp only [hpt, f.injective.eq_iff, sum_ite_eq', mem_univ, ite_true, add_sub_cancel]
    exact ⟨hmp.integrable_comp_of_integrable ha, hmp.hasLaw.integral_comp ha.aestronglyMeasurable⟩
  · have hi' (j) : f j ≠ i := fun hj ↦ hi ⟨j, hj⟩
    have hpt (y : Fin n → E) : update y i a ∘ f = fun j ↦ y (f j) :=
      funext fun j ↦ by simp [hi' j]
    have hmp := measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ P) f
    simp only [hpt, hi', ite_false, sum_const_zero, add_zero]
    exact ⟨hmp.integrable_comp_of_integrable hh, hmp.hasLaw.integral_comp hh.aestronglyMeasurable⟩

/-- **The Hájek projection of a U-statistic.** For a symmetric integrable kernel `h` of order
`m + 1`, with mean `θ`, and a sample of size `n ≥ m + 1` from `P`, the Hájek projection of
`Uₙ - θ` is `((m + 1)/n) ∑ᵢ (∫ h(xᵢ, y) dPᵐ(y) - θ)`, almost everywhere. -/
theorem hajekProjection_uStatistic_sub_integral_ae_eq (P : Measure E)
    [IsProbabilityMeasure P] {m n : ℕ} (hmn : m + 1 ≤ n) {h : (Fin (m + 1) → E) → ℝ}
    (hsym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, h (x ∘ σ) = h x)
    (hh : Integrable h (Measure.pi fun _ : Fin (m + 1) ↦ P)) :
    hajekProjection (fun _ : Fin n ↦ P)
        (fun x ↦ uStatistic (m + 1) n h x - ∫ z, h z ∂(Measure.pi fun _ ↦ P))
      =ᵐ[Measure.pi fun _ ↦ P] fun x ↦ ((m + 1 : ℕ) / n : ℝ) *
        ∑ i, ((∫ y, h (Fin.cons (x i) y) ∂(Measure.pi fun _ ↦ P)) -
          ∫ z, h z ∂(Measure.pi fun _ ↦ P)) := by
  set θ := ∫ z, h z ∂(Measure.pi fun _ : Fin (m + 1) ↦ P)
  have hD : ((n.descFactorial (m + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.descFactorial_eq_zero_iff_lt.not.2 (not_lt.2 hmn))
  have hmean : ∫ y, (uStatistic (m + 1) n h y - θ) ∂(Measure.pi fun _ : Fin n ↦ P) = 0 := by
    rw [integral_sub (integrable_uStatistic P hh) (integrable_const θ),
      integral_uStatistic P hmn hh]
    simp [θ]
  filter_upwards [ae_all_iff.2 fun i : Fin n ↦ (measurePreserving_eval (fun _ : Fin n ↦ P)
    i).quasiMeasurePreserving.ae (ae_integrable_finCons (fun _ ↦ P) hh)] with x hx
  rw [hajekProjection_eq_integral_add_sum, hmean, zero_add, mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm (f : Fin (m + 1) ↪ Fin n) :=
    integrable_and_integral_comp_update_embedding P hsym hh f i (hx i)
  set c := (∫ y, h (Fin.cons (x i) y) ∂(Measure.pi fun _ : Fin m ↦ P)) - θ
  -- Every index is the `j`-th value of equally many embeddings: the left side is the U-statistic
  -- of the kernel `z ↦ ∑ j, if z j = i then c else 0` on the sample of the indices themselves.
  have hcount : ((n.descFactorial (m + 1) : ℕ) : ℝ)⁻¹ *
      ∑ f : Fin (m + 1) ↪ Fin n, ∑ j, (if f j = i then c else 0) = ((m + 1 : ℕ) / n : ℝ) * c := by
    have h0 := uStatistic_sum_apply_eq_mul_sum hmn (fun l : Fin n ↦ if l = i then c else 0) id
    rw [uStatistic_eq_sum_embedding] at h0
    simpa only [comp_apply, id_eq, Fintype.sum_ite_eq'] using h0
  have hU : ∫ y, uStatistic (m + 1) n h (update y i (x i)) ∂(Measure.pi fun _ : Fin n ↦ P) =
      θ + ((m + 1 : ℕ) / n : ℝ) * c := by
    simp only [uStatistic_eq_sum_embedding]
    rw [integral_const_mul, integral_finsetSum _ fun f _ ↦ (hterm f).1]
    simp only [(hterm _).2, sum_add_distrib, sum_const, card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_add, inv_mul_cancel_left₀ hD, hcount]
  rw [integral_sub _ (integrable_const θ), hU]
  · simp
  · simp only [uStatistic_eq_sum_embedding]
    exact (integrable_finsetSum _ fun f _ ↦ (hterm f).1).const_mul _

/-! ### The second moment of the remainder -/

/-- A product of two terms of a degenerate kernel `r` over injections `f`, `f'` has integral at
most `∫ r²`, and `0` unless `f'` takes two distinct values in the range of `f`. -/
theorem integral_comp_mul_comp_le_of_degenerate
    (P : Measure E) [IsProbabilityMeasure P] {m n : ℕ} (r : (Fin (m + 1) → E) → ℝ)
    (hr : MemLp r 2 (Measure.pi fun _ ↦ P))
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
      ∫ x, r (x ∘ f) ^ 2 ∂(Measure.pi fun _ ↦ P) = ∫ z, r z ^ 2 ∂(Measure.pi fun _ ↦ P) :=
    (hmp f hf).hasLaw.integral_comp (hr.aestronglyMeasurable.pow 2)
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
  · refine le_of_eq (integral_comp_mul_comp_eq_zero_of_degenerate P r hdeg hf
      fun a b ha hb' ↦ ?_)
    by_contra hab
    exact hb ⟨a, b, hab, ha, hb'⟩

/-- The second moment of a sum of degenerate kernel terms over the injections: only the pairs of
injections sharing at least two indices contribute, each at most `∫ r²`. -/
theorem integral_sq_sum_comp_le_of_degenerate (P : Measure E)
    [IsProbabilityMeasure P] {m n : ℕ} (r : (Fin (m + 1) → E) → ℝ)
    (hr : MemLp r 2 (Measure.pi fun _ ↦ P))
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
          have := TauCeti.card_filter_exists_ne_apply_mem_range_le f
          simp only [Fintype.card_fin, add_tsub_cancel_right] at this
          exact_mod_cast this
  calc ∑ f ∈ I, ∫ x, ∑ f' ∈ I, r (x ∘ f) * r (x ∘ f') ∂(Measure.pi fun _ ↦ P)
      = ∑ f ∈ I, ∑ f' ∈ I, ∫ x, r (x ∘ f) * r (x ∘ f') ∂(Measure.pi fun _ ↦ P) :=
        Finset.sum_congr rfl fun f hf ↦ integral_finsetSum _ fun f' hf' ↦ hprod f hf f' hf'
    _ ≤ ∑ f ∈ I, ∑ f' ∈ I, (if bad f f' then V else 0) :=
        sum_le_sum fun f hf ↦ sum_le_sum fun f' hf' ↦ hterm f hf f' hf'
    _ ≤ ∑ _f ∈ I, ((m + 1) ^ 3 * m * n ^ (m + 1 - 2) : ℕ) * V := sum_le_sum hcount
    _ = _ := by
        rw [sum_const, card_filter_injective, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The second moment of a degenerate U-statistic of order `k = m + 1` is bounded by
`k³ (k - 1) n^(k - 2) / (n)ₖ` times the second moment of its kernel. For `n < k` both sides
vanish. -/
theorem integral_sq_uStatistic_le_of_degenerate (P : Measure E)
    [IsProbabilityMeasure P] {m n : ℕ} (r : (Fin (m + 1) → E) → ℝ)
    (hr : MemLp r 2 (Measure.pi fun _ ↦ P))
    (hdeg : ∀ j₀ : Fin (m + 1), ∀ᵐ a ∂P,
      ∫ z, r (j₀.insertNth a z) ∂(Measure.pi fun _ : Fin m ↦ P) = 0) :
    ∫ x, uStatistic (m + 1) n r x ^ 2 ∂(Measure.pi fun _ ↦ P) ≤
      ((m + 1 : ℝ) ^ 3 * m * n ^ (m + 1 - 2)) *
        (∫ z, r z ^ 2 ∂(Measure.pi fun _ ↦ P)) / n.descFactorial (m + 1) := by
  simp only [uStatistic_def, mul_pow, integral_const_mul]
  have hb := integral_sq_sum_comp_le_of_degenerate P r hr hdeg (n := n)
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  by_cases hd : (n.descFactorial (m + 1) : ℝ) = 0
  · rw [hd]; simp
  field_simp

/-- **Second moment of a degenerate U-statistic of order two.** If both partial integrals of the
kernel `r` vanish almost everywhere, then `n Uₙ` has `L²` norm at most `4 ‖r‖₂` for every sample
size `n`. The kernel need not be symmetric, and the bound is trivial if it is not in `L²`. -/
theorem eLpNorm_natCast_mul_uStatistic_two_le_of_degenerate (P : Measure E)
    [IsProbabilityMeasure P] {r : E → E → ℝ}
    (h₁ : ∀ᵐ a ∂P, ∫ b, r a b ∂P = 0) (h₂ : ∀ᵐ b ∂P, ∫ a, r a b ∂P = 0) (n : ℕ) :
    eLpNorm (fun x ↦ (n : ℝ) * uStatistic 2 n (fun w ↦ r (w 0) (w 1)) x) 2
      (Measure.pi fun _ : Fin n ↦ P) ≤ 4 * eLpNorm (uncurry r) 2 (P.prod P) := by
  rcases lt_or_ge n 2 with hn | hn
  · simp [uStatistic_of_lt _ _ hn]
  by_cases hr : MemLp (uncurry r) 2 (P.prod P)
  swap
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt_top_iff] at hr
    simp [hr]
  have hmp := measurePreserving_finTwoArrow P
  set R : (Fin 2 → E) → ℝ := fun w ↦ r (w 0) (w 1)
  have hR : MemLp R 2 (Measure.pi fun _ ↦ P) := hr.comp_measurePreserving hmp
  have hV : ∫ w, R w ^ 2 ∂(Measure.pi fun _ ↦ P) = ∫ z, uncurry r z ^ 2 ∂(P.prod P) :=
    hmp.integral_comp' fun z ↦ uncurry r z ^ 2
  -- Integration over the one remaining coordinate is integration against `P`.
  have hone (g : E → ℝ) : ∫ z : Fin 1 → E, g (z 0) ∂(Measure.pi fun _ ↦ P) = ∫ b, g b ∂P :=
    (measurePreserving_funUnique P (Fin 1)).integral_comp' g
  have hdeg (j₀ : Fin 2) : ∀ᵐ a ∂P,
      ∫ z, R (j₀.insertNth a z) ∂(Measure.pi fun _ : Fin 1 ↦ P) = 0 := by
    match j₀ with
    | 0 =>
      have hzero (a : E) (z : Fin 1 → E) : R ((0 : Fin 2).insertNth a z) = r a (z 0) := by
        simp only [R, Fin.insertNth_apply_same]
        exact congrArg (r a) (Fin.insertNth_apply_succAbove (α := fun _ ↦ E) 0 a z 0)
      simp_rw [hzero]
      exact h₁.mono fun a ha ↦ (hone (r a)).trans ha
    | 1 =>
      have hlast (a : E) (z : Fin 1 → E) : R ((1 : Fin 2).insertNth a z) = r (z 0) a := by
        simp only [R, Fin.insertNth_apply_same]
        exact congrArg (r · a) (Fin.insertNth_apply_succAbove (α := fun _ ↦ E) 1 a z 0)
      simp_rw [hlast]
      exact h₂.mono fun a ha ↦ (hone (r · a)).trans ha
  have hsum := integral_sq_uStatistic_le_of_degenerate (n := n) P R hR hdeg
  have hD : n.descFactorial 2 = n * (n - 1) := by simp [Nat.descFactorial, mul_comm]
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hn
  have hn2 : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
  have hV0 : 0 ≤ ∫ z, uncurry r z ^ 2 ∂(P.prod P) := integral_nonneg fun _ ↦ sq_nonneg _
  have hint : ∫ x, ‖(n : ℝ) * uStatistic 2 n R x‖ ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      4 ^ 2 * ∫ z, uncurry r z ^ 2 ∂(P.prod P) := by
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, integral_const_mul]
    rw [hV, hD] at hsum
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    have hq : (n : ℝ) ^ 2 * 8 / ((n * (n - 1) : ℕ) : ℝ) ≤ 4 ^ 2 := by
      push_cast
      field_simp
      linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hq hV0)
    norm_num
    ring
  refine (((memLp_uStatistic hR).const_mul _).eLpNorm_two_le_ofReal_mul_sqrt zero_le_four
    hint).trans_eq ?_
  rw [hr.eLpNorm_two_eq_ofReal_sqrt_integral, ENNReal.ofReal_mul zero_le_four]
  simp only [Real.norm_eq_abs, sq_abs, ENNReal.ofReal_ofNat]

/-- **Second moment of the Hájek remainder.** For a symmetric square-integrable kernel `h` of
order `m + 1` under `P`, with mean `θ` and first projection `g(a) = ∫ h(a, y) dPᵐ(y) - θ`, the
remainder `Uₙ - θ - ((m + 1)/n) ∑ᵢ g(xᵢ)` has second moment at most `C / n²` under `Pⁿ` for
`n ≥ 2 (m + 1)`. -/
theorem exists_integral_sq_uStatistic_sub_sub_mul_sum_integral_finCons_le
    (P : Measure E) [IsProbabilityMeasure P] {m : ℕ} (h : (Fin (m + 1) → E) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, h (x ∘ σ) = h x)
    (h2 : MemLp h 2 (Measure.pi fun _ : Fin (m + 1) ↦ P)) :
    ∃ C, ∀ n, 2 * (m + 1) ≤ n →
      ∫ x, (uStatistic (m + 1) n h x - ∫ y, h y ∂(Measure.pi fun _ ↦ P) -
          ((m + 1 : ℕ) / n : ℝ) * ∑ i, ((∫ y, h (Fin.cons (x i) y) ∂(Measure.pi fun _ ↦ P)) -
            ∫ y, h y ∂(Measure.pi fun _ ↦ P))) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤ C / (n : ℝ) ^ 2 := by
  set θ := ∫ y, h y ∂(Measure.pi fun _ : Fin (m + 1) ↦ P)
  set g : E → ℝ := fun a ↦ (∫ y, h (Fin.cons a y) ∂(Measure.pi fun _ : Fin m ↦ P)) - θ
  obtain ⟨hr, hdeg⟩ := memLp_and_degenerate_uStatistic_kernel P h hsym h2 θ rfl g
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
        uStatistic (m + 1) n r x :=
    uStatistic_sub_sub_mul_sum_eq_uStatistic hkn h θ g x
  simp_rw [heq]
  have hb := integral_sq_uStatistic_le_of_degenerate P r hr hdeg (n := n)
  have hnat : ((m * n ^ (m + 1 - 2) * n ^ 2 : ℕ) : ℝ) ≤
      ((m * 2 ^ (m + 1) * n.descFactorial (m + 1) : ℕ) : ℝ) := by
    have hpow : m * n ^ (m + 1 - 2) * n ^ 2 = m * n ^ (m + 1) := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · simp [hm]
      · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow, mul_assoc]
    exact_mod_cast Nat.mul_le_mul_left m (Nat.pow_le_two_pow_mul_descFactorial hn)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnat
  have hn' : 0 < n := by omega
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn'
  calc ∫ x, uStatistic (m + 1) n r x ^ 2 ∂(Measure.pi fun _ ↦ P)
      ≤ ((m + 1 : ℝ) ^ 3 * m * n ^ (m + 1 - 2)) * V / D := hb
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
theorem tendsto_integral_sq_sqrt_mul_uStatistic_sub_sub_mul_sum_integral_finCons
    (P : Measure E) [IsProbabilityMeasure P] {m : ℕ} (h : (Fin (m + 1) → E) → ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin (m + 1))) x, h (x ∘ σ) = h x)
    (h2 : MemLp h 2 (Measure.pi fun _ : Fin (m + 1) ↦ P)) :
    Tendsto (fun n : ℕ ↦ ∫ x, (Real.sqrt n * (uStatistic (m + 1) n h x -
        ∫ y, h y ∂(Measure.pi fun _ ↦ P) - ((m + 1 : ℕ) / n : ℝ) *
          ∑ i, ((∫ y, h (Fin.cons (x i) y) ∂(Measure.pi fun _ ↦ P)) -
            ∫ y, h y ∂(Measure.pi fun _ ↦ P)))) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ :=
    exists_integral_sq_uStatistic_sub_sub_mul_sum_integral_finCons_le P h hsym h2
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((eventually_ge_atTop (2 * (m + 1))).mono fun n hn ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat C)
  have hn' : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn'
  simp_rw [mul_pow, Real.sq_sqrt hn0.le]
  rw [integral_const_mul]
  calc (n : ℝ) * _ ≤ n * (C / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hC n hn) hn0.le
    _ = C / n := by field_simp

end MeasureTheory.Measure
