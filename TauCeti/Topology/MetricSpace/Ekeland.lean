/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ekeland's variational principle

Let `φ` be a lower semicontinuous real function, bounded below, on a complete metric space, and
let `ε > 0`. **Ekeland's variational principle** produces, from any starting point `x`, a point
`y` with `φ y + ε * dist y x ≤ φ x` which is the strict global minimum of the perturbed function
`z ↦ φ z + ε * dist z y`.

In Banach space theory this is the device behind the Bishop–Phelps theorem: applied to minus the
real part of a functional on a closed set, it produces a point admitting a supporting cone.

## Main results

* `LowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist`: Ekeland's variational
  principle.
* `LowerSemicontinuous.exists_add_mul_dist_le_and_le_add_mul_dist`: the non-strict form, on a
  complete pseudometric space.
* `LowerSemicontinuous.exists_dist_le_and_le_add_mul_dist`: the form for an `ε`-minimizer of an
  extended-real function on a complete pseudometric space: within distance `r` of it lies a
  minimum of `φ + (ε / r) * dist · z`.

## References

* I. Ekeland, *On the variational principle*, J. Math. Anal. Appl. 47 (1974), 324–353.
* R. R. Phelps, *Convex Functions, Monotone Operators and Differentiability*, 2nd ed.,
  Lecture Notes in Mathematics 1364, Springer, 1993, Chapter 3.
-/

public section

open Filter Set Topology

namespace LowerSemicontinuous

section MetricSpace

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → ℝ}

/-- **Ekeland's variational principle.** Let `φ` be a lower semicontinuous function, bounded below,
on a complete metric space, and let `ε > 0`. For every `x` there is a point `y` such that
`φ y + ε * dist y x ≤ φ x` and `y` is the strict global minimum of `z ↦ φ z + ε * dist z y`. -/
theorem exists_add_mul_dist_le_and_lt_add_mul_dist (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (range φ)) {ε : ℝ} (hε : 0 < ε) (x : X) :
    ∃ y, φ y + ε * dist y x ≤ φ x ∧ ∀ z, z ≠ y → φ y < φ z + ε * dist z y := by
  -- `S a` is the set of points improving on `a` by at least `ε` times their distance from `a`.
  set S : X → Set X := fun a ↦ {b | φ b + ε * dist b a ≤ φ a}
  have hS_self (a : X) : a ∈ S a := by simp [S]
  have hS_closed (a : X) : IsClosed (S a) :=
    (hφ.add (continuous_const.mul (continuous_id.dist continuous_const)).lowerSemicontinuous)
      |>.isClosed_preimage (φ a)
  have hS_trans {a b c : X} (hb : b ∈ S a) (hc : c ∈ S b) : c ∈ S a := by
    simp only [S, mem_ofPred_eq] at hb hc ⊢
    linarith [mul_le_mul_of_nonneg_left (dist_triangle c b a) hε.le]
  -- From any `a`, one can move to a point of `S a` which nearly minimizes `φ` on `S a`, up to
  -- `δ > 0`; the improvement set of such a point has radius at most `δ / ε`.
  have hnext (a : X) {δ : ℝ} (hδ : 0 < δ) : ∃ b ∈ S a, ∀ c ∈ S b, dist b c ≤ δ / ε := by
    obtain ⟨_, ⟨b, hb, rfl⟩, hlt⟩ :=
      Real.lt_sInf_add_pos (Set.Nonempty.image φ ⟨a, hS_self a⟩) hδ
    refine ⟨b, hb, fun c hc ↦ ?_⟩
    have hinf : sInf (φ '' S a) ≤ φ c :=
      csInf_le (hbdd.mono (image_subset_range _ _)) (mem_image_of_mem _ (hS_trans hb hc))
    simp only [S, mem_ofPred_eq] at hc
    rw [le_div_iff₀ hε, dist_comm, mul_comm]
    linarith
  choose next hnext_mem hnext_le using fun (a : X) (n : ℕ) ↦
    hnext a (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  -- The sequence starts at `u 0 = x` and moves by `u (n + 1) = next (u n) n`.
  let u : ℕ → X := fun n ↦ Nat.rec x (fun n a ↦ next a n) n
  have hu_succ (n : ℕ) : u (n + 1) = next (u n) n := rfl
  have hu_mono {m n : ℕ} (h : n ≤ m) : u m ∈ S (u n) := by
    induction h with
    | refl => exact hS_self _
    | step _ ih => exact hS_trans ih (hu_succ _ ▸ hnext_mem _ _)
  -- Past the first step, every `S (u (n + 1))` lies within `1 / (n + 1) / ε` of `u (n + 1)`.
  have hu_le (n : ℕ) {c : X} (hc : c ∈ S (u (n + 1))) : dist (u (n + 1)) c ≤ 1 / (n + 1) / ε := by
    rw [hu_succ] at hc ⊢
    exact hnext_le (u n) n c hc
  have hb : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) / ε) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const ε
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0'
    (s := fun n ↦ u (n + 1)) _ (fun _ _ h ↦ hu_le _ (hu_mono (Nat.succ_le_succ h))) hb
  -- The limit `y` lies in every `S (u n)`, which are closed and eventually contain `u (· + 1)`.
  have hyS (n : ℕ) : y ∈ S (u n) := (hS_closed _).mem_of_tendsto hy <|
    eventually_atTop.2 ⟨n, fun _ h ↦ hu_mono (Nat.le_succ_of_le h)⟩
  refine ⟨y, hyS 0, fun z hzy ↦ ?_⟩
  -- A point `z` with `φ z + ε * dist z y ≤ φ y` would lie in every `S (u n)`, so `u (· + 1)`
  -- would converge to `z` as well.
  by_contra! hz
  have hz_lim : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 z) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ hu_le n (hS_trans (hyS (n + 1)) hz)) hb
  exact hzy (tendsto_nhds_unique hz_lim hy)

end MetricSpace

variable {X : Type*} [PseudoMetricSpace X] [CompleteSpace X]

/-- **Ekeland's variational principle, non-strict form.** Let `φ` be a lower semicontinuous
function, bounded below, on a complete pseudometric space, and let `ε > 0`. For every `x` there is
a point `y` such that `φ y + ε * dist y x ≤ φ x` and `y` is a global minimum of
`z ↦ φ z + ε * dist z y`. -/
theorem exists_add_mul_dist_le_and_le_add_mul_dist {φ : X → ℝ} (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (range φ)) {ε : ℝ} (hε : 0 < ε) (x : X) :
    ∃ y, φ y + ε * dist y x ≤ φ x ∧ ∀ z, φ y ≤ φ z + ε * dist z y := by
  -- The strict form needs a metric space, so pass to the separation quotient. The function
  -- descends to it, because its closed sublevel sets are saturated.
  have hsep (x y : X) (h : Inseparable x y) : φ x = φ y :=
    le_antisymm ((h.mem_closed_iff (hφ.isClosed_preimage (φ y))).2 le_rfl)
      ((h.mem_closed_iff (hφ.isClosed_preimage (φ x))).1 le_rfl)
  set ψ := SeparationQuotient.lift φ hsep
  have hψ : LowerSemicontinuous ψ := lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦
    SeparationQuotient.isQuotientMap_mk.isClosed_preimage.1 (hφ.isClosed_preimage a)
  obtain ⟨b, hb⟩ := hbdd
  obtain ⟨y', hy, hymin⟩ := hψ.exists_add_mul_dist_le_and_lt_add_mul_dist
    ⟨b, forall_mem_range.2 <| SeparationQuotient.surjective_mk.forall.2 fun z ↦
      hb (mem_range_self z)⟩ hε (.mk x)
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y'
  refine ⟨y, by simpa [ψ, SeparationQuotient.dist_mk] using hy, fun z ↦ ?_⟩
  rcases eq_or_ne (SeparationQuotient.mk z) (.mk y) with h | h
  · have h := SeparationQuotient.mk_eq_mk.1 h
    simp [hsep z y h, Metric.inseparable_iff.1 h]
  · simpa [ψ, SeparationQuotient.dist_mk] using (hymin _ h).le

/-- **Ekeland's variational principle for extended-real functions.** Let `φ` be a lower
semicontinuous function to `EReal` on a complete pseudometric space, and let `x₀` be an
`ε`-minimizer of `φ`: `φ x₀ ≤ φ x + ε` for every `x`. For every `r > 0` there is a point `z` with
`dist z x₀ ≤ r` and `φ z ≤ φ x₀` which is a global minimum of `w ↦ φ w + (ε / r) * dist w z`. -/
theorem exists_dist_le_and_le_add_mul_dist {φ : X → EReal} (hφ : LowerSemicontinuous φ)
    {x₀ : X} {ε r : ℝ} (hr : 0 < r) (hmin : ∀ x, φ x₀ ≤ φ x + ε) :
    ∃ z, dist z x₀ ≤ r ∧ φ z ≤ φ x₀ ∧ ∀ w, φ z ≤ φ w + ((ε / r * dist w z : ℝ) : EReal) := by
  -- If `φ x₀` is infinite or `ε ≤ 0`, then `x₀` is a global minimum of `φ`.
  have hx₀r : dist x₀ x₀ ≤ r := by rw [dist_self]; exact hr.le
  rcases eq_or_ne (φ x₀) ⊥ with hx₀bot | hx₀bot
  · exact ⟨x₀, hx₀r, le_rfl, fun w ↦ by simp [hx₀bot]⟩
  rcases eq_or_ne (φ x₀) ⊤ with hx₀ | hx₀
  · refine ⟨x₀, hx₀r, le_rfl, fun w ↦ ?_⟩
    have hw : φ w = ⊤ := EReal.add_coe_eq_top_iff.mp (top_le_iff.mp (hx₀ ▸ hmin w))
    exact le_top.trans_eq (by rw [hw, EReal.top_add_coe])
  rcases le_or_gt ε 0 with hε | hε
  · obtain rfl : ε = 0 := by
      have h := hmin x₀
      rw [← EReal.coe_toReal hx₀ hx₀bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      linarith
    exact ⟨x₀, hx₀r, le_rfl, fun w ↦ by simpa using hmin w⟩
  -- `φ` is never `⊥`, since `φ x₀ ≤ φ x + ε`.
  have hbot (x : X) : φ x ≠ ⊥ := fun h ↦ hx₀bot (by simpa [h] using hmin x)
  -- Apply the real principle to `φ` on the closed, hence complete, sublevel set `S`.
  set S := {x | φ x ≤ φ x₀}
  have hS : IsClosed S := hφ.isClosed_preimage (φ x₀)
  have : CompleteSpace S := hS.completeSpace_coe
  have hx₀S : x₀ ∈ S := le_refl (φ x₀)
  have hcoe (x : S) : ((φ x).toReal : EReal) = φ x :=
    EReal.coe_toReal (ne_top_of_le_ne_top hx₀ x.property) (hbot x)
  -- `EReal.toReal` is not monotone, so the composition lemmas for semicontinuity do not apply;
  -- unfold the definition, using that `φ` is finite on `S` (`hcoe`).
  have hψ : LowerSemicontinuous fun x : S ↦ (φ x).toReal := fun x a ha ↦ by
    beta_reduce at ha ⊢
    rw [gt_iff_lt, ← EReal.coe_lt_coe_iff, hcoe] at ha
    filter_upwards [(continuous_subtypeVal.tendsto x).eventually (hφ x a ha)] with y hy
    rwa [gt_iff_lt, ← EReal.coe_lt_coe_iff, hcoe]
  have hlow (x : S) : (φ x₀).toReal ≤ (φ x).toReal + ε := by
    have h := hmin x
    rwa [← hcoe x, ← hcoe ⟨x₀, hx₀S⟩, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  obtain ⟨z, hz, hzmin⟩ := hψ.exists_add_mul_dist_le_and_le_add_mul_dist
    ⟨(φ x₀).toReal - ε, forall_mem_range.2 fun x ↦ by linarith [hlow x]⟩ (div_pos hε hr)
    ⟨x₀, hx₀S⟩
  have hd : dist (z : X) x₀ ≤ r := by
    rw [Subtype.dist_eq] at hz
    have h : ε / r * dist (z : X) x₀ ≤ ε := by linarith [hlow z]
    rwa [div_mul_eq_mul_div, div_le_iff₀ hr, mul_le_mul_iff_right₀ hε] at h
  refine ⟨z, hd, z.property, fun w ↦ ?_⟩
  by_cases hw : w ∈ S
  · rw [← hcoe z, ← hcoe ⟨w, hw⟩, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa only [Subtype.dist_eq] using hzmin ⟨w, hw⟩
  · exact (z.property.trans (not_le.1 hw).le).trans
      (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))

end LowerSemicontinuous
