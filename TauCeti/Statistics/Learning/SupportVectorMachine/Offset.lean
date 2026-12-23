/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.SupportVectorMachine.Basic
import TauCeti.Algebra.Order.Field.Basic

/-!
# The kernel support vector machine with offset and its dual

Let `H` be a real reproducing-kernel Hilbert space of functions on `X`, with scalar kernel
`K(x, y) = RKHS.kernel H x y 1`, and let `S : ι → X × Bool` be a sample of size `n`, with
points `xᵢ = (S i).1` and labels `yᵢ = labelSign (S i).2 = ±1`. The soft-margin support vector
machine with offset minimizes

`(h, b) ↦ λ ‖h‖² + n⁻¹ ∑ᵢ max(0, 1 - yᵢ (h(xᵢ) + b))`

over `H × ℝ`; this is the soft-margin objective of the family `K(·, xᵢ)` of `H`, since
`⟪h, K(·, x)⟫ = h(x)`. Its dual is the dual `kernelDual H S` of the machine without offset,
maximized over the box `0 ≤ αᵢ ≤ C = (2λn)⁻¹` cut by the hyperplane `∑ᵢ αᵢ yᵢ = 0`.

## Main results

* `TauCeti.isMinOn_softObjective_iff`: for `λ > 0` the dual has a maximizer `α` on the cut box.
  For every such maximizer, a pair `(h, b)` minimizes the objective exactly when
  `h = h_α = ∑ⱼ αⱼ yⱼ K(·, xⱼ)` and the margins `Mᵢ = yᵢ (h(xᵢ) + b)` satisfy `Mᵢ ≤ 1` where
  `αᵢ > 0` and `Mᵢ ≥ 1` where `αᵢ < C`; an offset `b` making `(h_α, b)` optimal exists; and the
  least value of the objective is `2λ` times the largest dual value.
* `TauCeti.setOf_isMinOn_softObjective_eq`: the optimal offsets are those for which the
  margins of `(h_α, b)` satisfy these conditions, an intersection of closed half-lines.
* `TauCeti.isClosed_setOf_isMinOn_softObjective`,
  `TauCeti.ordConnected_setOf_isMinOn_softObjective`: the optimal offsets form a closed
  interval.
* `TauCeti.setOf_isMinOn_softObjective_eq_singleton`: at a free index, `0 < αᵢ < C`, the
  optimal offset is unique, `b = yᵢ - h_α(xᵢ)`.
* `TauCeti.setOf_isMinOn_softObjective_eq_of_forall_eq`: for a nonempty sample with one label
  `y` only, the optimal offsets are the `b` with `y b ≥ 1`, an unbounded interval.

The proof needs no constraint qualification. The duality identity with offset writes the gap
between the objective and `2λ` times the dual as `λ ‖h - h_α‖²` plus terms that are
nonnegative on the box, minus `2λ b ∑ᵢ αᵢ yᵢ`, which vanishes on the hyperplane. An offset
closing the gap at a dual maximizer is found by moving pairs of coordinates along the
hyperplane: a maximizer admits no improving step `α + t (yᵢ eᵢ - yⱼ eⱼ)`, and this separates the
lower bounds on `b` coming from the margin conditions from the upper bounds.

## References

* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
  MIT Press, 2018, (5.26)–(5.30), p. 90, (5.33), p. 91, and (6.13)–(6.15), p. 116, for the dual
  with offset and the offset at a free index.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University
  Press, 2014, (15.5), p. 207, for the objective with offset.
-/

public section

open Finset Set

namespace TauCeti

variable {X H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [Fintype ι] {lam : ℝ}

/-- **The duality identity with offset.** For `(h, b) : H × ℝ` and `α : ι → ℝ`, with margins
`Mᵢ = yᵢ (h(xᵢ) + b)`, the gap between the soft-margin objective and `2λ` times the dual is
`λ ‖h - h_α‖² + ∑ᵢ (2λ αᵢ max(Mᵢ - 1, 0) + (n⁻¹ - 2λ αᵢ) max(0, 1 - Mᵢ)) - 2λ b ∑ᵢ αᵢ yᵢ`. -/
private theorem softObjective_sub_two_mul_kernelDual (lam : ℝ) (S : ι → X × Bool) (p : H × ℝ)
    (α : ι → ℝ) :
    lam * ‖p.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, max 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2)) -
        2 * lam * kernelDual H S α =
      lam * ‖p.1 - kernelExpansion H S α‖ ^ 2 +
        ∑ i, (2 * lam * α i * max (labelSign (S i).2 * (p.1 (S i).1 + p.2) - 1) 0 +
          ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) *
            max 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2))) -
        2 * lam * p.2 * ∑ i, α i * labelSign (S i).2 := by
  have hs : ∑ i, (2 * lam * α i * max (labelSign (S i).2 * (p.1 (S i).1 + p.2) - 1) 0 +
        ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) *
          max 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2))) =
      2 * lam * ∑ i, α i * (labelSign (S i).2 * p.1 (S i).1) +
        2 * lam * p.2 * ∑ i, α i * labelSign (S i).2 - 2 * lam * ∑ i, α i +
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2)) := by
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have hmax : max (labelSign (S i).2 * (p.1 (S i).1 + p.2) - 1) 0 =
        labelSign (S i).2 * (p.1 (S i).1 + p.2) - 1 +
          max 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2)) := by
      rw [← max_add_add_left]
      simp
    rw [hmax]
    ring
  rw [hs, norm_sub_sq_real, inner_kernelExpansion, kernelDual_eq_sum_sub_norm_sq]
  ring

/-- A term of the duality identity is nonnegative when its weight `a` lies in `[0, c]`. -/
private theorem slack_term_nonneg {a c m : ℝ} (ha : a ∈ Icc 0 c) :
    0 ≤ a * max (m - 1) 0 + (c - a) * max 0 (1 - m) :=
  add_nonneg (mul_nonneg ha.1 (le_max_right _ _)) (mul_nonneg (sub_nonneg.2 ha.2) (le_max_left _ _))

/-- **Weak duality with offset**: for `λ ≥ 0`, the soft-margin objective is at least `2λ` times
the dual at every point of the box `[0, (2λn)⁻¹]ⁿ` on the hyperplane `∑ᵢ αᵢ yᵢ = 0`. -/
private theorem two_mul_kernelDual_le_softObjective (hlam : 0 ≤ lam) (S : ι → X × Bool)
    (p : H × ℝ) {α : ι → ℝ}
    (hα : α ∈ Icc 0 (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∩
      {α | ∑ i, α i * labelSign (S i).2 = 0}) :
    2 * lam * kernelDual H S α ≤ lam * ‖p.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, max 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2)) := by
  have e := softObjective_sub_two_mul_kernelDual lam S p α
  rw [show ∑ i, α i * labelSign (S i).2 = 0 from hα.2, mul_zero, sub_zero] at e
  have hs := sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ slack_term_nonneg
    (m := labelSign (S i).2 * (p.1 (S i).1 + p.2))
    (mul_mem_Icc_inv_of_mem_Icc_mul_inv (Nat.cast_nonneg _) ⟨hα.1.1 i, hα.1.2 i⟩)
  have := mul_nonneg hlam (sq_nonneg ‖p.1 - kernelExpansion H S α‖)
  linarith

omit [CompleteSpace H] in
/-- Where the margins satisfy the complementary slackness conditions at a point `α` of the box,
every term of the duality identity beyond `λ ‖h - h_α‖²` vanishes. -/
private theorem sum_slack_terms_eq_zero (hlam : 0 < lam) (S : ι → X × Bool) (p : H × ℝ)
    {α : ι → ℝ} (hα : α ∈ Icc 0 (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹))
    (hm : ∀ i, (0 < α i → labelSign (S i).2 * (p.1 (S i).1 + p.2) ≤ 1) ∧
      (α i < (2 * lam * Fintype.card ι)⁻¹ → 1 ≤ labelSign (S i).2 * (p.1 (S i).1 + p.2))) :
    ∑ i, (2 * lam * α i * max (labelSign (S i).2 * (p.1 (S i).1 + p.2) - 1) 0 +
      ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) *
        max 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2))) = 0 := by
  refine sum_eq_zero fun i _ ↦ ?_
  -- The first term vanishes where `αᵢ = 0` or `Mᵢ ≤ 1`, the second where `Mᵢ ≥ 1` or `αᵢ = C`.
  have h₁ : 2 * lam * α i * max (labelSign (S i).2 * (p.1 (S i).1 + p.2) - 1) 0 = 0 := by
    rcases (hα.1 i).eq_or_lt with h0 | h0
    · rw [← h0, Pi.zero_apply, mul_zero, zero_mul]
    · rw [max_eq_right (by linarith [(hm i).1 h0]), mul_zero]
  have h₂ : ((Fintype.card ι : ℝ)⁻¹ - 2 * lam * α i) *
      max 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2)) = 0 := by
    rcases (hα.2 i).lt_or_eq with hlt | heq
    · rw [max_eq_left (by linarith [(hm i).2 hlt]), mul_zero]
    · rw [heq, mul_inv, mul_inv_cancel_left₀ (by positivity), sub_self, zero_mul]
  rw [h₁, h₂, add_zero]

/-- At a point `α` of the box on the hyperplane, the soft-margin objective at `(h, b)` equals
`2λ` times the dual exactly when `h = h_α` and the margins satisfy the complementary slackness
conditions. -/
private theorem softObjective_eq_two_mul_kernelDual_iff (hlam : 0 < lam) (S : ι → X × Bool)
    (p : H × ℝ) {α : ι → ℝ}
    (hα : α ∈ Icc 0 (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∩
      {α | ∑ i, α i * labelSign (S i).2 = 0}) :
    lam * ‖p.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, max 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2)) =
        2 * lam * kernelDual H S α ↔
      p.1 = kernelExpansion H S α ∧
        ∀ i, (0 < α i → labelSign (S i).2 * (p.1 (S i).1 + p.2) ≤ 1) ∧
          (α i < (2 * lam * Fintype.card ι)⁻¹ → 1 ≤ labelSign (S i).2 * (p.1 (S i).1 + p.2)) := by
  have e := softObjective_sub_two_mul_kernelDual lam S p α
  rw [show ∑ i, α i * labelSign (S i).2 = 0 from hα.2, mul_zero, sub_zero] at e
  refine ⟨fun hval ↦ ?_, fun ⟨h1, hm⟩ ↦ ?_⟩
  · have hw : ∀ i, 2 * lam * α i ∈ Icc 0 (Fintype.card ι : ℝ)⁻¹ := fun i ↦
      mul_mem_Icc_inv_of_mem_Icc_mul_inv (Nat.cast_nonneg _) ⟨hα.1.1 i, hα.1.2 i⟩
    have hs := sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ slack_term_nonneg
      (m := labelSign (S i).2 * (p.1 (S i).1 + p.2)) (hw i)
    have hsq := mul_nonneg hlam.le (sq_nonneg ‖p.1 - kernelExpansion H S α‖)
    -- Both parts of the gap are nonnegative and add up to `0`, so every term vanishes.
    have hz := (sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) ↦ slack_term_nonneg
      (m := labelSign (S i).2 * (p.1 (S i).1 + p.2)) (hw i)).1 (by linarith)
    have hn : lam * ‖p.1 - kernelExpansion H S α‖ ^ 2 = 0 := by linarith
    refine ⟨?_, fun i ↦ ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩⟩
    · rwa [mul_eq_zero, or_iff_right hlam.ne', sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hn
    · have h0 := ((add_eq_zero_iff_of_nonneg_left (mul_nonneg (hw i).1 (le_max_right _ _))
        (mul_nonneg (sub_nonneg.2 (hw i).2) (le_max_left _ _))).1 (hz i (Finset.mem_univ _))).1
      rw [mul_eq_zero, or_iff_right (by positivity)] at h0
      linarith [le_max_left (labelSign (S i).2 * (p.1 (S i).1 + p.2) - 1) 0]
    · have h0 := ((add_eq_zero_iff_of_nonneg_left (mul_nonneg (hw i).1 (le_max_right _ _))
        (mul_nonneg (sub_nonneg.2 (hw i).2) (le_max_left _ _))).1 (hz i (Finset.mem_univ _))).2
      have hlt' : 2 * lam * α i < (Fintype.card ι : ℝ)⁻¹ := by
        rw [← mul_inv_cancel_left₀ (by positivity : (2 * lam) ≠ 0) (Fintype.card ι : ℝ)⁻¹,
          ← mul_inv]
        exact mul_lt_mul_of_pos_left hlt (by positivity)
      rw [mul_eq_zero, or_iff_right (sub_ne_zero.2 hlt'.ne')] at h0
      linarith [le_max_right 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2))]
  · have hn : ‖p.1 - kernelExpansion H S α‖ = 0 := by rw [h1, sub_self, norm_zero]
    rw [sum_slack_terms_eq_zero hlam S p hα.1 hm, hn] at e
    linarith

/-- For `C ≥ 0`, the dual has a maximizer on the box `[0, C]ⁿ` cut by the hyperplane
`∑ᵢ αᵢ yᵢ = 0`. -/
private theorem exists_isMaxOn_kernelDual_inter {C : ℝ} (hC : 0 ≤ C) (S : ι → X × Bool) :
    ∃ α ∈ Icc (0 : ι → ℝ) (fun _ ↦ C) ∩ {α | ∑ i, α i * labelSign (S i).2 = 0},
      IsMaxOn (kernelDual H S) (Icc 0 (fun _ ↦ C) ∩ {α | ∑ i, α i * labelSign (S i).2 = 0})
        α := by
  have hD : kernelDual H S = fun α ↦ ∑ i, α i - (∑ i, ∑ j, α i * α j * labelSign (S i).2 *
      labelSign (S j).2 * RKHS.kernel H (S i).1 (S j).1 1) / 2 := funext (kernelDual_def S)
  have hc : Continuous (kernelDual H S) := by
    rw [hD]
    fun_prop
  exact (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)).exists_isMaxOn
    ⟨0, ⟨le_rfl, fun _ ↦ hC⟩, by simp⟩ hc.continuousOn

/-- Moving a dual point along a direction `d` changes the dual by a concave quadratic in the
step. -/
private theorem kernelDual_add_smul (S : ι → X × Bool) (α d : ι → ℝ) (t : ℝ) :
    kernelDual H S (α + t • d) = kernelDual H S α +
      t * ∑ i, d i * (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) -
        t ^ 2 * ‖kernelExpansion H S d‖ ^ 2 / 2 := by
  rw [kernelDual_eq_add_sum_sub_norm_sq S α, add_sub_cancel_left, map_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, mul_sum]
  congr 2
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  ring

/-- At a maximizer of the dual on the cut box, no step `α + t (yᵢ eᵢ - yⱼ eⱼ)` along the
hyperplane improves the dual. So if coordinate `i` can move by `t yᵢ` and coordinate `j` by
`-t yⱼ` inside the box for small `t > 0`, then `yᵢ (1 - mᵢ) ≤ yⱼ (1 - mⱼ)`, with the margins
`mₖ = yₖ h_α(xₖ)`. -/
private theorem labelSign_mul_le_of_isMaxOn {C : ℝ} (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 (fun _ ↦ C) ∩ {α | ∑ i, α i * labelSign (S i).2 = 0})
    (hmax : IsMaxOn (kernelDual H S)
      (Icc 0 (fun _ ↦ C) ∩ {α | ∑ i, α i * labelSign (S i).2 = 0}) α)
    {i j : ι} {ε : ℝ} (hε : 0 < ε)
    (hi : ∀ t ∈ Ioc 0 ε, α i + t * labelSign (S i).2 ∈ Icc 0 C)
    (hj : ∀ t ∈ Ioc 0 ε, α j - t * labelSign (S j).2 ∈ Icc 0 C) :
    labelSign (S i).2 * (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) ≤
      labelSign (S j).2 * (1 - labelSign (S j).2 * kernelExpansion H S α (S j).1) := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · exact le_rfl
  set d : ι → ℝ := Pi.single i (labelSign (S i).2) - Pi.single j (labelSign (S j).2) with hd
  -- The direction `d = yᵢ eᵢ - yⱼ eⱼ` is parallel to the hyperplane, and its pairing with the
  -- gradient `1 - mₖ` of the dual is `yᵢ (1 - mᵢ) - yⱼ (1 - mⱼ)`.
  have hdy : ∑ k, d k * labelSign (S k).2 = 0 := by
    simp [hd, sub_mul, sum_sub_distrib, Pi.single_apply, labelSign_mul_self]
  have hdg : ∑ k, d k * (1 - labelSign (S k).2 * kernelExpansion H S α (S k).1) =
      labelSign (S i).2 * (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) -
        labelSign (S j).2 * (1 - labelSign (S j).2 * kernelExpansion H S α (S j).1) := by
    simp [hd, sub_mul, sum_sub_distrib, Pi.single_apply]
  have key : ∀ t ∈ Ioc 0 ε,
      t * (labelSign (S i).2 * (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) -
        labelSign (S j).2 * (1 - labelSign (S j).2 * kernelExpansion H S α (S j).1)) ≤
      t * (0 + t * (‖kernelExpansion H S d‖ ^ 2 / 2)) := by
    intro t ht
    have hk : ∀ k, (α + t • d) k ∈ Icc 0 C := by
      intro k
      by_cases hki : k = i
      · subst hki
        simpa [hd, hij] using hi t ht
      · by_cases hkj : k = j
        · subst hkj
          simpa [hd, hki, sub_eq_add_neg] using hj t ht
        · simpa [hd, hki, hkj] using (⟨hα.1.1 k, hα.1.2 k⟩ : α k ∈ Icc 0 C)
    have hsum : ∑ k, (α + t • d) k * labelSign (S k).2 = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
        ← mul_sum, hdy, mul_zero, add_zero]
      exact hα.2
    have : kernelDual H S (α + t • d) ≤ kernelDual H S α :=
      hmax ⟨⟨fun k ↦ (hk k).1, fun k ↦ (hk k).2⟩, hsum⟩
    rw [kernelDual_add_smul, hdg] at this
    nlinarith
  have := le_of_forall_mem_Ioc_mul_le hε fun t ht ↦ le_of_mul_le_mul_left (key t ht) ht.1
  linarith

/-- At a maximizer of the dual on the cut box, write `fₖ = yₖ (1 - mₖ)` with the margins
`mₖ = yₖ h_α(xₖ)`. Some `b` lies above `fᵢ` for every coordinate `i` that can move by `t yᵢ`
inside the box for small `t > 0`, and below `fⱼ` for every `j` that can move by `-t yⱼ`. -/
private theorem exists_offset_bounds_of_isMaxOn {C : ℝ} (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 (fun _ ↦ C) ∩ {α | ∑ i, α i * labelSign (S i).2 = 0})
    (hmax : IsMaxOn (kernelDual H S)
      (Icc 0 (fun _ ↦ C) ∩ {α | ∑ i, α i * labelSign (S i).2 = 0}) α) :
    ∃ b, (∀ i, (∃ ε > (0 : ℝ), ∀ t ∈ Set.Ioc 0 ε, α i + t * labelSign (S i).2 ∈ Icc 0 C) →
        labelSign (S i).2 * (1 - labelSign (S i).2 * kernelExpansion H S α (S i).1) ≤ b) ∧
      ∀ j, (∃ ε > (0 : ℝ), ∀ t ∈ Set.Ioc 0 ε, α j - t * labelSign (S j).2 ∈ Icc 0 C) →
        b ≤ labelSign (S j).2 * (1 - labelSign (S j).2 * kernelExpansion H S α (S j).1) := by
  classical
  set f : ι → ℝ := fun k ↦
    labelSign (S k).2 * (1 - labelSign (S k).2 * kernelExpansion H S α (S k).1)
  set lo := Finset.univ.filter fun i ↦
    ∃ ε > 0, ∀ t ∈ Set.Ioc 0 ε, α i + t * labelSign (S i).2 ∈ Set.Icc 0 C
  set hi := Finset.univ.filter fun j ↦
    ∃ ε > 0, ∀ t ∈ Set.Ioc 0 ε, α j - t * labelSign (S j).2 ∈ Set.Icc 0 C
  have hlh : ∀ i ∈ lo, ∀ j ∈ hi, f i ≤ f j := by
    intro i hi' j hj'
    obtain ⟨ε₁, h₁, hε₁⟩ := (mem_filter.1 hi').2
    obtain ⟨ε₂, h₂, hε₂⟩ := (mem_filter.1 hj').2
    exact labelSign_mul_le_of_isMaxOn S hα hmax (lt_min h₁ h₂)
      (fun t ht ↦ hε₁ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
      (fun t ht ↦ hε₂ t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)
  suffices ∃ b, (∀ i ∈ lo, f i ≤ b) ∧ ∀ j ∈ hi, b ≤ f j from
    let ⟨b, hblo, hbhi⟩ := this
    ⟨b, fun i h ↦ hblo i (mem_filter.2 ⟨Finset.mem_univ _, h⟩),
      fun j h ↦ hbhi j (mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
  rcases lo.eq_empty_or_nonempty with hl | hl
  · rcases hi.eq_empty_or_nonempty with hh | hh
    · exact ⟨0, by simp [hl], by simp [hh]⟩
    · exact ⟨hi.inf' hh f, by simp [hl], fun j hj ↦ inf'_le f hj⟩
  · exact ⟨lo.sup' hl f, fun i hi ↦ le_sup' f hi,
      fun j hj ↦ sup'_le hl f fun i hi ↦ hlh i hi j hj⟩

/-- At a maximizer of the dual on the cut box there is an offset `b` for which the margins
`yᵢ (h_α(xᵢ) + b)` satisfy the complementary slackness conditions. -/
private theorem exists_offset_of_isMaxOn {C : ℝ} (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 (fun _ ↦ C) ∩ {α | ∑ i, α i * labelSign (S i).2 = 0})
    (hmax : IsMaxOn (kernelDual H S)
      (Icc 0 (fun _ ↦ C) ∩ {α | ∑ i, α i * labelSign (S i).2 = 0}) α) :
    ∃ b, ∀ i, (0 < α i → labelSign (S i).2 * (kernelExpansion H S α (S i).1 + b) ≤ 1) ∧
      (α i < C → 1 ≤ labelSign (S i).2 * (kernelExpansion H S α (S i).1 + b)) := by
  obtain ⟨b, hblo, hbhi⟩ := exists_offset_bounds_of_isMaxOn S hα hmax
  -- Steps down from a positive coordinate and up from a coordinate below `C` stay in the box;
  -- whether such a step is `t yᵢ` or `-t yᵢ` depends on the label.
  have h0 : ∀ i, 0 ≤ α i := fun i ↦ hα.1.1 i
  have hC : ∀ i, α i ≤ C := fun i ↦ hα.1.2 i
  have down : ∀ i, 0 < α i → ∀ t ∈ Ioc 0 (α i), α i - t ∈ Icc 0 C := fun i _ t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1, hC i]⟩
  have up : ∀ i, α i < C → ∀ t ∈ Ioc 0 (C - α i), α i + t ∈ Icc 0 C := fun i _ t ht ↦
    ⟨by linarith [ht.1, h0 i], by linarith [ht.2]⟩
  refine ⟨b, fun i ↦ ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩⟩
  · cases hl : (S i).2
    · have := hblo i ⟨α i, hpos, fun t ht ↦ by simpa [hl, sub_eq_add_neg] using down i hpos t ht⟩
      simp only [hl, labelSign_false] at this ⊢
      linarith
    · have := hbhi i ⟨α i, hpos, fun t ht ↦ by simpa [hl] using down i hpos t ht⟩
      simp only [hl, labelSign_true] at this ⊢
      linarith
  · cases hl : (S i).2
    · have := hbhi i ⟨C - α i, by linarith, fun t ht ↦ by simpa [hl] using up i hlt t ht⟩
      simp only [hl, labelSign_false] at this ⊢
      linarith
    · have := hblo i ⟨C - α i, by linarith, fun t ht ↦ by simpa [hl] using up i hlt t ht⟩
      simp only [hl, labelSign_true] at this ⊢
      linarith

/-- **The box-constrained dual with offset.** Let `λ > 0`, `C = (2λn)⁻¹` and let `F` be the box
`[0, C]ⁿ` cut by the hyperplane `∑ᵢ αᵢ yᵢ = 0`. The dual objective has a maximizer on `F`. For
every maximizer `α`, a pair `(h, b)` minimizes the soft-margin objective
`λ ‖h‖² + n⁻¹ ∑ᵢ max(0, 1 - yᵢ (h(xᵢ) + b))` (that of the family `K(·, xᵢ)`) exactly when
`h = ∑ⱼ αⱼ yⱼ K(·, xⱼ)` and the margins `Mᵢ = yᵢ (h(xᵢ) + b)` satisfy `Mᵢ ≤ 1` where `αᵢ > 0`
and `Mᵢ ≥ 1` where `αᵢ < C`; such an offset `b` exists; and the minimum value is `2λ` times the
dual value. -/
theorem isMinOn_softObjective_iff (lam : ℝ) (hlam : 0 < lam) (S : ι → X × Bool) :
    (∃ α ∈ Icc (0 : ι → ℝ) (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∩
        {α | ∑ i, α i * labelSign (S i).2 = 0},
      IsMaxOn (kernelDual H S) (Icc 0 (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∩
        {α | ∑ i, α i * labelSign (S i).2 = 0}) α) ∧
    ∀ α ∈ Icc (0 : ι → ℝ) (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∩
        {α | ∑ i, α i * labelSign (S i).2 = 0},
      IsMaxOn (kernelDual H S) (Icc 0 (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∩
        {α | ∑ i, α i * labelSign (S i).2 = 0}) α →
      (∀ p : H × ℝ,
        IsMinOn (fun q : H × ℝ ↦ lam * ‖q.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ *
            ∑ i, max 0 (1 - labelSign (S i).2 * (q.1 (S i).1 + q.2))) univ p ↔
          p.1 = ∑ j, (α j * labelSign (S j).2) • RKHS.kerFun H (S j).1 1 ∧
            ∀ i, (0 < α i → labelSign (S i).2 * (p.1 (S i).1 + p.2) ≤ 1) ∧
              (α i < (2 * lam * Fintype.card ι)⁻¹ →
                1 ≤ labelSign (S i).2 * (p.1 (S i).1 + p.2))) ∧
      (∃ b : ℝ, IsMinOn (fun q : H × ℝ ↦ lam * ‖q.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ *
          ∑ i, max 0 (1 - labelSign (S i).2 * (q.1 (S i).1 + q.2))) univ
          (∑ j, (α j * labelSign (S j).2) • RKHS.kerFun H (S j).1 1, b)) ∧
      ∀ p : H × ℝ,
        IsMinOn (fun q : H × ℝ ↦ lam * ‖q.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ *
            ∑ i, max 0 (1 - labelSign (S i).2 * (q.1 (S i).1 + q.2))) univ p →
          lam * ‖p.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ *
            ∑ i, max 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2)) =
            2 * lam * kernelDual H S α := by
  refine ⟨exists_isMaxOn_kernelDual_inter (by positivity) S, fun α hα hmax ↦ ?_⟩
  simp only [← kernelExpansion_def]
  obtain ⟨b, hb⟩ := exists_offset_of_isMaxOn S hα hmax
  have hval := (softObjective_eq_two_mul_kernelDual_iff hlam S (kernelExpansion H S α, b) hα).2
    ⟨rfl, hb⟩
  -- Weak duality makes `2λ D(α)` a lower bound, attained at `(h_α, b)`; so the minimizers are
  -- the pairs at which the objective equals `2λ D(α)`.
  have hiff : ∀ p : H × ℝ, IsMinOn (fun q : H × ℝ ↦ lam * ‖q.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, max 0 (1 - labelSign (S i).2 * (q.1 (S i).1 + q.2))) univ p ↔
      lam * ‖p.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, max 0 (1 - labelSign (S i).2 * (p.1 (S i).1 + p.2)) =
        2 * lam * kernelDual H S α := fun p ↦
    ⟨fun hp ↦ le_antisymm (hval ▸ hp (mem_univ (kernelExpansion H S α, b)))
        (two_mul_kernelDual_le_softObjective hlam.le S p hα),
      fun hp ↦ isMinOn_univ_iff.2 fun q ↦ hp ▸ two_mul_kernelDual_le_softObjective hlam.le S q hα⟩
  exact ⟨fun p ↦ (hiff p).trans (softObjective_eq_two_mul_kernelDual_iff hlam S p hα),
    ⟨b, (hiff _).2 hval⟩, fun p hp ↦ (hiff p).1 hp⟩

/-- **The optimal offsets.** At a maximizer `α` of the dual on the cut box, the offsets `b` of the
minimizers `(h, b)` of the soft-margin objective are the `b` for which the margins
`yᵢ (h_α(xᵢ) + b)` satisfy the complementary slackness conditions: an intersection of closed
half-lines. -/
theorem setOf_isMinOn_softObjective_eq (hlam : 0 < lam) (S : ι → X × Bool) {α : ι → ℝ}
    (hα : α ∈ Icc 0 (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∩
      {α | ∑ i, α i * labelSign (S i).2 = 0})
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∩
      {α | ∑ i, α i * labelSign (S i).2 = 0}) α) :
    {b : ℝ | ∃ h : H, IsMinOn (fun q : H × ℝ ↦ lam * ‖q.1‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, max 0 (1 - labelSign (S i).2 * (q.1 (S i).1 + q.2))) univ (h, b)} =
      {b | ∀ i, (0 < α i → labelSign (S i).2 * (kernelExpansion H S α (S i).1 + b) ≤ 1) ∧
        (α i < (2 * lam * Fintype.card ι)⁻¹ →
          1 ≤ labelSign (S i).2 * (kernelExpansion H S α (S i).1 + b))} := by
  have hchar := ((isMinOn_softObjective_iff (H := H) lam hlam S).2 α hα hmax).1
  simp only [← kernelExpansion_def] at hchar
  ext b
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun hb ↦ ⟨_, (hchar _).2 ⟨rfl, hb⟩⟩⟩
  obtain ⟨rfl, hm⟩ := (hchar (h, b)).1 hh
  exact hm

/-- The optimal offsets of the soft-margin objective form a closed set. -/
theorem isClosed_setOf_isMinOn_softObjective (hlam : 0 < lam) (S : ι → X × Bool) :
    IsClosed {b : ℝ | ∃ h : H, IsMinOn (fun q : H × ℝ ↦ lam * ‖q.1‖ ^ 2 +
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - labelSign (S i).2 * (q.1 (S i).1 + q.2)))
        univ (h, b)} := by
  obtain ⟨α, hα, hmax⟩ := (isMinOn_softObjective_iff (H := H) lam hlam S).1
  rw [setOf_isMinOn_softObjective_eq hlam S hα hmax, ofPred_forall]
  refine isClosed_iInter fun i ↦ ?_
  rw [ofPred_and]
  exact (isClosed_imp isOpen_const (isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_imp isOpen_const (isClosed_le continuous_const (by fun_prop)))

/-- The optimal offsets of the soft-margin objective form an interval. -/
theorem ordConnected_setOf_isMinOn_softObjective (hlam : 0 < lam) (S : ι → X × Bool) :
    OrdConnected {b : ℝ | ∃ h : H, IsMinOn (fun q : H × ℝ ↦ lam * ‖q.1‖ ^ 2 +
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - labelSign (S i).2 * (q.1 (S i).1 + q.2)))
        univ (h, b)} := by
  obtain ⟨α, hα, hmax⟩ := (isMinOn_softObjective_iff (H := H) lam hlam S).1
  rw [setOf_isMinOn_softObjective_eq hlam S hα hmax, ofPred_forall]
  refine ordConnected_iInter fun i ↦ ⟨fun x hx z hz b hb ↦ ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩⟩
  · have h₁ := hx.1 hpos
    have h₂ := hz.1 hpos
    cases hl : (S i).2 <;> simp only [hl, labelSign_true, labelSign_false] at h₁ h₂ ⊢ <;>
      linarith [hb.1, hb.2]
  · have h₁ := hx.2 hlt
    have h₂ := hz.2 hlt
    cases hl : (S i).2 <;> simp only [hl, labelSign_true, labelSign_false] at h₁ h₂ ⊢ <;>
      linarith [hb.1, hb.2]

/-- **The offset at a free index.** If a maximizer `α` of the dual on the cut box has a free
coordinate, `0 < αᵢ < C`, then the optimal offset is unique: it is `yᵢ - h_α(xᵢ)`. -/
theorem setOf_isMinOn_softObjective_eq_singleton (hlam : 0 < lam) (S : ι → X × Bool)
    {α : ι → ℝ}
    (hα : α ∈ Icc 0 (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∩
      {α | ∑ i, α i * labelSign (S i).2 = 0})
    (hmax : IsMaxOn (kernelDual H S) (Icc 0 (fun _ ↦ (2 * lam * Fintype.card ι)⁻¹) ∩
      {α | ∑ i, α i * labelSign (S i).2 = 0}) α)
    {i : ι} (hpos : 0 < α i) (hlt : α i < (2 * lam * Fintype.card ι)⁻¹) :
    {b : ℝ | ∃ h : H, IsMinOn (fun q : H × ℝ ↦ lam * ‖q.1‖ ^ 2 +
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - labelSign (S i).2 * (q.1 (S i).1 + q.2)))
        univ (h, b)} = {labelSign (S i).2 - kernelExpansion H S α (S i).1} := by
  obtain ⟨b₀, hb₀⟩ := (((isMinOn_softObjective_iff (H := H) lam hlam S).2 α hα hmax).2.1)
  refine eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨b₀, _, hb₀⟩, fun b hb ↦ ?_⟩
  rw [setOf_isMinOn_softObjective_eq hlam S hα hmax] at hb
  have heq := congrArg (labelSign (S i).2 * ·) (le_antisymm ((hb i).1 hpos) ((hb i).2 hlt))
  simp only [← mul_assoc, labelSign_mul_self, one_mul, mul_one] at heq
  linarith

/-- **One label only.** For a nonempty sample whose labels all equal `l`, the optimal offsets
are the `b` with `y b ≥ 1`, `y = labelSign l`: an unbounded interval. -/
theorem setOf_isMinOn_softObjective_eq_of_forall_eq [Nonempty ι] (hlam : 0 < lam)
    (S : ι → X × Bool) {l : Bool} (hl : ∀ i, (S i).2 = l) :
    {b : ℝ | ∃ h : H, IsMinOn (fun q : H × ℝ ↦ lam * ‖q.1‖ ^ 2 +
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, max 0 (1 - labelSign (S i).2 * (q.1 (S i).1 + q.2)))
        univ (h, b)} = {b | 1 ≤ labelSign l * b} := by
  obtain ⟨α, hα, hmax⟩ := (isMinOn_softObjective_iff (H := H) lam hlam S).1
  -- On the hyperplane `l ∑ᵢ αᵢ = 0` the only point of the box is `0`.
  have hα0 : α = 0 := by
    have hs : ∑ i, α i * labelSign (S i).2 = 0 := hα.2
    simp only [hl, ← sum_mul, mul_eq_zero, labelSign_ne_zero, or_false] at hs
    funext i
    exact (sum_eq_zero_iff_of_nonneg fun i _ ↦ hα.1.1 i).1 hs i (Finset.mem_univ _)
  subst hα0
  have hC : (0 : ℝ) < (2 * lam * Fintype.card ι)⁻¹ := by
    have : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    positivity
  rw [setOf_isMinOn_softObjective_eq hlam S hα hmax]
  ext b
  simp only [mem_ofPred_eq, Pi.zero_apply, lt_irrefl, false_implies, true_and, map_zero,
    RKHS.coe_zero, zero_add, hl]
  exact ⟨fun h ↦ h (Classical.arbitrary ι) hC, fun h _ _ ↦ h⟩

end TauCeti
