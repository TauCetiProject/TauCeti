/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LSPath.TimedEval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Uniform limits of parametrized paths

A sequence of forward paths in `𝕜 × V` (`TauCeti.PLPath.IsForward`) with the same final time
converges to a forward path if its values converge uniformly in time under every linear form on `V`
(`TauCeti.PLPath.IsUniformLimit`). The limit is unique. Lowering operators and concatenation are
compatible with limits.

For an archimedean field, the straight path from `x` to `y` is the limit of the zigzag paths whose
steps are in turn `y / n` and `-x / n`, each taken `n` times
(`TauCeti.PLPath.isUniformLimit_zigzag`).

## Main definitions

* `TauCeti.PLPath.IsUniformLimit`: uniform convergence of a sequence of forward paths.

## Main results

* `TauCeti.PLPath.IsUniformLimit.eq`: limits are unique.
* `TauCeti.PLPath.IsUniformLimit.exists_lower_eq_some`: a lowering operator that applies to all
  members of a sequence applies to the limit, and the images converge.
* `TauCeti.PLPath.isUniformLimit_zigzag`: zigzag paths converge to a straight path.
-/

public section

namespace TauCeti.PLPath

open Module

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V]

/-- The forward paths `u n` *converge uniformly* to the forward path `p`: they have the same final
time as `p`, and their values converge to those of `p` uniformly in time under every linear form. -/
structure IsUniformLimit (u : ℕ → PLPath 𝕜 (𝕜 × V)) (p : PLPath 𝕜 (𝕜 × V)) : Prop where
  /-- The members of the sequence are forward. -/
  isForward_apply (n : ℕ) : (u n).IsForward
  /-- The limit is forward. -/
  isForward : p.IsForward
  /-- The members of the sequence have the same final time as the limit. -/
  endpoint_fst (n : ℕ) : (u n).endpoint.1 = p.endpoint.1
  /-- The values converge uniformly under every linear form. -/
  exists_forall_le (l : Dual 𝕜 V) {ε : 𝕜} (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∀ t, |l ((u n).evalAt t) - l (p.evalAt t)| ≤ ε

namespace IsUniformLimit

variable {u u' : ℕ → PLPath 𝕜 (𝕜 × V)} {p p' q : PLPath 𝕜 (𝕜 × V)}

/-- Uniform limits are unique. -/
theorem eq (hp : IsUniformLimit u p) (hq : IsUniformLimit u q) : p = q := by
  refine hp.isForward.ext hq.isForward ((hp.endpoint_fst 0).symm.trans (hq.endpoint_fst 0))
    fun t => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff 𝕜 _).1 fun l => ?_)
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  obtain ⟨M, hM⟩ := hp.exists_forall_le l (half_pos hε)
  obtain ⟨N, hN⟩ := hq.exists_forall_le l (half_pos hε)
  have h₁ := abs_le.1 (hM _ (le_max_left M N) t)
  have h₂ := abs_le.1 (hN _ (le_max_right M N) t)
  rw [map_sub, zero_add, abs_le]
  constructor <;> linarith

/-- If the minimal heights of the members of a sequence are all `c`, then so is that of the
limit. -/
theorem minHeight_eq (hp : IsUniformLimit u p) {F : Dual 𝕜 V} {c : 𝕜}
    (hc : ∀ n, (u n).minHeight (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) = c) :
    p.minHeight (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) = c := by
  refine sub_eq_zero.1 (abs_eq_zero.1
    (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)))
  obtain ⟨N, hN⟩ := hp.exists_forall_le F hε
  have h := (hp.isForward_apply N).abs_minHeight_sub_le hp.isForward (hN N le_rfl)
  rwa [hc, abs_sub_comm, ← zero_add ε] at h

/-- **Lowering and limits.** If a lowering operator applies to all members of a convergent sequence,
then it applies to the limit, and the images converge to the image of the limit. -/
theorem exists_lower_eq_some (hp : IsUniformLimit u p) {F : Dual 𝕜 V} {x : V}
    (hu : ∀ n, lower (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) ((0 : 𝕜), x) (u n) = some (u' n)) :
    ∃ p', lower (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) ((0 : 𝕜), x) p = some p' ∧
      IsUniformLimit u' p' := by
  obtain ⟨p', hp'⟩ : ∃ p', lower (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) ((0 : 𝕜), x) p = some p' := by
    refine Option.ne_none_iff_exists'.1 fun h => ?_
    rw [lower_eq_none_iff] at h
    obtain ⟨N, hN⟩ := hp.exists_forall_le F (half_pos (half_pos (sub_pos.2 h)))
    have h₁ := abs_le.1 ((hp.isForward_apply N).abs_minHeight_sub_le hp.isForward (hN N le_rfl))
    have h₂ := abs_le.1 (hN N le_rfl p.endpoint.1)
    rw [hp.isForward.evalAt_of_le le_rfl,
      (hp.isForward_apply N).evalAt_of_le (hp.endpoint_fst N).le] at h₂
    have h₃ : ¬ (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) (u N).endpoint -
        (u N).minHeight (F ∘ₗ LinearMap.snd 𝕜 𝕜 V) < 1 := fun h₃ =>
      Option.some_ne_none _ ((hu N).symm.trans (lower_eq_none_iff.2 h₃))
    simp only [LinearMap.comp_apply, LinearMap.snd_apply] at h h₁ h₂ h₃
    linarith [h₁.1, h₂.2]
  refine ⟨p', hp', ⟨fun n => (hp.isForward_apply n).of_lower_eq_some (hu n),
    hp.isForward.of_lower_eq_some hp', fun n => ?_, fun l ε hε => ?_⟩⟩
  · rw [endpoint_fst_of_lower_eq_some (hu n), endpoint_fst_of_lower_eq_some hp', hp.endpoint_fst n]
  · have hK : 0 < 4 * (|l x| + 1) := by positivity
    obtain ⟨M, hM⟩ := hp.exists_forall_le l (half_pos hε)
    obtain ⟨N, hN⟩ := hp.exists_forall_le F (div_pos hε hK)
    refine ⟨max M N, fun n hn t => (abs_evalAt_sub_le_of_lower_eq_some (hp.isForward_apply n)
      hp.isForward (hp.endpoint_fst n) (hu n) hp' (hN n (le_of_max_le_right hn))
      (hM n (le_of_max_le_left hn)) t).trans ?_⟩
    have : 2 * (ε / (4 * (|l x| + 1))) * |l x| ≤ ε / 2 := by
      rw [show 2 * (ε / (4 * (|l x| + 1))) * |l x| = ε / 2 * (|l x| / (|l x| + 1)) by
        field_simp; ring]
      exact mul_le_of_le_one_right (half_pos hε).le
        ((div_le_one (by positivity)).2 (by linarith))
    linarith

/-- Concatenation is compatible with uniform limits. -/
theorem mul {v : ℕ → PLPath 𝕜 (𝕜 × V)} (hp : IsUniformLimit u p) (hq : IsUniformLimit v q) :
    IsUniformLimit (fun n => u n * v n) (p * q) where
  isForward_apply n := (hp.isForward_apply n).mul (hq.isForward_apply n)
  isForward := hp.isForward.mul hq.isForward
  endpoint_fst n := by simp [hp.endpoint_fst n, hq.endpoint_fst n]
  exists_forall_le l ε hε := by
    obtain ⟨M, hM⟩ := hp.exists_forall_le l (half_pos hε)
    obtain ⟨N, hN⟩ := hq.exists_forall_le l (half_pos hε)
    refine ⟨max M N, fun n hn t => ?_⟩
    have h₁ := abs_le.1 (hM n (le_of_max_le_left hn) t)
    have h₂ := abs_le.1 (hN n (le_of_max_le_right hn) (t - p.endpoint.1))
    rw [evalAt_mul, evalAt_mul, hp.endpoint_fst n, map_add, map_add, abs_le]
    constructor <;> linarith

variable (𝕜 V) in
/-- The constant sequence of constant paths. -/
protected theorem one : IsUniformLimit (fun _ => (1 : PLPath 𝕜 (𝕜 × V))) 1 :=
  ⟨fun _ => isForward_one, isForward_one, fun _ => rfl, fun _ _ hε => ⟨0, by simp [hε.le]⟩⟩

end IsUniformLimit

/-! ### Straight paths and zigzags -/

private theorem abs_evalAt_straight_le {d : 𝕜} (hd : 0 < d) (v : V) (l : Dual 𝕜 V) (t : 𝕜) :
    |l ((straight 𝕜 (d, v)).evalAt t)| ≤ |l v| := by
  rw [evalAt_straight, map_smul, smul_eq_mul, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  rw [abs_of_nonneg (div_nonneg (le_max_left _ _) hd.le)]
  exact (div_le_one hd).2 (max_le hd.le (min_le_right _ _))

/-- Straight paths along converging vectors converge. -/
theorem isUniformLimit_straight {d : 𝕜} (hd : 0 < d) {v : ℕ → V} {w : V}
    (h : ∀ (l : Dual 𝕜 V) (ε : 𝕜), 0 < ε → ∃ N, ∀ n, N ≤ n → |l (v n) - l w| ≤ ε) :
    IsUniformLimit (fun n => straight 𝕜 (d, v n)) (straight 𝕜 (d, w)) where
  isForward_apply n := isForward_straight hd _
  isForward := isForward_straight hd _
  endpoint_fst n := by simp
  exists_forall_le l ε hε := by
    obtain ⟨N, hN⟩ := h l ε hε
    refine ⟨N, fun n hn t => ?_⟩
    have := abs_evalAt_straight_le hd (v n - w) l t
    rw [evalAt_straight, smul_sub, map_sub, ← evalAt_straight, ← evalAt_straight,
      map_sub] at this
    exact this.trans (hN n hn)

private theorem IsForward.pow {p : PLPath 𝕜 (𝕜 × V)} (hp : p.IsForward) (n : ℕ) :
    (p ^ n).IsForward := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hp

private theorem endpoint_pow (p : PLPath 𝕜 (𝕜 × V)) (n : ℕ) :
    (p ^ n).endpoint = n • p.endpoint := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, endpoint_mul, ih, succ_nsmul]

private theorem abs_evalAt_pow_sub_le {p q : PLPath 𝕜 (𝕜 × V)} (hp : p.IsForward)
    (hq : q.IsForward) (he : p.endpoint = q.endpoint) {l : Dual 𝕜 V} {δ : 𝕜}
    (h : ∀ t, |l (p.evalAt t) - l (q.evalAt t)| ≤ δ) (n : ℕ) (t : 𝕜) :
    |l ((p ^ n).evalAt t) - l ((q ^ n).evalAt t)| ≤ δ := by
  induction n generalizing t with
  | zero => simpa using (abs_nonneg _).trans (h 0)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact abs_evalAt_mul_sub_le (hp.pow n) hp (hq.pow n) hq
      (by rw [endpoint_pow, endpoint_pow, he]) ih h t

/-- One period of the zigzag of `isUniformLimit_zigzag` stays close to the straight path. -/
private theorem abs_evalAt_step_sub_le {N : 𝕜} (hN : 0 < N) (x y : V) (l : Dual 𝕜 V) (s : 𝕜) :
    |l ((straight 𝕜 ((2 * N)⁻¹, N⁻¹ • y) * straight 𝕜 ((2 * N)⁻¹, -(N⁻¹ • x))).evalAt s) -
      l ((straight 𝕜 (N⁻¹, N⁻¹ • (y - x))).evalAt s)| ≤ N⁻¹ * (|l y| + |l x| + |l (y - x)|) := by
  have hd : 0 < (2 * N)⁻¹ := by positivity
  have h₁ := abs_le.1 (abs_evalAt_straight_le hd (N⁻¹ • y) l s)
  have h₂ := abs_le.1 (abs_evalAt_straight_le hd (-(N⁻¹ • x)) l (s - (2 * N)⁻¹))
  have h₃ := abs_le.1 (abs_evalAt_straight_le (inv_pos.2 hN) (N⁻¹ • (y - x)) l s)
  have hs (v : V) : |l (N⁻¹ • v)| = N⁻¹ * |l v| := by
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hN)]
  rw [map_neg, abs_neg] at h₂
  rw [hs] at h₁ h₂ h₃
  rw [evalAt_mul, endpoint_straight, map_add, abs_le, mul_add, mul_add]
  constructor <;> linarith

/-- **Zigzags converge to straight paths.** The straight path from `x` to `y`, run in time `1`, is
the uniform limit of the paths that take in turn the steps `y / (n + 1)` and `-x / (n + 1)`, each
`n + 1` times. -/
theorem isUniformLimit_zigzag [Archimedean 𝕜] (x y : V) :
    IsUniformLimit (fun n : ℕ =>
      (straight 𝕜 ((2 * (n + 1 : 𝕜))⁻¹, (n + 1 : 𝕜)⁻¹ • y) *
        straight 𝕜 ((2 * (n + 1 : 𝕜))⁻¹, -((n + 1 : 𝕜)⁻¹ • x))) ^ (n + 1))
      (straight 𝕜 ((1 : 𝕜), y - x)) := by
  have hn (n : ℕ) : (0 : 𝕜) < n + 1 := by positivity
  have hd (n : ℕ) : (0 : 𝕜) < (2 * (n + 1 : 𝕜))⁻¹ := by positivity
  have hf (n : ℕ) := (isForward_straight (hd n) ((n + 1 : 𝕜)⁻¹ • y)).mul
    (isForward_straight (hd n) (-((n + 1 : 𝕜)⁻¹ • x)))
  have hhalf (n : ℕ) : (2 * (n + 1 : 𝕜))⁻¹ + (2 * (n + 1 : 𝕜))⁻¹ = (n + 1 : 𝕜)⁻¹ := by
    have := (hn n).ne'
    field_simp
    ring
  have hpow (n : ℕ) : straight 𝕜 ((1 : 𝕜), y - x) =
      straight 𝕜 ((n + 1 : 𝕜)⁻¹, (n + 1 : 𝕜)⁻¹ • (y - x)) ^ (n + 1) := by
    rw [← straight_natCast_smul]
    congr 1
    have := (hn n).ne'
    ext <;> simp [smul_smul, this]
  refine ⟨fun n => (hf n).pow _, isForward_straight one_pos _, fun n => ?_, fun l ε hε => ?_⟩
  · have := (hn n).ne'
    simp only [endpoint_pow, endpoint_mul, endpoint_straight, Prod.smul_fst, Prod.fst_add, hhalf]
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ this]
  · set K := |l y| + |l x| + |l (y - x)|
    obtain ⟨N, hN⟩ := exists_nat_ge (K / ε)
    refine ⟨N, fun n hNn t => ?_⟩
    rw [hpow n]
    refine (abs_evalAt_pow_sub_le (hf n) (isForward_straight (inv_pos.2 (hn n)) _) ?_
      (δ := (n + 1 : 𝕜)⁻¹ * K) (abs_evalAt_step_sub_le (hn n) x y l) (n + 1) t).trans ?_
    · rw [endpoint_mul, endpoint_straight, endpoint_straight, endpoint_straight, Prod.mk_add_mk,
        hhalf, smul_sub, sub_eq_add_neg]
    · rw [inv_mul_le_iff₀ (hn n)]
      rw [div_le_iff₀ hε] at hN
      have : (N : 𝕜) ≤ n := Nat.cast_le.2 hNn
      nlinarith

end TauCeti.PLPath
