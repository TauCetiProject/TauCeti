/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Statistics.Samples.EmpiricalMean
import TauCeti.Analysis.Convex.Function.Uniform

/-!
# Stability of strongly convex empirical risk minimization

Let `ℓ z h` be the loss of a parameter `h` in a real normed space at the data point `z`, Lipschitz
in `h` with constant `K` on a set `s`, and let `A S` minimize over `s` an objective
`empiricalMean (fun z ↦ ℓ z h) S + R h` that is `m`-strongly convex on `s`, with `m > 0`. Replacing
one of the `n` training points moves the minimizer by at most `2 K / (n m)` and therefore changes
every loss by at most `2 K ^ 2 / (n m)`: regularized empirical risk minimization is uniformly
stable. The regularizer `R` need not be Lipschitz.

Two cases are stated separately. Without a regularizer it suffices that each loss is `m`-strongly
convex (Hardt–Recht, Theorem 4, with the constant `4`). In a reproducing kernel Hilbert space with
`‖K(x, x)‖ ≤ r ^ 2`, the penalty `λ ‖h‖ ^ 2` makes the objective `2 λ`-strongly convex, and a loss
that is convex and `G`-Lipschitz in the prediction `h x` is `G |r|`-Lipschitz in `h`, which gives
uniform stability with constant `G ^ 2 r ^ 2 / (n λ)` (Mohri–Rostamizadeh–Talwalkar,
Proposition 14.4).

## Main results

* `TauCeti.norm_sub_le_of_isMinOn_regularized`: the displacement of the minimizer.
* `TauCeti.uniformStability_regularized`: uniform stability for a strongly convex objective.
* `TauCeti.uniformStability_strongConvexOn`: empirical risk minimization for strongly convex losses.
* `TauCeti.uniformStability_rkhs_regularized`: regularized kernel methods.

## References

* M. Hardt, B. Recht, *Patterns, Predictions, and Actions*, Princeton University Press, 2022.
* M. Mohri, A. Rostamizadeh, A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT Press,
  2018, Section 14.
-/

public section

open Set Function
open scoped NNReal BigOperators

namespace TauCeti

section NormedSpace

variable {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {s : Set E}
  {ℓ : Z → E → ℝ} {R : E → ℝ} {K : ℝ≥0} {m : ℝ} {A : (Fin n → Z) → E}

/-- **Displacement of a regularized empirical risk minimizer.** Let `a` and `b` minimize over `s`
the objectives `h ↦ empiricalMean (fun z ↦ ℓ z h) S + R h` of a sample `S` and of the sample in
which the `i`-th point of `S` is replaced by `w`. If the objective of `S` is `m`-strongly convex on
`s`, with `m > 0`, and the losses `ℓ (S i)` and `ℓ w` of the two points are `K`-Lipschitz on `s`,
then `‖a - b‖ ≤ 2 K / (n m)`. -/
theorem norm_sub_le_of_isMinOn_regularized {S : Fin n → Z} {i : Fin n} {w : Z} {a b : E}
    (hm : 0 < m) (hi : LipschitzOnWith K (ℓ (S i)) s) (hw : LipschitzOnWith K (ℓ w) s)
    (hconv : StrongConvexOn s m fun h ↦ empiricalMean (fun z ↦ ℓ z h) S + R h)
    (ha : a ∈ s) (hb : b ∈ s)
    (hmin : IsMinOn (fun h ↦ empiricalMean (fun z ↦ ℓ z h) S + R h) s a)
    (hmin' : IsMinOn (fun h ↦ empiricalMean (fun z ↦ ℓ z h) (update S i w) + R h) s b) :
    ‖a - b‖ ≤ 2 * K / (n * m) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  -- the two objectives differ by the loss at the replaced point
  have hobj (h : E) : empiricalMean (fun z ↦ ℓ z h) S + R h -
      (empiricalMean (fun z ↦ ℓ z h) (update S i w) + R h) = (ℓ (S i) h - ℓ w h) / n := by
    rw [add_sub_add_right_eq_sub, ← neg_sub, empiricalMean_update_sub, ← neg_div, neg_sub]
  have hd := hconv.mul_norm_sub_sq_le_of_isMinOn_of_isMinOn (C := 2 * K / n) ha hb hmin hmin'
    fun h hh ↦ by
      rw [hobj, hobj]
      have h1 := (le_abs_self _).trans (hi.norm_sub_le hb hh)
      have h2 := (le_abs_self _).trans (hw.norm_sub_le hh hb)
      rw [norm_sub_rev] at h2
      calc (ℓ (S i) b - ℓ w b) / n - (ℓ (S i) h - ℓ w h) / n =
          ((ℓ (S i) b - ℓ (S i) h) + (ℓ w h - ℓ w b)) / n := by ring
        _ ≤ (K * ‖b - h‖ + K * ‖b - h‖) / n := by gcongr
        _ = 2 * K / n * ‖b - h‖ := by ring
  rcases (norm_nonneg (a - b)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [← div_div, le_div_iff₀' hm]
    exact le_of_mul_le_mul_right (by rwa [mul_assoc, ← sq]) h0

/-- **Uniform stability of regularized empirical risk minimization.** Let the loss
`ℓ z` be `K`-Lipschitz on `s` for every `z`, and let the objective
`h ↦ empiricalMean (fun z ↦ ℓ z h) S + R h` be `m`-strongly convex on `s`, with `m > 0`, and
minimized over `s` by `A S`, for every sample `S` of size `n`. Then replacing one training point
changes the loss of the minimizer at every point by at most `2 K ^ 2 / (n m)`. -/
theorem uniformStability_regularized (hm : 0 < m) (hℓ : ∀ z, LipschitzOnWith K (ℓ z) s)
    (hconv : ∀ S : Fin n → Z,
      StrongConvexOn s m fun h ↦ empiricalMean (fun z ↦ ℓ z h) S + R h)
    (hA : ∀ S, A S ∈ s)
    (hmin : ∀ S, IsMinOn (fun h ↦ empiricalMean (fun z ↦ ℓ z h) S + R h) s (A S))
    (S : Fin n → Z) (i : Fin n) (w z : Z) :
    |ℓ z (A (update S i w)) - ℓ z (A S)| ≤ 2 * K ^ 2 / (n * m) :=
  calc |ℓ z (A (update S i w)) - ℓ z (A S)| ≤ K * ‖A (update S i w) - A S‖ :=
        (hℓ z).norm_sub_le (hA _) (hA _)
    _ ≤ K * (2 * K / (n * m)) := by
        gcongr
        rw [norm_sub_rev]
        exact norm_sub_le_of_isMinOn_regularized hm (hℓ _) (hℓ _) (hconv _) (hA _) (hA _) (hmin _)
          (hmin _)
    _ = 2 * K ^ 2 / (n * m) := by ring

/-- **Stability of empirical risk minimization for strongly convex losses.** If every loss `ℓ z`
is `m`-strongly convex on `s`, with `m > 0`, and `K`-Lipschitz there, and `A S` minimizes the
empirical mean of the loss over `s` for every sample `S` of size `n`, then replacing one training
point changes the loss of the minimizer at every point by at most `2 K ^ 2 / (n m)`. -/
theorem uniformStability_strongConvexOn (hm : 0 < m) (hℓ : ∀ z, LipschitzOnWith K (ℓ z) s)
    (hconv : ∀ z, StrongConvexOn s m (ℓ z)) (hA : ∀ S, A S ∈ s)
    (hmin : ∀ S : Fin n → Z, IsMinOn (fun h ↦ empiricalMean (fun z ↦ ℓ z h) S) s (A S))
    (S : Fin n → Z) (i : Fin n) (w z : Z) :
    |ℓ z (A (update S i w)) - ℓ z (A S)| ≤ 2 * K ^ 2 / (n * m) := by
  have hne : Nonempty (Fin n) := ⟨i⟩
  refine uniformStability_regularized (R := 0) hm hℓ (fun S ↦ ?_) hA (by simpa using hmin) S i w z
  simp only [Pi.zero_apply, add_zero, empiricalMean_eq_expect]
  exact UniformConvexOn.expect Finset.univ_nonempty fun j _ ↦ hconv (S j)

end NormedSpace

/-- **Stability of regularized kernel methods.** Let `H` be a reproducing kernel Hilbert space of
functions on `X` with values in a real Hilbert space `V` and kernel bounded by `r ^ 2` on the
diagonal. Let the loss `c y` be convex and `G`-Lipschitz in the prediction, let `lam > 0`, and for
every sample `S` of size `n` let `A S` minimize `n⁻¹ ∑ᵢ c yᵢ (h xᵢ) + lam * ‖h‖ ^ 2`. Then replacing
one training point changes the loss of `A S` at every point by at most `G ^ 2 r ^ 2 / (n lam)`. -/
theorem uniformStability_rkhs_regularized {X Y V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X V] {n : ℕ} {c : Y → V → ℝ} {G : ℝ≥0}
    (hconv : ∀ y, ConvexOn ℝ univ (c y)) (hlip : ∀ y, LipschitzWith G (c y)) {r lam : ℝ}
    (hlam : 0 < lam) (hr : ∀ x, ‖RKHS.kernel H x x‖ ≤ r ^ 2) {A : (Fin n → X × Y) → H}
    (hA : ∀ S, IsMinOn (fun h : H ↦ (∑ i, c (S i).2 (h (S i).1)) / n + lam * ‖h‖ ^ 2) univ (A S))
    (S : Fin n → X × Y) (i : Fin n) (w z : X × Y) :
    |c z.2 (A (update S i w) z.1) - c z.2 (A S z.1)| ≤ (G : ℝ) ^ 2 * r ^ 2 / (n * lam) := by
  have hne : Nonempty (Fin n) := ⟨i⟩
  have hℓ (z : X × Y) : LipschitzOnWith (G * ‖r‖₊) (fun h : H ↦ c z.2 (h z.1)) univ := by
    refine (LipschitzWith.of_dist_le_mul fun h h' ↦ ?_).lipschitzOnWith
    calc dist (c z.2 (h z.1)) (c z.2 (h' z.1)) ≤ G * ‖(h - h') z.1‖ := by
          simpa [dist_eq_norm] using (hlip z.2).dist_le_mul (h z.1) (h' z.1)
      _ ≤ G * (‖h - h'‖ * ‖r‖) := by
          gcongr
          refine (RKHS.norm_apply_le _ _).trans ?_
          gcongr
          exact (Real.sqrt_le_sqrt (hr _)).trans_eq (Real.sqrt_sq_eq_abs r)
      _ = ↑(G * ‖r‖₊) * dist h h' := by
          rw [dist_eq_norm, NNReal.coe_mul, coe_nnNorm]
          ring
  have hobj (S : Fin n → X × Y) : StrongConvexOn univ (2 * lam) fun h : H ↦
      empiricalMean (fun z ↦ c z.2 (h z.1)) S + lam * ‖h‖ ^ 2 := by
    rw [strongConvexOn_iff_convex, ← strongConvexOn_zero]
    simp only [mul_div_cancel_left₀ lam two_ne_zero, add_sub_cancel_right, empiricalMean_eq_expect]
    refine UniformConvexOn.expect Finset.univ_nonempty fun j _ ↦ strongConvexOn_zero.2 ?_
    simpa [comp_def] using (hconv (S j).2).comp_linearMap (RKHS.eval H (S j).1 : H →ₗ[ℝ] V)
  have h := uniformStability_regularized (K := G * ‖r‖₊) (by positivity) hℓ hobj
    (fun _ ↦ mem_univ _) (by simpa only [empiricalMean_def] using hA) S i w z
  refine h.trans_eq ?_
  rw [NNReal.coe_mul, coe_nnNorm, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

end TauCeti
