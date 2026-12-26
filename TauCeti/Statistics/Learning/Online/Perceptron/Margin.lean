/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Margin
public import TauCeti.Statistics.Learning.Online.Perceptron.Basic

-- Proof-only: `InnerProductSpace` structure on `SeparationQuotient` to apply `isGreatest_margin`
-- in a seminormed real inner product space.
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The perceptron mistake bound via the distance to the convex hull

Let `x : ι → E` be a sample in a real inner product space with labels `y : ι → ℝ`, and let
`γ⋆ = Metric.infDist 0 (convexHull ℝ (Set.range fun i => y i • x i))` be the distance from the
origin to the convex hull of the signed sample points `y i • x i`.

Combining the maximum-margin theorem (`TauCeti.isGreatest_margin`) with Novikoff's bound
(`TauCeti.card_perceptronUpdates_le_of_forall_mem`), this file proves:

* `TauCeti.div_infDist_le_mul_norm_div`: for `0 ≤ R` and every `u` and `γ > 0` separating the
  sample (`∀ i, γ ≤ y i * ⟪u, x i⟫`), `R / γ⋆ ≤ R * ‖u‖ / γ`, so the hull distance `γ⋆` yields the
  sharpest possible Novikoff bound on the sample.
* `TauCeti.isLeast_novikoff_bound`: for a finite sample with `0 < γ⋆` and any `R : ℝ`,
  `(R / γ⋆) ^ 2` is the least element of the set of all Novikoff bounds `(R * ‖u‖ / γ) ^ 2` over
  separating pairs `(u, γ)` with `γ > 0`.
* `TauCeti.card_perceptronUpdates_le_sq_div_infDist_of_norm_smul_le`: when
  `∀ i, ‖y i • x i‖ ≤ R` and `0 < γ⋆`, the perceptron makes at most `(R / γ⋆) ^ 2` updates on every
  sequence drawn from the sample.
* `TauCeti.card_perceptronUpdates_le_sq_div_infDist`: the combined statement for `±1`-labelled
  samples with `‖x i‖ ≤ R` and `0 < γ⋆`, pairing the `(R / γ⋆) ^ 2` update bound with Novikoff
  optimality.

## References

* A. B. J. Novikoff, *On convergence proofs on perceptrons*, Symposium on the Mathematical Theory
  of Automata 12 (1962), 615–622.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge University Press,
  2014, Chapter 15 and Theorem 21.16.
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Optimality of the hull-distance margin among Novikoff bounds.** For a sample `x : ι → E` with
labels `y : ι → ℝ` and `0 ≤ R`, every separator `u` with margin `γ > 0`
(`∀ i, γ ≤ y i * ⟪u, x i⟫`) satisfies `R / γ⋆ ≤ R * ‖u‖ / γ`, where
`γ⋆ = Metric.infDist 0 (convexHull ℝ (Set.range fun i => y i • x i))`. -/
theorem div_infDist_le_mul_norm_div {ι : Type*} (x : ι → E) (y : ι → ℝ) {R : ℝ} (hR : 0 ≤ R)
    {u : E} {γ : ℝ} (hγ : 0 < γ) (hmargin : ∀ i, γ ≤ y i * ⟪u, x i⟫) :
    R / infDist 0 (convexHull ℝ (range fun i => y i • x i)) ≤ R * ‖u‖ / γ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [range_eq_empty, convexHull_empty, infDist_empty, div_zero]
    positivity
  have hconv : Convex ℝ {z : E | γ ≤ ⟪u, z⟫} :=
    convex_halfSpace_ge ⟨fun a b => inner_add_right u a b, fun s a => real_inner_smul_right u a s⟩ γ
  have hsub : convexHull ℝ (range fun i => y i • x i) ⊆ {z : E | γ ≤ ⟪u, z⟫} :=
    convexHull_min (range_subset_iff.mpr fun i => by
      simpa only [mem_ofPred_eq, real_inner_smul_right] using hmargin i) hconv
  have hne : (convexHull ℝ (range fun i => y i • x i)).Nonempty := (range_nonempty _).convexHull
  have ⟨c₀, hc₀⟩ := hne
  have hu : 0 < ‖u‖ :=
    pos_of_mul_pos_left (hγ.trans_le ((hsub hc₀).trans (real_inner_le_norm u c₀))) (norm_nonneg c₀)
  have hdiv : γ / ‖u‖ ≤ infDist 0 (convexHull ℝ (range fun i => y i • x i)) :=
    (le_infDist hne).mpr fun c hc => by
      rw [div_le_iff₀ hu, dist_zero_left, mul_comm]
      exact (hsub hc).trans (real_inner_le_norm u c)
  have hle : γ ≤ infDist 0 (convexHull ℝ (range fun i => y i • x i)) * ‖u‖ :=
    (div_le_iff₀ hu).mp hdiv
  have hsep : 0 < infDist 0 (convexHull ℝ (range fun i => y i • x i)) :=
    (div_pos hγ hu).trans_le hdiv
  rw [div_le_div_iff₀ hsep hγ]
  have hmul := mul_le_mul_of_nonneg_left hle hR
  linarith

/-- For a finite sample `x : ι → E` with labels `y : ι → ℝ`, any `R : ℝ`, and positive hull
distance `γ⋆ = Metric.infDist 0 (convexHull ℝ (Set.range fun i => y i • x i))`, `(R / γ⋆) ^ 2` is
the least Novikoff bound `(R * ‖u‖ / γ) ^ 2` attainable by a separator `(u, γ)` with `γ > 0` and
`∀ i, γ ≤ y i * ⟪u, x i⟫`. -/
theorem isLeast_novikoff_bound {ι : Type*} [Finite ι] (x : ι → E) (y : ι → ℝ) (R : ℝ)
    (hsep : 0 < infDist 0 (convexHull ℝ (range fun i => y i • x i))) :
    IsLeast
      {b : ℝ | ∃ (u : E) (γ : ℝ), 0 < γ ∧ (∀ i, γ ≤ y i * ⟪u, x i⟫) ∧ b = (R * ‖u‖ / γ) ^ 2}
      ((R / infDist 0 (convexHull ℝ (range fun i => y i • x i))) ^ 2) := by
  have : Nonempty ι := not_isEmpty_iff.mp fun (_ : IsEmpty ι) => by
    simp only [range_eq_empty, convexHull_empty, infDist_empty, lt_self_iff_false] at hsep
  let _ := Fintype.ofFinite ι
  set γ₀ := infDist 0 (convexHull ℝ (range fun i => y i • x i))
  refine ⟨?_, ?_⟩
  · let q : E →ₗ[ℝ] SeparationQuotient E := (SeparationQuotient.mkCLM ℝ E).toLinearMap
    have hq_iso : Isometry q := Isometry.of_dist_eq SeparationQuotient.dist_mk
    have hdist : infDist 0 (convexHull ℝ (range fun i => y i • q (x i))) = γ₀ := by
      have hrange : (range fun i => y i • q (x i)) = q '' (range fun i => y i • x i) := by
        ext z
        simp [q]
      rw [hrange, ← LinearMap.image_convexHull, ← map_zero q]
      exact infDist_image hq_iso
    obtain ⟨⟨⟨w', hw', hwm⟩, _⟩, _⟩ := isGreatest_margin (fun i => y i • q (x i))
    obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk w'
    have hw_le : ‖w‖ ≤ 1 := by
      simpa [SeparationQuotient.norm_mk] using mem_closedBall_zero_iff.mp hw'
    have hw_ge : 1 ≤ ‖w‖ := by
      have h1 := margin_le_infDist_mul_norm (fun i => y i • q (x i)) (SeparationQuotient.mk w)
      rw [hwm, hdist, SeparationQuotient.norm_mk] at h1
      nlinarith
    refine ⟨w, γ₀, hsep, fun i => ?_, by rw [le_antisymm hw_le hw_ge, mul_one]⟩
    have hi := margin_le_inner (fun i => y i • q (x i)) (SeparationQuotient.mk w) i
    rw [hwm, hdist, real_inner_smul_right] at hi
    simpa only [q, ContinuousLinearMap.coe_coe, SeparationQuotient.mkCLM_apply,
      SeparationQuotient.inner_mk_mk] using hi
  · rintro _ ⟨u, γ, hγ, hmargin, rfl⟩
    have hle := div_infDist_le_mul_norm_div x y (abs_nonneg R) hγ hmargin
    have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg R) hsep.le) hle 2
    simpa only [div_pow, mul_pow, sq_abs] using hsq

/-- **The perceptron mistake bound via the hull distance.** If `∀ i, ‖y i • x i‖ ≤ R` and
`γ⋆ = Metric.infDist 0 (convexHull ℝ (Set.range fun i => y i • x i))` is positive, then on every
sequence `s : ℕ → ι` drawn from the sample the perceptron makes at most `(R / γ⋆) ^ 2` updates
among its first `T` rounds. -/
theorem card_perceptronUpdates_le_sq_div_infDist_of_norm_smul_le {ι : Type*}
    (x : ι → E) (y : ι → ℝ) {R : ℝ} (hR : ∀ i, ‖y i • x i‖ ≤ R)
    (hsep : 0 < infDist 0 (convexHull ℝ (range fun i => y i • x i)))
    (s : ℕ → ι) (T : ℕ) :
    ((perceptronUpdates (x ∘ s) (y ∘ s) T).card : ℝ) ≤
      (R / infDist 0 (convexHull ℝ (range fun i => y i • x i))) ^ 2 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [perceptronUpdates_zero, Finset.card_empty, Nat.cast_zero]
    positivity
  let x' : Fin T → E := fun t => x (s t)
  let y' : Fin T → ℝ := fun t => y (s t)
  have hsub : convexHull ℝ (range fun t => y' t • x' t) ⊆
      convexHull ℝ (range fun i => y i • x i) :=
    convexHull_mono (range_subset_iff.mpr fun t => ⟨s t, rfl⟩)
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hdist_le : infDist 0 (convexHull ℝ (range fun i => y i • x i)) ≤
      infDist 0 (convexHull ℝ (range fun t => y' t • x' t)) :=
    infDist_le_infDist_of_subset hsub (range_nonempty _).convexHull
  have hsep' : 0 < infDist 0 (convexHull ℝ (range fun t => y' t • x' t)) :=
    hsep.trans_le hdist_le
  obtain ⟨u, γ, hγ, hmargin, hb⟩ := (isLeast_novikoff_bound x' y' R hsep').left
  have hnov : ((perceptronUpdates (x ∘ s) (y ∘ s) T).card : ℝ) ≤ (R * ‖u‖ / γ) ^ 2 :=
    card_perceptronUpdates_le_of_forall_mem (fun t _ => hR (s t)) hγ
      (fun t ht => hmargin ⟨t, (mem_perceptronUpdates.mp ht).left⟩)
  have hRnn : 0 ≤ R := (norm_nonneg _).trans (hR (s 0))
  have hdiv : R / infDist 0 (convexHull ℝ (range fun t => y' t • x' t)) ≤
      R / infDist 0 (convexHull ℝ (range fun i => y i • x i)) :=
    div_le_div_of_nonneg_left hRnn hsep hdist_le
  exact hnov.trans (hb ▸ pow_le_pow_left₀ (div_nonneg hRnn hsep'.le) hdiv 2)

/-- **The perceptron on a `±1`-labelled sample.** If the labels satisfy `y i = ±1`, the instances
have norm at most `R`, and `γ⋆ = Metric.infDist 0 (convexHull ℝ (Set.range fun i => y i • x i))` is
positive, then on every sequence drawn from the sample the perceptron makes at most `(R / γ⋆) ^ 2`
updates among its first `T` rounds, and `R / γ⋆ ≤ R * ‖u‖ / γ` for every separator `u` of margin
`γ > 0` (`∀ i, γ ≤ y i * ⟪u, x i⟫`). -/
theorem card_perceptronUpdates_le_sq_div_infDist {ι : Type*}
    (x : ι → E) (y : ι → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1) (R : ℝ) (hR : ∀ i, ‖x i‖ ≤ R)
    (hsep : 0 < infDist 0 (convexHull ℝ (range fun i => y i • x i))) :
    (∀ (s : ℕ → ι) (T : ℕ), ((perceptronUpdates (x ∘ s) (y ∘ s) T).card : ℝ) ≤
        (R / infDist 0 (convexHull ℝ (range fun i => y i • x i))) ^ 2) ∧
      ∀ (u : E) (γ : ℝ), 0 < γ → (∀ i, γ ≤ y i * ⟪u, x i⟫) →
        R / infDist 0 (convexHull ℝ (range fun i => y i • x i)) ≤ R * ‖u‖ / γ := by
  have ⟨i₀⟩ : Nonempty ι := not_isEmpty_iff.mp fun (_ : IsEmpty ι) => by
    simp only [range_eq_empty, convexHull_empty, infDist_empty, lt_self_iff_false] at hsep
  have hR' : ∀ i, ‖y i • x i‖ ≤ R := fun i => by
    rcases hy i with h | h <;> simpa [h] using hR i
  have hRnn : 0 ≤ R := (norm_nonneg (x i₀)).trans (hR i₀)
  exact ⟨card_perceptronUpdates_le_sq_div_infDist_of_norm_smul_le x y hR' hsep,
    fun _ _ hγ hmargin => div_infDist_le_mul_norm_div x y hRnn hγ hmargin⟩

end TauCeti
