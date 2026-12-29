/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Data.Sym.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Quadratic matching distance on unordered tuples

Almgren's distance on Q-points (De Lellis–Spadaro 2011, Definition 0.2) minimizes
the ℓ² distance between ordered representatives. We work over a pseudometric space
and prove separation for metric spaces. The distance is named explicitly to avoid
installing a competing topology on symmetric powers.
-/

@[expose] public section

open WithLp
open scoped ENNReal

namespace Sym

variable {α : Type*} {n : ℕ} [PseudoMetricSpace α]

/-- The least ℓ² distance between orderings of two unordered tuples. -/
noncomputable def qDist (s t : Sym α n) : ℝ :=
  sInf {r | ∃ f g : Fin n → α, ofFn f = s ∧ ofFn g = t ∧
    dist (toLp 2 f) (toLp 2 g) = r}

/-- Forgetting the order cannot increase the ℓ² distance. -/
theorem qDist_ofFn_le (f g : Fin n → α) :
    qDist (ofFn f) (ofFn g) ≤ dist (toLp 2 f) (toLp 2 g) := by
  refine csInf_le ⟨0, ?_⟩ ⟨f, g, rfl, rfl, rfl⟩
  rintro _ ⟨_, _, _, _, rfl⟩
  exact dist_nonneg

/-- With the first ordering prescribed, the second tuple admits an optimal ordering. -/
theorem exists_qDist_eq_dist (f : Fin n → α) (t : Sym α n) :
    ∃ g : Fin n → α, ofFn g = t ∧ qDist (ofFn f) t = dist (toLp 2 f) (toLp 2 g) := by
  obtain ⟨g, hg, hmin⟩ := Set.exists_min_image _ (fun g ↦ dist (toLp 2 f) (toLp 2 g))
    (finite_setOf_ofFn_eq t) (ofFn_surjective t)
  refine ⟨g, hg, le_antisymm (hg ▸ qDist_ofFn_le f g) ?_⟩
  refine le_csInf ⟨_, f, g, rfl, hg, rfl⟩ ?_
  rintro _ ⟨u, v, hu, hv, rfl⟩
  obtain ⟨σ, rfl⟩ := ofFn_eq_ofFn_iff.mp hu
  refine (hmin (v ∘ σ) ((ofFn_comp_perm σ v).trans hv)).trans_eq ?_
  rw [PiLp.dist_eq_sum (by norm_num), PiLp.dist_eq_sum (by norm_num)]
  exact congrArg (fun x : ℝ ↦ x ^ (1 / (2 : ℝ≥0∞).toReal))
    (Equiv.sum_comp σ (fun i ↦ dist (u i) (v i) ^ (2 : ℝ≥0∞).toReal))

/-- Matching distance is symmetric. -/
theorem qDist_comm (s t : Sym α n) : qDist s t = qDist t s := by
  unfold qDist
  congr 1
  ext r
  constructor <;> rintro ⟨f, g, hf, hg, h⟩ <;>
    exact ⟨g, f, hg, hf, (dist_comm _ _).trans h⟩

/-- Optimal matchings through a common ordering give the triangle inequality. -/
theorem qDist_triangle (s t u : Sym α n) : qDist s u ≤ qDist s t + qDist t u := by
  obtain ⟨g, rfl⟩ := ofFn_surjective t
  obtain ⟨f, rfl, hf⟩ := exists_qDist_eq_dist g s
  obtain ⟨h, rfl, hh⟩ := exists_qDist_eq_dist g u
  rw [qDist_comm (ofFn f) (ofFn g), hf, hh, dist_comm (toLp 2 g) (toLp 2 f)]
  exact (qDist_ofFn_le f h).trans (dist_triangle _ _ _)

/-- Matching distance is nonnegative. -/
theorem qDist_nonneg (s t : Sym α n) : 0 ≤ qDist s t := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨_, _, h⟩ := exists_qDist_eq_dist f t
  exact h.symm ▸ dist_nonneg

/-- Every tuple has zero distance to itself. -/
@[simp]
theorem qDist_self (s : Sym α n) : qDist s s = 0 := by
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  exact le_antisymm ((qDist_ofFn_le f f).trans_eq (dist_self _)) (qDist_nonneg _ _)

/-- In a metric space the matching distance separates unordered tuples. -/
@[simp]
theorem qDist_eq_zero_iff {β : Type*} [MetricSpace β] {s t : Sym β n} :
    qDist s t = 0 ↔ s = t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ qDist_self _⟩
  obtain ⟨f, rfl⟩ := ofFn_surjective s
  obtain ⟨g, rfl, hg⟩ := exists_qDist_eq_dist f t
  exact congrArg ofFn (congrArg ofLp (dist_eq_zero.mp (hg.symm.trans h)))

/-- The squared matching distance is the minimum sum of squared displacements
over permutations of the second tuple, including in the presence of repeated points. -/
theorem isLeast_qDist_sq {E : Type*} [SeminormedAddCommGroup E] (f g : Fin n → E) :
    IsLeast (Set.range fun σ : Equiv.Perm (Fin n) ↦ ∑ i, ‖f i - g (σ i)‖ ^ 2)
      (qDist (ofFn f) (ofFn g) ^ 2) := by
  have cost (σ : Equiv.Perm (Fin n)) :
      dist (toLp 2 f) (toLp 2 (g ∘ σ)) ^ 2 = ∑ i, ‖f i - g (σ i)‖ ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2]
    simp only [Function.comp_apply, dist_eq_norm]
  constructor
  · obtain ⟨h, hh, he⟩ := exists_qDist_eq_dist f (ofFn g)
    obtain ⟨σ, rfl⟩ := ofFn_eq_ofFn_iff.mp hh.symm
    exact ⟨σ, by rw [he, cost]⟩
  · rintro _ ⟨σ, rfl⟩
    refine le_trans ?_ (cost σ).le
    exact pow_le_pow_left₀ (qDist_nonneg _ _)
      (by simpa only [ofFn_comp_perm] using qDist_ofFn_le f (g ∘ σ)) 2

end Sym
