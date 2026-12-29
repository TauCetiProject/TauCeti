/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Selecting the levels of a broken limit

A sequence that breaks, such as a sequence of connecting orbits of a flow or of Floer cylinders, is
normalized by shifts `σ_0 ≤ σ_1 ≤ ⋯ ≤ σ_m`, one for each regular value between its end values,
and the translates at each shift converge to a limit `g_i`. Two consecutive limits are related in
one of two ways: either the difference of their shifts converges, and `g_(i+1)` is a translate of
`g_i`, or it tends to infinity, and the two limits are joined at a rest point along a neck. The
levels of the broken limit are obtained by keeping one limit out of each run of translates
(`TauCeti.exists_levels_of_translate_or_neck`).

This step is pure bookkeeping: it uses no dynamics. The limits are elements of any type `α`, and
the rest points elements of any type `β`, with relations `S g x` (`g` starts at `x`), `T g x`
(`g` ends at `x`) and a predicate `P` on rest points. The only property of translates that is
used is that a limit starting at `x` has translates starting at `x`. So the lemma applies to
orbits of a flow on a compact space, to Floer trajectories in a symplectic vector space, where the
ends are uniform limits of loops, and to Floer cylinders in a manifold, whose loops converge after
an embedding.

## Main results

* `TauCeti.exists_levels_of_translate_or_neck`: keeping one limit out of each run of translates
  gives a chain of levels from the start to the end, with diverging differences of shifts between
  consecutive levels.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Keeping one limit out of each run of translates.** Let `g_0, …, g_m` be limits normalized by
shifts `σ_i`, such that `g_0` starts at `x₀` and `g_m` ends at `x₁`, and any two consecutive ones
are either translates of each other, with converging difference of shifts, so that `g_(i+1)`
starts wherever `g_i` does, or meet at a point `x` with `P x`, with diverging difference of
shifts. Then some of the `g_i`, the levels `g_(r_0), …, g_(r_ℓ)`, form a chain from `x₀` to `x₁`
through points `y_j` with `P (y j)`, with diverging differences of shifts between consecutive
levels; the first level is a bounded shift away from `g_0`. -/
theorem exists_levels_of_translate_or_neck {α β : Type*} {P : β → Prop} {S T : α → β → Prop} :
    ∀ (m : ℕ) (σ : Fin (m + 1) → ℕ → ℝ) (g : Fin (m + 1) → α) (x₀ x₁ : β),
      P x₀ → P x₁ → S (g 0) x₀ → T (g (Fin.last m)) x₁ →
      (∀ i : Fin m, (∃ δ, Tendsto (fun n ↦ σ i.succ n - σ i.castSucc n) atTop (𝓝 δ) ∧
          ∀ x, S (g i.castSucc) x → S (g i.succ) x) ∨
        (Tendsto (fun n ↦ σ i.succ n - σ i.castSucc n) atTop atTop ∧ ∃ x, P x ∧
          T (g i.castSucc) x ∧ S (g i.succ) x)) →
      ∃ ℓ : ℕ, ∃ r : Fin (ℓ + 1) → Fin (m + 1), ∃ y : Fin (ℓ + 2) → β,
        y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧ (∀ i, P (y i)) ∧
        (∀ j, S (g (r j)) (y j.castSucc) ∧ T (g (r j)) (y j.succ)) ∧
        (∀ j : Fin ℓ, Tendsto (fun n ↦ σ (r j.succ) n - σ (r j.castSucc) n) atTop atTop) ∧
        ∃ Δ, Tendsto (fun n ↦ σ (r 0) n - σ 0 n) atTop (𝓝 Δ)
  | 0, σ, g, x₀, x₁, hx₀, hx₁, h0, hm, _ =>
    ⟨0, id, ![x₀, x₁], rfl, rfl, fun i ↦ by fin_cases i <;> assumption,
      fun j ↦ by fin_cases j; exact ⟨h0, hm⟩, fun j ↦ j.elim0, 0, by simp⟩
  | m + 1, σ, g, x₀, x₁, hx₀, hx₁, h0, hm, hgap => by
    have hm' : T (g (Fin.last m).succ) x₁ := by rwa [Fin.succ_last]
    have hgap' (i : Fin m) := hgap i.succ
    simp only [← Fin.succ_castSucc] at hgap'
    rcases hgap 0 with ⟨δ, hδ, hS⟩ | ⟨hσ, y₁, hy₁, htop₀, hbot₁⟩
    · -- The first two limits are translates: drop the first one.
      have h1 : S (g (0 : Fin (m + 1)).succ) x₀ := hS x₀ h0
      obtain ⟨ℓ, r, y, hy0, hyl, hyP, hlev, hdiv, Δ, hΔ⟩ :=
        exists_levels_of_translate_or_neck m (fun i ↦ σ i.succ) (fun i ↦ g i.succ) x₀ x₁ hx₀ hx₁
          h1 hm' hgap'
      refine ⟨ℓ, fun j ↦ (r j).succ, y, hy0, hyl, hyP, hlev, hdiv, Δ + δ, ?_⟩
      refine (hΔ.add hδ).congr fun n ↦ ?_
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      ring
    · -- The first two limits meet at the orbit `y₁`: the first one is a level.
      obtain ⟨ℓ, r, y, hy0, hyl, hyP, hlev, hdiv, Δ, hΔ⟩ :=
        exists_levels_of_translate_or_neck m (fun i ↦ σ i.succ) (fun i ↦ g i.succ) y₁ x₁ hy₁ hx₁
          hbot₁ hm' hgap'
      refine ⟨ℓ + 1, Fin.cons 0 fun j ↦ (r j).succ, Fin.cons x₀ y, rfl, ?_,
        Fin.cases hx₀ hyP, Fin.cases ?_ fun j ↦ ?_, Fin.cases ?_ fun j ↦ ?_, 0, by simp⟩
      · rw [← Fin.succ_last, Fin.cons_succ, hyl]
      · simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_one, hy0]
        exact ⟨h0, by simpa using htop₀⟩
      · simpa only [Fin.cons_succ, ← Fin.succ_castSucc] using hlev j
      · -- The shift of the second level is a bounded distance from that of the neck's far side.
        refine (hσ.atTop_add hΔ).congr fun n ↦ ?_
        simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_one]
        ring
      · simpa only [Fin.cons_succ, ← Fin.succ_castSucc] using hdiv j

end TauCeti
