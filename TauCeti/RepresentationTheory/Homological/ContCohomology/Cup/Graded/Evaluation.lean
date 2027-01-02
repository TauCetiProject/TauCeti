/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Evaluation

/-!
# Evaluation of the Alexander–Whitney cup product

Evaluating the Alexander–Whitney cup product of the coinduced resolution at a tuple
`(x₀, …, xₘ₊ₙ)` pairs the first cochain at `(x₀, …, xₘ)` with the second at
`(xₘ, …, xₘ₊ₙ)`. This file proves this formula for the evaluation map `TopRep.resolutionEval`,
by induction on the recursive construction of `TauCeti.TopPairing.resolutionCup`.

## Main results

* `TauCeti.TopPairing.resolutionEval_pointwise`: evaluation of the pointwise pairing of a
  coefficient with an element of the coinduced resolution.
* `TauCeti.TopPairing.resolutionEval_resolutionCup`: evaluation of the Alexander–Whitney cup
  product at a tuple.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer (1982), Chapter V, §3.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §4.
-/

public section

namespace TauCeti.TopPairing

open CategoryTheory TopRep

universe u v w

variable {R : Type u} [CommRing R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{max v w} R G} (P : TopPairing X Y Z)

/-- Evaluating the pointwise pairing of a coefficient with an element of the coinduced resolution
pairs the coefficient with the evaluated element. -/
theorem resolutionEval_pointwise (n : ℕ) (a : X.V) (F : (resolutionX Y n).V) (x : Fin n → G) :
    resolutionEval Z n (P.pointwise n n rfl (a, F)) x = P.bil a (resolutionEval Y n F x) := by
  induction n with
  | zero =>
    rw [resolutionEval_zero_apply, resolutionEval_zero_apply, pointwise_zero_apply]
  | succ n ih =>
    rw [resolutionEval_succ_apply, resolutionEval_succ_apply]
    exact (congrArg (fun t ↦ resolutionEval Z n t (Fin.tail x))
      (P.pointwise_succ_apply rfl a F (x 0))).trans (ih (F (x 0)) (Fin.tail x))

/-- **Evaluation of the Alexander–Whitney cup product.** At a tuple `(x₀, …, xₖ)`, the cup
product of an `m`-cochain and an `n`-cochain pairs the first cochain at `(x₀, …, xₘ)` with the
second at `(xₘ, …, xₘ₊ₙ)`. -/
theorem resolutionEval_resolutionCup (m n k : ℕ) (hk : k = n + m)
    (a : (resolutionX X (m + 1)).V) (b : (resolutionX Y (n + 1)).V) (x : Fin (k + 1) → G) :
    resolutionEval Z (k + 1) (P.resolutionCup m n k hk (a, b)) x =
      P.bil (resolutionEval X (m + 1) a fun i ↦ x ⟨i, by have := i.isLt; omega⟩)
        (resolutionEval Y (n + 1) b fun j ↦ x ⟨m + j, by have := j.isLt; omega⟩) := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = n := by omega
    rw [resolutionEval_succ_apply, resolutionEval_succ_apply X 0 a, resolutionEval_zero_apply,
      resolutionEval_succ_apply Y k b]
    refine (congrArg (fun t ↦ resolutionEval Z k t (Fin.tail x))
      (P.resolutionCup_zero_apply hk a b (x 0))).trans ?_
    rw [P.resolutionEval_pointwise]
    apply congrArg₂ (fun u v ↦ P.bil u v)
    · simp
    · apply congrArg₂
        (fun (F : (resolutionX Y k).V) (y : Fin k → G) ↦ resolutionEval Y k F y)
      · simp
      · funext i
        simp [Fin.tail_def]
  | succ m ih =>
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [resolutionEval_succ_apply, resolutionEval_succ_apply X (m + 1) a]
    refine (congrArg (fun t ↦ resolutionEval Z (l + 1) t (Fin.tail x))
      (P.resolutionCup_succ_apply hk a b (x 0))).trans ?_
    refine (ih l (by omega) (a (x 0)) (Fin.tail x)).trans ?_
    apply congrArg₂ (fun u v ↦ P.bil u v)
    · refine congrArg (resolutionEval X (m + 1) _) ?_
      funext i
      simp only [Fin.tail_def]
      congr 1
    · apply congrArg (resolutionEval Y (n + 1) b)
      funext j
      apply congrArg x
      apply Fin.ext
      simp only [Fin.val_succ]
      omega

end TauCeti.TopPairing
