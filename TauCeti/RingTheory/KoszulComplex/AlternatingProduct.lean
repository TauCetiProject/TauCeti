/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.AlternatingSplit
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.NoncommProd

/-!
# Products in alternating evaluation

On a commuting family, the product of the arguments of every contributing
tuple is independent of its ordering. Thus a twist by the product can
be taken outside alternating evaluation.
-/

public section

namespace TauCeti

open Finset

variable {ι G M : Type*} [LinearOrder ι] [Monoid G] [AddCommGroup M]
  (g : ι → G) (hg : Pairwise fun i j ↦ Commute (g i) (g j)) {m n : ℕ}

theorem partialProd_front (t : Fin (m + n) → G) (i : Fin (m + 1)) :
    Fin.partialProd (t ∘ Fin.castAdd n) i = Fin.partialProd t ⟨i, by omega⟩ := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [Fin.partialProd_succ, ih]
    exact (Fin.partialProd_succ t (Fin.castAdd n j)).symm

theorem alternatingEval_congr_prod (f h : (Fin m → G) → M) (S : Finset ι)
    (e : ∀ t, Fin.partialProd t (Fin.last m) = S.noncommProd g (hg.set_pairwise _) →
      f t = h t) : alternatingEval g m f S = alternatingEval g m h S := by
  induction m generalizing S with
  | zero =>
    by_cases hs : S = ∅
    · subst S
      simp only [alternatingEval_zero, ↓reduceIte]
      exact e _ (by simp)
    · simp [hs]
  | succ m ih =>
    rw [alternatingEval_succ, alternatingEval_succ]
    refine sum_congr rfl fun i hi ↦ congrArg _ (ih _ _ _ ?_)
    intro t ht
    apply e
    rw [← Fin.succ_last, Fin.partialProd_succ', Fin.cons_zero, Fin.tail_cons, ht]
    exact S.mul_noncommProd_erase hi g _ _

open TauCeti.ExteriorAlgebra

variable {N P : Type*} [AddCommGroup N] [AddCommGroup P]

/-- The Alexander–Whitney formula with a twist by the ordered product
evaluates to the signed Koszul product. Only additivity in each variable
is required of the pairing. -/
theorem alternatingEval_cup (B : M →+ N →+ P) (ρ : G → N →+ N)
    (x : (Fin m → G) → M) (y : (Fin n → G) → N) (J : Finset ι) :
    alternatingEval g (m + n) (fun t ↦ B (x (t ∘ Fin.castAdd n))
      (ρ (Fin.partialProd t ⟨m, by omega⟩) (y (t ∘ Fin.natAdd m)))) J =
    ∑ T ∈ J.powerset, (∏ j ∈ J \ T, basisEraseSign j T) •
      B (alternatingEval g m x (J \ T))
        (ρ ((J \ T).noncommProd g (hg.set_pairwise _)) (alternatingEval g n y T)) := by
  let F (a : Fin m → G) (b : Fin n → G) :=
    B (x a) (ρ (Fin.partialProd a (Fin.last m)) (y b))
  refine Eq.trans ?_ ((alternatingEval_split g F J).trans ?_)
  · simp only [F, partialProd_front]
    rfl
  refine sum_congr rfl fun T _ ↦ congrArg _ ?_
  let z := ρ ((J \ T).noncommProd g (hg.set_pairwise _)) (alternatingEval g n y T)
  refine Eq.trans (alternatingEval_congr_prod g hg _ (fun a ↦ B (x a) z) _ ?_)
    (alternatingEval_map g (B.flip z) x _)
  intro a ha
  unfold F
  rw [ha]
  exact alternatingEval_map g ((B (x a)).comp (ρ _)) y T

end TauCeti
