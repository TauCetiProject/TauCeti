/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.AlternatingEvaluation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.HeadDefect

/-!
# Alternating evaluation intertwines the bar and Koszul differentials

For a family of commuting group elements, the terms in the bar
differential involving multiplication of adjacent entries cancel under
alternating evaluation. The remaining terms give the Koszul differential
for the action differences.
-/

public section

namespace TauCeti

open Finset TauCeti.ExteriorAlgebra inhomogeneousCochains

universe u

variable {ι : Type*} [LinearOrder ι]

theorem sum_eraseSign_pair_eq_zero {M : Type*} [AddCommGroup M] (J : Finset ι)
    (F : ι → ι → M) (h : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → F i j = F j i) :
    (∑ i ∈ J, basisEraseSign i J • ∑ j ∈ J.erase i,
      basisEraseSign j (J.erase i) • F i j) = 0 := by
  simp only [smul_sum, smul_smul]
  rw [sum_sigma']
  refine sum_involution (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨i, j⟩ hp ↦ ?_)
    (fun ⟨i, j⟩ hp _ e ↦ ?_) (fun ⟨i, j⟩ hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_sigma, mem_erase] at hp
    dsimp only
    rw [h i hp.1 j hp.2.2 hp.2.1.symm,
      basisEraseSign_mul_basisEraseSign_erase hp.1 hp.2.2 hp.2.1.symm, Units.neg_smul,
      neg_add_cancel]
  · simp only [mem_sigma, mem_erase] at hp
    exact hp.2.1 (congrArg Sigma.fst e)
  · simp only [mem_sigma, mem_erase] at hp ⊢
    exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩

variable {k G : Type u} [CommRing k] [Monoid G] (A : Rep k G) (g : ι → G)
  (hg : Pairwise fun i j ↦ Commute (g i) (g j)) {n : ℕ}

include hg in
theorem alternatingEval_headDefect (f : (Fin n → G) → A.V) (J : Finset ι) :
    (∑ i ∈ J, basisEraseSign i J •
      alternatingEval g n (headDefect A f (g i)) (J.erase i)) = 0 := by
  induction n generalizing J with
  | zero =>
    apply sum_eq_zero
    intro i _
    simp [show headDefect A f (g i) = 0 from funext (headDefect_zero A f (g i))]
  | succ n ih =>
    let F (i j : ι) (t : Fin n → G) :=
      headDefect A f (g i) (Fin.cons (g j) t) +
        headDefect A (fun v ↦ f (Fin.cons (g i) v)) (g j) t
    have symm : ∀ i j, i ≠ j → F i j = F j i := by
      intro i j hij
      funext t
      dsimp only [F]
      rw [headDefect_cons, headDefect_cons, (hg hij).eq, add_comm]
    refine Eq.trans ?_ (sum_eraseSign_pair_eq_zero J
      (fun i j ↦ alternatingEval g n (F i j) ((J.erase i).erase j)) ?_)
    · refine sum_congr rfl fun i _ ↦ ?_
      simp only [F, alternatingEval_add, smul_add, sum_add_distrib, ih, add_zero,
        alternatingEval_succ]
    · intro i _ j _ hij
      rw [symm i j hij, erase_right_comm]

include hg in
theorem alternatingEval_d (f : (Fin n → G) → A.V) :
    alternatingEval g (n + 1) ((d A n).hom f) =
      koszulCochainDifferential (fun i ↦ A.ρ (g i) - 1) (alternatingEval g n f) := by
  funext J
  rw [alternatingEval_succ, koszulCochainDifferential_apply,
    ← zero_add (∑ i ∈ J, basisEraseSign i J • (A.ρ (g i) - 1)
      (alternatingEval g n f (J.erase i))), ← alternatingEval_headDefect A g hg f J,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have e : (fun t : Fin n → G ↦ ((d A n).hom f) (Fin.cons (g i) t)) =
      (fun t ↦ headDefect A f (g i) t + (A.ρ (g i) - 1) (f t)) :=
    by simp [headDefect]
  rw [e, alternatingEval_add, alternatingEval_map g (A.ρ (g i) - 1) f, smul_add]

end TauCeti
