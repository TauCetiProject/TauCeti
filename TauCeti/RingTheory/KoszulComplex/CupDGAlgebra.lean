/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CupAlgebra
public import TauCeti.Algebra.Homology.DG.Algebra.Defs

/-!
# The differential graded algebra of commuting automorphisms

The twisted Koszul multiplication and the ordinary difference differential
give a differential graded algebra in the sense of `TauCeti.IsDGAlgebra`.
-/

public section

noncomputable section

open Finset Function

namespace TauCeti

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
  (γ : ι → A ≃ₐ[R] A) (hγ : Pairwise (Commute on γ)) [LinearOrder ι] [Fintype ι]

theorem koszulCup_leibniz_int {p : ℤ} {a : Finset ι → A}
    (ha : a ∈ koszulCochainsInt R ι A p) (b : Finset ι → A) :
    koszulCochainDifferential (koszulDifference γ) (koszulCup γ hγ a b) =
      koszulCup γ hγ (koszulCochainDifferential (koszulDifference γ) a) b +
        p.negOnePow • koszulCup γ hγ a (koszulCochainDifferential (koszulDifference γ) b) := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [koszulCochainsInt_eq_bot hp, Submodule.mem_bot] at ha
    simp [ha]
  lift p to ℕ using hp
  rw [koszulCochainsInt_natCast] at ha
  have he : (p : ℤ).negOnePow = (-1 : ℤˣ) ^ p := by
    apply Units.ext
    simp [Int.coe_negOnePow_natCast]
  rw [he, ← univ_sum_single b]
  simp only [map_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ ↦ koszulCup_leibniz γ hγ ha (q := S.card) ?_
  rw [← koszulCochainsInt_natCast]
  exact single_mem_koszulCochainsInt R S (b S)

namespace KoszulCupAlgebra

/-- The Koszul differential of the difference operators on the twisted algebra. -/
def differential : Module.End R (KoszulCupAlgebra γ hγ) :=
  (cochain γ hγ).symm.toLinearMap ∘ₗ koszulCochainDifferential (koszulDifference γ) ∘ₗ
    (cochain γ hγ).toLinearMap

lemma cochain_differential (a : KoszulCupAlgebra γ hγ) :
    cochain γ hγ (differential γ hγ a) =
      koszulCochainDifferential (koszulDifference γ) (cochain γ hγ a) :=
  by simp [differential]

/-- The twisted Koszul algebra is a differential graded algebra. -/
theorem isDGAlgebra : IsDGAlgebra (grading γ hγ) (differential γ hγ) where
  map_mem {p a} ha := by
    rw [mem_grading, cochain_differential]
    exact koszulCochainDifferential_mem_koszulCochainsInt _ ((mem_grading γ hγ).mp ha)
  sq_zero a := by
    apply (cochain γ hγ).injective
    rw [cochain_differential, cochain_differential, map_zero]
    exact koszulCochainDifferential_koszulCochainDifferential _ (koszulDifference_commute γ hγ) _
  leibniz {p a} ha b := by
    apply (cochain γ hγ).injective
    rw [cochain_differential, cochain_mul, map_add, cochain_mul, cochain_differential,
      Units.smul_def, map_zsmul, cochain_mul, cochain_differential]
    exact koszulCup_leibniz_int γ hγ ((mem_grading γ hγ).mp ha) _

end KoszulCupAlgebra

end TauCeti
