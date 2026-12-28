/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.AlternatingDifferential
public import TauCeti.RingTheory.KoszulComplex.CochainComplex

/-!
# From inhomogeneous cochains to Koszul cochains

A commuting family gives a comparison map in every degree, with no
invertibility assumption on factorials or finiteness assumption on the family.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory groupCohomology

universe u v

variable {ι : Type v} [LinearOrder ι] {k G : Type (max u v)} [CommRing k] [Group G]
  (A : Rep k G) (g : ι → G) (hg : Pairwise fun i j ↦ Commute (g i) (g j))

omit [LinearOrder ι] in
include hg in
theorem actionDifferences_pairwise :
    Pairwise fun i j ↦ Commute (A.ρ (g i) - 1) (A.ρ (g j) - 1) :=
  fun _ _ h ↦ (((hg h).map A.ρ).sub_left (.one_left _)).sub_right (.one_right _)

/-- The Koszul complex of the action differences in nonnegative degrees. -/
abbrev actionKoszul :=
  (koszulCochainComplex _ (actionDifferences_pairwise A g hg)).restriction
    ComplexShape.embeddingUpNat

/-- The alternating comparison from ordinary group cochains. -/
def alternatingMap : inhomogeneousCochains A ⟶ actionKoszul A g hg where
  f n := ModuleCat.ofHom (LinearMap.codRestrict (koszulCochainsInt k ι A.V (n : ℤ))
    ((koszulCochains k ι A.V n).subtype.comp (alternatingEvalLinear g k n)) (by
      intro f
      rw [koszulCochainsInt_natCast]
      exact (alternatingEvalLinear g k n f).property))
  comm' := by
    rintro i j (rfl : i + 1 = j)
    ext f : 2
    apply Subtype.ext
    rw [inhomogeneousCochains.d_def]
    erw [koszulCochainComplex_d_apply _ (actionDifferences_pairwise A g hg)
      (show (i : ℤ) + 1 = ↑(i + 1) by simp)]
    change koszulCochainDifferential _ (alternatingEvalLinear g k i f).val =
      (alternatingEvalLinear g k (i + 1) ((inhomogeneousCochains.d A i).hom f)).val
    rw [alternatingEvalLinear_apply, alternatingEvalLinear_apply, alternatingEval_d A g hg]

theorem alternatingMap_apply (n : ℕ) (f : (Fin n → G) → A.V) (J : Finset ι) :
    ((alternatingMap A g hg).f n f).val J = alternatingEval g n f J := by
  exact congrFun (alternatingEvalLinear_apply g k f) J

end TauCeti
