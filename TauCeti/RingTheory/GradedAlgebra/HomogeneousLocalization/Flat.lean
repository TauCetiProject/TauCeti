/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-!
# Flatness of homogeneous localizations

If the graded pieces are flat over the coefficient ring in sufficiently high degree, then
the degree-zero localization at any homogeneous element of positive degree is flat. Every
finite relation in the localization can be cleared of denominators in a single high degree.
-/

public section

namespace HomogeneousLocalization.Away

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {f : A} {d : ℕ}

/-- The degree-zero localization at a positive-degree element is flat if the graded pieces
are flat in sufficiently high degree. -/
theorem flat_of_eventually_flat (hf : f ∈ 𝒜 d) (hd : 0 < d) (N : ℕ)
    (hflat : ∀ n, N ≤ n → Module.Flat R (𝒜 n)) : Module.Flat R (Away 𝒜 f) := by
  classical
  refine Module.Flat.of_forall_isTrivialRelation fun {l r x} hx ↦ ?_
  choose e a ha hxa using fun i ↦ Away.mk_surjective 𝒜 hf (x i)
  let n := max N (Finset.univ.sup e)
  have hen (i : Fin l) : e i ≤ n := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right ..)
  let y (i : Fin l) := promoteNumerator hf (e i) n (hen i) ⟨a i, ha i⟩
  have hy (i : Fin l) : mkLinearMap hf n (y i) = x i := by
    rw [show y i = _ from rfl, mkLinearMap_promoteNumerator, mkLinearMap_apply]
    exact hxa i
  have hsum : mkLinearMap hf n (∑ i, r i • y i) = 0 := by
    simpa only [map_sum, map_smul, hy] using hx
  rw [mkLinearMap_apply] at hsum
  obtain ⟨k, hk⟩ := (Away.mk_eq_zero_iff hf _).mp hsum
  let p := promoteNumerator hf n (n + k) (Nat.le_add_right n k)
  have hp : ∑ i, r i • p (y i) = 0 := by
    simp_rw [← map_smul]
    rw [← map_sum]
    apply Subtype.ext
    simpa only [p, coe_promoteNumerator, Nat.add_sub_cancel_left, Submodule.coe_zero,
      mul_comm _ (f ^ k)] using hk
  have : Module.Flat R (𝒜 ((n + k) • d)) := hflat _ (by
    rw [nsmul_eq_mul]
    exact (le_max_left N (Finset.univ.sup e)).trans <|
      (Nat.le_add_right n k).trans (Nat.le_mul_of_pos_right _ hd))
  obtain ⟨m, b, z, hz, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hp
  refine ⟨m, b, fun j ↦ mkLinearMap hf (n + k) (z j), fun i ↦ ?_, hb⟩
  have hzi := congrArg (mkLinearMap hf (n + k)) (hz i)
  simpa only [p, mkLinearMap_promoteNumerator, hy, map_sum, map_smul] using hzi

end HomogeneousLocalization.Away
