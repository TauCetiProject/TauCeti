/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CoinducedKoszul
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
import TauCeti.RepresentationTheory.Invariants

/-!
# Alternating evaluation in degree zero

For any commuting generating family the comparison identifies degree
zero on both sides with the fixed submodule.
-/

public section

namespace TauCeti

open _root_.groupCohomology

universe u

variable {ι : Type} [LinearOrder ι] {k G : Type u} [CommRing k] [Group G]
  (A : Rep k G) (g : ι → G) (hg : Pairwise fun i j ↦ Commute (g i) (g j))

theorem actionKoszul_invariant (h : Subgroup.closure (Set.range g) = ⊤)
    (y : (actionKoszul A g hg).X 0) (hy : (actionKoszul A g hg).d 0 1 y = 0) :
    y.val ∅ ∈ A.ρ.invariants := by
  rw [A.ρ.mem_invariants_iff_of_closure_eq_top h]
  rintro _ ⟨i, rfl⟩
  have e := actionKoszul_d_apply g hg A 0 y
  rw [hy] at e
  have he := congrFun e.symm {i}
  change koszulCochainDifferential _ y.val {i} = 0 at he
  rw [koszulCochainDifferential_apply, Finset.sum_singleton, Finset.erase_singleton,
    smul_eq_zero_iff_eq] at he
  exact sub_eq_zero.mp he

theorem quasiIsoAt_alternatingMap_zero (h : Subgroup.closure (Set.range g) = ⊤) :
    QuasiIsoAt (alternatingMap A g hg) 0 := by
  rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (p := 0) (m := 1) (by simp) (by simp)]
  constructor
  · intro y hy
    have he := actionKoszul_invariant A g hg h y hy
    refine ⟨fun _ ↦ y.val ∅, ?_, 0, ?_⟩
    · rw [inhomogeneousCochains.d_def]
      funext t
      simp [inhomogeneousCochains.d_hom_apply, he (t 0)]
      rfl
    · rw [map_zero, eq_comm, sub_eq_zero]
      apply Subtype.ext
      funext J
      rw [alternatingMap_apply, alternatingEval_zero]
      by_cases e : J = ∅
      · simp [e]
      · have hm : y.val ∈ koszulCochains k ι A.V 0 := by
          rw [← koszulCochainsInt_natCast]
          exact y.property
        simp [e, mem_koszulCochains.mp hm J (by simpa using e)]
  · intro x _ b hb
    rw [HomologicalComplex.shape _ _ _ (by simp)] at hb
    refine ⟨0, ?_⟩
    rw [map_zero]
    funext t
    have he := alternatingMap_apply A g hg 0 x ∅
    rw [← hb, alternatingEval_zero, ite_eq_left rfl] at he
    rw [Subsingleton.elim t Fin.elim0]
    exact he

end TauCeti
