/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.AlternatingMap
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.TranslationPrimitive
public import TauCeti.RepresentationTheory.Induction.TrivialSubgroup
public import TauCeti.RingTheory.KoszulComplex.JointKernels

/-!
# Koszul acyclicity on coinduced representations

For commuting translations admitting integer coordinates the Koszul
complex of their differences on a coinduced representation has no
positive cohomology. This applies in particular to any basis of a
finite rank free abelian group.
-/

public section

namespace TauCeti

open _root_.Rep

universe u

variable {ι : Type} [LinearOrder ι] {k G : Type u} [CommRing k] [Group G]
  (X : Type u) [AddCommGroup X] [Module k X] (g : ι → G)
  (hg : Pairwise fun i j ↦ Commute (g i) (g j))
  (c : ι → G → ℤ) (hc : ∀ i j x, c i (x * g j) = c i x + if j = i then 1 else 0)

private theorem diff_apply (v : G) (f : coindBot k G X) (a : G) :
    (((coindBot k G X).ρ v - 1) f).val a = f.val (a * v) - f.val a := by
  rw [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, Representation.coe_coind_apply]
  rfl

include hg hc in
theorem coindBot_koszul_exact [Finite ι] (q : ℕ) :
    koszulCoboundaries (fun i ↦ (coindBot k G X).ρ (g i) - 1) (q + 1) =
    koszulCocycles (fun i ↦ (coindBot k G X).ρ (g i) - 1) (q + 1) := by
  refine koszulCoboundaries_eq_cocycles_of_surjective _ ?_
    (actionDifferences_pairwise _ g hg) _
  intro S i hi f hf
  let F := translationPrimitive (g i) (c i) f.val
  refine ⟨(coindBotEquivPi k G X).symm F, ?_, ?_⟩
  · apply Subtype.ext
    funext x
    rw [diff_apply, coindBotEquivPi_symm_apply_coe]
    exact translationPrimitive_sub _ _ _ (fun a ↦ by simp [hc]) x
  · intro j hj
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    apply Subtype.ext
    funext x
    rw [diff_apply, coindBotEquivPi_symm_apply_coe]
    apply sub_eq_zero.mpr
    refine translationPrimitive_invariant _ _ _ (hg hji) (fun a ↦ by simp [hc, hji]) ?_ x
    intro a
    apply sub_eq_zero.mp
    rw [← diff_apply X (k := k), hf j hj]
    rfl

theorem actionKoszul_d_apply (A : Rep k G) (q : ℕ) (x : (actionKoszul A g hg).X q) :
    ((actionKoszul A g hg).d q (q + 1) x).val =
      koszulCochainDifferential (fun i ↦ A.ρ (g i) - 1) x.val :=
  koszulCochainComplex_d_apply _ (actionDifferences_pairwise A g hg)
    (show (q : ℤ) + 1 = ↑(q + 1) by simp) x

include hc in
theorem actionKoszul_coindBot_exactAt [Finite ι] (q : ℕ) :
    (actionKoszul (coindBot k G X) g hg).ExactAt (q + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ q (q + 1) (q + 2) (by simp) (by simp),
    CategoryTheory.ShortComplex.moduleCat_exact_iff]
  intro x hx
  let D := fun i ↦ (coindBot k G X).ρ (g i) - 1
  have hx' : (actionKoszul (coindBot k G X) g hg).d (q + 1) (q + 2) x = 0 := hx
  have h : x.val ∈ koszulCoboundaries D (q + 1) := by
    rw [coindBot_koszul_exact X g hg c hc, mem_koszulCocycles]
    constructor
    · rw [← koszulCochainsInt_natCast]
      exact x.property
    · rw [← actionKoszul_d_apply g hg, hx']
      rfl
  obtain ⟨y, hy, e⟩ := (mem_koszulCoboundaries_succ D).mp h
  rw [← koszulCochainsInt_natCast] at hy
  exact ⟨⟨y, hy⟩, Subtype.ext ((actionKoszul_d_apply g hg _ q ⟨y, hy⟩).trans e)⟩

end TauCeti
