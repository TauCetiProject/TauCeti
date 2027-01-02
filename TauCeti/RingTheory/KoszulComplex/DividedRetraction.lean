/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.DividedMap
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

/-!
# A retraction criterion for divided Koszul comparisons

Suppose the coefficient map splits and the target on the complementary
summand has a commuting combination of its operators equal to multiplication
by the parameter. Cartan contraction then gives a primitive for every
complementary cycle after décalage.
-/

public section

open CategoryTheory CochainComplex Finset

universe u v

namespace TauCeti

variable {R : Type u} [CommRing R] {ι : Type*} [LinearOrder ι]
  {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {D : ι → Module.End R M} {E : ι → Module.End R N}
  {f : R} (u : M →ₗ[R] N) (v : N →ₗ[R] M)

private lemma differential_retraction (hv : ∀ i x, v (E i x) = f • D i (v x))
    (ω : Finset ι → N) :
    v ∘ koszulCochainDifferential E ω = f • koszulCochainDifferential D (v ∘ ω) := by
  ext J
  simp only [koszulCochainDifferential_apply, Function.comp_apply, Pi.smul_apply, hv,
    map_sum, map_zsmul_unit, smul_sum, smul_comm f]

private lemma exists_primitive_complement [Fintype ι] (a : ι → Module.End R N)
    (ha : ∀ i j, Commute (E j) (a i))
    (hs : ∀ x, ∑ i, a i (E i x) = f • (x - u (v x))) {n : ℤ}
    (ω : koszulCochainsInt R ι N n) (hω : koszulCochainDifferential E ω.val = 0) :
    ∃ b : koszulCochainsInt R ι N (n - 1),
      koszulCochainDifferential E b.val = f • (ω.val - u ∘ v ∘ ω.val) := by
  refine ⟨⟨∑ i, a i ∘ koszulCochainContraction R i ω.val, Submodule.sum_mem _ fun i _ ↦
    comp_mem_koszulCochainsInt _ (koszulCochainContraction_mem_koszulCochainsInt i ω.property)⟩,
    ?_⟩
  rw [map_sum]
  funext J
  erw [Finset.sum_apply]
  refine (sum_congr rfl fun i _ ↦ ?_).trans (hs (ω.val J))
  rw [koszulCochainDifferential_comp_of_commute E (ha i),
    koszulCochainDifferential_koszulCochainContraction_of_eq_zero E i hω]
  rfl

/-- A divided comparison is a quasi-isomorphism when a scaled retraction exists
and a commuting combination contracts the complementary summand up to `f`. -/
theorem quasiIso_koszulPrincipalDecalageLift [Fintype ι]
    (hD : Pairwise fun i j ↦ Commute (D i) (D j))
    (hE : Pairwise fun i j ↦ Commute (E i) (E j))
    (hf : IsSMulRegular N f) (hm : IsSMulRegular M f)
    (hu : ∀ i x, E i (u x) = f • u (D i x))
    (hv : ∀ i x, v (E i x) = f • D i (v x)) (hvu : ∀ x, v (u x) = x)
    (a : ι → Module.End R N) (ha : ∀ i j, Commute (E j) (a i))
    (hs : ∀ x, ∑ i, a i (E i x) = f • (x - u (v x))) :
    QuasiIso (koszulPrincipalDecalageLift hD hE hf u hu) := by
  constructor
  intro n
  rw [moduleCat_quasiIsoAt_iff]
  have hreg := isSMulRegular_koszulCochainComplex_X E hE hf
  constructor
  · intro y hy
    have hy' : koszulCochainDifferential E y.val.val = 0 := by
      rw [← koszulCochainComplex_d_apply E hE rfl,
        (principalDecalage_d_eq_zero_iff hreg).mp hy]
      rfl
    refine ⟨⟨v ∘ y.val.val, comp_mem_koszulCochainsInt v y.val.property⟩, ?_, ?_⟩
    · apply Subtype.ext
      erw [koszulCochainComplex_d_apply _ _ rfl]
      apply IsSMulRegular.pi (fun _ ↦ hm)
      change f • koszulCochainDifferential D (v ∘ y.val.val) = f • (0 : Finset ι → M)
      rw [← differential_retraction v hv, hy', smul_zero]
      ext
      simp
    · obtain ⟨b, hb⟩ := exists_primitive_complement u v a ha hs y.val hy'
      obtain ⟨z, hz⟩ := (exists_principalDecalage_d_eq_iff hreg (sub_add_cancel n 1)
        (y.val - ((koszulPrincipalDecalageLift hD hE hf u hu).f n
          ⟨v ∘ y.val.val, comp_mem_koszulCochainsInt v y.val.property⟩).val)).mpr
          ⟨b, Subtype.ext ((koszulCochainComplex_d_apply E hE (sub_add_cancel n 1) b).trans
            (hb.trans (by
              funext J
              simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply]
              change _ = f • (y.val.val J - _)
              erw [koszulPrincipalDecalageLift_f_apply]
              rfl)))⟩
      exact ⟨z, Subtype.ext hz⟩
  · intro x _ b hb
    refine ⟨⟨v ∘ b.val.val, comp_mem_koszulCochainsInt v b.val.property⟩, ?_⟩
    have he := smul_principalDecalage_d hreg (n - 1) n b
    rw [hb] at he
    apply Subtype.ext
    erw [koszulCochainComplex_d_apply _ _ (sub_add_cancel n 1)]
    apply IsSMulRegular.pi (fun _ ↦ hm)
    change f • koszulCochainDifferential D (v ∘ b.val.val) = f • x.val
    rw [← differential_retraction v hv, ← koszulCochainComplex_d_apply E hE (sub_add_cancel n 1),
      ← he, koszulCochainComplex_X_smul_val]
    funext J
    simp only [Function.comp_apply, Pi.smul_apply, map_smul]
    erw [koszulPrincipalDecalageLift_f_apply, hvu]

end TauCeti
