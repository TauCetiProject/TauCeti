/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CupDGAlgebra
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic

/-!
# Equivariant maps of twisted Koszul algebras

An algebra map intertwining the individual automorphisms intertwines
every finite product of them. Applying it coefficientwise respects the
cup product and the Koszul differential.
-/

public section

noncomputable section

open Finset Function

namespace TauCeti

variable {R A B ι : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {γ : ι → A ≃ₐ[R] A} {δ : ι → B ≃ₐ[R] B}
  (hγ : Pairwise (Commute on γ)) (hδ : Pairwise (Commute on δ))
  (f : A →ₐ[R] B) (hf : ∀ i a, f (γ i a) = δ i (f a)) [LinearOrder ι]

include hf in
theorem map_koszulAction (S : Finset ι) (a : A) :
    f (koszulAction γ hγ S a) = koszulAction δ hδ S (f a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h : Disjoint ({i} : Finset ι) S := disjoint_singleton_left.mpr hi
    rw [← singleton_union, koszulAction_union γ hγ h, koszulAction_union δ hδ h,
      koszulAction_singleton, koszulAction_singleton, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      hf, ih]

include hf in
lemma map_koszulDifference_differential (a : Finset ι → A) :
    f ∘ koszulCochainDifferential (koszulDifference γ) a =
      koszulCochainDifferential (koszulDifference δ) (f ∘ a) := by
  funext S
  simp only [comp_apply, koszulCochainDifferential_apply, map_sum, map_zsmul_unit,
    koszulDifference_apply, map_sub, hf]

variable [Fintype ι]

include hf in
theorem map_koszulCup (a b : Finset ι → A) :
    f ∘ koszulCup γ hγ a b = koszulCup δ hδ (f ∘ a) (f ∘ b) := by
  funext J
  simp only [comp_apply, koszulCup_apply, Finset.sum_apply, map_sum]
  refine sum_congr rfl fun S _ ↦ sum_congr rfl fun T _ ↦ ?_
  split
  · simp [Pi.single_apply, apply_ite f, map_zsmul_unit, map_koszulAction hγ hδ f hf]
  · exact map_zero f

namespace KoszulCupAlgebra

/-- Equivariant algebra maps induce morphisms of differential graded algebras. -/
def map (hf : ∀ i a, f (γ i a) = δ i (f a)) :
    DGAlgHom (isDGAlgebra γ hγ) (isDGAlgebra δ hδ) where
  toAlgHom :=
    { toFun := fun a ↦ (cochain δ hδ).symm (f ∘ cochain γ hγ a)
      map_zero' := by simp
      map_add' := by
        intro a b
        rw [← map_add, map_add (cochain γ hγ)]
        congr 1
        ext
        simp
      map_one' := by
        rw [cochain_one, LinearEquiv.symm_apply_eq, cochain_one]
        ext
        simp [Pi.single_apply, apply_ite f]
      map_mul' := by
        intro a b
        rw [cochain_mul, map_koszulCup hγ hδ f hf, LinearEquiv.symm_apply_eq, cochain_mul,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      commutes' := by
        intro r
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
          LinearEquiv.symm_apply_eq, map_smul, cochain_one, cochain_one]
        ext
        simp [Pi.single_apply, apply_ite f] }
  map_mem {p a} ha := by
    rw [mem_grading] at ha ⊢
    change cochain δ hδ ((cochain δ hδ).symm _) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact comp_mem_koszulCochainsInt f ha
  map_d' a := by
    apply (cochain δ hδ).injective
    change cochain δ hδ (differential δ hδ ((cochain δ hδ).symm _)) =
      cochain δ hδ ((cochain δ hδ).symm _)
    rw [cochain_differential, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      cochain_differential, map_koszulDifference_differential f hf]

@[simp]
lemma cochain_map (a : KoszulCupAlgebra γ hγ) :
    cochain δ hδ (map hγ hδ f hf a) = f ∘ cochain γ hγ a :=
  (cochain δ hδ).apply_symm_apply _

@[simp]
theorem map_id :
    map hγ hγ (AlgHom.id R A) (fun _ _ ↦ rfl) = DGAlgHom.id (isDGAlgebra γ hγ) := by
  apply DGAlgHom.ext
  intro a
  apply (cochain γ hγ).injective
  rw [cochain_map hγ hγ (AlgHom.id R A) (fun _ _ ↦ rfl) a, DGAlgHom.id_apply]
  rfl

theorem map_comp {C : Type*} [Ring C] [Algebra R C] {ε : ι → C ≃ₐ[R] C}
    (hε : Pairwise (Commute on ε)) (g : B →ₐ[R] C) (hg : ∀ i b, g (δ i b) = ε i (g b)) :
    map hγ hε (g.comp f) (fun i a ↦ by simp [hf, hg]) =
      (map hδ hε g hg).comp (map hγ hδ f hf) := by
  apply DGAlgHom.ext
  intro a
  apply (cochain ε hε).injective
  rw [DGAlgHom.comp_apply, cochain_map, cochain_map, cochain_map]
  rfl

end KoszulCupAlgebra

end TauCeti
