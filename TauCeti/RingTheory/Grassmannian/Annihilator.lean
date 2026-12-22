/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.ProjectiveBaseChange
public import TauCeti.RingTheory.Grassmannian.Dual
public import TauCeti.RingTheory.Grassmannian.Incidence

/-!
# Incidence under annihilator duality

For a finite projective module of constant rank, taking annihilators reverses containment
of Grassmannian points of complementary quotient ranks. The incidence ideal of two points
agrees with that of their annihilators in reverse order. In particular this is an identity
of ideals even over nonreduced coefficient algebras. This permits Grassmannian duality to
restrict to the closed incidence subschemes defining flag schemes.
-/

public section

universe u v w

open TensorProduct
open scoped Module.Grassmannian

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M] {A : Type w} [CommRing A] [Algebra R A]
  {k l k' l' : ℕ}

/-- Annihilators reverse containment of two subbundles, also when their ranks differ. -/
@[simp]
theorem baseChangeDualEquiv_le_iff (h : ∀ p, rankAtStalk (R := R) M p = k + l)
    (h' : ∀ p, rankAtStalk (R := R) M p = k' + l')
    (N : G(k, A ⊗[R] M; A)) (P : G(k', A ⊗[R] M; A)) :
    (baseChangeDualEquiv A h' P).toSubmodule ≤ (baseChangeDualEquiv A h N).toSubmodule ↔
      N.toSubmodule ≤ P.toSubmodule := by
  constructor
  · intro hle x hx
    rw [← (baseChangeDualEquiv A h').symm_apply_apply P, mem_baseChangeDualEquiv_symm_iff]
    intro ξ hξ
    exact (mem_baseChangeDualEquiv_iff h N ξ).1 (hle hξ) x hx
  · intro hle ξ hξ
    rw [mem_baseChangeDualEquiv_iff]
    intro x hx
    exact (mem_baseChangeDualEquiv_iff h' P ξ).1 hξ x (hle hx)

/-- Annihilator duality identifies the actual incidence ideals of the two opposite containment
conditions. To test inclusion in an arbitrary ideal, one may reduce both points modulo it. -/
@[simp]
theorem incidenceLocus_baseChangeDualEquiv (h : ∀ p, rankAtStalk (R := R) M p = k + l)
    (h' : ∀ p, rankAtStalk (R := R) M p = k' + l')
    (N : G(k, A ⊗[R] M; A)) (P : G(k', A ⊗[R] M; A)) :
    (baseChangeDualEquiv A h' P).incidenceLocus (baseChangeDualEquiv A h N) =
      N.incidenceLocus P := by
  refine eq_of_forall_ge_iff fun J ↦ ?_
  let f : A →ₐ[R] A ⧸ J := Ideal.Quotient.mkₐ R J
  have hker : RingHom.ker (f : A →+* A ⧸ J) = J := Ideal.Quotient.mkₐ_ker R J
  have hmap (I : Ideal A) : I ≤ J ↔ I.map (f : A →+* A ⧸ J) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, hker]
  have hleft := hmap ((baseChangeDualEquiv A h' P).incidenceLocus (baseChangeDualEquiv A h N))
  have hright := hmap (N.incidenceLocus P)
  apply hleft.trans (Iff.trans ?_ hright.symm)
  rw [← incidenceLocus_map f (baseChangeDualEquiv A h' P) (baseChangeDualEquiv A h N),
    ← incidenceLocus_map f N P, ← baseChangeDualEquiv_map h' f P,
    ← baseChangeDualEquiv_map h f N, incidenceLocus_eq_bot_iff, incidenceLocus_eq_bot_iff]
  exact baseChangeDualEquiv_le_iff h h' _ _

variable {S : Type*} [CommRing S] [Algebra R S] {V : Type*} [AddCommGroup V]
  [Module S V] [Module R V] [IsScalarTower R S V] [Module.Finite S V] [Module.Projective S V]
  [Algebra S A] [IsScalarTower R S A] {f : M →ₗ[R] V} (hf : IsBaseChange S f)

/-- The bijection of Grassmannian points along a change of base ring commutes with the
annihilator bijection, using the dual of the module base change. -/
theorem _root_.IsBaseChange.grassmannianEquiv_baseChangeDualEquiv
    (h : ∀ p, rankAtStalk (R := R) M p = k + l)
    (N : G(k, A ⊗[S] V; A)) :
    hf.dual_of_finite_projective.grassmannianEquiv A
        (baseChangeDualEquiv A (fun p ↦ (Module.rankAtStalk_isBaseChange hf p).trans (h _)) N) =
      baseChangeDualEquiv A h (hf.grassmannianEquiv A N) := by
  refine eq_of_le ?_
  rw [IsBaseChange.toSubmodule_grassmannianEquiv]
  rintro _ ⟨ξ, hξ, rfl⟩
  rw [mem_baseChangeDualEquiv_iff]
  intro x hx
  rw [IsBaseChange.toSubmodule_grassmannianEquiv] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (hf.baseChangeEvaluation_cancelBaseChange ξ y).trans
    ((mem_baseChangeDualEquiv_iff _ _ _).mp hξ y hy)

end Module.Grassmannian
