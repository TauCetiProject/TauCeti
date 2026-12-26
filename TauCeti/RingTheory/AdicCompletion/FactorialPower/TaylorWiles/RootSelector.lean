/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.FactorialPower.RootSelector
public import TauCeti.RingTheory.AdicCompletion.FactorialPower.TaylorWiles
import Mathlib.Algebra.GroupWithZero.Idempotent
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import TauCeti.RingTheory.Idempotents.Jacobson

/-!
# Root selectors for Taylor–Wiles projectors

When each Taylor–Wiles polynomial isolates a specified residual eigenvalue, the
Taylor–Wiles projector is the product of the corresponding root selectors. On a
module killed by a power of the coefficient ideal, its image is the simultaneous
maximal generalized eigenspace. These identifications allow repeated unselected
roots and generalized eigenvectors in the selected summand.
-/

public section

open Module Polynomial

namespace Ideal

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] {I : Ideal R}
  [IsAdicComplete I S] [∀ k, Finite (S ⧸ (I ^ k • (⊤ : Submodule R S)))]
  {Q : Finset ι} {q : ι → R[X]} {V : ι → S} {a : ι → R}

/-- If each `V x` satisfies the polynomial `(X - C (a x)) * q x` modulo every maximal
ideal, and `q x` is a unit at `a x`, the Taylor–Wiles projector is the product of the
selectors for the specified roots. -/
theorem taylorWilesProjector_eq_prod_rootSelector
    (hsimple : ∀ x ∈ Q, IsUnit (algebraMap R S ((q x).eval (a x))))
    (hroot : ∀ (𝔪 : Ideal S) [𝔪.IsMaximal], ∀ x ∈ Q, aeval (V x) ((X - C (a x)) * q x) ∈ 𝔪) :
    I.taylorWilesProjector Q q V = ∏ x ∈ Q, I.rootSelector (V x) (a x) := by
  classical
  have hprod : IsIdempotentElem (∏ x ∈ Q, I.rootSelector (V x) (a x)) := by
    rw [isIdempotentElem_iff, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ ↦ (isIdempotentElem_rootSelector (V x) (a x)).eq
  refine (isIdempotentElem_taylorWilesProjector (I := I)).eq_of_commute_of_sub_mem_jacobson
    hprod (.all _ _) ?_
  rw [Ring.jacobson_eq_sInf_isMaximal, mem_sInf]
  intro 𝔪 (h𝔪 : 𝔪.IsMaximal)
  have hI := IsAdicComplete.map_le_of_isMaximal I 𝔪
  rw [← Quotient.eq, map_prod]
  have hiff := Quotient.mk_taylorWilesProjector_eq_one_iff_of_mem 𝔪 hI a (hroot 𝔪)
    fun x hx hm ↦ h𝔪.ne_top (eq_top_of_isUnit_mem _ hm (hsimple x hx))
  by_cases hall : ∀ x ∈ Q, V x - algebraMap R S (a x) ∈ 𝔪
  · rw [hiff.mpr hall]
    exact (Finset.prod_eq_one fun x hx ↦ by
      rw [Quotient.mk_rootSelector 𝔪 hI, ite_eq_left (hall x hx)]).symm
  · have hzero := (IsIdempotentElem.iff_eq_zero_or_one.mp
      ((isIdempotentElem_taylorWilesProjector (I := I)).map (Quotient.mk 𝔪))).resolve_right
        (fun h ↦ hall (hiff.mp h))
    obtain ⟨x, hx, hx'⟩ := not_forall₂.mp hall
    rw [hzero]
    exact (Finset.prod_eq_zero hx (by rw [Quotient.mk_rootSelector 𝔪 hI, ite_eq_right hx'])).symm

variable {M : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- On a module killed by a power of `I`, the Taylor–Wiles projector associated to isolated
roots fixes exactly their simultaneous generalized eigenspace. -/
theorem taylorWilesProjector_smul_eq_self_iff_forall_mem_maxGenEigenspace
    {k : ℕ} (hM : IsTorsionBySet R M (I ^ k : Ideal R))
    (hsimple : ∀ x ∈ Q, IsUnit (algebraMap R S ((q x).eval (a x))))
    (hroot : ∀ (𝔪 : Ideal S) [𝔪.IsMaximal], ∀ x ∈ Q, aeval (V x) ((X - C (a x)) * q x) ∈ 𝔪)
    {m : M} :
    I.taylorWilesProjector Q q V • m = m ↔
      ∀ x ∈ Q, m ∈ (Algebra.lsmul R R M (V x)).maxGenEigenspace (a x) := by
  classical
  rw [taylorWilesProjector_eq_prod_rootSelector hsimple hroot]
  simp_rw [← rootSelector_smul_eq_self_iff hM]
  let e (x : ι) := I.rootSelector (V x) (a x)
  constructor
  · intro hm x hx
    have he : e x * (∏ y ∈ Q, e y) = ∏ y ∈ Q, e y := by
      rw [← Finset.mul_prod_erase Q e hx, ← mul_assoc, (isIdempotentElem_rootSelector _ _).eq]
    calc
      e x • m = e x • ((∏ y ∈ Q, e y) • m) := by rw [hm]
      _ = m := by rw [← mul_smul, he, hm]
  · intro hm
    suffices ∀ P ⊆ Q, (∏ x ∈ P, e x) • m = m from this Q le_rfl
    intro P
    induction P using Finset.induction_on with
    | empty => simp
    | insert x P hx ih =>
      intro hP
      rw [Finset.prod_insert hx, mul_smul, ih (fun y hy ↦ hP (Finset.mem_insert_of_mem hy)),
        hm x (hP (Finset.mem_insert_self x P))]

end Ideal
