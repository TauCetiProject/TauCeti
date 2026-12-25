/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.Picard
public import TauCeti.RingTheory.PicardGroup.ClassGroup
import TauCeti.RingTheory.DedekindDomain.Steinitz.Basic

/-!
# The Steinitz class is the determinant

A finite projective module `M` over a Dedekind domain `A` has two invariants of rank one: its
Steinitz class in the ideal class group, the class of `J₁ ⋯ Jₙ` for any decomposition
`M ≃ J₁ × ⋯ × Jₙ` into nonzero ideals, and the class of its determinant line
`TauCeti.projectiveDeterminant A M` in the Picard group. They correspond to each other under
`ClassGroup.equivPic : Cl(A) ≃ Pic(A)`, with no inversion
(`ClassGroup.equivPic_steinitzClass_eq_mk_projectiveDeterminant`).

So Steinitz's classification can be read with determinants: finite projective modules are
isomorphic exactly when their ranks and their determinants agree. Here the zero module is included,
with rank zero and trivial determinant. Since ranks add and determinants multiply on products,
finite projective modules cancel from products.

## Main results

* `ClassGroup.equivPic_steinitzClass_eq_mk_projectiveDeterminant`: the Steinitz class corresponds
  to the class of the determinant line.
* `Module.nonempty_linearEquiv_iff_finrank_eq_and_mk_projectiveDeterminant_eq`: rank and determinant
  classify finite projective modules.
* `Module.nonempty_linearEquiv_of_prod_linearEquiv_prod`: cancellation of finite projective modules.
* `Module.free_iff_mk_projectiveDeterminant_eq_one`: a finite projective module is free exactly when
  its determinant is trivial.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Chapter I, §3,
  Propositions 3.4–3.5.
-/

public section

open Module CommRing TauCeti
open scoped nonZeroDivisors

universe u

variable {A : Type u} [CommRing A] [IsDedekindDomain A]

/-- **The Steinitz class is the determinant.** Over a Dedekind domain `A`, the Steinitz class of a
finite projective module `M` corresponds under `ClassGroup.equivPic` to the Picard class of the
determinant line of `M`. -/
theorem ClassGroup.equivPic_steinitzClass_eq_mk_projectiveDeterminant (M : Type*) [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Projective A M] :
    ClassGroup.equivPic A (steinitzClass A M) = Pic.mk A (projectiveDeterminant A M) := by
  rcases h : finrank A M with _ | r
  · have : Subsingleton M := finrank_zero_iff.mp h
    rw [steinitzClass_eq_one_of_free, map_one, Pic.mk_projectiveDeterminant_of_free]
  · obtain ⟨I, hI, ⟨e⟩⟩ := exists_linearEquiv_pi_prod_ideal M h
    lift I to (Ideal A)⁰ using mem_nonZeroDivisors_of_ne_zero hI
    simp [steinitzClass_congr e, Pic.mk_projectiveDeterminant_congr e, ClassGroup.equivPic_mk0,
      -ClassGroup.equivPic_apply]

namespace Module

variable {M N P : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M]
  [AddCommGroup N] [Module A N] [Module.Finite A N] [Module.Projective A N]
  [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]

/-- **Rank and determinant classify finite projective modules over a Dedekind domain.** Two of them
are isomorphic exactly when they have the same rank and their determinant lines are isomorphic. -/
theorem nonempty_linearEquiv_iff_finrank_eq_and_mk_projectiveDeterminant_eq :
    Nonempty (M ≃ₗ[A] N) ↔ finrank A M = finrank A N ∧
      Pic.mk A (projectiveDeterminant A M) = Pic.mk A (projectiveDeterminant A N) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.finrank_eq, Pic.mk_projectiveDeterminant_congr e⟩, fun ⟨hr, hd⟩ ↦ ?_⟩
  rcases h : finrank A M with _ | r
  · have : Subsingleton M := finrank_zero_iff.mp h
    have : Subsingleton N := finrank_zero_iff.mp (hr.symm.trans h)
    exact ⟨LinearEquiv.ofSubsingleton M N⟩
  · -- in rank `r + 1` the determinant line is `⋀ʳ⁺¹`
    have hM (p) : rankAtStalk (R := A) M p = r + 1 := by
      rw [rankAtStalk_eq_finrank_of_isDomain, h]
    have hN (p) : rankAtStalk (R := A) N p = r + 1 := by
      rw [rankAtStalk_eq_finrank_of_isDomain, ← hr, h]
    rw [nonempty_linearEquiv_iff_nonempty_linearEquiv_exteriorPower M N h (hr.symm.trans h),
      ← projectiveDeterminant_constantRank hM, ← projectiveDeterminant_constantRank hN]
    exact Pic.mk_eq_mk_iff.mp hd

omit [Module.Finite A N] [Module.Projective A N] in
/-- **Cancellation.** Let `M` and `P` be finite projective modules over a Dedekind domain. A module
`N` with `M × P ≃ N × P` is isomorphic to `M`. -/
theorem nonempty_linearEquiv_of_prod_linearEquiv_prod (e : (M × P) ≃ₗ[A] N × P) :
    Nonempty (M ≃ₗ[A] N) := by
  have : Module.Finite A (N × P) := .equiv e
  have : Module.Projective A (N × P) := .of_equiv e
  have : Module.Finite A N := .of_surjective (LinearMap.fst A N P) LinearMap.fst_surjective
  have : Module.Projective A N := .of_split (LinearMap.inl A N P) (LinearMap.fst A N P)
    (LinearMap.fst_comp_inl ..)
  refine nonempty_linearEquiv_iff_finrank_eq_and_mk_projectiveDeterminant_eq.mpr ⟨?_, ?_⟩
  · -- the ranks at the generic point add up, whatever the universes of the modules
    have h := congrFun (rankAtStalk_eq_of_equiv e) ⊥
    rw [rankAtStalk_prod, rankAtStalk_prod, Pi.add_apply, Pi.add_apply,
      Nat.add_right_cancel_iff] at h
    simpa only [rankAtStalk_eq_finrank_of_isDomain] using h
  · simpa using Pic.mk_projectiveDeterminant_congr e

/-- A finite projective module over a Dedekind domain is free exactly when its determinant is
trivial. -/
theorem free_iff_mk_projectiveDeterminant_eq_one :
    Module.Free A M ↔ Pic.mk A (projectiveDeterminant A M) = 1 := by
  refine ⟨fun _ ↦ Pic.mk_projectiveDeterminant_of_free, fun h ↦ ?_⟩
  obtain ⟨e⟩ := (nonempty_linearEquiv_iff_finrank_eq_and_mk_projectiveDeterminant_eq (A := A)
    (M := M) (N := Fin (finrank A M) → A)).mpr ⟨by simp, by simp [h]⟩
  exact .of_equiv e.symm

end Module
