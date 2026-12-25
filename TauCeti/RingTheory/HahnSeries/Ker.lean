/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HahnSeries.Map
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The kernel of a change of coefficients of Hahn series

A ring homomorphism `f : R → S` induces the ring homomorphism `HahnSeries.mapRingHom f` from Hahn
series over `R` to Hahn series over `S`. Its kernel consists of the series with coefficients in
`ker f`, and it is surjective when `f` is.

The coefficients of an element of the `n`th power of this kernel lie in `(ker f) ^ n`, because each
coefficient of a product is a finite sum of products of coefficients. So the kernel is a nilpotent
ideal when `ker f` is. The kernel need not be the extension of the ideal `ker f`: a series with
coefficients in an ideal that is not finitely generated need not be a finite combination of
elements of this ideal.

## Main results

* `HahnSeries.mapRingHom_surjective`, `HahnSeries.mapAlgHom_surjective`: surjectivity of the
  change of coefficients.
* `HahnSeries.coeff_mem_ker_pow`: the coefficients of the elements of the powers of the kernel.
* `HahnSeries.isNilpotent_ker_mapRingHom`, `HahnSeries.isNilpotent_ker_mapAlgHom`: the kernel is
  nilpotent when `ker f` is.
-/

public section

namespace HahnSeries

variable {Γ R S : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

/-- A surjective homomorphism of coefficient rings is surjective on Hahn series. -/
theorem mapRingHom_surjective [NonAssocSemiring R] [NonAssocSemiring S] {f : R →+* S}
    (hf : Function.Surjective f) :
    Function.Surjective (mapRingHom f : R⟦Γ⟧ →+* S⟦Γ⟧) :=
  fun x ↦ by simpa only [mapRingHom_apply] using exists_map_eq_iff.mpr fun g ↦ hf (x.coeff g)

section Semiring

variable [Semiring R] [Semiring S] {f : R →+* S}

/-- A Hahn series is killed by a change of coefficients exactly when all its coefficients are. -/
theorem mem_ker_mapRingHom_iff {x : R⟦Γ⟧} :
    x ∈ RingHom.ker (mapRingHom f : R⟦Γ⟧ →+* S⟦Γ⟧) ↔ ∀ g, x.coeff g ∈ RingHom.ker f := by
  simp [RingHom.mem_ker, HahnSeries.ext_iff, funext_iff]

end Semiring

section CommSemiring

variable [CommSemiring R] [Semiring S] {f : R →+* S}

/-- The coefficients of an element of the `n`th power of the kernel of a change of coefficients `f`
lie in `(ker f) ^ n`. -/
theorem coeff_mem_ker_pow {n : ℕ} {x : R⟦Γ⟧}
    (hx : x ∈ RingHom.ker (mapRingHom f : R⟦Γ⟧ →+* S⟦Γ⟧) ^ n) (g : Γ) :
    x.coeff g ∈ RingHom.ker f ^ n := by
  induction n generalizing x g with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx ⊢
    induction hx using Submodule.mul_induction_on' generalizing g with
    | mem_mul_mem y hy z hz =>
      rw [coeff_mul]
      exact sum_mem fun p _ ↦ Ideal.mul_mem_mul (ih hy p.1) (mem_ker_mapRingHom_iff.1 hz p.2)
    | add y _ z _ hy hz =>
      rw [coeff_add]
      exact add_mem (hy g) (hz g)

/-- If the kernel of a homomorphism of coefficient rings is nilpotent, then so is the kernel of the
induced homomorphism of Hahn series. -/
theorem isNilpotent_ker_mapRingHom (hf : IsNilpotent (RingHom.ker f)) :
    IsNilpotent (RingHom.ker (mapRingHom f : R⟦Γ⟧ →+* S⟦Γ⟧)) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, (Submodule.eq_bot_iff _).2 fun x hx ↦ HahnSeries.ext (funext fun g ↦ ?_)⟩
  simpa [hn] using coeff_mem_ker_pow hx g

variable {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A S] {φ : R →ₐ[A] S}

attribute [local instance] HahnSeries.instAlgebra

variable (Γ) in
/-- A surjective homomorphism of coefficient algebras is surjective on Hahn series. -/
theorem mapAlgHom_surjective (hφ : Function.Surjective φ) :
    Function.Surjective (mapAlgHom φ : R⟦Γ⟧ →ₐ[A] S⟦Γ⟧) := by
  rw [← AlgHom.coe_toRingHom, coe_mapAlgHom]
  exact mapRingHom_surjective hφ

variable (Γ) in
/-- If the kernel of a homomorphism of coefficient algebras is nilpotent, then so is the kernel of
the induced homomorphism of Hahn series. -/
theorem isNilpotent_ker_mapAlgHom (hφ : IsNilpotent (RingHom.ker (φ : R →+* S))) :
    IsNilpotent (RingHom.ker ((mapAlgHom φ : R⟦Γ⟧ →ₐ[A] S⟦Γ⟧) : R⟦Γ⟧ →+* S⟦Γ⟧)) := by
  rw [coe_mapAlgHom]
  exact isNilpotent_ker_mapRingHom hφ

end CommSemiring

end HahnSeries
