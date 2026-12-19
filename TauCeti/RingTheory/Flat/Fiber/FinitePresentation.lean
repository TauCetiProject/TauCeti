/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.RingTheory.Flat.QuotientRegular
import TauCeti.RingTheory.Extension.Presentation.Models
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.BaseChange
import TauCeti.RingTheory.Flat.CoefficientDescent
/-!
# Fibrewise regular equations in flat finitely presented algebras

An element of a flat finitely presented algebra is a nonzerodivisor, with flat quotient,
when it is a nonzerodivisor on every residue-field fibre. Neither ring is assumed Noetherian.

These results supply the fibre criterion for relative effective Cartier divisors over an arbitrary
base, which uses both regularity of a local equation and flatness of its quotient.

## Main results

* `Module.Flat.isSMulRegular_of_forall_isSMulRegular_fiber`: regularity of the equation.
* `Module.Flat.quotient_span_singleton_of_forall_isSMulRegular_fiber`: flatness of its quotient.
* `Ideal.exists_notMem_forall_pow_mul_mem_map`: for a flat finitely presented algebra,
  a fibre-kernel condition gives regularity modulo every extended ideal on one principal
  open neighbourhood of the given prime.

## References

* The Stacks Project, Tags 00MD and 00ME.
-/

public section

open TensorProduct LinearMap
open scoped Pointwise

namespace Algebra

universe u

/-- Let `B` be a flat finitely presented `A`-algebra. Suppose the base map to `K` has kernel
equal to the contraction of `prime` and `t ∉ prime` annihilates the multiplication kernel of
`f` on `B ⊗[A] K`. One principal open neighbourhood of `prime` makes multiplication by `f`
injective simultaneously in every quotient of `B` by an ideal extended from `A`. -/
theorem _root_.Ideal.exists_notMem_forall_pow_mul_mem_map {A : Type u} {B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] [Algebra.FinitePresentation A B]
    (prime : Ideal B) [prime.IsPrime] (f t : B) (ht : t ∉ prime) {K : Type*}
    [CommRing K] [Algebra A K] (hK : RingHom.ker (algebraMap A K) = prime.comap (algebraMap A B))
    (hfib : ∀ x : B ⊗[A] K, f • x = 0 → t • x = 0) :
    ∃ g ∉ prime, ∀ (I : Ideal A) (x : B),
      f * x ∈ I.map (algebraMap A B) → ∃ n : ℕ, g ^ n * x ∈ I.map (algebraMap A B) := by
  let v : Bool → B
    | true => f
    | false => t
  obtain ⟨R₀, _, _, _, S₀, _, _, _, e, v₀, hv₀⟩ :=
    Algebra.FinitePresentation.exists_isNoetherianRing_and_map_one_tmul_eq (A := A) v
  let f₀ := v₀ true
  let t₀ := v₀ false
  have hf₀ : e (1 ⊗ₜ f₀) = f := hv₀ true
  have ht₀ : e (1 ⊗ₜ t₀) = t := hv₀ false
  have : Module.Flat A (A ⊗[R₀] S₀) := Module.Flat.of_linearEquiv
    e.toLinearEquiv
  have he : (e : A ⊗[R₀] S₀ →+* B).comp (algebraMap A _)
    = algebraMap A B :=
    RingHom.ext fun a ↦ e.commutes a
  set q' := prime.comap (e : A ⊗[R₀] S₀ →+* B)
  let eK : (A ⊗[R₀] S₀) ⊗[A] K ≃ₐ[A]
    B ⊗[A] K := Algebra.TensorProduct.congr e
    AlgEquiv.refl
  have hE (b : A ⊗[R₀] S₀) (x : (A ⊗[R₀] S₀) ⊗[A] K) :
      eK (b • x) = e b • eK x :=
    AlgHom.tensorProduct_map_smul e.toAlgHom
      (AlgEquiv.refl : K ≃ₐ[A] K).toAlgHom.toLinearMap b x
  obtain ⟨g, hg, hP⟩ := q'.exists_notMem_forall_pow_mul_mem_map_of_tensor f₀ t₀
    (by
      rw [Ideal.mem_comap, ← AlgEquiv.toAlgHom_toRingHom, AlgHom.coe_toRingHom,
        AlgEquiv.toAlgHom_apply, ht₀]
      exact ht)
    (by rw [hK, Ideal.comap_comap, he])
    (fun x hx ↦ by
      apply eK.injective
      rw [hE, map_zero, ht₀]
      apply hfib
      rw [← hf₀, ← hE, hx, map_zero])
  have hmap (I : Ideal A) (y : A ⊗[R₀] S₀) : e
    y ∈ I.map (algebraMap A B) ↔
      y ∈ I.map (algebraMap A (A ⊗[R₀] S₀)) := by
    -- Forgetting the algebra structure via the ring equivalence gives the same ring hom.
    have he' : (e.toRingEquiv : A ⊗[R₀] S₀ →+* B).comp (algebraMap
      A _) = algebraMap A B := he
    rw [← he', ← Ideal.map_map, Ideal.map_comap_of_equiv, Ideal.mem_comap]
    simp
  refine ⟨e g, hg, fun I x hx ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨n, hn⟩ := hP I x (by
    rw [← hmap, map_mul, hf₀]
    exact hx)
  exact ⟨n, by rw [← map_pow, ← map_mul, hmap]; exact hn⟩

end Algebra
namespace Module.Flat

/-- An element of a flat finitely presented algebra is regular if it is regular on all fibres. -/
theorem isSMulRegular_of_forall_isSMulRegular_fiber {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Flat R B] [Algebra.FinitePresentation R B] {b : B}
    (h : ∀ (p : Ideal R) [p.IsPrime],
      IsSMulRegular (p.Fiber B) ((1 : p.ResidueField) ⊗ₜ[R] b)) : IsSMulRegular B b := by
  refine IsSMulRegular.of_right_eq_zero_of_smul fun x hx ↦ ?_
  refine eq_zero_of_localization x fun q hq ↦ ?_
  have := hq.isPrime
  let p := q.comap (algebraMap R B)
  let e := Algebra.TensorProduct.comm R B p.ResidueField
  have hfib : IsSMulRegular (B ⊗[R] p.ResidueField) (b ⊗ₜ[R] (1 : p.ResidueField)) :=
    (TauCeti.isSMulRegular_map_iff e _).mp (by simpa [e] using h p)
  obtain ⟨g, hg, hP⟩ := Ideal.exists_notMem_forall_pow_mul_mem_map q b 1
    ((Ideal.ne_top_iff_one q).mp hq.ne_top) p.ker_algebraMap_residueField
    (fun y hy ↦ by
      rw [one_smul]
      rw [← Algebra.TensorProduct.tmul_one_mul_eq_smul, ← smul_eq_mul] at hy
      exact hfib.right_eq_zero_of_smul hy)
  obtain ⟨n, hn⟩ := hP ⊥ x (by
    simpa only [Ideal.map_bot, Submodule.mem_bot, smul_eq_mul] using hx)
  exact (IsLocalization.map_eq_zero_iff q.primeCompl _ x).mpr
    ⟨(⟨g, hg⟩ : q.primeCompl) ^ n, by
      simpa only [SubmonoidClass.coe_pow, Ideal.map_bot, Submodule.mem_bot,
        smul_eq_mul] using hn⟩

/-- A principal quotient of a flat finitely presented algebra is flat when its equation is
regular on every residue-field fibre. -/
theorem quotient_span_singleton_of_forall_isSMulRegular_fiber {R B : Type*}
    [CommRing R] [CommRing B] [Algebra R B] [Flat R B] [Algebra.FinitePresentation R B] {b : B}
    (h : ∀ (p : Ideal R) [p.IsPrime],
      IsSMulRegular (p.Fiber B) ((1 : p.ResidueField) ⊗ₜ[R] b)) :
    Flat R (B ⧸ Ideal.span {b}) := by
  apply quotient_span_singleton_of_lTensor_mulLeft_injective b
  intro I _
  have hregular : IsSMulRegular ((R ⧸ I) ⊗[R] B) ((1 : R ⧸ I) ⊗ₜ[R] b) :=
    isSMulRegular_of_forall_isSMulRegular_fiber fun p _ ↦
      p.isSMulRegular_fiber_baseChange_iff.mpr (h _)
  exact (Algebra.TensorProduct.isSMulRegular_one_tmul_iff_lTensor_mulLeft_injective
    (R ⧸ I) b).mp hregular

end Module.Flat
