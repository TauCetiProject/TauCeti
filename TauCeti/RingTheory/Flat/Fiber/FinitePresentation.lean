/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.RingTheory.Flat.QuotientRegular
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.RingTheory.Extension.Presentation.Models
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.Flat.Fiber.Regular
import TauCeti.RingTheory.Flat.CoefficientDescent
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Localization.Module.TensorProduct
import TauCeti.RingTheory.TensorProduct.Quotient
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

private theorem exists_notMem_forall_pow_mul_mem_map_of_universal_kernel
    {R₀ R₁ S₀ : Type*} {A : Type u} [CommRing R₀] [CommRing R₁]
    [CommRing A] [CommRing S₀] [Algebra R₀ R₁] [Algebra R₀ A]
    [Algebra R₁ A] [IsScalarTower R₀ R₁ A] [Algebra R₀ S₀]
    (prime : Ideal (A ⊗[R₀] S₀)) (f : S₀)
    (g : R₁ ⊗[R₀] S₀)
    (hg : Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A)
      (AlgHom.id R₀ S₀) g ∉ prime)
    (hP : ∀ (N : Type u) [AddCommGroup N] [Module R₁ N]
      (x : (R₁ ⊗[R₀] S₀) ⊗[R₁] N),
      (1 ⊗ₜ f : R₁ ⊗[R₀] S₀) • x = 0 → ∃ n : ℕ, g ^ n • x = 0) :
    ∃ g ∉ prime, ∀ (I : Ideal A) (x : A ⊗[R₀] S₀),
      (1 ⊗ₜ f) * x ∈ I.map (algebraMap A _) →
      ∃ n : ℕ, g ^ n * x ∈ I.map (algebraMap A _) := by
  let B := A ⊗[R₀] S₀
  let ι : R₁ ⊗[R₀] S₀ →ₐ[R₀] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀)
  let f₁ : R₁ ⊗[R₀] S₀ := 1 ⊗ₜ f
  have hιf : ι f₁ = 1 ⊗ₜ f := by
    dsimp only [ι, f₁, B]
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  refine ⟨ι g, hg, fun I x hx ↦ ?_⟩
  let e := Algebra.TensorProduct.baseChangeTensorEquiv
    (R₀ := R₀) (A := A) (S₀ := S₀) (R₁ := R₁)
    (A ⧸ I)
  set y := e.symm (x ⊗ₜ[A] (1 : A ⧸ I))
  have hy : f₁ • y = 0 := by
    apply e.injective
    rw [Algebra.TensorProduct.baseChangeTensorEquiv_smul, LinearEquiv.apply_symm_apply,
      LinearEquiv.map_zero, hιf, smul_tmul', smul_eq_mul,
      Algebra.TensorProduct.tmul_one_eq_zero_iff_mem_map]
    exact hx
  obtain ⟨n, hn⟩ := hP (A ⧸ I) y hy
  refine ⟨n, (Algebra.TensorProduct.tmul_one_eq_zero_iff_mem_map I _).mp ?_⟩
  have := congr(e $hn)
  rw [Algebra.TensorProduct.baseChangeTensorEquiv_smul, LinearEquiv.apply_symm_apply,
    LinearEquiv.map_zero, map_pow, smul_tmul', smul_eq_mul] at this
  exact this

private theorem exists_notMem_forall_pow_mul_mem_map_of_tensor {R₀ A S₀ : Type u}
    [CommRing R₀] [CommRing A] [CommRing S₀] [Algebra R₀ A] [Algebra R₀ S₀]
    [IsNoetherianRing R₀] [Algebra.FiniteType R₀ S₀] [Module.Flat A (A ⊗[R₀] S₀)]
    (prime : Ideal (A ⊗[R₀] S₀)) [prime.IsPrime] (f t : S₀)
    (ht : (1 ⊗ₜ t : A ⊗[R₀] S₀) ∉ prime) {K : Type*} [CommRing K] [Algebra A K]
    (hK : RingHom.ker (algebraMap A K) = prime.comap (algebraMap A (A ⊗[R₀] S₀)))
    (hfib : ∀ x : (A ⊗[R₀] S₀) ⊗[A] K,
      (1 ⊗ₜ f : A ⊗[R₀] S₀) • x = 0 → (1 ⊗ₜ t : A ⊗[R₀] S₀) • x = 0) :
    ∃ g ∉ prime, ∀ (I : Ideal A) (x : A ⊗[R₀] S₀),
      (1 ⊗ₜ f) * x ∈ I.map (algebraMap A _) → ∃ n : ℕ, g ^ n * x ∈ I.map (algebraMap A _) := by
  classical
  obtain ⟨R₁, -, hR₁, hflat⟩ := prime.exists_fg_flat_localization_tensor (S₀ := S₀)
  set B := A ⊗[R₀] S₀
  set S₁ := R₁ ⊗[R₀] S₀
  let ι : S₁ →ₐ[R₀] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀)
  have hval : R₁.val = IsScalarTower.toAlgHom R₀ R₁ A := by
    ext x
    simp [IsScalarTower.toAlgHom_apply]
  have hι : Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀) = ι :=
    congrArg (Algebra.TensorProduct.map · (AlgHom.id R₀ S₀)) hval
  rw [hι] at hflat
  set q₁ := prime.comap ι.toRingHom
  set f₁ : S₁ := 1 ⊗ₜ f
  set t₁ : S₁ := 1 ⊗ₜ t
  have hιf : ι f₁ = 1 ⊗ₜ f := by
    dsimp only [ι, f₁, S₁, B]
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  have hιt : ι t₁ = 1 ⊗ₜ t := by
    dsimp only [ι, t₁, S₁, B]
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  have ht₁ : t₁ ∉ q₁ := by
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hιt]
    exact ht
  let : Algebra R₀ K := ((algebraMap A K).comp (algebraMap R₀ A)).toAlgebra
  have : IsScalarTower R₀ A K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R₀ R₁ K := ⟨fun r a z ↦ by
    -- The intermediate-subalgebra action is the restriction of the ambient algebra action.
    change (r • (a : A)) • z = r • ((a : A) • z)
    exact smul_assoc r (a : A) z⟩
  have H₁ := Algebra.TensorProduct.smul_eq_zero_imp_of_baseChange
    (A := A) K f₁ t₁ (by
      -- The tensor base-change map is the local abbreviation `ι`.
      change ∀ x : B ⊗[A] K,
        ι f₁ • x = 0 → ι t₁ • x = 0
      simpa only [hιf, hιt] using hfib)
  set p₁ := q₁.comap (algebraMap R₁ S₁)
  have hker : ∀ r : R₁, algebraMap R₁ K r = 0 ↔ r ∈ p₁ := by
    intro r
    rw [← RingHom.mem_ker, R₁.ker_algebraMap_eq_comap_comap_tensorProductMap_val prime hK, hι]
  have hfib₁ := q₁.mem_map_of_mul_mem_map_of_tensor hflat hker f₁ t₁ ht₁ H₁
  obtain ⟨g, hg, hP⟩ := Ideal.exists_notMem_forall_pow_smul_eq_zero q₁ f₁ hfib₁
  exact exists_notMem_forall_pow_mul_mem_map_of_universal_kernel prime f g hg hP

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
    Algebra.FinitePresentation.exists_isNoetherianRing_and_eq_one_tmul (A := A) v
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
  obtain ⟨g, hg, hP⟩ := exists_notMem_forall_pow_mul_mem_map_of_tensor q' f₀ t₀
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
  by_contra hne
  have hann : (Submodule.span B {x}).annihilator ≠ ⊤ := by
    intro htop
    apply hne
    have : (1 : B) ∈ (Submodule.span B {x}).annihilator := htop ▸ Submodule.mem_top
    simpa using (Submodule.mem_annihilator_span_singleton _ _).mp this
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hann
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
  apply hg
  exact hq.isPrime.mem_of_pow_mem n
    (hle ((Submodule.mem_annihilator_span_singleton _ _).mpr (by
      simpa only [Ideal.map_bot, Submodule.mem_bot, smul_eq_mul] using hn)))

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
  exact (isSMulRegular_one_tmul_iff_lTensor_mulLeft_injective (R ⧸ I) b).mp hregular

end Module.Flat
