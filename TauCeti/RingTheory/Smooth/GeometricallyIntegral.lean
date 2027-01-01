/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.Algebra.MvPolynomial.Map
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.RingTheory.Etale.StandardEtale.BaseChange
import TauCeti.RingTheory.Etale.StandardEtale.Irreducible
import TauCeti.RingTheory.FiniteType.GenericPointLifting
import TauCeti.RingTheory.FiniteType.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.BertiniNoether
import TauCeti.RingTheory.Smooth.Generic
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness
import TauCeti.RingTheory.TensorProduct.Injective

/-!
# Geometrically integral fibres of a smooth algebra

Let `B` be an algebra of finite type over a domain `A`, with smooth generic fibre. If the geometric
generic fibre `L ⊗[A] B`, for an algebraically closed field `L` containing `A`, is a domain, then
`k ⊗[A] B` is a domain for every field `k` over `A` in which a suitable nonzero element of `A` is
nonzero. So geometric integrality of the fibres spreads out from the generic point of `Spec A`.

After inverting an element of `A` the algebra `B` is smooth. Near its generic point `B` is a
standard étale algebra `(A[X₁, …, Xₙ][Y]/P)[1/g]` over a polynomial ring. Over `L` this algebra is a
domain, so `P` has an irreducible factor that is divisible by `P` up to a power of `g`. The
factorization is defined over a finitely generated extension of `A`, and the factor stays
irreducible over almost all fields by the Bertini–Noether theorem. Finally `B` embeds in its
localization on almost all fibres by generic flatness.

## Main results

* `TauCeti.exists_ne_zero_forall_isDomain_tensorProduct`: geometric integrality spreads out.

## References

* A. Grothendieck, J. Dieudonné, *EGA IV₃*, Théorème 9.7.7.
* The Stacks Project, Tag 0559.
-/

public section

open TensorProduct Polynomial

namespace TauCeti

universe w

/-- Let `E` be a standard étale algebra over a polynomial ring over a domain `A`. If `E` is a domain
over an algebraically closed field `L` containing `A`, then it has no zero divisors over every
algebraically closed field in which a suitable nonzero element of `A` is nonzero. -/
private theorem exists_ne_zero_forall_noZeroDivisors_of_presentation {A σ E : Type*}
    [CommRing A] [IsDomain A] [CommRing E] [Algebra A E] [Algebra (MvPolynomial σ A) E]
    [IsScalarTower A (MvPolynomial σ A) E] (P : StandardEtalePresentation (MvPolynomial σ A) E)
    (L : Type*) [Field L] [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L] [IsDomain (L ⊗[A] E)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [IsAlgClosed k] [Algebra A k],
      algebraMap A k a ≠ 0 → NoZeroDivisors (k ⊗[A] E) := by
  classical
  obtain ⟨_, _, Q, -, hf, hg, -⟩ := P.exists_presentation_tensorProduct L
  obtain ⟨p, hp, ⟨s, hs⟩, m, ⟨r, hr⟩⟩ := Q.exists_irreducible_dvd
  rw [hf] at hs
  rw [hf, hg] at hr
  -- The factorization is defined over a finitely generated subalgebra `A'` of `L`.
  obtain ⟨A', hA', h⟩ := exists_fg_forall_exists_map_map_eq (A := A) {p, s, r}
  obtain ⟨p, rfl⟩ := h p (by simp)
  obtain ⟨s, rfl⟩ := h s (by simp)
  obtain ⟨r, rfl⟩ := h r (by simp)
  have : FaithfulSMul A A' := .tower_bot A A' L
  have : Algebra.FiniteType A A' := A'.fg_iff_finiteType.mp hA'
  have hinj : Function.Injective
      (mapRingHom (MvPolynomial.map (σ := σ) (algebraMap A' L))) :=
    map_injective _ (MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective A' L))
  have hs' : P.f.map (MvPolynomial.map (algebraMap A A')) = p * s := hinj <| by
    rw [map_mul, coe_mapRingHom]
    rwa [IsScalarTower.algebraMap_eq A A' L, ← MvPolynomial.map_comp_map,
      ← Polynomial.map_map] at hs
  have hr' : p * P.g.map (MvPolynomial.map (algebraMap A A')) ^ m =
      P.f.map (MvPolynomial.map (algebraMap A A')) * r := hinj <| by
    rw [map_mul, map_mul, map_pow, coe_mapRingHom]
    rwa [IsScalarTower.algebraMap_eq A A' L, ← MvPolynomial.map_comp_map,
      ← Polynomial.map_map, ← Polynomial.map_map] at hr
  obtain ⟨c, hc, hirr⟩ := exists_ne_zero_forall_irreducible_map_map.{w} L hp
  obtain ⟨a, ha, hpt⟩ := exists_ne_zero_forall_exists_algHom_apply_ne_zero.{w} (A := A) hc
  refine ⟨a, ha, fun k _ _ _ hk ↦ ?_⟩
  -- A point of `A` where `a` does not vanish extends to `A'` and keeps `p` irreducible.
  obtain ⟨q, hq⟩ := hpt hk
  let : Algebra A' k := q.toRingHom.toAlgebra
  have : IsScalarTower A A' k := .of_algebraMap_eq fun x ↦ (q.commutes x).symm
  obtain ⟨_, _, Qk, -, hfk, hgk, -⟩ := P.exists_presentation_tensorProduct k
  refine Qk.noZeroDivisors_of_prime (m := m) (hirr k hq).prime ?_ ?_
  · rw [hfk, IsScalarTower.algebraMap_eq A A' k, ← MvPolynomial.map_comp_map,
      ← Polynomial.map_map, hs', Polynomial.map_mul]
    exact dvd_mul_right _ _
  · rw [hfk, hgk, IsScalarTower.algebraMap_eq A A' k, ← MvPolynomial.map_comp_map,
      ← Polynomial.map_map, ← Polynomial.map_map, ← Polynomial.map_pow, ← Polynomial.map_mul,
      hr', Polynomial.map_mul]
    exact dvd_mul_right _ _

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem exists_ne_zero_forall_isDomain_tensorProduct_of_isAlgClosed {A B : Type*}
    (L : Type*) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] [Algebra.Smooth A B] [Field L]
    [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L] [IsDomain (L ⊗[A] B)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [IsAlgClosed k] [Algebra A k],
      algebraMap A k a ≠ 0 → IsDomain (k ⊗[A] B) := by
  have : Module.Flat A B := Algebra.Smooth.flat A B
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[A] L ⊗[A] B) :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective A L)
  have : IsDomain B := hinj.isDomain
  have : FaithfulSMul A (L ⊗[A] B) := .trans A L _
  have : FaithfulSMul A B := .tower_bot A B (L ⊗[A] B)
  have : Algebra.IsSmoothAt A (⊥ : Ideal B) :=
    Algebra.smoothLocus_eq_univ.ge (Set.mem_univ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B))
  obtain ⟨f, hf, n, _, _, ⟨⟨P⟩⟩⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := (⊥ : Ideal B))
  replace hf : f ≠ 0 := mt Ideal.mem_bot.mpr hf
  -- Inverting `f` commutes with extension of scalars.
  have : IsDomain (Localization.Away ((1 : L) ⊗ₜ[A] f)) :=
    Localization.Away.isDomain (by simpa using hinj.ne hf)
  have : IsDomain (L ⊗[A] Localization.Away f) := (IsLocalization.Away.tensorProductEquivTMulRight
    A L f (Localization.Away f)).toMulEquiv.isDomain _
  obtain ⟨a₁, ha₁, h₁⟩ := exists_ne_zero_forall_noZeroDivisors_of_presentation.{w} P L
  obtain ⟨a₂, ha₂, h₂⟩ := (LinearMap.mulLeft B f).exists_ne_zero_forall_lTensor_injective (A := A)
    (mul_right_injective₀ hf)
  obtain ⟨a₃, ha₃, h₃⟩ :=
    exists_ne_zero_forall_exists_algHom_apply_ne_zero.{w} (A := A) (one_ne_zero (α := B))
  refine ⟨a₁ * a₂ * a₃, mul_ne_zero (mul_ne_zero ha₁ ha₂) ha₃, fun k _ _ _ hk ↦ ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hk
  obtain ⟨⟨hk₁, hk₂⟩, hk₃⟩ := hk
  -- The fibre embeds in its localization at `1 ⊗ f`, which has no zero divisors.
  have hreg : (1 : k) ⊗ₜ[A] f ∈ nonZeroDivisors (k ⊗[A] B) := by
    have hl : (LinearMap.mulLeft B f).restrictScalars A = LinearMap.mulLeft A f := by ext; simp
    rw [← nonZeroDivisorsLeft_eq_nonZeroDivisors]
    exact ((Algebra.TensorProduct.isSMulRegular_one_tmul_iff_lTensor_mulLeft_injective k f).mpr
      (hl ▸ h₂ k hk₂.isUnit)).isLeftRegular.mem_nonZeroDivisorsLeft
  have := h₁ k hk₁
  have := (IsLocalization.Away.tensorProductEquivTMulRight A k f
    (Localization.Away f)).symm.toMulEquiv.noZeroDivisors _
  have : NoZeroDivisors (k ⊗[A] B) := (IsLocalization.injective (Localization.Away
    ((1 : k) ⊗ₜ[A] f)) (Submonoid.powers_le.mpr hreg)).noZeroDivisors _ (map_zero _) (map_mul _)
  obtain ⟨q, -⟩ := h₃ hk₃
  have : Nontrivial (k ⊗[A] B) :=
    (Algebra.TensorProduct.lift (.id k k) q fun _ _ ↦ .all _ _).toRingHom.domain_nontrivial
  exact NoZeroDivisors.to_isDomain _

/-- The case of a smooth algebra `B` over `A`. -/
private theorem exists_ne_zero_forall_isDomain_tensorProduct_of_smooth {A B : Type*} (L : Type*)
    [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] [Algebra.Smooth A B] [Field L]
    [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L] [IsDomain (L ⊗[A] B)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k],
      algebraMap A k a ≠ 0 → IsDomain (k ⊗[A] B) := by
  obtain ⟨a, ha, h⟩ := exists_ne_zero_forall_isDomain_tensorProduct_of_isAlgClosed.{w}
    (A := A) (B := B) L
  refine ⟨a, ha, fun k _ _ hk ↦ ?_⟩
  have : Module.Flat A B := Algebra.Smooth.flat A B
  -- The fibre over `k` embeds in the fibre over an algebraic closure of `k`.
  let K := AlgebraicClosure k
  have := h K (by
    rw [IsScalarTower.algebraMap_apply A k K]
    exact (_root_.map_ne_zero _).mpr hk)
  exact Function.Injective.isDomain
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A k K) (AlgHom.id A B))
    (Algebra.TensorProduct.map_id_injective _ (algebraMap k K).injective)

/-- **Geometric integrality spreads out from the generic fibre.** Let `B` be an algebra of finite
type over a domain `A` with fraction field `K`, with smooth generic fibre `K ⊗[A] B`. Suppose that
`L ⊗[A] B` is a domain for an algebraically closed field `L` containing `A`. There is a nonzero
element `a` of `A` such that `k ⊗[A] B` is a domain for every field `k` over `A` in which `a` is
nonzero. -/
theorem exists_ne_zero_forall_isDomain_tensorProduct {A B : Type*} (K L : Type*) [CommRing A]
    [IsDomain A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B] [Field K] [Algebra A K]
    [IsFractionRing A K] [Algebra.FormallySmooth K (K ⊗[A] B)] [Field L] [IsAlgClosed L]
    [Algebra A L] [FaithfulSMul A L] [IsDomain (L ⊗[A] B)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k],
      algebraMap A k a ≠ 0 → IsDomain (k ⊗[A] B) := by
  obtain ⟨r, hr, hsm⟩ := exists_ne_zero_forall_smooth_tensorProduct A B K
  -- After inverting `r` the algebra is smooth, and the fibres can be treated over `A₁ = A[1/r]`.
  let A₁ := Localization.Away r
  have : IsDomain A₁ := Localization.Away.isDomain hr
  have hu : IsUnit (algebraMap A A₁ r) := IsLocalization.Away.algebraMap_isUnit r
  have : Algebra.Smooth A₁ (A₁ ⊗[A] B) := hsm A₁ hu
  have hL : IsUnit (algebraMap A L r) :=
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A L)).mpr hr).isUnit
  let : Algebra A₁ L := (IsLocalization.Away.lift r hL).toAlgebra
  have : IsScalarTower A A₁ L :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq r hL x).symm
  have : FaithfulSMul A₁ L := (faithfulSMul_iff_algebraMap_injective A₁ L).mpr <|
    IsLocalization.injective_of_map_algebraMap_zero (M := .powers r) A₁ _ fun x hx ↦ by
      rw [← IsScalarTower.algebraMap_apply] at hx
      rw [(map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A L)).mp hx, map_zero]
  have : IsDomain (L ⊗[A₁] (A₁ ⊗[A] B)) :=
    (Algebra.TensorProduct.cancelBaseChange A A₁ L L B).toMulEquiv.isDomain _
  obtain ⟨a₁, ha₁, h⟩ := exists_ne_zero_forall_isDomain_tensorProduct_of_smooth.{w}
    (A := A₁) (B := A₁ ⊗[A] B) L
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r a₁
  refine ⟨r * a, mul_ne_zero hr ?_, fun k _ _ hk ↦ ?_⟩
  · rintro rfl
    rw [map_zero] at ha
    exact mul_ne_zero ha₁ (hu.pow n).ne_zero ha
  rw [map_mul] at hk
  have hrk := (left_ne_zero_of_mul hk).isUnit
  let : Algebra A₁ k := (IsLocalization.Away.lift r hrk).toAlgebra
  have : IsScalarTower A A₁ k :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq r hrk x).symm
  have := h k fun h0 ↦ right_ne_zero_of_mul hk <| by
    rw [IsScalarTower.algebraMap_apply A A₁ k, ← ha, map_mul, h0, zero_mul]
  exact (Algebra.TensorProduct.cancelBaseChange A A₁ k k B).symm.toMulEquiv.isDomain _


end TauCeti
