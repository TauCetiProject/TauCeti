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
import TauCeti.RingTheory.Etale.StandardEtale.Irreducible
import TauCeti.RingTheory.FiniteType.GenericPointLifting
import TauCeti.RingTheory.MvPolynomial.BertiniNoether
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# Geometrically integral fibres of a smooth algebra

Let `B` be a smooth algebra over a domain `A`. If the geometric generic fibre `L ⊗[A] B`, for an
algebraically closed field `L` containing `A`, is a domain, then `k ⊗[A] B` is a domain for every
field `k` over `A` in which a suitable nonzero element of `A` is nonzero. So geometric integrality
of the fibres spreads out from the generic point of `Spec A`.

Near its generic point `B` is a standard étale algebra `(A[X₁, …, Xₙ][Y]/P)[1/g]` over a polynomial
ring. Over `L` this algebra is a domain, so `P` has an irreducible factor that is divisible by `P`
up to a power of `g`. The factorization is defined over a finitely generated extension of `A`, and
the factor stays irreducible over almost all fields by the Bertini–Noether theorem. Finally `B`
embeds in its localization on almost all fibres by generic flatness.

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

private theorem map_map_algebraMap {A A' R σ : Type*} [CommRing A] [CommRing A'] [CommRing R]
    [Algebra A A'] [Algebra A R] [Algebra A' R] [IsScalarTower A A' R] (q : (MvPolynomial σ A)[X]) :
    q.map (MvPolynomial.map (algebraMap A R)) =
      (q.map (MvPolynomial.map (algebraMap A A'))).map (MvPolynomial.map (algebraMap A' R)) := by
  rw [Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
  · simp [← IsScalarTower.algebraMap_apply A A' R]
  · simp

/-- Let `E` be a standard étale algebra over a polynomial ring over a domain `A`. If `E` is a domain
over an algebraically closed field `L` containing `A`, then it has no zero divisors over every
algebraically closed field in which a suitable nonzero element of `A` is nonzero. -/
private theorem exists_ne_zero_forall_noZeroDivisors_of_presentation {A σ E : Type*} [Finite σ]
    [CommRing A] [IsDomain A] [CommRing E] [Algebra A E] [Algebra (MvPolynomial σ A) E]
    [IsScalarTower A (MvPolynomial σ A) E] (P : StandardEtalePresentation (MvPolynomial σ A) E)
    (L : Type*) [Field L] [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L] [IsDomain (L ⊗[A] E)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [IsAlgClosed k] [Algebra A k],
      algebraMap A k a ≠ 0 → NoZeroDivisors (k ⊗[A] E) := by
  classical
  obtain ⟨_, Q, hf, hg⟩ := P.exists_tensorProduct L
  obtain ⟨p, hp, ⟨s, hs⟩, m, ⟨r, hr⟩⟩ := Q.exists_irreducible_dvd
  rw [hf] at hs
  rw [hf, hg] at hr
  -- The factorization is defined over a finitely generated subalgebra `A'` of `L`.
  obtain ⟨A', hA', h⟩ := exists_fg_forall_exists_map_map_eq (A := A) {p, s, r}
  obtain ⟨p, rfl⟩ := h p (by simp)
  obtain ⟨s, rfl⟩ := h s (by simp)
  obtain ⟨r, rfl⟩ := h r (by simp)
  have : FaithfulSMul A A' := (faithfulSMul_iff_algebraMap_injective A A').mpr
    (.of_comp (f := algebraMap A' L) (by
      rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
      exact FaithfulSMul.algebraMap_injective A L))
  have : Algebra.FiniteType A A' := A'.fg_iff_finiteType.mp hA'
  have hinj : Function.Injective
      (mapRingHom (MvPolynomial.map (σ := σ) (algebraMap A' L))) :=
    map_injective _ (MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective A' L))
  have hs' : P.f.map (MvPolynomial.map (algebraMap A A')) = p * s := hinj <| by
    rw [map_mul, coe_mapRingHom]; rwa [map_map_algebraMap (A' := A') P.f] at hs
  have hr' : p * P.g.map (MvPolynomial.map (algebraMap A A')) ^ m =
      P.f.map (MvPolynomial.map (algebraMap A A')) * r := hinj <| by
    rw [map_mul, map_mul, map_pow, coe_mapRingHom]
    rwa [map_map_algebraMap (A' := A') P.g, map_map_algebraMap (A' := A') P.f] at hr
  obtain ⟨c, hc, hirr⟩ := exists_ne_zero_forall_irreducible_map_map.{w} L hp
  obtain ⟨a, ha, hpt⟩ := exists_ne_zero_forall_exists_algHom_apply_ne_zero.{w} (A := A) hc
  refine ⟨a, ha, fun k _ _ _ hk ↦ ?_⟩
  -- A point of `A` where `a` does not vanish extends to `A'` and keeps `p` irreducible.
  obtain ⟨q, hq⟩ := hpt hk
  let : Algebra A' k := q.toRingHom.toAlgebra
  have : IsScalarTower A A' k := .of_algebraMap_eq fun x ↦ (q.commutes x).symm
  obtain ⟨_, Qk, hfk, hgk⟩ := P.exists_tensorProduct k
  refine Qk.noZeroDivisors_of_prime (m := m) (hirr k hq).prime ?_ ?_
  · rw [hfk, map_map_algebraMap (A' := A') P.f, hs', Polynomial.map_mul]
    exact dvd_mul_right _ _
  · rw [hfk, hgk, map_map_algebraMap (A' := A') P.f, map_map_algebraMap (A' := A') P.g,
      ← Polynomial.map_pow, ← Polynomial.map_mul, hr',
      Polynomial.map_mul]
    exact dvd_mul_right _ _

/-- Extension of scalars commutes with inverting an element. -/
private theorem isLocalizationAway_tensorProduct {A B : Type*} (k : Type*) [CommRing A] [CommRing B]
    [CommRing k] [Algebra A B] [Algebra A k] (f : B) :
    letI := (Algebra.TensorProduct.map (.id k k)
      (IsScalarTower.toAlgHom A B (Localization.Away f))).toAlgebra
    IsLocalization.Away ((1 : k) ⊗ₜ[A] f) (k ⊗[A] Localization.Away f) := by
  let g := Algebra.TensorProduct.map (.id k k) (IsScalarTower.toAlgHom A B (Localization.Away f))
  let : Algebra (k ⊗[A] B) (k ⊗[A] Localization.Away f) := g.toAlgebra
  have : IsScalarTower k (k ⊗[A] B) (k ⊗[A] Localization.Away f) :=
    .of_algebraMap_eq fun x ↦ (g.commutes x).symm
  have := IsLocalization.tensorProduct_tensorProduct_right A k (.powers f) (Localization.Away f)
    (RingHom.ext fun b ↦ by simp [RingHom.algebraMap_toAlgebra, g])
  rwa [Submonoid.map_powers] at this

/-- If multiplication by `f` stays injective after extension of scalars to `k`, then so does the
localization map away from `f`. -/
private theorem map_localizationAway_injective {A B : Type*} (k : Type*) [CommRing A] [CommRing B]
    [CommRing k] [Algebra A B] [Algebra A k] (f : B)
    (h : Function.Injective (((LinearMap.mulLeft B f).restrictScalars A).lTensor k)) :
    Function.Injective (Algebra.TensorProduct.map (.id k k)
      (IsScalarTower.toAlgHom A B (Localization.Away f))) := by
  let := (Algebra.TensorProduct.map (.id k k)
    (IsScalarTower.toAlgHom A B (Localization.Away f))).toAlgebra
  have := isLocalizationAway_tensorProduct (A := A) k f
  have hf : (1 : k) ⊗ₜ[A] f ∈ nonZeroDivisors (k ⊗[A] B) := by
    refine mem_nonZeroDivisors_iff_left.mpr fun z hz ↦ ?_
    refine (injective_iff_map_eq_zero _).mp h z (Eq.trans ?_ hz)
    clear hz
    induction z with
    | tmul x y => simp
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
  exact IsLocalization.injective _ (Submonoid.powers_le.mpr hf)

private theorem exists_ne_zero_forall_isDomain_tensorProduct_of_isAlgClosed {A B : Type*}
    (L : Type*) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] [Algebra.Smooth A B] [Field L]
    [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L] [IsDomain (L ⊗[A] B)] :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [IsAlgClosed k] [Algebra A k],
      algebraMap A k a ≠ 0 → IsDomain (k ⊗[A] B) := by
  have : Module.Flat A B := Algebra.Smooth.flat A B
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[A] L ⊗[A] B) :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective A L)
  have : IsDomain B := hinj.isDomain
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr <| by
    refine .of_comp (f := (Algebra.TensorProduct.includeRight : B →ₐ[A] L ⊗[A] B)) ?_
    have h : ⇑(Algebra.TensorProduct.includeRight : B →ₐ[A] L ⊗[A] B) ∘ algebraMap A B =
        algebraMap L (L ⊗[A] B) ∘ algebraMap A L := funext fun a ↦ by
      rw [Function.comp_apply, AlgHom.commutes, Function.comp_apply,
        ← IsScalarTower.algebraMap_apply]
    rw [h]
    exact (algebraMap L (L ⊗[A] B)).injective.comp (FaithfulSMul.algebraMap_injective A L)
  have : Algebra.IsSmoothAt A (⊥ : Ideal B) :=
    Algebra.smoothLocus_eq_univ.ge (Set.mem_univ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B))
  obtain ⟨f, hf, n, _, _, ⟨⟨P⟩⟩⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := (⊥ : Ideal B))
  replace hf : f ≠ 0 := hf
  have : IsDomain (L ⊗[A] Localization.Away f) := by
    let := (Algebra.TensorProduct.map (.id L L)
      (IsScalarTower.toAlgHom A B (Localization.Away f))).toAlgebra
    have := isLocalizationAway_tensorProduct (A := A) L f
    exact IsLocalization.isDomain_of_le_nonZeroDivisors _
      (powers_le_nonZeroDivisors_of_noZeroDivisors (by simpa using hinj.ne hf))
  obtain ⟨a₁, ha₁, h₁⟩ := exists_ne_zero_forall_noZeroDivisors_of_presentation.{w} P L
  obtain ⟨a₂, ha₂, h₂⟩ := Module.exists_ne_zero_forall_lTensor_injective (A := A)
    (LinearMap.mulLeft B f) (mul_right_injective₀ hf)
  obtain ⟨a₃, ha₃, h₃⟩ :=
    exists_ne_zero_forall_exists_algHom_apply_ne_zero.{w} (A := A) (one_ne_zero (α := B))
  refine ⟨a₁ * a₂ * a₃, mul_ne_zero (mul_ne_zero ha₁ ha₂) ha₃, fun k _ _ _ hk ↦ ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hk
  obtain ⟨⟨hk₁, hk₂⟩, hk₃⟩ := hk
  have := h₁ k hk₁
  have : NoZeroDivisors (k ⊗[A] B) :=
    (map_localizationAway_injective k f (h₂ k hk₂.isUnit)).noZeroDivisors _ (map_zero _) (map_mul _)
  obtain ⟨q, -⟩ := h₃ hk₃
  have : Nontrivial (k ⊗[A] B) :=
    (Algebra.TensorProduct.lift (.id k k) q fun _ _ ↦ .all _ _).toRingHom.domain_nontrivial
  exact NoZeroDivisors.to_isDomain _

/-- **Geometric integrality spreads out from the generic fibre.** Let `B` be a smooth algebra over a
domain `A`, and suppose that `L ⊗[A] B` is a domain for an algebraically closed field `L` containing
`A`. There is a nonzero element `a` of `A` such that `k ⊗[A] B` is a domain for every field `k` over
`A` in which `a` is nonzero. -/
theorem exists_ne_zero_forall_isDomain_tensorProduct {A B : Type*} (L : Type*) [CommRing A]
    [IsDomain A] [CommRing B] [Algebra A B] [Algebra.Smooth A B] [Field L] [IsAlgClosed L]
    [Algebra A L] [FaithfulSMul A L] [IsDomain (L ⊗[A] B)] :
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
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A k K) (AlgHom.id A B)).toRingHom
    (Module.Flat.rTensor_preserves_injective_linearMap (M := B)
      (IsScalarTower.toAlgHom A k K).toLinearMap (algebraMap k K).injective)

end TauCeti
