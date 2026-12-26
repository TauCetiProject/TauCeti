/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import TauCeti.RingTheory.IsTensorProduct.Pushout
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.Etale.Basic
import TauCeti.RingTheory.Flat.Models

/-!
# Finite étale algebras have models of finite type

Mathlib's `Algebra.Etale.exists_subalgebra_fg` shows that an étale `A`-algebra `B` is the base
change `A ⊗[A₀] B₀` of an étale algebra `B₀` over an `R`-subalgebra `A₀` of `A` of finite type.
This file shows that when `B` is moreover finite over `A`, the model can be chosen finite étale.

Starting from an étale model `B₀` over `A₀`, the images `1 ⊗ y` of finitely many generators `y`
of `B₀` are integral over `A`, so they satisfy monic equations over `A`. Adjoining the finitely
many coefficients of these equations to `A₀` gives a larger subalgebra `A₁` of finite type, and
the equations already hold in `A₁ ⊗[A₀] B₀`: since `B₀` is flat over `A₀`, the map
`A₁ ⊗[A₀] B₀ → A ⊗[A₀] B₀` is injective. Hence `A₁ ⊗[A₀] B₀` is a finite étale model of `B`.

These models reduce statements about finite étale algebras over arbitrary rings to statements
over rings of finite type over `R`, for example their descent along directed colimits of rings.

If `A = S ⊗[R] R'` is a base change, the models can be taken over the images in `A` of the rings
`S ⊗[R] A₁`, for finitely generated subalgebras `A₁` of `R'`. One finite set spans all these models
as subalgebras of `B`, and every finite subset of `B` lies in one of them.

## Main results

* `Algebra.Etale.exists_subalgebra_fg_of_finite`: a finite étale `A`-algebra is the base change of
  a finite étale algebra over an `R`-subalgebra of `A` of finite type.
* `Algebra.Etale.exists_finset_forall_exists_subalgebra_of_isPushout`: a finite étale algebra over
  `S ⊗[R] R'` is the union of finite étale algebras over the images of `S ⊗[R] A₁`, for finitely
  generated subalgebras `A₁` of `R'`, that are all spanned by one finite set.
* `TauCeti.Algebra.exists_etale_finite_algEquiv_tensorProduct_of_factorization`: descent through
  any family of ring maps through which maps from finitely presented rings factor.

## References

* [Stacks Project, Lemma 10.143.3 (8)](https://stacks.math.columbia.edu/tag/00U2) for the étale
  case.
-/

public section

universe w v u

open TensorProduct Polynomial

namespace Algebra.Etale

variable (R : Type*) [CommRing R] (A : Type u) (B : Type*) [CommRing A] [Algebra R A]
  [CommRing B] [Algebra A B]

/-- Let `A` be an `R`-algebra. If `B` is a finite étale `A`-algebra, there exists an
`R`-subalgebra of finite type `A₀` of `A` and a finite étale `A₀`-algebra `B₀` such that
`B ≃ₐ A ⊗[A₀] B₀`. -/
theorem exists_subalgebra_fg_of_finite [Etale A B] [Module.Finite A B] :
    ∃ (A₀ : Subalgebra R A) (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra A₀ B₀),
      A₀.FG ∧ Etale A₀ B₀ ∧ Module.Finite A₀ B₀ ∧ Nonempty (B ≃ₐ[A] A ⊗[A₀] B₀) := by
  classical
  obtain ⟨A₀, B₀, _, _, hA₀, _, ⟨e⟩⟩ := exists_subalgebra_fg R A B
  obtain ⟨t, ht⟩ := (FiniteType.out : (⊤ : Subalgebra A₀ B₀).FG)
  -- The images of the generators of `B₀` are integral over `A`.
  have : Module.Finite A (A ⊗[A₀] B₀) := .equiv e.toLinearEquiv
  choose p hpm hp using fun y : t ↦ IsIntegral.isIntegral (R := A) ((1 : A) ⊗ₜ[A₀] (y : B₀))
  -- Adjoin the coefficients of their equations to `A₀`.
  let A₁ : Subalgebra R A := A₀ ⊔ adjoin R (Finset.univ.biUnion fun y ↦ (p y).coeffs : Set A)
  have hle : A₀ ≤ A₁ := le_sup_left
  let : Algebra A₀ A₁ := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower A₀ A₁ A := .of_algebraMap_eq fun _ ↦ rfl
  -- Each equation lifts to a monic polynomial over `A₁`.
  have hq (y : t) : ∃ q : A₁[X], q.map (algebraMap A₁ A) = p y ∧ q.Monic := by
    refine (lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts _).2 fun n ↦ ?_)
      (hpm y)).imp fun _ h ↦ ⟨h.1, h.2.2⟩
    by_cases hn : (p y).coeff n = 0
    · exact ⟨0, by simp [hn]⟩
    refine ⟨⟨_, le_sup_right (a := A₀) (subset_adjoin ?_)⟩, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨y, Finset.mem_univ _, coeff_mem_coeffs hn⟩)
  choose q hqp hqm using hq
  -- Since `B₀` is flat over `A₀`, the equations already hold over `A₁`.
  let Φ := Algebra.TensorProduct.map (ofId A₁ A) (.id A₀ B₀)
  have hΦ₁ (a : A₁) (b : B₀) : Φ (a ⊗ₜ b) = (a : A) ⊗ₜ b := Algebra.TensorProduct.map_tmul ..
  -- As an `A₀`-linear map, `Φ` is by definition `rTensor B₀` of the inclusion `A₁ → A`.
  have hΦ : Function.Injective Φ :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B₀)
      ((ofId A₁ A).toLinearMap.restrictScalars A₀) Subtype.val_injective
  have hint (y : t) : IsIntegral A₁ ((1 : A₁) ⊗ₜ[A₀] (y : B₀)) := by
    refine ⟨q y, hqm y, hΦ ?_⟩
    rw [← aeval_def, ← aeval_algHom_apply, hΦ₁]
    simpa [← aeval_def, ← hqp] using hp y
  have : Module.Finite A₁ (A₁ ⊗[A₀] B₀) := by
    refine ⟨?_⟩
    rw [← Algebra.top_toSubmodule, ← TensorProduct.adjoin_one_tmul_image_eq_top (A := A₁) _ ht]
    exact fg_adjoin_of_finite (t.finite_toSet.image _) (by simpa using fun y hy ↦ hint ⟨y, hy⟩)
  exact ⟨A₁, A₁ ⊗[A₀] B₀, inferInstance, inferInstance,
    hA₀.sup (Subalgebra.fg_adjoin_finset _), inferInstance, inferInstance,
    ⟨e.trans (TensorProduct.cancelBaseChange A₀ A₁ A A B₀).symm⟩⟩

open Algebra.IsPushout in
/-- Let `S' = S ⊗[R] R'` and let `B` be a finite étale `S'`-algebra. There is a finite subset `u` of
`B` such that every finite subset of `B` lies in a finite étale algebra `B₁ ⊆ B` over the image of
`S ⊗[R] A₁` in `S'`, for some finitely generated subalgebra `A₁` of `R'`, that is spanned by `u`. -/
theorem exists_finset_forall_exists_subalgebra_of_isPushout (R S R' S' B : Type*) [CommRing R]
    [CommRing S] [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R' S']
    [Algebra R S'] [Algebra S S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
    [IsPushout R S R' S'] [CommRing B] [Algebra S' B] [Etale S' B] [Module.Finite S' B] :
    ∃ u : Finset B, ∀ T : Finset B, ∃ (A₁ : Subalgebra R R')
      (B₁ : Subalgebra (tensorSubalgebraHom S S' A₁).range B), A₁.FG ∧
        Etale (tensorSubalgebraHom S S' A₁).range B₁ ∧
        Module.Finite (tensorSubalgebraHom S S' A₁).range B₁ ∧
        B₁.toSubmodule = Submodule.span (tensorSubalgebraHom S S' A₁).range (u : Set B) ∧
        (T : Set B) ⊆ B₁ := by
  classical
  obtain ⟨R₀, B₀, _, _, ⟨t, ht⟩, _, _, ⟨e⟩⟩ := exists_subalgebra_fg_of_finite S S' B
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R₀) (M := B₀)
  set u : Finset B := s.image fun i ↦ e.symm (1 ⊗ₜ i) with hu
  have hspan (x : B) : x ∈ Submodule.span S' (u : Set B) := by
    have h : Submodule.span S' (TensorProduct.mk R₀ S' B₀ 1 '' (s : Set B₀)) = ⊤ := by
      rw [← Submodule.baseChange_span, hs, Submodule.baseChange_top]
    have hx := Submodule.mem_map_of_mem (f := e.symm.toLinearMap) (h.ge (x := e x) trivial)
    rw [Submodule.map_span, Set.image_image] at hx
    simpa [hu] using hx
  -- `A₁` generates `R₀` and the coefficients of the elements of `T` with respect to `u`
  choose c _ hc using fun x ↦ Submodule.mem_span_finset.1 (hspan x)
  refine ⟨u, fun T ↦ ?_⟩
  obtain ⟨A₁, hA₁, hle⟩ := exists_fg_subset_range_tensorSubalgebraHom R S R'
    (t ∪ T.biUnion fun x ↦ u.image (c x))
  have hR₀ : R₀ ≤ (tensorSubalgebraHom S S' A₁).range := by
    rw [← ht, Algebra.adjoin_le_iff]
    exact fun x hx ↦ hle (Finset.mem_coe.2 (Finset.mem_union_left _ hx))
  let : Algebra R₀ (tensorSubalgebraHom S S' A₁).range := (Subalgebra.inclusion hR₀).toAlgebra
  have : IsScalarTower R₀ (tensorSubalgebraHom S S' A₁).range S' := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨B₁, ⟨e₁⟩, hB₁⟩ :=
    Module.Flat.exists_subalgebra_toSubmodule_eq_span
      (A₁ := (tensorSubalgebraHom S S' A₁).range) e hs
  rw [← Finset.coe_image, ← hu] at hB₁
  refine ⟨A₁, B₁, hA₁, .of_equiv e₁, .equiv e₁.toLinearEquiv, hB₁, fun x hx ↦ ?_⟩
  rw [← hc x, SetLike.mem_coe, ← Subalgebra.mem_toSubmodule, hB₁]
  refine sum_mem fun i hi ↦ Submodule.smul_mem _
    (⟨c x i, hle (Finset.mem_coe.2 (Finset.mem_union_right _ ?_))⟩ :
      (tensorSubalgebraHom S S' A₁).range)
    (Submodule.subset_span hi)
  exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ hi⟩

end Algebra.Etale

namespace TauCeti.Algebra

/-- If every map from a finitely presented `ℤ`-algebra into `S` factors through some
`ψ i : A i →+* S`, every finite étale `S`-algebra is the base change of a finite étale
`A i`-algebra. The model lies in the universe of the stage rings, even when `S` is larger. -/
theorem exists_etale_finite_algEquiv_tensorProduct_of_factorization
    {S : Type u} [CommRing S] {ι : Type w} (A : ι → Type v) [∀ i, CommRing (A i)]
    (ψ : ∀ i, A i →+* S)
    (h : ∀ (P : Type u) [CommRing P] [Algebra.FinitePresentation ℤ P] (g : P →+* S),
      ∃ i, ∃ φ : P →+* A i, (ψ i).comp φ = g)
    (B : Type*) [CommRing B] [Algebra S B] [Algebra.Etale S B] [Module.Finite S B] :
    ∃ i, ∃ (Bᵢ : Type v) (_ : CommRing Bᵢ) (_ : Algebra (A i) Bᵢ),
      Algebra.Etale (A i) Bᵢ ∧ Module.Finite (A i) Bᵢ ∧
      letI := (ψ i).toAlgebra
      Nonempty (B ≃ₐ[S] S ⊗[A i] Bᵢ) := by
  obtain ⟨S₀, B₀, _, _, hS₀, _, _, ⟨e⟩⟩ :=
    Algebra.Etale.exists_subalgebra_fg_of_finite ℤ S B
  have : Algebra.FinitePresentation ℤ S₀ :=
    Algebra.FinitePresentation.of_finiteType.mp (Subalgebra.fg_iff_finiteType S₀ |>.mp hS₀)
  obtain ⟨i, φ, hφ⟩ := h S₀ (algebraMap S₀ S)
  let := (ψ i).toAlgebra
  let : Algebra S₀ (A i) := φ.toAlgebra
  have : IsScalarTower S₀ (A i) S := .of_algebraMap_eq fun x ↦ congr($hφ x).symm
  -- Finiteness keeps the stage model small even if the intermediate subring is larger.
  have : Small.{v} (A i ⊗[S₀] B₀) := Module.Finite.small (A i) _
  let e' := Shrink.algEquiv (A i) (A i ⊗[S₀] B₀)
  exact ⟨i, Shrink.{v} (A i ⊗[S₀] B₀), inferInstance, inferInstance, inferInstance,
    .equiv e'.symm.toLinearEquiv,
    ⟨e.trans <| (Algebra.TensorProduct.cancelBaseChange S₀ (A i) S S B₀).symm.trans <|
      Algebra.TensorProduct.congr .refl e'.symm⟩⟩

end TauCeti.Algebra
