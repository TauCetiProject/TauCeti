/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.RingTheory.Ideal.Prod
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Localization.LocalizationLocalization

/-!
# Localization commutes with binary products of commutative semirings

If ring homomorphisms `f₁ : A →+* B₁` and `f₂ : A →+* B₂` identify `A` with `B₁ × B₂` (that is,
`x ↦ (f₁ x, f₂ x)` is bijective), and `M : Submonoid A` is a submonoid, then for any localizations
`S` of `A` at `M`, `S₁` of `B₁` at `M.map f₁`, and `S₂` of `B₂` at `M.map f₂`, the product
`S₁ × S₂` is itself a localization of `A` at `M` (`IsLocalization.prod_of_bijective`), and hence
the induced product map `S → S₁ × S₂` is bijective (`IsLocalization.bijective_prod_map`).
Specializing to `M = Submonoid.powers r` gives the corresponding result for away localizations
(`IsLocalization.Away.bijective_prod_map`).

Localizing a product `R₁ × R₂` of two commutative semirings at a prime `q` recovers a localization
of `R₁` or of `R₂` at a prime whose preimage under the projection is `q`, since projecting onto a
factor localizes `R₁ × R₂` away from `(1, 0)` or `(0, 1)`
(`Ideal.exists_ringEquiv_localization_atPrime_prod`).

## Main results

* `IsLocalization.prod_of_bijective`: if `f₁ : A →+* B₁` and `f₂ : A →+* B₂` identify `A` with
  `B₁ × B₂`, then `S₁ × S₂` is a localization of `A` at `M` via the induced `A`-algebra structure.
* `IsLocalization.bijective_prod_map`: localization at an arbitrary submonoid `M` preserves
  binary-product decompositions of commutative semirings.
* `IsLocalization.Away.bijective_prod_map`: specialization to away localizations
  `IsLocalization.Away r S`.
* `Ideal.exists_ringEquiv_localization_atPrime_prod`: any localization `T` of `R₁ × R₂` at a prime
  `q` is isomorphic as a semiring to `Localization.AtPrime P` for a prime `P` of `R₁` or `R₂` whose
  preimage under the corresponding projection is `q`, compatibly with that projection.
-/

public section

namespace IsLocalization

/-- If `f₁ : A →+* B₁` and `f₂ : A →+* B₂` identify `A` with `B₁ × B₂`, and `S₁ × S₂` carries an
`A`-algebra structure compatible with `f₁` and `f₂`, then `S₁ × S₂` is a localization of `A` at
`M`. -/
theorem prod_of_bijective {A B₁ B₂ S₁ S₂ : Type*} [CommSemiring A] [CommSemiring B₁]
    [CommSemiring B₂] [CommSemiring S₁] [CommSemiring S₂]
    [Algebra B₁ S₁] [Algebra B₂ S₂] [Algebra A (S₁ × S₂)]
    (M : Submonoid A) (f₁ : A →+* B₁) (f₂ : A →+* B₂)
    [IsLocalization (M.map f₁) S₁] [IsLocalization (M.map f₂) S₂]
    (hf : Function.Bijective fun x : A ↦ (f₁ x, f₂ x))
    (hmap : ∀ a : A, algebraMap A (S₁ × S₂) a =
      (algebraMap B₁ S₁ (f₁ a), algebraMap B₂ S₂ (f₂ a))) :
    IsLocalization M (S₁ × S₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    rw [hmap]
    exact Prod.isUnit_iff.mpr
      ⟨IsLocalization.map_units (M := M.map f₁) S₁ ⟨f₁ m, Submonoid.mem_map_of_mem f₁ hm⟩,
        IsLocalization.map_units (M := M.map f₂) S₂ ⟨f₂ m, Submonoid.mem_map_of_mem f₂ hm⟩⟩
  · rintro ⟨z₁, z₂⟩
    obtain ⟨⟨b₁, _, ⟨m₁, hm₁, rfl⟩⟩, h₁⟩ := IsLocalization.surj (M.map f₁) z₁
    obtain ⟨⟨b₂, _, ⟨m₂, hm₂, rfl⟩⟩, h₂⟩ := IsLocalization.surj (M.map f₂) z₂
    dsimp only at h₁ h₂
    obtain ⟨a, ha⟩ := hf.surjective (b₁ * f₁ m₂, b₂ * f₂ m₁)
    have ha₁ : f₁ a = b₁ * f₁ m₂ := congrArg Prod.fst ha
    have ha₂ : f₂ a = b₂ * f₂ m₁ := congrArg Prod.snd ha
    refine ⟨(a, ⟨m₁ * m₂, M.mul_mem hm₁ hm₂⟩), ?_⟩
    rw [hmap, hmap]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, ha₁, map_mul, ← h₁]; ring
    · simp only [Prod.snd_mul, ha₂, map_mul, ← h₂]; ring
  · intro a b hab
    rw [hmap, hmap] at hab
    obtain ⟨⟨_, ⟨m₁, hm₁, rfl⟩⟩, hm₁_eq⟩ :=
      IsLocalization.exists_of_eq (M := M.map f₁) (congrArg Prod.fst hab)
    obtain ⟨⟨_, ⟨m₂, hm₂, rfl⟩⟩, hm₂_eq⟩ :=
      IsLocalization.exists_of_eq (M := M.map f₂) (congrArg Prod.snd hab)
    dsimp only at hm₁_eq hm₂_eq
    refine ⟨⟨m₁ * m₂, M.mul_mem hm₁ hm₂⟩, hf.injective (Prod.ext ?_ ?_)⟩
    · simpa only [map_mul, mul_assoc, mul_left_comm] using congrArg (f₁ m₂ * ·) hm₁_eq
    · simpa only [map_mul, mul_assoc] using congrArg (f₂ m₁ * ·) hm₂_eq

/-- If `f₁ : A →+* B₁` and `f₂ : A →+* B₂` identify `A` with `B₁ × B₂`, then the induced map from
a localization `S` of `A` at `M` to `S₁ × S₂` (localizations of `B₁` at `M.map f₁` and `B₂` at
`M.map f₂`) is bijective. -/
theorem bijective_prod_map {A B₁ B₂ S S₁ S₂ : Type*} [CommSemiring A] [CommSemiring B₁]
    [CommSemiring B₂] [CommSemiring S] [CommSemiring S₁] [CommSemiring S₂]
    [Algebra A S] [Algebra B₁ S₁] [Algebra B₂ S₂]
    (M : Submonoid A) [IsLocalization M S]
    (f₁ : A →+* B₁) (f₂ : A →+* B₂)
    [IsLocalization (M.map f₁) S₁] [IsLocalization (M.map f₂) S₂]
    (hf : Function.Bijective fun x : A ↦ (f₁ x, f₂ x)) :
    Function.Bijective fun z : S ↦
      (IsLocalization.map S₁ f₁ (M.le_comap_map (f := f₁)) z,
        IsLocalization.map S₂ f₂ (M.le_comap_map (f := f₂)) z) := by
  let φ : A →+* S₁ × S₂ := ((algebraMap B₁ S₁).comp f₁).prod ((algebraMap B₂ S₂).comp f₂)
  let _ : Algebra A (S₁ × S₂) := φ.toAlgebra
  have _ : IsLocalization M (S₁ × S₂) :=
    prod_of_bijective M f₁ f₂ hf fun _ ↦ rfl
  let e : S ≃ₐ[A] S₁ × S₂ := IsLocalization.algEquiv M S (S₁ × S₂)
  have hring : (IsLocalization.map S₁ f₁ (M.le_comap_map (f := f₁))).prod
      (IsLocalization.map S₂ f₂ (M.le_comap_map (f := f₂))) = e.toRingHom :=
    IsLocalization.ringHom_ext M (RingHom.ext fun a ↦ Prod.ext
      (by simp [e, φ, RingHom.algebraMap_toAlgebra])
      (by simp [e, φ, RingHom.algebraMap_toAlgebra]))
  have heq : (fun z : S ↦ (IsLocalization.map S₁ f₁ (M.le_comap_map (f := f₁)) z,
      IsLocalization.map S₂ f₂ (M.le_comap_map (f := f₂)) z)) = e :=
    funext fun z ↦ RingHom.congr_fun hring z
  rw [heq]
  exact e.bijective

/-- Specialization of `IsLocalization.bijective_prod_map` to away localizations: if `f₁ : A →+* B₁`
and `f₂ : A →+* B₂` identify `A` with `B₁ × B₂`, then the induced map
`S → S₁ × S₂` on localizations away from `r`, `f₁ r`, `f₂ r` is bijective. -/
theorem Away.bijective_prod_map {A B₁ B₂ S S₁ S₂ : Type*} [CommSemiring A] [CommSemiring B₁]
    [CommSemiring B₂] [CommSemiring S] [CommSemiring S₁] [CommSemiring S₂]
    [Algebra A S] [Algebra B₁ S₁] [Algebra B₂ S₂]
    (r : A) [IsLocalization.Away r S]
    (f₁ : A →+* B₁) (f₂ : A →+* B₂)
    [IsLocalization.Away (f₁ r) S₁] [IsLocalization.Away (f₂ r) S₂]
    (hf : Function.Bijective fun x : A ↦ (f₁ x, f₂ x)) :
    Function.Bijective fun z : S ↦
      (IsLocalization.Away.map S S₁ f₁ r z, IsLocalization.Away.map S S₂ f₂ r z) := by
  simpa only [Away.map_eq_map] using IsLocalization.bijective_prod_map (Submonoid.powers r) f₁ f₂ hf

end IsLocalization

namespace Ideal

/-- Every localization `T` of a product `R₁ × R₂` of two commutative semirings at a prime `q` is
isomorphic as a semiring to the localization of `R₁` or of `R₂` at a prime whose preimage under the
corresponding projection is `q`. The isomorphism sends the image of `x` in `T` to the image of the
corresponding component of `x`. -/
theorem exists_ringEquiv_localization_atPrime_prod {R₁ R₂ : Type*} [CommSemiring R₁]
    [CommSemiring R₂] (q : Ideal (R₁ × R₂)) [q.IsPrime] (T : Type*) [CommSemiring T]
    [Algebra (R₁ × R₂) T] [IsLocalization.AtPrime T q] :
    (∃ (P : Ideal R₁) (_ : P.IsPrime), P.comap (RingHom.fst R₁ R₂) = q ∧
      ∃ e : T ≃+* Localization.AtPrime P,
        ∀ x : R₁ × R₂, e (algebraMap _ T x) = algebraMap R₁ _ x.1) ∨
    ∃ (P : Ideal R₂) (_ : P.IsPrime), P.comap (RingHom.snd R₁ R₂) = q ∧
      ∃ e : T ≃+* Localization.AtPrime P,
        ∀ x : R₁ × R₂, e (algebraMap _ T x) = algebraMap R₂ _ x.2 := by
  obtain ⟨P, _, rfl⟩ | ⟨P, _, rfl⟩ := (ideal_prod_prime q).mp inferInstance
  · let := (RingHom.fst R₁ R₂).toAlgebra
    have hP : P.comap (RingHom.fst R₁ R₂) = P.prod ⊤ := by simp [Ideal.prod]
    have : P.LiesOver (P.prod (⊤ : Ideal R₂)) :=
      ⟨by rw [under_def, RingHom.algebraMap_toAlgebra, hP]⟩
    let e := (Submonoid.powers ((1, 0) : R₁ × R₂)).algEquivAtPrimeOfLiesOver T
      (Localization.AtPrime P) (P.prod ⊤) P
    refine .inl ⟨P, inferInstance, hP, e.toRingEquiv, fun x ↦ (e.commutes x).trans ?_⟩
    rw [IsScalarTower.algebraMap_apply _ R₁, RingHom.algebraMap_toAlgebra, RingHom.coe_fst]
  · let := (RingHom.snd R₁ R₂).toAlgebra
    have hP : P.comap (RingHom.snd R₁ R₂) = Ideal.prod ⊤ P := by simp [Ideal.prod]
    have : P.LiesOver (Ideal.prod (⊤ : Ideal R₁) P) :=
      ⟨by rw [under_def, RingHom.algebraMap_toAlgebra, hP]⟩
    let e := (Submonoid.powers ((0, 1) : R₁ × R₂)).algEquivAtPrimeOfLiesOver T
      (Localization.AtPrime P) (Ideal.prod ⊤ P) P
    refine .inr ⟨P, inferInstance, hP, e.toRingEquiv, fun x ↦ (e.commutes x).trans ?_⟩
    rw [IsScalarTower.algebraMap_apply _ R₂, RingHom.algebraMap_toAlgebra, RingHom.coe_snd]

end Ideal
