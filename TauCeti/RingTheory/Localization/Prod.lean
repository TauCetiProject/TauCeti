/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Localization commutes with binary products of commutative semirings

If ring homomorphisms `f₁ : A →+* B₁` and `f₂ : A →+* B₂` identify `A` with `B₁ × B₂` (that is,
`x ↦ (f₁ x, f₂ x)` is bijective), and `M : Submonoid A` is a submonoid, then for any localizations
`S` of `A` at `M`, `S₁` of `B₁` at `M.map f₁`, and `S₂` of `B₂` at `M.map f₂`, the product
`S₁ × S₂` is itself a localization of `A` at `M` (`IsLocalization.prod_of_bijective`), and hence
the induced product map `S → S₁ × S₂` is bijective (`IsLocalization.bijective_prod_map`).
Specializing to `M = Submonoid.powers r` gives the corresponding result for away localizations
(`IsLocalization.Away.bijective_prod_map`).

## Main results

* `IsLocalization.prod_of_bijective`: if `f₁ : A →+* B₁` and `f₂ : A →+* B₂` identify `A` with
  `B₁ × B₂`, then `S₁ × S₂` is a localization of `A` at `M` via the induced `A`-algebra structure.
* `IsLocalization.bijective_prod_map`: localization at an arbitrary submonoid `M` preserves
  binary-product decompositions of commutative semirings.
* `IsLocalization.Away.map_eq_map`: `IsLocalization.Away.map` agrees with `IsLocalization.map`
  along `Submonoid.le_comap_map`.
* `IsLocalization.Away.bijective_prod_map`: specialization to away localizations
  `IsLocalization.Away r S`.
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
    [IsLocalization (M.map f₁.toMonoidHom) S₁] [IsLocalization (M.map f₂.toMonoidHom) S₂]
    (hf : Function.Bijective fun x : A ↦ (f₁ x, f₂ x))
    (hmap : ∀ a : A, algebraMap A (S₁ × S₂) a =
      (algebraMap B₁ S₁ (f₁ a), algebraMap B₂ S₂ (f₂ a))) :
    IsLocalization M (S₁ × S₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    rw [hmap]
    exact Prod.isUnit_iff.mpr
      ⟨IsLocalization.map_units (M := M.map f₁.toMonoidHom) S₁
          ⟨f₁ m, Submonoid.mem_map_of_mem f₁.toMonoidHom hm⟩,
        IsLocalization.map_units (M := M.map f₂.toMonoidHom) S₂
          ⟨f₂ m, Submonoid.mem_map_of_mem f₂.toMonoidHom hm⟩⟩
  · rintro ⟨z₁, z₂⟩
    obtain ⟨⟨b₁, _, ⟨m₁, hm₁, rfl⟩⟩, h₁⟩ := IsLocalization.surj (M.map f₁.toMonoidHom) z₁
    obtain ⟨⟨b₂, _, ⟨m₂, hm₂, rfl⟩⟩, h₂⟩ := IsLocalization.surj (M.map f₂.toMonoidHom) z₂
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at h₁ h₂
    obtain ⟨a, ha⟩ := hf.surjective (b₁ * f₁ m₂, b₂ * f₂ m₁)
    have ha₁ : f₁ a = b₁ * f₁ m₂ := congrArg Prod.fst ha
    have ha₂ : f₂ a = b₂ * f₂ m₁ := congrArg Prod.snd ha
    refine ⟨(a, ⟨m₁ * m₂, M.mul_mem hm₁ hm₂⟩), ?_⟩
    rw [hmap, hmap]
    refine Prod.ext ?_ ?_
    · calc z₁ * algebraMap B₁ S₁ (f₁ (m₁ * m₂))
          = z₁ * algebraMap B₁ S₁ (f₁ m₁) * algebraMap B₁ S₁ (f₁ m₂) := by
            rw [map_mul, map_mul, mul_assoc]
        _ = algebraMap B₁ S₁ (b₁ * f₁ m₂) := by rw [h₁, map_mul]
        _ = algebraMap B₁ S₁ (f₁ a) := by rw [ha₁]
    · calc z₂ * algebraMap B₂ S₂ (f₂ (m₁ * m₂))
          = z₂ * algebraMap B₂ S₂ (f₂ m₂) * algebraMap B₂ S₂ (f₂ m₁) := by
            rw [map_mul, map_mul, mul_comm (algebraMap B₂ S₂ (f₂ m₁)), mul_assoc]
        _ = algebraMap B₂ S₂ (b₂ * f₂ m₁) := by rw [h₂, map_mul]
        _ = algebraMap B₂ S₂ (f₂ a) := by rw [ha₂]
  · intro a b hab
    rw [hmap, hmap] at hab
    obtain ⟨⟨_, ⟨m₁, hm₁, rfl⟩⟩, hm₁_eq⟩ :=
      IsLocalization.exists_of_eq (M := M.map f₁.toMonoidHom) (congrArg Prod.fst hab)
    obtain ⟨⟨_, ⟨m₂, hm₂, rfl⟩⟩, hm₂_eq⟩ :=
      IsLocalization.exists_of_eq (M := M.map f₂.toMonoidHom) (congrArg Prod.snd hab)
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at hm₁_eq hm₂_eq
    refine ⟨⟨m₁ * m₂, M.mul_mem hm₁ hm₂⟩, hf.injective (Prod.ext ?_ ?_)⟩
    · calc f₁ (m₁ * m₂ * a) = f₁ m₂ * (f₁ m₁ * f₁ a) := by simp only [map_mul]; ac_rfl
        _ = f₁ m₂ * (f₁ m₁ * f₁ b) := by rw [hm₁_eq]
        _ = f₁ (m₁ * m₂ * b) := by simp only [map_mul]; ac_rfl
    · calc f₂ (m₁ * m₂ * a) = f₂ m₁ * (f₂ m₂ * f₂ a) := by simp only [map_mul, mul_assoc]
        _ = f₂ m₁ * (f₂ m₂ * f₂ b) := by rw [hm₂_eq]
        _ = f₂ (m₁ * m₂ * b) := by simp only [map_mul, mul_assoc]

/-- If `f₁ : A →+* B₁` and `f₂ : A →+* B₂` identify `A` with `B₁ × B₂`, then the induced map from
a localization `S` of `A` at `M` to `S₁ × S₂` (localizations of `B₁` at `M.map f₁` and `B₂` at
`M.map f₂`) is bijective. -/
theorem bijective_prod_map {A B₁ B₂ S S₁ S₂ : Type*} [CommSemiring A] [CommSemiring B₁]
    [CommSemiring B₂] [CommSemiring S] [CommSemiring S₁] [CommSemiring S₂]
    [Algebra A S] [Algebra B₁ S₁] [Algebra B₂ S₂]
    (M : Submonoid A) [IsLocalization M S]
    (f₁ : A →+* B₁) (f₂ : A →+* B₂)
    [IsLocalization (M.map f₁.toMonoidHom) S₁] [IsLocalization (M.map f₂.toMonoidHom) S₂]
    (hf : Function.Bijective fun x : A ↦ (f₁ x, f₂ x)) :
    Function.Bijective fun z : S ↦
      (IsLocalization.map S₁ f₁ (M.le_comap_map (f := f₁.toMonoidHom)) z,
        IsLocalization.map S₂ f₂ (M.le_comap_map (f := f₂.toMonoidHom)) z) := by
  let φ : A →+* S₁ × S₂ := ((algebraMap B₁ S₁).comp f₁).prod ((algebraMap B₂ S₂).comp f₂)
  let _ : Algebra A (S₁ × S₂) := φ.toAlgebra
  have _ : IsLocalization M (S₁ × S₂) :=
    prod_of_bijective M f₁ f₂ hf fun _ ↦ rfl
  let e : S ≃ₐ[A] S₁ × S₂ := IsLocalization.algEquiv M S (S₁ × S₂)
  have hring : (IsLocalization.map S₁ f₁ (M.le_comap_map (f := f₁.toMonoidHom))).prod
      (IsLocalization.map S₂ f₂ (M.le_comap_map (f := f₂.toMonoidHom))) = e.toRingHom :=
    IsLocalization.ringHom_ext M (RingHom.ext fun a ↦ Prod.ext
      (by simp [e, φ, RingHom.algebraMap_toAlgebra])
      (by simp [e, φ, RingHom.algebraMap_toAlgebra]))
  have heq : (fun z : S ↦ (IsLocalization.map S₁ f₁ (M.le_comap_map (f := f₁.toMonoidHom)) z,
      IsLocalization.map S₂ f₂ (M.le_comap_map (f := f₂.toMonoidHom)) z)) = e :=
    funext fun z ↦ RingHom.congr_fun hring z
  rw [heq]
  exact e.bijective

/-- For any ring homomorphism `f : A →+* B`, `IsLocalization.Away.map` agrees with
`IsLocalization.map` along the canonical inclusion
`Submonoid.powers r ≤ (Submonoid.map f.toMonoidHom (Submonoid.powers r)).comap f.toMonoidHom`. -/
theorem Away.map_eq_map {A B S S' : Type*} [CommSemiring A] [CommSemiring B]
    [CommSemiring S] [CommSemiring S'] [Algebra A S] [Algebra B S']
    (r : A) [IsLocalization.Away r S] (f : A →+* B) [IsLocalization.Away (f r) S']
    [IsLocalization ((Submonoid.powers r).map f.toMonoidHom) S'] (z : S) :
    IsLocalization.Away.map S S' f r z =
      IsLocalization.map S' f ((Submonoid.powers r).le_comap_map (f := f.toMonoidHom)) z :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers r) (RingHom.ext fun a ↦ by
    simp only [RingHom.comp_apply, IsLocalization.Away.map, IsLocalization.map_eq]
    exact (IsLocalization.map_eq _ a).symm)) z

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
  have _ : IsLocalization ((Submonoid.powers r).map f₁.toMonoidHom) S₁ := by
    rwa [Submonoid.map_powers]
  have _ : IsLocalization ((Submonoid.powers r).map f₂.toMonoidHom) S₂ := by
    rwa [Submonoid.map_powers]
  simpa only [Away.map_eq_map] using IsLocalization.bijective_prod_map (Submonoid.powers r) f₁ f₂ hf

end IsLocalization
