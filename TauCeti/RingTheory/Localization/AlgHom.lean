/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Saturation

/-!
# Algebra homomorphisms out of a localization

Let `B` be a localization of a commutative `k`-algebra `A` at a submonoid `M`. Restriction along
`A → B` identifies the `k`-algebra homomorphisms `B →ₐ[k] R` with those `A →ₐ[k] R` sending every
element of `M` to a unit: it is injective by `IsLocalization.algHom_ext`, and this file computes
its image. For a localization away from `f`, the image consists of the homomorphisms sending `f`
to a unit. In the language of points, the `R`-points of the basic open `Spec A_f` of `Spec A` are
the `R`-points of `Spec A` at which `f` takes a unit value. It also records the tower-composition
law for `IsLocalization.liftAlgHom`.

If every element of a submonoid `S` divides an element of `T`, that is, `S` is contained in the
saturation of `T`, then the elements of `S` are units in any localization at `T`. This gives a
canonical map from the localization at `S` to the localization at `T`, although `S` need not be
contained in `T`.

## Main results

* `IsLocalization.range_comp_toAlgHom`: the image of restriction along `A → B` for a localization
  at `M` is `{x | ∀ m ∈ M, IsUnit (x m)}`.
* `IsLocalization.Away.range_comp_toAlgHom`: for a localization away from `f`, the image is
  `{x | IsUnit (x f)}`.
* `IsLocalization.liftAlgHom_liftAlgHom`: lifting a homomorphism through a tower of localizations
  `A → B → C` agrees with lifting directly from `A` to `C`.
* `AlgHom.extendScalarsOfIsLocalizationEquiv`: scalar extension and restriction give a bijection
  `(A →ₐ[R] B) ≃ (A →ₐ[S] B)` whenever `S` is a localization of `R` at a submonoid `M`.
* `TauCeti.localizationLift`: the canonical map `S⁻¹A → T⁻¹A` if every element of `S` divides an
  element of `T`.
* `TauCeti.IsLocalization.injective_of_apply_algebraMap_eq`: a ring map between localizations at
  the image of a submonoid `M` of `R` that extends an injective `R`-algebra map is injective.
-/

public section

variable {k A B R : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]
  [CommSemiring B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  [CommSemiring R] [Algebra k R]

/-- A `k`-algebra homomorphism out of `A` extends to the localization `B` of `A` at `M` exactly
when it sends every element of `M` to a unit. -/
theorem IsLocalization.range_comp_toAlgHom (M : Submonoid A) [IsLocalization M B] :
    Set.range (fun x : B →ₐ[k] R ↦ x.comp (IsScalarTower.toAlgHom k A B)) =
      {x | ∀ m ∈ M, IsUnit (x m)} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ m hm
    exact (IsLocalization.map_units B ⟨m, hm⟩).map y
  · intro hx
    exact ⟨IsLocalization.liftAlgHom (S := B) fun m : M ↦ hx m m.property,
      AlgHom.ext fun a ↦ IsLocalization.lift_eq _ a⟩

/-- A `k`-algebra homomorphism out of `A` extends to the localization `B` of `A` away from `f`
exactly when it sends `f` to a unit. -/
theorem IsLocalization.Away.range_comp_toAlgHom (f : A) [IsLocalization.Away f B] :
    Set.range (fun x : B →ₐ[k] R ↦ x.comp (IsScalarTower.toAlgHom k A B)) =
      {x | IsUnit (x f)} := by
  rw [IsLocalization.range_comp_toAlgHom (Submonoid.powers f)]
  ext x
  refine ⟨fun hx ↦ hx f (Submonoid.mem_powers f), ?_⟩
  rintro hx _ ⟨n, rfl⟩
  simpa only [map_pow] using hx.pow n

/-- Lifting a `k`-algebra homomorphism through a tower of localizations `A → B → C` agrees
with lifting directly from `A` to `C`. -/
theorem IsLocalization.liftAlgHom_liftAlgHom {C : Type*} [CommSemiring C] [Algebra k C]
    [Algebra B C] [IsScalarTower k B C] [Algebra A C] [IsScalarTower k A C]
    [IsScalarTower A B C] {M : Submonoid A} {N : Submonoid B} {P : Submonoid A}
    [IsLocalization M B] [IsLocalization N C] [IsLocalization P C]
    {f : A →ₐ[k] R}
    (hfM : ∀ m : M, IsUnit (f m))
    (hfN : ∀ n : N, IsUnit (IsLocalization.liftAlgHom (S := B) hfM n))
    (hfP : ∀ p : P, IsUnit (f p)) :
    IsLocalization.liftAlgHom (S := C) hfN = IsLocalization.liftAlgHom (S := C) hfP := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext P
  ext x
  have hL : IsLocalization.liftAlgHom (S := C) hfN (algebraMap A C x) = f x := by
    rw [IsScalarTower.algebraMap_apply A B C]
    simp [IsLocalization.lift_eq]
  simpa [IsLocalization.lift_eq] using hL

section ExtendScalars

variable {R : Type*} [CommSemiring R] (M : Submonoid R) (S : Type*) [CommSemiring S]
  [Algebra R S] [IsLocalization M S] {A B : Type*} [Semiring A] [Semiring B]
  [Algebra R A] [Algebra S A] [IsScalarTower R S A]
  [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-- Extending and restricting scalars along a localization `R → S` at a submonoid `M` gives a
canonical equivalence `(A →ₐ[R] B) ≃ (A →ₐ[S] B)`. -/
noncomputable def AlgHom.extendScalarsOfIsLocalizationEquiv : (A →ₐ[R] B) ≃ (A →ₐ[S] B) where
  toFun γ := γ.extendScalarsOfIsLocalization S M
  invFun f := f.restrictScalars R
  left_inv _ := AlgHom.ext fun _ ↦ rfl
  right_inv _ := AlgHom.ext fun _ ↦ rfl

@[simp]
theorem AlgHom.extendScalarsOfIsLocalizationEquiv_apply (γ : A →ₐ[R] B) (x : A) :
    AlgHom.extendScalarsOfIsLocalizationEquiv M S γ x = γ x := by
  rfl

@[simp]
theorem AlgHom.extendScalarsOfIsLocalizationEquiv_symm_apply (f : A →ₐ[S] B) (x : A) :
    (AlgHom.extendScalarsOfIsLocalizationEquiv M S).symm f x = f x := by
  rfl

end ExtendScalars

namespace TauCeti

/-- If every element of `S` divides an element of `T`, the canonical map `S⁻¹A → L` of `A`-algebras
to a localization `L` of `A` at `T`. -/
noncomputable def localizationLift {A : Type*} [CommRing A] {S T : Submonoid A} (L : Type*)
    [CommRing L] [Algebra A L] [IsLocalization T L] (h : S ≤ T.saturation.toSubmonoid) :
    Localization S →ₐ[A] L :=
  IsLocalization.liftAlgHom (M := S) (f := Algebra.ofId A L) fun s ↦
    (IsLocalization.mem_saturation_iff_isUnit_algebraMap T L).1 (h s.property)

/-- The canonical map `S⁻¹A → L` sends `a / s` to an element whose product with `s` is `a`. As `s`
is a unit in `L`, this determines its value. -/
@[simp]
theorem localizationLift_mk'_mul_algebraMap {A : Type*} [CommRing A] {S T : Submonoid A} (L : Type*)
    [CommRing L] [Algebra A L] [IsLocalization T L] (h : S ≤ T.saturation.toSubmonoid)
    (a : A) (s : S) :
    localizationLift L h (IsLocalization.mk' (Localization S) a s) * algebraMap A L s =
      algebraMap A L a := by
  rw [← (localizationLift L h).commutes, ← map_mul, IsLocalization.mk'_spec, AlgHom.commutes]

/-- Let `Cₘ` and `Dₘ` be the localizations of `R`-algebras `C` and `D` at the image of a submonoid
`M` of `R`. A ring map `F : Cₘ →+* Dₘ` extending an injective `R`-algebra map `φ : C →ₐ[R] D` is
injective. -/
theorem IsLocalization.injective_of_apply_algebraMap_eq {R C D Cₘ Dₘ : Type*} [CommRing R]
    [CommRing C] [CommRing D] [CommRing Cₘ] [CommRing Dₘ] [Algebra R C] [Algebra R D]
    [Algebra C Cₘ] [Algebra D Dₘ] (M : Submonoid R)
    [IsLocalization (Algebra.algebraMapSubmonoid C M) Cₘ]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) Dₘ] {φ : C →ₐ[R] D}
    (hφ : Function.Injective φ) {F : Cₘ →+* Dₘ}
    (hF : ∀ c, F (algebraMap C Cₘ c) = algebraMap D Dₘ (φ c)) : Function.Injective F := by
  have : IsLocalization ((Algebra.algebraMapSubmonoid C M).map φ.toRingHom) Dₘ := by
    rw [AlgHom.toRingHom_eq_coe, ← Submonoid.map_coe_toMonoidHom, AlgHom.toRingHom_toMonoidHom,
      Submonoid.map_coe_toMonoidHom, Algebra.algebraMapSubmonoid_map_eq M φ]
    infer_instance
  rw [← IsLocalization.map_unique (M := Algebra.algebraMapSubmonoid C M) (S := Cₘ) (Q := Dₘ)
    (g := φ.toRingHom) (hy := Submonoid.le_comap_map _) F hF]
  exact IsLocalization.map_injective_of_injective _ _ _ hφ

end TauCeti
