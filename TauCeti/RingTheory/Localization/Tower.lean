/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Localizations in a tower of algebras

Given a submonoid `M` of a commutative semiring `R` and a localization `S` of `R` at `M`, a
compatible ring homomorphism `f : S →+* Q` is bijective if and only if `Q` is also a localization
of `R` at `M` (`IsLocalization.bijective_iff`), completing Mathlib's `IsLocalization.bijective`.
Consequently, for a ring homomorphism `φ : B →+* C` and submonoids `M` of `B` and `N` of `C` with
`M ≤ N.comap φ`, the induced map `IsLocalization.map T φ hMN : S →+* T` between arbitrary
localizations is bijective if and only if any localization `L` of `C` at `N` (with the compatible
`B`-algebra structure) is also a localization of `B` at `M` (`IsLocalization.map_bijective_iff`,
and `IsLocalization.Away.map_bijective_iff` for away localizations).

Now let `A → B → S` be a tower of commutative semirings and `M` a submonoid of `A`. Going up, if
`S` is a localization of `A` at `M`, then `S` is also a localization of `B` at the image of `M` if
and only if any two elements of `B` with the same image in `S` are equalized by the image of some
element of `M` (`IsLocalization.isLocalization_algebraMapSubmonoid_iff`). In particular, when
`B → S` is injective (for instance, `B` is an `A`-subalgebra of `S`), inverting `M` in `B` changes
nothing beyond `S`, so the induced map `S₁ →+* S₂` between arbitrary localizations of `A` at `M`
and of `B` at the image of `M` is bijective
(`IsLocalization.map_bijective_of_injective_algebraMap_localization`, and
`IsLocalization.Away.map_bijective_of_injective_algebraMap_localization` for localizations away
from an element `a`). This applies to the affine charts `A[I/a] ⊆ A_a` of a blowup, which become
`A_a` again after inverting `a`.

Going down, if `S` is a localization of `B` at the image of `M`, then `S` is already a localization
of `A` at `M` if and only if every element of `B` is pushed into the image of `A` by some element
of `M` and any two elements of `A` with the same image in `B` are equalized by some element of `M`.
When `A` is a commutative ring and `A → B` is surjective, this simplifies to asking that every
element of `ker (A → B)` be annihilated by some element of `M`.

## Main results

* `IsLocalization.bijective_iff`: for a localization `S` of `R` at `M`, a compatible ring
  homomorphism `S →+* Q` is bijective if and only if `Q` is a localization of `R` at `M`.
* `IsLocalization.map_bijective_iff` and `IsLocalization.Away.map_bijective_iff`: for `φ : B →+* C`
  carrying `M` into `N`, the induced map `S →+* T` between localizations is bijective if and only
  if a localization `L` of `C` at `N` is also a localization of `B` at `M`.
* `IsLocalization.isLocalization_algebraMapSubmonoid_iff` and
  `IsLocalization.isLocalization_algebraMapSubmonoid_of_injective`: characterization of when a
  localization `S` of `A` at `M` is also a localization of `B` at the image of `M`, and the
  injective special case.
* `IsLocalization.map_bijective_of_injective_algebraMap_localization` and
  `IsLocalization.Away.map_bijective_of_injective_algebraMap_localization`: for `S` a localization
  of `A` at `M` (or away from `a`) and `B → S` injective, the induced map between arbitrary
  localizations of `A` and `B` is bijective.
* `IsLocalization.iff_of_isLocalization_algebraMapSubmonoid`: characterization of when a
  localization `S` of `B` at the image of `M` is already a localization of `A` at `M`.
* `IsLocalization.iff_exists_mul_eq_zero_of_surjective`: for a surjective map `A → B` out of a
  commutative ring, a localization `S` of `B` at the image of `M` is a localization of `A` at `M`
  if and only if every element of `ker (A → B)` is annihilated by some element of `M`.
-/

public section

namespace IsLocalization

/-- Let `S` be a localization of `R` at `M`, and let `f : S →+* Q` be a ring homomorphism
compatible with the `R`-algebra structures on `S` and `Q`. Then `f` is bijective if and only if
`Q` is also a localization of `R` at `M`. -/
protected theorem bijective_iff {R S Q : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring Q]
    [Algebra R S] [Algebra R Q] (M : Submonoid R) [IsLocalization M S]
    (f : S →+* Q) (hf : f.comp (algebraMap R S) = algebraMap R Q) :
    Function.Bijective f ↔ IsLocalization M Q :=
  ⟨fun h ↦ isLocalization_of_algEquiv M
    (AlgEquiv.ofCommutes (RingEquiv.ofBijective f h) (RingHom.congr_fun hf)),
   fun _ ↦ IsLocalization.bijective M f hf⟩

/-- Let `φ : B →+* C` be a ring homomorphism, `M` and `N` submonoids of `B` and `C` with
`φ(M) ⊆ N`, `S` a localization of `B` at `M`, and `T`, `L` localizations of `C` at `N` where `L`
carries a `B`-algebra structure compatible with `φ`. Then the induced map
`IsLocalization.map T φ hMN : S →+* T` is bijective if and only if `L` is also a localization of
`B` at `M`. -/
theorem map_bijective_iff {B C S T L : Type*} [CommSemiring B] [CommSemiring C]
    [CommSemiring S] [CommSemiring T] [CommSemiring L] [Algebra B S] [Algebra C T]
    [Algebra B L] [Algebra C L] {M : Submonoid B} {N : Submonoid C}
    [IsLocalization M S] [IsLocalization N T] [IsLocalization N L]
    (φ : B →+* C) (hMN : M ≤ N.comap φ)
    (hφ : (algebraMap C L).comp φ = algebraMap B L) :
    Function.Bijective (map (M := M) (S := S) (T := N) T φ hMN) ↔ IsLocalization M L := by
  let eC : T ≃ₐ[C] L := algEquiv N T L
  rw [← eC.bijective.of_comp_iff' (map T φ hMN)]
  exact IsLocalization.bijective_iff M ((eC : T →+* L).comp (map T φ hMN)) <| RingHom.ext fun x ↦ by
    simp [eC, ← hφ]

/-- Let `φ : B →+* C` be a ring homomorphism, `b : B`, `S` a localization of `B` away from `b`,
and `T`, `L` localizations of `C` away from `φ b`, where `L` carries a `B`-algebra structure
compatible with `φ`. Then the induced map `IsLocalization.Away.map S T φ b : S →+* T` is
bijective if and only if `L` is also a localization of `B` away from `b`. -/
theorem Away.map_bijective_iff {B C S T L : Type*} [CommSemiring B] [CommSemiring C]
    [CommSemiring S] [CommSemiring T] [CommSemiring L] [Algebra B S] [Algebra C T]
    [Algebra B L] [Algebra C L] (φ : B →+* C) (b : B)
    (hφ : (algebraMap C L).comp φ = algebraMap B L) [IsLocalization.Away b S]
    [IsLocalization.Away (φ b) T] [IsLocalization.Away (φ b) L] :
    Function.Bijective (Away.map S T φ b) ↔ IsLocalization.Away b L := by
  rw [Away.map]
  exact IsLocalization.map_bijective_iff (M := .powers b) (N := .powers (φ b)) φ _ hφ

section Intermediate

variable {A B S : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring S] [Algebra A B]
  [Algebra B S] [Algebra A S] [IsScalarTower A B S]

/-- **Going up in a tower of algebras.** If `S` is a localization of `A` at `M`, then `S` is also
a localization of an intermediate `A`-algebra `B` at the image of `M` if and only if any two
elements of `B` with the same image in `S` are equalized by the image of some element of `M`. -/
theorem isLocalization_algebraMapSubmonoid_iff (M : Submonoid A) [IsLocalization M S] :
    IsLocalization (Algebra.algebraMapSubmonoid B M) S ↔
      ∀ x y : B, algebraMap B S x = algebraMap B S y →
        ∃ m ∈ M, algebraMap A B m * x = algebraMap A B m * y := by
  refine ⟨fun _ x y hxy ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨⟨_, m, hm, rfl⟩, hmxy⟩ := exists_of_eq (M := Algebra.algebraMapSubmonoid B M) hxy
    exact ⟨m, hm, hmxy⟩
  · exact
      { map_units := by
          rintro ⟨_, m, hm, rfl⟩
          simpa [← IsScalarTower.algebraMap_apply] using map_units S ⟨m, hm⟩
        surj z := by
          obtain ⟨⟨r, m⟩, hz⟩ := surj M z
          exact ⟨⟨algebraMap A B r, ⟨_, Algebra.mem_algebraMapSubmonoid_of_mem m⟩⟩,
            by simpa [← IsScalarTower.algebraMap_apply] using hz⟩
        exists_of_eq hxy := by
          obtain ⟨m, hm, hmxy⟩ := heq _ _ hxy
          exact ⟨⟨_, m, hm, rfl⟩, hmxy⟩ }

/-- **An intermediate ring of a localization.** If `S` is a localization of `A` at `M` and the
map `B → S` from an intermediate `A`-algebra `B` is injective, then `S` is the localization of
`B` at the image of `M`. -/
theorem isLocalization_algebraMapSubmonoid_of_injective (M : Submonoid A) [IsLocalization M S]
    (h : Function.Injective (algebraMap B S)) :
    IsLocalization (Algebra.algebraMapSubmonoid B M) S :=
  (isLocalization_algebraMapSubmonoid_iff M).mpr fun _ _ hxy ↦ ⟨1, M.one_mem, by simp [h hxy]⟩

/-- **Inverting `M` in an intermediate ring of `M⁻¹ A`.** If `S` is a localization of `A` at `M`
and the map `B → S` from an intermediate `A`-algebra `B` is injective, then the induced map
`S₁ →+* S₂` between arbitrary localizations of `A` at `M` and of `B` at the image of `M` is
bijective. -/
theorem map_bijective_of_injective_algebraMap_localization {S₁ S₂ : Type*} [CommSemiring S₁]
    [CommSemiring S₂] [Algebra A S₁] [Algebra B S₂] (M : Submonoid A) [IsLocalization M S]
    [IsLocalization M S₁] [IsLocalization (Algebra.algebraMapSubmonoid B M) S₂]
    (h : Function.Injective (algebraMap B S)) :
    Function.Bijective (map (M := M) (S := S₁) (T := Algebra.algebraMapSubmonoid B M) S₂
      (algebraMap A B) (Submonoid.le_comap_map M)) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid B M) S :=
    isLocalization_algebraMapSubmonoid_of_injective M h
  exact (map_bijective_iff (S := S₁) (T := S₂) (L := S) (N := Algebra.algebraMapSubmonoid B M)
    (algebraMap A B) (Submonoid.le_comap_map M) (IsScalarTower.algebraMap_eq A B S).symm).mpr ‹_›

/-- **Inverting `a` in an intermediate ring of `A_a`.** If `S` is a localization of `A` away
from `a` and the map `B → S` from an intermediate `A`-algebra `B` is injective, then the induced
map `S₁ →+* S₂` between arbitrary localizations of `A` away from `a` and of `B` away from the image
of `a` is bijective. -/
theorem Away.map_bijective_of_injective_algebraMap_localization {S₁ S₂ : Type*} [CommSemiring S₁]
    [CommSemiring S₂] [Algebra A S₁] [Algebra B S₂] (a : A) [IsLocalization.Away a S]
    [IsLocalization.Away a S₁] [IsLocalization.Away (algebraMap A B a) S₂]
    (h : Function.Injective (algebraMap B S)) :
    Function.Bijective (Away.map S₁ S₂ (algebraMap A B) a) := by
  simpa only [funext (Away.map_eq_map (algebraMap A B) a S₁ S₂), Algebra.algebraMapSubmonoid] using
    IsLocalization.map_bijective_of_injective_algebraMap_localization
      (S := S) (S₁ := S₁) (S₂ := S₂) (.powers a) h

/-- **Descending a localization along an algebra map.** If `S` is a localization of `B` at the
image of a submonoid `M` of `A`, then `S` is already a localization of `A` at `M` if and only if
every element of `B` is pushed into the image of `A` by some element of `M`, and any two elements
of `A` with the same image in `B` are equalized by some element of `M`. -/
theorem iff_of_isLocalization_algebraMapSubmonoid (M : Submonoid A)
    [IsLocalization (Algebra.algebraMapSubmonoid B M) S] :
    IsLocalization M S ↔
      (∀ b : B, ∃ m ∈ M, ∃ a : A, algebraMap A B m * b = algebraMap A B a) ∧
      (∀ x y : A, algebraMap A B x = algebraMap A B y → ∃ m ∈ M, m * x = m * y) := by
  constructor
  · intro _
    refine ⟨fun b ↦ ?_, fun x y h ↦ ?_⟩
    · obtain ⟨⟨a, m⟩, hb⟩ := surj M (algebraMap B S b)
      have h' : algebraMap B S (b * algebraMap A B m) = algebraMap B S (algebraMap A B a) := by
        simpa [map_mul, ← IsScalarTower.algebraMap_apply] using hb
      obtain ⟨⟨_, k, hk, rfl⟩, hbm⟩ :=
        exists_of_eq (M := Algebra.algebraMapSubmonoid B M) h'
      refine ⟨k * m, M.mul_mem hk m.property, k * a, ?_⟩
      simpa [map_mul, mul_assoc, mul_left_comm, mul_comm] using hbm
    · have h' : algebraMap A S x = algebraMap A S y := by
        simpa only [← IsScalarTower.algebraMap_apply] using congrArg (algebraMap B S) h
      obtain ⟨m, hm⟩ := exists_of_eq (M := M) h'
      exact ⟨m, m.property, hm⟩
  · rintro ⟨hsurj, heq⟩
    exact
      { map_units m := by
          rw [IsScalarTower.algebraMap_apply A B S]
          exact map_units S ⟨algebraMap A B m, Algebra.mem_algebraMapSubmonoid_of_mem m⟩
        surj s := by
          obtain ⟨⟨b, _, m, hm, rfl⟩, hs⟩ := surj (Algebra.algebraMapSubmonoid B M) s
          obtain ⟨k, hk, a, ha⟩ := hsurj b
          refine ⟨⟨a, k * m, M.mul_mem hk hm⟩, ?_⟩
          have ha' := congrArg (algebraMap B S) ha
          simp only [map_mul, ← IsScalarTower.algebraMap_apply] at hs ha' ⊢
          rw [mul_left_comm, hs, ha']
        exists_of_eq {x y} h := by
          simp only [IsScalarTower.algebraMap_apply A B S] at h
          obtain ⟨⟨_, m, hm, rfl⟩, hxy⟩ := exists_of_eq (M := Algebra.algebraMapSubmonoid B M) h
          simp only [← map_mul] at hxy
          obtain ⟨k, hk, hkxy⟩ := heq (m * x) (m * y) hxy
          exact ⟨⟨k * m, M.mul_mem hk hm⟩, by simpa [mul_assoc] using hkxy⟩ }

end Intermediate

/-- If `A → B` is a surjective algebra map from a commutative ring `A` and `S` is a localization
of `B` at the image of `M`, then `S` is a localization of `A` at `M` if and only if every element
of `ker (A → B)` is annihilated by some element of `M`. -/
theorem iff_exists_mul_eq_zero_of_surjective {A B S : Type*} [CommRing A] [CommSemiring B]
    [CommSemiring S] [Algebra A B] [Algebra B S] [Algebra A S] [IsScalarTower A B S]
    (M : Submonoid A) [IsLocalization (Algebra.algebraMapSubmonoid B M) S]
    (hAB : Function.Surjective (algebraMap A B)) :
    IsLocalization M S ↔ ∀ x ∈ RingHom.ker (algebraMap A B), ∃ m ∈ M, m * x = 0 := by
  rw [iff_of_isLocalization_algebraMapSubmonoid (B := B) M]
  refine ⟨fun ⟨_, heq⟩ x hx ↦ ?_, fun hker ↦ ⟨fun b ↦ ?_, fun x y hxy ↦ ?_⟩⟩
  · simpa using heq x 0 (by simpa using hx)
  · obtain ⟨a, rfl⟩ := hAB b
    exact ⟨1, M.one_mem, a, by simp⟩
  · obtain ⟨m, hm, hmx⟩ := hker (x - y) ((RingHom.sub_mem_ker_iff_eq _).mpr hxy)
    exact ⟨m, hm, sub_eq_zero.mp (by rwa [← mul_sub])⟩

end IsLocalization
