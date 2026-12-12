/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Ideal.Maps

/-!
# Localizations in a tower of algebras

Let `A → B → S` be a tower of commutative semirings and `M` a submonoid of `A`.

Going up, if `S` is a localization of `A` at `M` and `B → S` is injective (for instance, `B` is an
`A`-subalgebra of `S`), then `S` is also the localization of `B` at the image of `M`: inverting `M`
in `B` changes nothing beyond `S`. In particular, for the localization away from an element `a`,
the induced map `A_a → B_a` is bijective. This applies to the affine charts `A[I/a] ⊆ A_a` of a
blowup, which become `A_a` again after inverting `a`.

Going down, if `S` is a localization of `B` at the image of `M`, then `S` is already a localization
of `A` at `M` if and only if every element of `B` is pushed into the image of `A` by some element
of `M` and any two elements of `A` with the same image in `B` are equalized by some element of `M`.
When `A` is a commutative ring and `A → B` is surjective, this simplifies to asking that every
element of `ker (A → B)` be annihilated by some element of `M`.

## Main results

* `IsLocalization.isLocalization_algebraMapSubmonoid_of_injective`: `S` is the localization of
  `B` at the image of `M`.
* `IsLocalization.Away.bijective_awayMap_of_injective`: for `S` a localization away from `a`,
  the map `Localization.awayMap (algebraMap A B) a : A_a → B_a` is bijective.
* `IsLocalization.Away.bijective_awayMap_iff`: for `φ : B → C` and a localization `L` of `C` away
  from `φ b`, the map `awayMap φ b : B_b → C_{φ b}` is bijective exactly when `L` is also a
  localization of `B` away from `b`.
* `IsLocalization.iff_of_isLocalization_algebraMapSubmonoid`: characterization of when a
  localization `S` of `B` at the image of `M` is already a localization of `A` at `M`.
* `IsLocalization.iff_exists_mul_eq_zero_of_surjective`: for a surjective map `A → B` out of a
  commutative ring, a localization `S` of `B` at the image of `M` is a localization of `A` at `M`
  if and only if every element of `ker (A → B)` is annihilated by some element of `M`.
-/

public section

namespace IsLocalization

section Intermediate

variable {A B S : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring S] [Algebra A B]
  [Algebra B S] [Algebra A S] [IsScalarTower A B S]

/-- **An intermediate ring of a localization.** If `S` is a localization of `A` at `M` and the
map `B → S` from an intermediate `A`-algebra `B` is injective, then `S` is the localization of
`B` at the image of `M`. -/
theorem isLocalization_algebraMapSubmonoid_of_injective (M : Submonoid A) [IsLocalization M S]
    (h : Function.Injective (algebraMap B S)) :
    IsLocalization (Algebra.algebraMapSubmonoid B M) S where
  map_units := by
    rintro ⟨_, m, hm, rfl⟩
    simpa [← IsScalarTower.algebraMap_apply] using map_units S ⟨m, hm⟩
  surj z := by
    obtain ⟨⟨r, m⟩, hz⟩ := surj M z
    exact ⟨⟨algebraMap A B r, ⟨_, Algebra.mem_algebraMapSubmonoid_of_mem m⟩⟩,
      by simpa [← IsScalarTower.algebraMap_apply] using hz⟩
  exists_of_eq hxy := ⟨1, by simpa using h hxy⟩

/-- **Inverting `a` in an intermediate ring of `A_a`.** If `S` is a localization of `A` away
from `a` and the map `B → S` from an intermediate `A`-algebra `B` is injective, then the induced
map `A_a → B_a` of localizations away from `a` is bijective. -/
theorem Away.bijective_awayMap_of_injective (a : A) [IsLocalization.Away a S]
    (h : Function.Injective (algebraMap B S)) :
    Function.Bijective (Localization.awayMap (algebraMap A B) a) := by
  have : IsLocalization.Away (algebraMap A B a) S := by
    simpa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using
      isLocalization_algebraMapSubmonoid_of_injective (Submonoid.powers a) h
  -- `A_a → B_a → S` is a map of localizations of `A` at `a`, and `B_a → S` is an isomorphism.
  let e₂ := algEquiv (Submonoid.powers (algebraMap A B a)) (Localization.Away (algebraMap A B a)) S
  have hbij := IsLocalization.bijective (Submonoid.powers a)
    ((e₂ : Localization.Away (algebraMap A B a) →+* S).comp
      (Localization.awayMap (algebraMap A B) a))
    (RingHom.ext fun r ↦ by
      simp [Localization.awayMap, Away.map, map_eq, IsScalarTower.algebraMap_apply A B S])
  exact (Function.Bijective.of_comp_iff' e₂.bijective _).mp hbij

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

/-- Let `φ : B → C` be a ring homomorphism, `b : B`, and `L` a localization of `C` away from `φ b`
whose `B`-algebra structure is the composite `B → C → L`. Then `awayMap φ b : B_b → C_{φ b}` is
bijective if and only if `L` is also a localization of `B` away from `b`. -/
theorem Away.bijective_awayMap_iff {B C L : Type*} [CommRing B] [CommRing C] [CommRing L]
    [Algebra B L] [Algebra C L] (φ : B →+* C) (b : B)
    (hφ : (algebraMap C L).comp φ = algebraMap B L) [IsLocalization.Away (φ b) L] :
    Function.Bijective (Localization.awayMap φ b) ↔ IsLocalization.Away b L := by
  let eC := algEquiv (.powers (φ b)) (Localization.Away (φ b)) L
  -- `awayMap φ b` followed by `eC` is compatible with the maps from `B`.
  have hcomm (x : B) : eC (Localization.awayMap φ b (algebraMap B _ x)) = algebraMap B L x := by
    simp [Localization.awayMap, Away.map, map_eq, eC, ← hφ]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact isLocalization_of_algEquiv (.powers b) (AlgEquiv.ofCommutes
      (e := (RingEquiv.ofBijective _ h).trans eC.toRingEquiv) hcomm)
  · let eB := algEquiv (.powers b) (Localization.Away b) L
    have : Localization.awayMap φ b = (eC.symm : L →+* _).comp (eB : _ →+* L) :=
      ringHom_ext (.powers b) <| RingHom.ext fun x ↦ by
        simp [eB, eC.symm_apply_eq.mpr (hcomm x).symm]
    rw [this, RingHom.coe_comp]
    exact eC.symm.bijective.comp eB.bijective

end IsLocalization
