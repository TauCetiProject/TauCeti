/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Prismatic.Nygaard

/-!
# The image ring and the images of divided Frobenius

The zeroth graded image is a subring of the reduction isomorphic to the quotient by
the first Nygaard step. The higher graded images are modules over this subring. A
lift of the generator through Frobenius makes these images an increasing filtration.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal

variable {B : Type*} [CommRing B] (φ : B →+* B) {d : B} (hd : IsRegular d)

/-- The coefficient ring of the image filtration, the image of Frobenius modulo `d`. -/
abbrev imageRing (d : B) : Subring (B ⧸ span {d}) :=
  ((Ideal.Quotient.mk (span {d})).comp φ).range

/-- The coefficient ring identifies with the quotient by the first Nygaard step.
This identification does not require the generator to be regular. -/
noncomputable def quotientFilOneEquivImageRing (d : B) :
    B ⧸ fil φ (span {d}) 1 ≃+* imageRing φ d :=
  let f := (Ideal.Quotient.mk (span {d})).comp φ
  (quotEquivOfEq (show fil φ (span {d}) 1 = RingHom.ker f by
    ext x
    rw [fil_one, mem_comap, RingHom.mem_ker, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem])).trans f.quotientKerEquivRange

/-- Under the identification with `B / Fil¹`, the class of `x` acts through `φ x` modulo `d`. -/
@[simp] theorem quotientFilOneEquivImageRing_mk (d x : B) :
    (quotientFilOneEquivImageRing φ d (Ideal.Quotient.mk _ x) : B ⧸ span {d}) =
      Ideal.Quotient.mk _ (φ x) := by
  rfl

/-- The degree-`i` image of graded divided Frobenius as a module over the degree-zero ring. -/
noncomputable def dividedImage (i : ℕ) : Submodule (imageRing φ d) (B ⧸ span {d}) where
  carrier := Set.range (grDividedFrobenius φ hd i)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  smul_mem' := by
    rintro ⟨_, r, rfl⟩ _ ⟨a, rfl⟩
    exact ⟨r • a, (grDividedFrobenius φ hd i).map_smulₛₗ r a⟩

variable {φ hd}

/-- The underlying set of a step of the image filtration. -/
theorem mem_dividedImage {i : ℕ} {x : B ⧸ span {d}} :
    x ∈ dividedImage φ hd i ↔ x ∈ Set.range (grDividedFrobenius φ hd i) := Iff.rfl

/-- The image in degree zero consists of Frobenius images modulo `d`. -/
@[simp] theorem mem_dividedImage_zero {x : B ⧸ span {d}} :
    x ∈ dividedImage φ hd 0 ↔ x ∈ imageRing φ d := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [grDividedFrobenius_mk, dividedFrobenius_zero_apply]
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Submodule.Quotient.mk ⟨x, by simp⟩, ?_⟩
    rw [grDividedFrobenius_mk, dividedFrobenius_zero_apply]
    rfl

/-- The filtration by images is multiplicative. -/
theorem mul_mem_dividedImage {i j : ℕ} {x y : B ⧸ span {d}}
    (hx : x ∈ dividedImage φ hd i) (hy : y ∈ dividedImage φ hd j) :
    x * y ∈ dividedImage φ hd (i + j) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  refine ⟨Submodule.Quotient.mk ⟨a * b, mul_mem_fil a.property b.property⟩, ?_⟩
  rw [grDividedFrobenius_mk, grDividedFrobenius_mk, grDividedFrobenius_mk,
    dividedFrobenius_mul, Ideal.Quotient.mk_eq_mk, map_mul]
  rfl

/-- If `d` lifts through `φ`, the filtration by images is increasing. -/
theorem monotone_dividedImage {e : B} (he : φ e = d) : Monotone (dividedImage φ hd) := by
  have h : 1 ∈ dividedImage φ hd 1 := by
    rw [← map_one (Ideal.Quotient.mk (span {d})), mem_dividedImage,
      mk_mem_range_grDividedFrobenius_iff]
    exact ⟨e, by simp [he]⟩
  apply monotone_nat_of_le_succ
  intro i x hx
  simpa using mul_mem_dividedImage hx h

end TauCeti.Prismatic.Nygaard
