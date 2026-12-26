/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Residue classes over a subring

For a subring `R` of a ring `A`, `R.residueClass g x₀` is the class
`x₀ + g R^ι`, where `g` is a unit of `A`. It is the additive coset through `x₀` of the
lattice `R.latticeMultiple g = g R^ι`, so centre independence comes from Mathlib's coset API.
These classes are the domains of local quadratic Gauss integrals.

The set `R.congruentPairs g n` consists of the pairs `(ω₁, ω₂)` of vectors with `ω₁` integral and
`ω₂` in the class of `ω₁`, that is, with `g⁻¹ (ω₁ - ω₂)` integral.

The lattice `g R^ι` is stable under every matrix `M` whose conjugate `g⁻¹ M g` has entries in `R`
(`Subring.mulVec_mem_latticeMultiple`).

## References

The corresponding finite-place constructions are `New.Floors.IntegralPlace.latticeMultiple`
and `New.Floors.IntegralPlace.residueClass` in
`grh/src/Lib/SiegelWeil/OneVector/ResidueClasses.lean` of
[grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC).

`Subring.congruentPairs` is adapted from `New.Floors.IntegralPlace.congruentPairs` in
`src/New/Spanning/Frames/StandardLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped Pointwise

namespace Subring

variable {A ι : Type*} [Ring A] (R : Subring A)

/-- The lattice `g R^ι` of coordinate vectors whose coordinates lie in `g R`. -/
def latticeMultiple (g : Aˣ) : AddSubgroup (ι → A) :=
  AddSubgroup.pi Set.univ fun _ ↦ R.toAddSubgroup.comap (AddMonoidHom.mulLeft (↑g⁻¹ : A))

@[simp]
theorem mem_latticeMultiple (g : Aˣ) (d : ι → A) :
    d ∈ R.latticeMultiple g ↔ ∀ i, (↑g⁻¹ : A) * d i ∈ R := by
  simp [latticeMultiple, AddSubgroup.mem_pi]

open Matrix in
/-- The lattice `g R^ι` is stable under a matrix `M` whose conjugate `g⁻¹ M g` has all its entries
in `R`; over a commutative ring, under every matrix with entries in `R`. -/
theorem mulVec_mem_latticeMultiple [Fintype ι] {g : Aˣ} {M : Matrix ι ι A}
    (hM : ∀ i j, (↑g⁻¹ : A) * M i j * g ∈ R) {d : ι → A} (hd : d ∈ R.latticeMultiple g) :
    M *ᵥ d ∈ R.latticeMultiple g := by
  rw [mem_latticeMultiple] at hd ⊢
  intro i
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  -- each term `g⁻¹ (M i j d j)` is the product of `g⁻¹ M i j g ∈ R` and `g⁻¹ d j ∈ R`
  refine R.sum_mem fun j _ => ?_
  simpa [mul_assoc] using R.mul_mem (hM i j) (hd j)

/-- The class `x₀ + g R^ι`, described by its coordinates. -/
def residueClass (g : Aˣ) (x₀ : ι → A) : Set (ι → A) :=
  {x | ∀ i, (↑g⁻¹ : A) * (x i - x₀ i) ∈ R}

@[simp]
theorem mem_residueClass (g : Aˣ) (x₀ x : ι → A) :
    x ∈ R.residueClass g x₀ ↔ ∀ i, (↑g⁻¹ : A) * (x i - x₀ i) ∈ R := Iff.rfl

/-- Membership in a class is equivalent to an integral displacement. -/
theorem mem_residueClass_iff_exists (g : Aˣ) (x₀ x : ι → A) :
    x ∈ R.residueClass g x₀ ↔ ∃ y : ι → R, x = x₀ + g • (fun i ↦ (y i : A)) := by
  constructor
  · intro hx
    refine ⟨fun i ↦ ⟨_, hx i⟩, ?_⟩
    ext i
    simp [Units.smul_def, ← mul_assoc]
  · rintro ⟨y, rfl⟩
    simp [residueClass, Units.smul_def, ← mul_assoc]

/-- A class is a product of one-dimensional affine images of the subring. -/
theorem residueClass_eq_pi (g : Aˣ) (x₀ : ι → A) :
    R.residueClass g x₀ = Set.pi Set.univ
      (fun i ↦ (fun y : A ↦ x₀ i + g * y) '' (R : Set A)) := by
  ext x
  simp only [mem_residueClass, Set.mem_univ_pi, Set.mem_image]
  constructor
  · intro h i
    refine ⟨_, h i, ?_⟩
    simp [← mul_assoc]
  · intro h i
    obtain ⟨y, hy, hi⟩ := h i
    rw [← hi]
    simpa [← mul_assoc] using hy

/-- A class is the additive coset through its centre of the lattice `g R^ι`. -/
theorem residueClass_eq_vadd (g : Aˣ) (x₀ : ι → A) :
    R.residueClass g x₀ = x₀ +ᵥ ((R.latticeMultiple g : AddSubgroup (ι → A)) : Set (ι → A)) := by
  ext x
  simp [mem_leftAddCoset_iff, neg_add_eq_sub]

/-- Two classes of the same scale agree exactly when their centres are congruent. -/
theorem residueClass_eq_iff (g : Aˣ) (x₀ x₁ : ι → A) :
    R.residueClass g x₁ = R.residueClass g x₀ ↔ x₁ ∈ R.residueClass g x₀ := by
  rw [residueClass_eq_vadd, residueClass_eq_vadd, leftAddCoset_eq_iff, ← neg_mem_iff]
  simp [mem_leftAddCoset_iff, neg_add_eq_sub]

/-- Changing the centre within a class does not change the class. -/
theorem residueClass_eq_of_mem (g : Aˣ) {x₀ x₁ : ι → A}
    (h : x₁ ∈ R.residueClass g x₀) : R.residueClass g x₁ = R.residueClass g x₀ :=
  (R.residueClass_eq_iff g x₀ x₁).2 h

/-- Adding two class members adds their centres. -/
theorem add_mem_residueClass (g : Aˣ) {x₀ y₀ x y : ι → A}
    (hx : x ∈ R.residueClass g x₀) (hy : y ∈ R.residueClass g y₀) :
    x + y ∈ R.residueClass g (x₀ + y₀) := by
  intro i
  convert R.add_mem (hx i) (hy i) using 1
  · dsimp
    noncomm_ring

/-- Negation takes a class to the class with opposite centre. -/
theorem neg_mem_residueClass (g : Aˣ) {x₀ x : ι → A}
    (hx : x ∈ R.residueClass g x₀) : -x ∈ R.residueClass g (-x₀) := by
  intro i
  convert R.neg_mem (hx i) using 1
  · dsimp
    noncomm_ring

/-- Translating a class member by an element of the lattice `g R^ι` stays in the class. -/
theorem add_mem_residueClass_of_mem_latticeMultiple (g : Aˣ) {x₀ x d : ι → A}
    (hx : x ∈ R.residueClass g x₀) (hd : d ∈ R.latticeMultiple g) :
    x + d ∈ R.residueClass g x₀ := by
  intro i
  convert R.add_mem (hx i) ((R.mem_latticeMultiple g d).1 hd i) using 1
  · dsimp
    noncomm_ring

/-- The pairs `(ω₁, ω₂)` of vectors with `ω₁` and `g⁻¹ (ω₁ - ω₂)` integral: pairs of integral
vectors congruent modulo `g`, when the unit `g` is integral. -/
def congruentPairs (g : Aˣ) (n : Type*) : Set ((n → A) × (n → A)) :=
  {ω | (∀ i, ω.1 i ∈ R) ∧ ∀ i, ↑g⁻¹ * (ω.1 i - ω.2 i) ∈ R}

/-- Membership in the set of congruent pairs. -/
@[simp]
theorem mem_congruentPairs {g : Aˣ} {n : Type*} {ω : (n → A) × (n → A)} :
    ω ∈ R.congruentPairs g n ↔ (∀ i, ω.1 i ∈ R) ∧ ∀ i, ↑g⁻¹ * (ω.1 i - ω.2 i) ∈ R := .rfl

/-- The pair `(0, 0)` is congruent. -/
theorem zero_mem_congruentPairs (g : Aˣ) (n : Type*) : 0 ∈ R.congruentPairs g n := by
  simp [R.zero_mem]

end Subring
