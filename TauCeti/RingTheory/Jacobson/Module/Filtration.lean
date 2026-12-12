/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Radical

/-!
# The descending radical filtration of a module

Each step takes the module Jacobson radical of the preceding submodule and maps it
into the ambient module. The construction works for modules over arbitrary rings.

## Main definition

* `TauCeti.radicalPower`: the iterated module Jacobson radical in the ambient module.

## Main result

* `LinearMap.map_radicalPower_le`: semilinear maps over a surjective scalar homomorphism
  preserve the filtration.
-/

public section

namespace TauCeti

universe u v

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

/-- The iterated module radical as a submodule of the original module. -/
noncomputable def radicalPower : ℕ → Submodule R M
  | 0 => ⊤
  | n + 1 => (Module.jacobson R (radicalPower n)).map (radicalPower n).subtype

@[simp] theorem radicalPower_zero : radicalPower R M 0 = ⊤ := by
  rw [radicalPower]

/-- A successor term is the module radical of its predecessor, inside the ambient module. -/
theorem radicalPower_succ (n : ℕ) :
    radicalPower R M (n + 1) =
      (Module.jacobson R (radicalPower R M n)).map (radicalPower R M n).subtype := by
  rw [radicalPower]

/-- A vector is in the next radical term exactly when its lift to the preceding term
belongs to that term's Jacobson radical. -/
theorem mem_radicalPower_succ_iff {n : ℕ} {x : M} :
    x ∈ radicalPower R M (n + 1) ↔
      ∃ hx : x ∈ radicalPower R M n,
        (⟨x, hx⟩ : radicalPower R M n) ∈ Module.jacobson R (radicalPower R M n) := by
  rw [radicalPower_succ]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, hxrad⟩
    exact ⟨⟨x, hx⟩, hxrad, rfl⟩

/-- Viewed from inside the preceding term, a successor term is its module Jacobson radical. -/
@[simp] theorem comap_radicalPower_succ (n : ℕ) :
    (radicalPower R M (n + 1)).comap (radicalPower R M n).subtype =
      Module.jacobson R (radicalPower R M n) := by
  rw [radicalPower_succ, Submodule.comap_map_eq_of_injective
    (radicalPower R M n).subtype_injective]

/-- Successive powers form a descending chain even when the module has infinite length. -/
theorem radicalPower_succ_le (n : ℕ) : radicalPower R M (n + 1) ≤ radicalPower R M n := by
  rw [radicalPower_succ]
  exact Submodule.map_subtype_le _ _

/-- Increasing the index gives a smaller radical term in any module. -/
theorem radicalPower_antitone : Antitone (radicalPower R M) :=
  antitone_nat_of_succ_le (radicalPower_succ_le R M)

/-- The first power is the native Jacobson radical of the ambient module. -/
@[simp] theorem radicalPower_one : radicalPower R M 1 = Module.jacobson R M := by
  rw [radicalPower_succ, radicalPower_zero]
  have hmap : (⊤ : Submodule R M).subtype =
      (Submodule.topEquiv (R := R) (M := M)).toLinearMap := by
    ext x
    rfl
  rw [hmap]
  exact Module.map_jacobson_of_bijective Submodule.topEquiv.bijective

end TauCeti

namespace LinearMap

open TauCeti

/-- The map from a submodule to its image agrees with the original semilinear map after
including the submodule and its image into their ambient modules. -/
theorem subtype_comp_submoduleMap {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
    {σ : R →+* S} [RingHomSurjective σ] (f : M →ₛₗ[σ] N) (p : Submodule R M) :
    (p.map f).subtype.comp (f.submoduleMap p) = f.comp p.subtype := by
  ext x
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.submoduleMap_coe_apply]

/-- The image of a successor term is obtained by mapping the preceding term's Jacobson
radical into the image of that term and then including it into the target module. -/
theorem map_radicalPower_succ {R S M N : Type*} [Ring R] [Semiring S]
    [AddCommGroup M] [AddCommMonoid N] [Module R M] [Module S N]
    {σ : R →+* S} [RingHomSurjective σ] (f : M →ₛₗ[σ] N) (n : ℕ) :
    (radicalPower R M (n + 1)).map f =
      ((Module.jacobson R (radicalPower R M n)).map
        (f.submoduleMap (radicalPower R M n))).map ((radicalPower R M n).map f).subtype := by
  rw [radicalPower_succ, ← Submodule.map_comp, ← f.subtype_comp_submoduleMap,
    Submodule.map_comp]

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module S N] {σ : R →+* S} [RingHomSurjective σ]

/-- A semilinear map over a surjective scalar homomorphism preserves the radical filtration. -/
theorem map_radicalPower_le (f : M →ₛₗ[σ] N) (n : ℕ) :
    (radicalPower R M n).map f ≤ radicalPower S N n := by
  induction n with
  | zero =>
    rw [radicalPower_zero]
    exact le_top
  | succ n ih =>
    rw [f.map_radicalPower_succ, radicalPower_succ]
    let U := radicalPower R M n
    let V := radicalPower S N n
    calc
      _ ≤ (Module.jacobson S (U.map f)).map (U.map f).subtype :=
        Submodule.map_mono (Module.map_jacobson_le _)
      _ = ((Module.jacobson S (U.map f)).map (Submodule.inclusion ih)).map V.subtype := by
        rw [← Submodule.map_comp, Submodule.subtype_comp_inclusion]
      _ ≤ _ := Submodule.map_mono (Module.map_jacobson_le _)

end LinearMap
