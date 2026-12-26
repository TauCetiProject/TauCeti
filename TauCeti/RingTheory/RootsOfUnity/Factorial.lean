/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Units.Hom
public import TauCeti.GroupTheory.Divisible.FactorialRoots

/-!
# Coherent systems of factorial roots of unity

For a commutative monoid `M`, a *coherent system of factorial roots of unity* is a family of units
`σ : ℕ → Mˣ` such that `σᵢ` is a `(i + 1)!`-th root of unity and `σⱼ ^ ((j + 1)! / (i + 1)!) = σᵢ`
for `i ≤ j`. Equivalently, `σ₀ = 1` and `σ_{i+1} ^ (i + 2) = σᵢ` for every `i`. These families form
a subgroup `TauCeti.factorialRootsOfUnity M` of the pointwise group `ℕ → Mˣ`, commutative since
`M` is.

For a commutative ring `B`, these are the `B`-valued points of the diagonalizable group
`lim μ_n = lim μ_{(i+1)!}`: the coherence equations are the transitions of the tower
`… → μ_{(i+2)!} → μ_{(i+1)!} → …`, and an individual family of `(i + 1)!`-th roots of unity need
not be coherent. The group structure is pointwise multiplication of units. A monoid homomorphism
`φ` from `M` to `N` maps coherent systems to coherent systems
(`TauCeti.restrictFactorialRootsOfUnity`), functorially in `φ`.

## Main definitions

* `TauCeti.factorialRootsOfUnity M`: the subgroup of coherent systems of factorial roots of unity
  in `ℕ → Mˣ`.
* `TauCeti.restrictFactorialRootsOfUnity φ`: the group homomorphism induced by a monoid
  homomorphism `φ` from `M` to `N`, applying `Units.map φ` at every level.

## Main results

* `TauCeti.mem_factorialRootsOfUnity_iff`: the defining form `σ₀ = 1` and
  `σ_{i+1} ^ (i + 2) = σᵢ`.
* `TauCeti.mem_factorialRootsOfUnity_iff_pow`: the displayed form, every `σᵢ` is a
  `(i + 1)!`-th root of unity and `σⱼ ^ ((j + 1)! / (i + 1)!) = σᵢ` for `i ≤ j`.
* `TauCeti.factorialRootsOfUnity.pow_succ_factorial_eq_one`,
  `TauCeti.factorialRootsOfUnity.pow_succ_factorial_div_succ_factorial_eq`: these equations for a
  member.
* `TauCeti.factorialRootsOfUnity.pow_succ_factorial_sub_one_eq_inv`: `σᵢ ^ ((i + 1)! - 1) = σᵢ⁻¹`.
* `TauCeti.restrictFactorialRootsOfUnity_eq_id`, `TauCeti.restrictFactorialRootsOfUnity_id`,
  `TauCeti.restrictFactorialRootsOfUnity_comp`: functoriality, for arbitrary classes of monoid
  homomorphisms.

## References

* M. Talpo, A. Vistoli, *Infinite root stacks and quasi-coherent sheaves on logarithmic
  schemes*, Proc. Lond. Math. Soc. (3) 116 (2018), arXiv:1410.1164, §3.1: the group scheme
  `lim μ_n`, the Cartier dual of `ℚ/ℤ`, whose points are coherent systems of roots of unity.
-/

public section

open Nat

namespace TauCeti

variable {M N P : Type*} [CommMonoid M] [CommMonoid N] [CommMonoid P]

variable (M) in
/-- The subgroup of coherent systems of factorial roots of unity in `M`: the families of units
`σ : ℕ → Mˣ` with `σ₀ = 1` and `σ_{i+1} ^ (i + 2) = σᵢ`, so that `σᵢ` is a `(i + 1)!`-th root of
unity and `σⱼ ^ ((j + 1)! / (i + 1)!) = σᵢ` for `i ≤ j`
(`TauCeti.mem_factorialRootsOfUnity_iff_pow`). For a commutative ring `M` these are the `M`-valued
points of the diagonalizable group `lim μ_n`; the group law is pointwise. -/
def factorialRootsOfUnity : Subgroup (ℕ → Mˣ) where
  carrier := {σ | σ 0 = 1 ∧ ∀ i, σ (i + 1) ^ (i + 2) = σ i}
  one_mem' := ⟨rfl, fun _ => one_pow _⟩
  mul_mem' := fun ⟨ha0, ha⟩ ⟨hb0, hb⟩ =>
    ⟨by simp [ha0, hb0], fun i => by simp only [Pi.mul_apply, mul_pow, ha, hb]⟩
  inv_mem' := fun ⟨ha0, ha⟩ => ⟨by simp [ha0], fun i => by simp only [Pi.inv_apply, inv_pow, ha]⟩

/-- A family of units is a coherent system of factorial roots of unity if and only if `σ₀ = 1`
and `σ_{i+1} ^ (i + 2) = σᵢ` for every `i`. -/
@[simp]
theorem mem_factorialRootsOfUnity_iff {σ : ℕ → Mˣ} :
    σ ∈ factorialRootsOfUnity M ↔ σ 0 = 1 ∧ ∀ i, σ (i + 1) ^ (i + 2) = σ i :=
  Iff.rfl

namespace factorialRootsOfUnity

variable {σ : ℕ → Mˣ}

/-- In a coherent system of factorial roots of unity, `σ₀ = 1`. -/
theorem apply_zero (hσ : σ ∈ factorialRootsOfUnity M) : σ 0 = 1 :=
  hσ.1

/-- In a coherent system of factorial roots of unity, `σ_{i+1} ^ (i + 2) = σᵢ`. -/
theorem succ_pow (hσ : σ ∈ factorialRootsOfUnity M) (i : ℕ) : σ (i + 1) ^ (i + 2) = σ i :=
  hσ.2 i

/-- Every member `σᵢ` of a coherent system of factorial roots of unity is a `(i + 1)!`-th root of
unity. -/
theorem pow_succ_factorial_eq_one (hσ : σ ∈ factorialRootsOfUnity M) (i : ℕ) :
    σ i ^ (i + 1)! = 1 :=
  pow_succ_factorial_eq hσ.1 hσ.2 i

/-- The members of a coherent system of factorial roots of unity are compatible:
`σⱼ ^ ((j + 1)! / (i + 1)!) = σᵢ` for `i ≤ j`. -/
theorem pow_succ_factorial_div_succ_factorial_eq (hσ : σ ∈ factorialRootsOfUnity M) {i j : ℕ}
    (h : i ≤ j) : σ j ^ ((j + 1)! / (i + 1)!) = σ i :=
  TauCeti.pow_succ_factorial_div_succ_factorial_eq hσ.2 h

/-- In a coherent system of factorial roots of unity, `σᵢ ^ ((i + 1)! - 1)` is the inverse of
`σᵢ`. -/
theorem pow_succ_factorial_sub_one_eq_inv (hσ : σ ∈ factorialRootsOfUnity M) (i : ℕ) :
    σ i ^ ((i + 1)! - 1) = (σ i)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel (factorial_pos _),
    pow_succ_factorial_eq_one hσ]

end factorialRootsOfUnity

/-- A family of units is a coherent system of factorial roots of unity if and only if every `σᵢ` is
a `(i + 1)!`-th root of unity and `σⱼ ^ ((j + 1)! / (i + 1)!) = σᵢ` for every `i ≤ j`. Both
conditions are needed: over `ℤ`, the family with `σ₁ = -1` and `σᵢ = 1` otherwise satisfies the
first but not the second. -/
theorem mem_factorialRootsOfUnity_iff_pow {σ : ℕ → Mˣ} :
    σ ∈ factorialRootsOfUnity M ↔
      (∀ i, σ i ^ (i + 1)! = 1) ∧ ∀ i j, i ≤ j → σ j ^ ((j + 1)! / (i + 1)!) = σ i := by
  refine ⟨fun hσ => ⟨factorialRootsOfUnity.pow_succ_factorial_eq_one hσ,
    fun _ _ => factorialRootsOfUnity.pow_succ_factorial_div_succ_factorial_eq hσ⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩
  · simpa using h1 0
  · intro i
    simpa [factorial_succ (i + 1), Nat.mul_div_cancel _ (factorial_pos (i + 1))] using
      h2 i (i + 1) (Nat.le_succ i)

section Restrict

variable {F : Type*} [FunLike F M N] [MonoidHomClass F M N]

/-- The coherent system of factorial roots of unity induced by a monoid homomorphism `φ` from `M`
to `N`, applying `Units.map φ` at every level, as a group homomorphism. -/
def restrictFactorialRootsOfUnity (φ : F) :
    factorialRootsOfUnity M →* factorialRootsOfUnity N where
  toFun σ := ⟨fun i => Units.map (φ : M →* N) (σ.val i), by
    simp [mem_factorialRootsOfUnity_iff, ← map_pow, factorialRootsOfUnity.succ_pow σ.prop,
      factorialRootsOfUnity.apply_zero σ.prop]⟩
  map_one' := Subtype.ext <| funext fun _ => map_one (Units.map (φ : M →* N))
  map_mul' _ _ := Subtype.ext <| funext fun _ => map_mul (Units.map (φ : M →* N)) _ _

/-- The units of the coherent system induced by `φ` are `Units.map φ σᵢ`. -/
@[simp]
theorem restrictFactorialRootsOfUnity_apply (φ : F) (σ : factorialRootsOfUnity M) (i : ℕ) :
    (restrictFactorialRootsOfUnity φ σ).val i = Units.map (φ : M →* N) (σ.val i) := by
  simp [restrictFactorialRootsOfUnity]

/-- The underlying values of the coherent system induced by `φ` are `φ σᵢ`. -/
theorem restrictFactorialRootsOfUnity_coe_apply (φ : F) (σ : factorialRootsOfUnity M) (i : ℕ) :
    ((restrictFactorialRootsOfUnity φ σ).val i : N) = φ (σ.val i) := by
  simp

/-- The coherent systems induced by a composite are induced in two steps. -/
theorem restrictFactorialRootsOfUnity_comp {G : Type*} [FunLike G N P] [MonoidHomClass G N P]
    (φ : F) (ψ : G) :
    restrictFactorialRootsOfUnity ((ψ : N →* P).comp φ) =
      (restrictFactorialRootsOfUnity ψ).comp (restrictFactorialRootsOfUnity φ) :=
  MonoidHom.ext fun _ => Subtype.ext <| funext fun _ => Units.ext <| by simp

end Restrict

/-- A monoid homomorphism acting as the identity, such as `MonoidHom.id`, `RingHom.id` or
`AlgHom.id`, induces the identity on coherent systems. -/
theorem restrictFactorialRootsOfUnity_eq_id {F : Type*} [FunLike F M M] [MonoidHomClass F M M]
    (φ : F) (hφ : ∀ x, φ x = x) : restrictFactorialRootsOfUnity φ = MonoidHom.id _ :=
  MonoidHom.ext fun _ => Subtype.ext <| funext fun _ => Units.ext <| by simp [hφ]

/-- The identity homomorphism induces the identity on coherent systems. -/
@[simp]
theorem restrictFactorialRootsOfUnity_id :
    restrictFactorialRootsOfUnity (MonoidHom.id M) = MonoidHom.id _ :=
  restrictFactorialRootsOfUnity_eq_id _ fun _ => rfl

end TauCeti
