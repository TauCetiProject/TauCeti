/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.Algebra.Algebra.Units.Action
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The roots of unity are preserved by an action by monoid endomorphisms

A monoid `G` acting on `Mˣ` by monoid endomorphisms preserves `ζ ^ n = 1`, so the subgroup
`rootsOfUnity n M` is `G`-stable and inherits the action. This file records that stability and
installs the inherited `MulDistribMulAction`.

The intended instance is the absolute Galois group acting on `μₙ ⊆ (Kˢ)ˣ`, where the action is in
general nontrivial and is exactly what the Kummer isomorphism depends on; the statement needs
nothing about fields, so it is proved for an arbitrary action by monoid endomorphisms.

## Main results

* `TauCeti.smul_mem_rootsOfUnity`: `rootsOfUnity n M` is stable under the action.
* `TauCeti.rootsOfUnity.mulDistribMulAction`: the inherited action on `rootsOfUnity n M`.
* `TauCeti.rootsOfUnity.map_smul_of_isCyclic`: every homomorphism from `rootsOfUnity n M` to
  `rootsOfUnity m M` is equivariant when `rootsOfUnity n M` is cyclic.
* `TauCeti.smul_mul_inv_mem_rootsOfUnity_of_smul_pow_eq`: if `g` fixes `αⁿ`, then `g(α) / α` is an
  `n`th root of unity.
* `TauCeti.smul_mul_inv_mem_rootsOfUnity`: for a commutative semiring `K` and a commutative
  `K`-algebra `L`, if the `n`th power of a unit `α` of `L` comes from a unit of `K`, then `g(α) / α`
  is an `n`th root of unity for every `K`-algebra automorphism `g`.
-/

public section

namespace TauCeti

variable {G M : Type*} [Monoid G] [CommMonoid M] [MulDistribMulAction G Mˣ] (n : ℕ)

variable {n} in
/-- An action by monoid endomorphisms preserves the `n`-th roots of unity. -/
theorem smul_mem_rootsOfUnity (g : G) {ζ : Mˣ} (hζ : ζ ∈ rootsOfUnity n M) :
    g • ζ ∈ rootsOfUnity n M := by
  simp_all [mem_rootsOfUnity, ← smul_pow']

/-- The action of `G` on `rootsOfUnity n M` inherited from its action on `Mˣ`. -/
instance rootsOfUnity.mulDistribMulAction : MulDistribMulAction G (rootsOfUnity n M) where
  smul g ζ := ⟨g • (ζ : Mˣ), smul_mem_rootsOfUnity g ζ.property⟩
  one_smul _ := Subtype.ext (one_smul G _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_mul _ _ _ := Subtype.ext (smul_mul' _ _ _)
  smul_one _ := Subtype.ext (smul_one _)

@[simp, norm_cast]
theorem rootsOfUnity.coe_smul (g : G) (ζ : rootsOfUnity n M) :
    ((g • ζ : rootsOfUnity n M) : Mˣ) = g • (ζ : Mˣ) :=
  rfl

variable {n} in
/-- **Every homomorphism `μₙ → μₘ` is equivariant** when `μₙ` is cyclic: an element of `G` then acts
on `μₙ` as a power map, and the values of the homomorphism are `n`-th roots of unity. -/
theorem rootsOfUnity.map_smul_of_isCyclic {m : ℕ} [IsCyclic (rootsOfUnity n M)]
    (φ : rootsOfUnity n M →* rootsOfUnity m M) (g : G) (x : rootsOfUnity n M) :
    φ (g • x) = g • φ x := by
  obtain ⟨k, hk⟩ := (MulDistribMulAction.toMonoidHom (rootsOfUnity n M) g).map_cyclic
  simp only [MulDistribMulAction.toMonoidHom_apply] at hk
  have hx : ((φ x : rootsOfUnity m M) : Mˣ) ∈ rootsOfUnity n M := by
    rw [mem_rootsOfUnity, ← Subgroup.coe_pow, ← map_pow, rootsOfUnity.pow_eq_one, map_one,
      Subgroup.coe_one]
  refine Subtype.ext ?_
  rw [hk, map_zpow, Subgroup.coe_zpow, rootsOfUnity.coe_smul]
  exact (congrArg Subtype.val (hk ⟨_, hx⟩)).symm

variable {n} in
/-- The ratio `g(α) / α` is an `n`th root of unity when `g` fixes `αⁿ`. -/
theorem smul_mul_inv_mem_rootsOfUnity_of_smul_pow_eq {g : G} {α : Mˣ}
    (h : g • α ^ n = α ^ n) : g • α * α⁻¹ ∈ rootsOfUnity n M := by
  rw [mem_rootsOfUnity, mul_pow, ← smul_pow', inv_pow, h, mul_inv_cancel]

/-- **The Kummer ratio is an `n`th root of unity**: if `αⁿ` is the image of a base unit,
then every algebra automorphism `g` fixes `αⁿ`, so `(g α / α)ⁿ = 1`. -/
theorem smul_mul_inv_mem_rootsOfUnity {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {n : ℕ} {a : Kˣ} {α : Lˣ}
    (hα : α ^ n = Units.map (algebraMap K L).toMonoidHom a)
    (g : L ≃ₐ[K] L) : g • α * α⁻¹ ∈ rootsOfUnity n L := by
  apply smul_mul_inv_mem_rootsOfUnity_of_smul_pow_eq
  rw [hα, RingHom.toMonoidHom_eq_coe, AlgEquiv.smul_units_map_algebraMap]

end TauCeti
