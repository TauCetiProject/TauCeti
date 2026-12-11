/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RootsOfUnity.TateModule

import TauCeti.GroupTheory.Divisible.Rat

/-!
# The Tate module of the roots of unity as homomorphisms from `ℚ/ℤ`

For a commutative monoid `E`, the character of rational exponents
`TauCeti.PrimeToPTateModule.ratChar E` sends a point `(ζ_n)_n` of the Tate module
`lim_{n ≥ 1} μ_n(E) = TauCeti.PrimeToPTateModule 1 E` to the homomorphism `ℚ → Eˣ`,
`k / n ↦ ζ_n ^ k`, which sends `1` to `1`, and it is injective
(`TauCeti.PrimeToPTateModule.ratChar_injective`). Conversely, for a homomorphism `χ : ℚ → Eˣ`
with `χ 1 = 1`, the values `χ (1 / n)` are compatible roots of unity. So the Tate module of the
roots of unity is the group `Hom(ℚ/ℤ, Eˣ)` of homomorphisms `ℚ → Eˣ` trivial at `1`.

## Main definitions

* `TauCeti.PrimeToPTateModule.ratCharEquiv E`: the isomorphism, given by `ratChar`, from
  `lim_{n ≥ 1} μ_n(E)` onto the kernel of evaluation at `1` on `Multiplicative ℚ →* Eˣ`; its
  inverse sends `χ` to `(χ (1 / n))_n`.

## Main results

* `TauCeti.PrimeToPTateModule.coe_proj_ratCharEquiv_symm_apply`: the level-`n` component of the
  point attached to `χ` is `χ (1 / n)`.
* `TauCeti.PrimeToPTateModule.range_ratChar`, `TauCeti.PrimeToPTateModule.mem_range_ratChar`: the
  characters of rational exponents are exactly the homomorphisms `Multiplicative ℚ →* Eˣ` sending
  `1` to `1`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

noncomputable section

open Multiplicative

namespace TauCeti.PrimeToPTateModule

variable {E : Type*} [CommMonoid E]

variable (E) in
/-- The point `(χ (1 / n))_n` of the Tate module `lim_n μ_n(E)` attached to a homomorphism
`χ : Multiplicative ℚ →* Eˣ` with `χ 1 = 1`. -/
private def ofRatChar :
    (MonoidHom.eval (ofAdd (1 : ℚ)) : (Multiplicative ℚ →* Eˣ) →* Eˣ).ker →*
      PrimeToPTateModule 1 E :=
  lift (fun m ↦ ((MonoidHom.eval (ofAdd ((m : ℕ) : ℚ)⁻¹)).comp
      (MonoidHom.eval (ofAdd (1 : ℚ)) : (Multiplicative ℚ →* Eˣ) →* Eˣ).ker.subtype).codRestrict
        (rootsOfUnity m E) fun χ ↦ by
          -- The value `χ (1 / m)` is an `m`-th root of unity since `χ 1 = 1`.
          rw [MonoidHom.comp_apply, MonoidHom.eval_apply_apply, Subgroup.coe_subtype,
            mem_rootsOfUnity]
          exact pow_apply_inv_natCast_eq_one
            ((MonoidHom.eval_apply_apply _ _).symm.trans (MonoidHom.mem_ker.mp χ.property)) m)
    fun m _ χ h ↦ by
      simp only [MonoidHom.codRestrict_apply, MonoidHom.comp_apply, MonoidHom.eval_apply_apply,
        Subgroup.coe_subtype]
      exact χ.val.apply_inv_natCast_pow_div m.property.1 h

/-- The level-`m` component of `ofRatChar E χ` is `χ (1 / m)`. -/
private theorem coe_proj_ofRatChar
    (χ : (MonoidHom.eval (ofAdd (1 : ℚ)) : (Multiplicative ℚ →* Eˣ) →* Eˣ).ker)
    (m : {m : ℕ // m ≠ 0 ∧ m.Coprime 1}) :
    (proj m (ofRatChar E χ) : Eˣ) = χ.val (ofAdd ((m : ℕ) : ℚ)⁻¹) := by
  rw [ofRatChar, proj_lift, MonoidHom.codRestrict_apply, Subtype.coe_mk, MonoidHom.comp_apply,
    MonoidHom.eval_apply_apply, Subgroup.coe_subtype]

/-- The character of rational exponents of `ofRatChar E χ` is `χ`. -/
private theorem ratChar_ofRatChar
    (χ : (MonoidHom.eval (ofAdd (1 : ℚ)) : (Multiplicative ℚ →* Eˣ) →* Eˣ).ker) :
    ratChar E (ofRatChar E χ) = χ.val :=
  MonoidHom.ext_rat_inv_factorial fun n ↦
    (ratChar_ofAdd_inv_natCast (ofRatChar E χ)
      ⟨n.factorial, n.factorial_ne_zero, Nat.coprime_one_right _⟩).trans (coe_proj_ofRatChar χ _)

variable (E) in
/-- **The Tate module of the roots of unity is `Hom(ℚ/ℤ, Eˣ)`.** The character of rational
exponents is an isomorphism from `lim_{n ≥ 1} μ_n(E)` onto the group of homomorphisms
`Multiplicative ℚ →* Eˣ` sending `1` to `1`. Its inverse sends `χ` to the point `(χ (1 / n))_n`
(`TauCeti.PrimeToPTateModule.coe_proj_ratCharEquiv_symm_apply`). -/
def ratCharEquiv :
    PrimeToPTateModule 1 E ≃*
      (MonoidHom.eval (ofAdd (1 : ℚ)) : (Multiplicative ℚ →* Eˣ) →* Eˣ).ker :=
  MonoidHom.toMulEquiv
    ((ratChar E).codRestrict _ fun x ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.eval_apply_apply, ← Int.cast_one, ratChar_ofAdd_intCast])
    (ofRatChar E)
    -- `ratChar` is injective, so the left inverse follows from the right inverse.
    (MonoidHom.ext fun x ↦ ratChar_injective <| by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, ratChar_ofRatChar,
        MonoidHom.codRestrict_apply, Subtype.coe_mk])
    (MonoidHom.ext fun χ ↦ Subtype.ext <| by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, MonoidHom.codRestrict_apply, Subtype.coe_mk,
        ratChar_ofRatChar])

/-- `ratCharEquiv E x` is the character of rational exponents of `x`. -/
@[simp]
theorem coe_ratCharEquiv_apply (x : PrimeToPTateModule 1 E) :
    (ratCharEquiv E x : Multiplicative ℚ →* Eˣ) = ratChar E x := by
  rw [ratCharEquiv, MonoidHom.toMulEquiv_apply, MonoidHom.codRestrict_apply, Subtype.coe_mk]

/-- The level-`n` component of the point of `lim_n μ_n(E)` attached to `χ` is `χ (1 / n)`. -/
@[simp]
theorem coe_proj_ratCharEquiv_symm_apply
    (χ : (MonoidHom.eval (ofAdd (1 : ℚ)) : (Multiplicative ℚ →* Eˣ) →* Eˣ).ker)
    (n : {m : ℕ // m ≠ 0 ∧ m.Coprime 1}) :
    (proj n ((ratCharEquiv E).symm χ) : Eˣ) = χ.val (ofAdd ((n : ℕ) : ℚ)⁻¹) := by
  rw [ratCharEquiv, MonoidHom.toMulEquiv_symm_apply, coe_proj_ofRatChar]

/-- The characters of rational exponents of the points of `lim_n μ_n(E)` are exactly the
homomorphisms `Multiplicative ℚ →* Eˣ` sending `1` to `1`. -/
theorem range_ratChar :
    (ratChar E).range = (MonoidHom.eval (ofAdd (1 : ℚ)) : (Multiplicative ℚ →* Eˣ) →* Eˣ).ker := by
  -- `ratChar E` is the inclusion of the kernel composed with the isomorphism `ratCharEquiv E`.
  have h : ratChar E = (MonoidHom.eval (ofAdd (1 : ℚ)) :
      (Multiplicative ℚ →* Eˣ) →* Eˣ).ker.subtype.comp (ratCharEquiv E).toMonoidHom :=
    MonoidHom.ext fun x ↦ (coe_ratCharEquiv_apply x).symm
  rw [h, MonoidHom.range_comp,
    MonoidHom.range_eq_top_of_surjective (ratCharEquiv E).toMonoidHom (ratCharEquiv E).surjective,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- A homomorphism `χ : Multiplicative ℚ →* Eˣ` is the character of rational exponents of a point
of `lim_n μ_n(E)` if and only if `χ 1 = 1`. -/
theorem mem_range_ratChar {χ : Multiplicative ℚ →* Eˣ} :
    χ ∈ (ratChar E).range ↔ χ (ofAdd (1 : ℚ)) = 1 := by
  rw [range_ratChar, MonoidHom.mem_ker, MonoidHom.eval_apply_apply]

/-- `TauCeti.PrimeToPTateModule.mem_range_ratChar` in the form that `simp` reaches from
`χ ∈ (ratChar E).range` by `MonoidHom.mem_range`. -/
@[simp]
theorem exists_ratChar_eq_iff {χ : Multiplicative ℚ →* Eˣ} :
    (∃ x, ratChar E x = χ) ↔ χ (ofAdd (1 : ℚ)) = 1 := by
  rw [← MonoidHom.mem_range, mem_range_ratChar]

end TauCeti.PrimeToPTateModule
