/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.Algebra.GroupWithZero.Units.UnitVector
public import TauCeti.RingTheory.BlochGroup.InversionSymbol
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.Algebra.Module.Torsion.Localization

/-!
# The rational pre-Bloch group and its differential

For a field `F`, the *rational pre-Bloch group* is `B₂(F) = ℚ ⊗ P(F)`, with symbols
`[x]₂ = 1 ⊗ [x]` and `[0]₂ = [1]₂ = 0`, and the rationalized unit group is
`U(F) = ℚ ⊗ Fˣ`, with the vector `u(x) = TauCeti.unitVector x` of `x` and `u(0) = 0`. They are
the weight-two and weight-one parts of the polylogarithmic complexes of Goncharov and of
Goncharov–Rudenko, whose weight-two complex is

```text
B₂(F) → Λ²U(F),   δ[x]₂ = (1 − x) ∧ x.
```

This differential `TauCeti.preBloch.rationalDifferential F` is the negative of the
rationalization of the Bloch boundary `TauCeti.preBloch.boundary`, `[x] ↦ x ∧ (1 − x)`, read in
the exterior square over `ℚ`. The weight-three complex continues with
`B₂(F) ⊗ U(F) → Λ³U(F)`, `[x]₂ ⊗ c ↦ (1 − x) ∧ x ∧ c`, which is
`TauCeti.preBloch.rationalDifferentialWedge F`, valued in the third exterior power of `U(F)`. Both
maps are defined, and are functorial, for every commutative ring, with `ℚ ⊗ Aˣ` in place of
`U(F)`; over a field their values on all symbols are expressed through `TauCeti.unitVector`.

Rationally the symbols are odd under inversion, `[x⁻¹]₂ = -[x]₂`, as soon as `F` has at least
four elements, because the inversion symbol `[x] + [x⁻¹]` is killed by two
(`TauCeti.two_nsmul_preBlochInvSymbol`). It holds trivially over the field with two elements,
where `P(F) = 0`, but fails over the field with three elements, where `P(F)` is infinite cyclic
on `[-1] = [(-1)⁻¹]` (`TauCeti.RingTheory.BlochGroup.SmallField`). Since `U(F)` is zero for every
finite field, the relation holds in `B₂(F) ⊗ U(F)` over every field.

## Main definitions

* `TauCeti.preBloch.rationalDifferential A`: the differential `ℚ ⊗ P(A) → Λ²(ℚ ⊗ Aˣ)`,
  `[x]₂ ↦ (1 − x) ∧ x`.
* `TauCeti.preBloch.rationalDifferentialWedge A`: the map
  `(ℚ ⊗ P(A)) ⊗ (ℚ ⊗ Aˣ) → Λ³(ℚ ⊗ Aˣ)`, `[x]₂ ⊗ c ↦ (1 − x) ∧ x ∧ c`.

## Main results

* `TauCeti.one_tmul_preBlochSymbol_inv`: `[x⁻¹]₂ = -[x]₂` when `F` has at least four elements.
* `TauCeti.one_tmul_preBlochSymbol_inv_tmul`: `[x⁻¹]₂ ⊗ c = -[x]₂ ⊗ c` over every field.
* `TauCeti.preBloch.rationalDifferential_one_tmul_of_isUnit`: `δ[x]₂ = (1 − x) ∧ x` for an
  exceptional unit `x`, and `TauCeti.preBloch.rationalDifferential_one_tmul`:
  `δ[x]₂ = u(1 − x) ∧ u(x)` for every element `x` of a field.
* `TauCeti.preBloch.rationalDifferential_comp_baseChange_map`: the differential commutes with
  the maps induced by a ring homomorphism.

## References

* A. B. Goncharov, *Geometry of configurations, polylogarithms, and motivic cohomology*, Adv.
  Math. **114** (1995), (0.1)–(0.3).
* A. B. Goncharov and D. Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on ζ_F(4)*, §1.1, (5)–(6).
-/

public section

noncomputable section

open TensorProduct Additive

namespace TauCeti

variable {F : Type*} [Field F]

/-- Over a field with at least four elements the rational symbols are odd under inversion:
`[x⁻¹]₂ = -[x]₂` in `ℚ ⊗ P(F)`. -/
theorem one_tmul_preBlochSymbol_inv (hF : 4 ≤ ENat.card F) (x : F) :
    (1 : ℚ) ⊗ₜ[ℤ] preBlochSymbol x⁻¹ = -((1 : ℚ) ⊗ₜ[ℤ] preBlochSymbol x) := by
  rw [eq_neg_iff_add_eq_zero, ← tmul_add, add_comm,
    ← preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv]
  have h : (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] preBlochInvSymbol x) = 0 := by
    rw [ofNat_smul_eq_nsmul ℚ 2, ← tmul_smul, two_nsmul_preBlochInvSymbol hF, tmul_zero]
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- Over every field, `[x⁻¹]₂ ⊗ c = -([x]₂ ⊗ c)` in `B₂(F) ⊗ U(F)`, with `B₂(F) = ℚ ⊗ P(F)` and
`U(F) = ℚ ⊗ Fˣ`. For at least four elements this is `TauCeti.one_tmul_preBlochSymbol_inv`; for
fewer, `Fˣ` is finite, so `U(F)` is zero. -/
theorem one_tmul_preBlochSymbol_inv_tmul (x : F) (c : ℚ ⊗[ℤ] Additive Fˣ) :
    ((1 : ℚ) ⊗ₜ[ℤ] preBlochSymbol x⁻¹) ⊗ₜ[ℚ] c = -(((1 : ℚ) ⊗ₜ[ℤ] preBlochSymbol x) ⊗ₜ[ℚ] c) := by
  by_cases hF : 4 ≤ ENat.card F
  · rw [one_tmul_preBlochSymbol_inv hF, neg_tmul]
  have : Finite F := ENat.card_lt_top.1 ((not_le.1 hF).trans (by decide))
  have : Subsingleton (ℚ ⊗[ℤ] Additive Fˣ) :=
    isAddTorsion_iff_subsingleton_rat_tensorProduct.1 isAddTorsion_of_finite
  rw [Subsingleton.elim c 0, tmul_zero, tmul_zero, neg_zero]

namespace preBloch

section CommRing

variable {A B : Type*} [CommRing A] [CommRing B]

variable (A) in
/-- The biadditive map `(a, b) ↦ (1 ⊗ b) ∧ (1 ⊗ a)` from `Aˣ` into `Λ²(ℚ ⊗ Aˣ)`. -/
private def wedgeSwap : Additive Aˣ →ₗ[ℤ] Additive Aˣ →ₗ[ℤ] ⋀[ℚ]^2 (ℚ ⊗[ℤ] Additive Aˣ) :=
  LinearMap.mk₂ ℤ (fun a b ↦ exteriorPower.ιMulti ℚ 2 ![(1 : ℚ) ⊗ₜ b, (1 : ℚ) ⊗ₜ a])
    (fun a a' b ↦ by rw [tmul_add, exteriorPower.ιMulti_two_add_right])
    (fun n a b ↦ by
      rw [tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, exteriorPower.ιMulti_two_smul_right]
      exact Int.cast_smul_eq_zsmul ℚ (M := ⋀[ℚ]^2 (ℚ ⊗[ℤ] Additive Aˣ)) n _)
    (fun a b b' ↦ by rw [tmul_add, exteriorPower.ιMulti_two_add_left])
    (fun n a b ↦ by
      rw [tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, exteriorPower.ιMulti_two_smul_left]
      exact Int.cast_smul_eq_zsmul ℚ (M := ⋀[ℚ]^2 (ℚ ⊗[ℤ] Additive Aˣ)) n _)

private theorem wedgeSwap_apply (a b : Additive Aˣ) :
    wedgeSwap A a b = exteriorPower.ιMulti ℚ 2 ![(1 : ℚ) ⊗ₜ b, (1 : ℚ) ⊗ₜ a] :=
  (rfl)

variable (A) in
/-- The map `a ∧ b ↦ (1 ⊗ b) ∧ (1 ⊗ a)` from `antisymSquare ℤ (Additive Aˣ)` into
`Λ²(ℚ ⊗ Aˣ)`. -/
private def wedgeSwapLift : antisymSquare ℤ (Additive Aˣ) →ₗ[ℤ] ⋀[ℚ]^2 (ℚ ⊗[ℤ] Additive Aˣ) :=
  antisymSquare.lift (wedgeSwap A) fun a b ↦ by
    rw [wedgeSwap_apply, wedgeSwap_apply, exteriorPower.ιMulti_two_swap, neg_add_cancel]

private theorem wedgeSwapLift_mk (a b : Additive Aˣ) :
    wedgeSwapLift A (antisymSquare.mk ℤ _ a b) =
      exteriorPower.ιMulti ℚ 2 ![(1 : ℚ) ⊗ₜ b, (1 : ℚ) ⊗ₜ a] :=
  antisymSquare.lift_mk _ _ _ _

variable (A) in
/-- The **differential of the rational pre-Bloch group**
`δ : ℚ ⊗ P(A) → Λ²(ℚ ⊗ Aˣ)`, `[x]₂ ↦ (1 − x) ∧ x` on the symbols of exceptional units
(`TauCeti.preBloch.rationalDifferential_one_tmul_of_isUnit`). It is the negative of the Bloch
boundary `TauCeti.preBloch.boundary`, `[x] ↦ x ∧ (1 − x)`, after rationalization and projection
to the exterior square. For a field `F` it is the differential `B₂(F) → Λ²U(F)` of the
weight-two polylogarithmic complex, `[x]₂ ↦ u(1 − x) ∧ u(x)` for every `x`
(`TauCeti.preBloch.rationalDifferential_one_tmul`). -/
def rationalDifferential : ℚ ⊗[ℤ] preBloch A →ₗ[ℚ] ⋀[ℚ]^2 (ℚ ⊗[ℤ] Additive Aˣ) :=
  LinearMap.liftBaseChange ℚ (wedgeSwapLift A ∘ₗ (boundary A).toIntLinearMap)

/-- `δ[x]₂ = (1 − x) ∧ x` for an exceptional unit `x`. -/
theorem rationalDifferential_one_tmul_of_isUnit {x : A} (hx : IsUnit x) (hx1 : IsUnit (1 - x)) :
    rationalDifferential A ((1 : ℚ) ⊗ₜ preBlochSymbol x) =
      exteriorPower.ιMulti ℚ 2 ![(1 : ℚ) ⊗ₜ ofMul hx1.unit, (1 : ℚ) ⊗ₜ ofMul hx.unit] := by
  simp [rationalDifferential, boundary_preBlochSymbol hx hx1, wedgeSwapLift_mk]

/-- **Functoriality.** The differential commutes with the maps induced by a ring homomorphism
`f : A →+* B` on the rational pre-Bloch groups and on `Λ²(ℚ ⊗ Aˣ)`. -/
theorem rationalDifferential_comp_baseChange_map (f : A →+* B) :
    rationalDifferential B ∘ₗ (map f).toIntLinearMap.baseChange ℚ =
      exteriorPower.map 2
          ((MonoidHom.toAdditive (Units.map (f : A →* B))).toIntLinearMap.baseChange ℚ) ∘ₗ
        rationalDifferential A := by
  -- The wedge-swap map commutes with the maps induced on units.
  have hsq : wedgeSwapLift B ∘ₗ
        antisymSquare.map (MonoidHom.toAdditive (Units.map (f : A →* B))).toIntLinearMap =
      (exteriorPower.map 2 ((MonoidHom.toAdditive
        (Units.map (f : A →* B))).toIntLinearMap.baseChange ℚ)).restrictScalars ℤ ∘ₗ
        wedgeSwapLift A :=
    antisymSquare.ext fun a b ↦ by
      rw [LinearMap.comp_apply, antisymSquare.map_mk, LinearMap.comp_apply, wedgeSwapLift_mk,
        wedgeSwapLift_mk, LinearMap.restrictScalars_apply, exteriorPower.map_apply_ιMulti_two]
      simp
  refine AlgebraTensorModule.curry_injective (LinearMap.ext_ring (LinearMap.ext fun p ↦ ?_))
  simpa [rationalDifferential, boundary_map] using LinearMap.congr_fun hsq (boundary A p)

variable (A) in
/-- The map `(ℚ ⊗ P(A)) ⊗ (ℚ ⊗ Aˣ) → Λ³(ℚ ⊗ Aˣ)`, `[x]₂ ⊗ c ↦ (1 − x) ∧ x ∧ c`
(`TauCeti.preBloch.coe_rationalDifferentialWedge_tmul`): the differential
`TauCeti.preBloch.rationalDifferential` on the first factor followed by the wedge product with
the second. For a field `F` it is the second differential `B₂(F) ⊗ U(F) → Λ³U(F)` of the
weight-three polylogarithmic complex. -/
def rationalDifferentialWedge :
    (ℚ ⊗[ℤ] preBloch A) ⊗[ℚ] (ℚ ⊗[ℤ] Additive Aˣ) →ₗ[ℚ] ⋀[ℚ]^3 (ℚ ⊗[ℤ] Additive Aˣ) :=
  LinearMap.codRestrict _ (TensorProduct.lift ((LinearMap.mul ℚ _).compl₁₂
      ((⋀[ℚ]^2 (ℚ ⊗[ℤ] Additive Aˣ)).subtype ∘ₗ rationalDifferential A) (ExteriorAlgebra.ι ℚ)))
    fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul b c =>
        have hc : ExteriorAlgebra.ι ℚ c ∈ ⋀[ℚ]^1 (ℚ ⊗[ℤ] Additive Aˣ) := by
          simpa only [pow_one] using LinearMap.mem_range_self (ExteriorAlgebra.ι ℚ) c
        exact SetLike.mul_mem_graded (rationalDifferential A b).property hc
      | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The wedge `δb ∧ c` for the generator `b ⊗ c`, as a product in the exterior algebra. -/
@[simp]
theorem coe_rationalDifferentialWedge_tmul (b : ℚ ⊗[ℤ] preBloch A) (c : ℚ ⊗[ℤ] Additive Aˣ) :
    (rationalDifferentialWedge A (b ⊗ₜ c) : ExteriorAlgebra ℚ (ℚ ⊗[ℤ] Additive Aˣ)) =
      (rationalDifferential A b : ExteriorAlgebra ℚ (ℚ ⊗[ℤ] Additive Aˣ)) *
        ExteriorAlgebra.ι ℚ c := by
  simp [rationalDifferentialWedge]

end CommRing

section Field

/-- `δ[x]₂ = u(1 − x) ∧ u(x)` for every `x ∈ F`, the vector of `0` being `0`; at `x = 0` and
`x = 1` both sides vanish. -/
@[simp]
theorem rationalDifferential_one_tmul (x : F) :
    rationalDifferential F ((1 : ℚ) ⊗ₜ preBlochSymbol x) =
      exteriorPower.ιMulti ℚ 2 ![unitVector (1 - x), unitVector x] := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [AlternatingMap.map_coord_zero _ (1 : Fin 2)]
  rcases eq_or_ne (1 - x) 0 with hx1 | hx1
  · obtain rfl : x = 1 := (sub_eq_zero.1 hx1).symm
    simp
  simp [rationalDifferential, boundary_preBlochSymbol_mk0 hx hx1, wedgeSwapLift_mk,
    unitVector_of_ne_zero hx, unitVector_of_ne_zero hx1]

/-- `δ([x]₂ ⊗ c) = u(1 − x) ∧ u(x) ∧ c` for every `x ∈ F`. -/
theorem rationalDifferentialWedge_one_tmul_tmul (x : F) (c : ℚ ⊗[ℤ] Additive Fˣ) :
    rationalDifferentialWedge F (((1 : ℚ) ⊗ₜ preBlochSymbol x) ⊗ₜ c) =
      exteriorPower.ιMulti ℚ 3 ![unitVector (1 - x), unitVector x, c] := by
  ext1
  simp [ExteriorAlgebra.ιMulti_apply, mul_assoc]

end Field

end preBloch

end TauCeti
