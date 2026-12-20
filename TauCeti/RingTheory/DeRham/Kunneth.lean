/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Localization
public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic
public import TauCeti.RingTheory.DeRham.Pullback
public import TauCeti.RingTheory.Kaehler.Pushout
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The Künneth formula for differential forms

Let `B` and `C` be `A`-algebras and `D = B ⊗[A] C` their pushout, given as any commutative square
satisfying `Algebra.IsPushout A B C D`. The differential forms of `D` over `A` decompose by
bidegree:

`Ωⁿ_(D/A) ≃ ⨁_(i ≤ n) Ωⁱ_(B/A) ⊗[A] Ω^(n - i)_(C/A)`,

the summand `Ωⁱ_(B/A) ⊗[A] Ω^(n - i)_(C/A)` being embedded by the *Künneth map*
`α ⊗ β ↦ α ∧ β`, the wedge product of the pullbacks of `α` and `β` along `B → D` and `C → D`.
The Künneth map intertwines the de Rham differential with the signed differential
`d(α ⊗ β) = dα ⊗ β + (-1)ⁱ α ⊗ dβ` of the tensor product of the two de Rham complexes. No
flatness, smoothness or finiteness hypothesis is needed; in particular this holds for polynomial
algebras, where `D` is again a polynomial algebra in the disjoint union of the variables.

The equivalence is the composite of three identifications. The differentials of a pushout split
as `Ω[D⁄A] ≃ Ω[D⁄C] × Ω[D⁄B]` (`KaehlerDifferential.prodEquivOfIsPushout`). The exterior powers of
a product decompose as `⋀ⁿ (M × N) ≃ ⨁ᵢ ⋀ⁱ M ⊗ ⋀ⁿ⁻ⁱ N`
(`TauCeti.exteriorPower.prodEquivTensor`). Finally `Ω[D⁄C]` and `Ω[D⁄B]` are the base changes of
`Ω[B⁄A]` and `Ω[C⁄A]` to `D`, hence so are their exterior powers, and a tensor product over `D` of
base changes from `B` and from `C` is the tensor product over `A`
(`IsBaseChange.tensorEquivOfIsPushout`).

## Main definitions

* `TauCeti.DeRham.kunnethMap A B C D p q n h`: the `A`-linear Künneth map
  `Ωᵖ_(B/A) ⊗[A] Ω^q_(C/A) → Ωⁿ_(D/A)` for `p + q = n`, defined for any `A`-algebra `D` under `B`
  and `C`.
* `TauCeti.DeRham.kunnethEquiv A B C D n`: for a pushout, the `A`-linear equivalence
  `⨁_(i ≤ n) Ωⁱ_(B/A) ⊗[A] Ω^(n - i)_(C/A) ≃ Ωⁿ_(D/A)`.

## Main results

* `TauCeti.DeRham.coe_kunnethMap_tmul`: the Künneth map sends `α ⊗ β` to the product of the
  pullbacks of `α` and `β`.
* `TauCeti.DeRham.coe_d_kunnethMap`: the Künneth map commutes with the differentials, with the
  Koszul sign `(-1)ᵖ`.
* `TauCeti.DeRham.zeroEquiv_kunnethMap_tmul`: in degree zero it is the multiplication
  `b ⊗ c ↦ b c`.
* `TauCeti.DeRham.kunnethEquiv_lof`: the Künneth equivalence restricts to the Künneth map on each
  summand.

## References

* B. Bhatt, *p-adic derived de Rham cohomology*, arXiv:1204.6560, proof of Proposition 2.7.
* The Stacks Project, Section 10.131, the module of differentials of a tensor product.
-/

public section

noncomputable section

namespace TauCeti.DeRham

open _root_.KaehlerDifferential TensorProduct
open scoped _root_.DirectSum

variable (A B C D : Type*) [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
  [IsScalarTower A B D] [IsScalarTower A C D]

/-- The **Künneth map** `Ωᵖ_(B/A) ⊗[A] Ω^q_(C/A) → Ωⁿ_(D/A)`, `p + q = n`, into the forms of an
algebra `D` receiving `B` and `C`: it sends `α ⊗ β` to the wedge product of the pullbacks of `α`
and `β` to `D` (`coe_kunnethMap_tmul`). -/
def kunnethMap (p q n : ℕ) (h : p + q = n) :
    Forms A B p ⊗[A] Forms A C q →ₗ[A] Forms A D n :=
  ((LinearEquiv.ofEq (⋀[D]^(p + q) Ω[D⁄A]) (⋀[D]^n Ω[D⁄A]) (by rw [h])).toLinearMap
    |>.restrictScalars A) ∘ₗ
    TensorProduct.lift (((exteriorPower.wedge D Ω[D⁄A] p q).restrictScalars₁₂ A A).compl₁₂
      (pullbackLinear (IsScalarTower.toAlgHom A B D) p)
      (pullbackLinear (IsScalarTower.toAlgHom A C D) q))

variable {A B C D}

/-- The Künneth map sends `α ⊗ β` to the product of the pullbacks of `α` and `β` in the exterior
algebra of `Ω[D⁄A]`, the factor from `B` first. -/
@[simp]
theorem coe_kunnethMap_tmul (p q n : ℕ) (h : p + q = n) (α : Forms A B p) (β : Forms A C q) :
    (kunnethMap A B C D p q n h (α ⊗ₜ β) : ExteriorAlgebra D Ω[D⁄A]) =
      (pullback (IsScalarTower.toAlgHom A B D) p α : ExteriorAlgebra D Ω[D⁄A]) *
        pullback (IsScalarTower.toAlgHom A C D) q β := by
  simp [kunnethMap]

/-- In degree zero the Künneth map is the multiplication `B ⊗[A] C → D`: under `Ω⁰ ≃ B`, `Ω⁰ ≃ C`
and `Ω⁰ ≃ D` it sends `b ⊗ c` to `b c`. -/
@[simp]
theorem zeroEquiv_kunnethMap_tmul (α : Forms A B 0) (β : Forms A C 0) :
    exteriorPower.zeroEquiv D Ω[D⁄A] (kunnethMap A B C D 0 0 0 rfl (α ⊗ₜ β)) =
      algebraMap B D (exteriorPower.zeroEquiv B Ω[B⁄A] α) *
        algebraMap C D (exteriorPower.zeroEquiv C Ω[C⁄A] β) := by
  apply (ExteriorAlgebra.algebraMap_leftInverse (R := D) Ω[D⁄A]).injective
  rw [← exteriorPower.coe_eq_algebraMap_zeroEquiv, coe_kunnethMap_tmul,
    exteriorPower.coe_eq_algebraMap_zeroEquiv, exteriorPower.coe_eq_algebraMap_zeroEquiv,
    zeroEquiv_pullback, zeroEquiv_pullback, ← map_mul, IsScalarTower.coe_toAlgHom',
    IsScalarTower.coe_toAlgHom']

/-- **The Künneth map commutes with the differentials**, with the Koszul sign: the de Rham
differential of the image of `α ⊗ β` is the image of `dα ⊗ β + (-1)ᵖ α ⊗ dβ`. The two terms land in
the bidegrees `(p + 1, q)` and `(p, q + 1)`; they are compared inside the exterior algebra. -/
theorem coe_d_kunnethMap (p q n : ℕ) (h : p + q = n) (t : Forms A B p ⊗[A] Forms A C q) :
    (d A D n (kunnethMap A B C D p q n h t) : ExteriorAlgebra D Ω[D⁄A]) =
      (kunnethMap A B C D (p + 1) q (n + 1) (by omega) ((d A B p).rTensor _ t) :
        ExteriorAlgebra D Ω[D⁄A]) +
      (-1 : ℤ) ^ p • (kunnethMap A B C D p (q + 1) (n + 1) (by omega) ((d A C q).lTensor _ t) :
        ExteriorAlgebra D Ω[D⁄A]) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, hx, hy, smul_add]
    abel
  | tmul α β =>
    -- Expand both sides in the exterior algebra: the graded Leibniz rule for `extDeriv` on the
    -- product of the two pullbacks, and `pullback_d` to move `d` inside each pullback.
    rw [coe_d, coe_kunnethMap_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      coe_kunnethMap_tmul, coe_kunnethMap_tmul, pullback_d, pullback_d, coe_d, coe_d,
      KaehlerDeRham.extDeriv_mul_of_mem_exteriorPower (pullback _ p α).property,
      ← Int.cast_smul_eq_zsmul D]
    simp

section Pushout

variable [Algebra.IsPushout A B C D]

/-- The map `Ωᵖ_(B/A) → ⋀ᵖ_D Ω[D⁄C]` sending `ω₁ ∧ ⋯ ∧ ωₚ` to the wedge of the images of the
`ωᵢ` in `Ω[D⁄C] ≃ D ⊗[B] Ω[B⁄A]` is a base change along `B → D`. -/
private theorem isBaseChange_left (p : ℕ) :
    haveI : Algebra.IsPushout A C B D := .symm inferInstance
    IsBaseChange D (((isBaseChange_map A C B D).exteriorPowerEquiv p).toLinearMap.restrictScalars B
      ∘ₗ TensorProduct.mk B D (Forms A B p) 1) :=
  haveI : Algebra.IsPushout A C B D := .symm inferInstance
  (isBaseChange_map A C B D).exteriorPower p

/-- The map `Ω^q_(C/A) → ⋀^q_D Ω[D⁄B]` sending `ω₁ ∧ ⋯ ∧ ω_q` to the wedge of the images of the
`ωᵢ` in `Ω[D⁄B] ≃ D ⊗[C] Ω[C⁄A]` is a base change along `C → D`. -/
private theorem isBaseChange_right (q : ℕ) :
    IsBaseChange D (((isBaseChange_map A B C D).exteriorPowerEquiv q).toLinearMap.restrictScalars C
      ∘ₗ TensorProduct.mk C D (Forms A C q) 1) :=
  (isBaseChange_map A B C D).exteriorPower q

variable (A B C D) in
/-- The comparison of a bidegree of forms with the corresponding piece of the exterior sum
comparison of `Ω[D⁄C] × Ω[D⁄B]`. -/
private def bidegreeEquiv (p q : ℕ) :
    ⋀[D]^p Ω[D⁄C] ⊗[D] ⋀[D]^q Ω[D⁄B] ≃ₗ[A] Forms A B p ⊗[A] Forms A C q :=
  IsBaseChange.tensorEquivOfIsPushout A (isBaseChange_left p) (isBaseChange_right q)

/-- The base change of `Ωᵖ_(B/A)` into `⋀ᵖ_D Ω[D⁄C]`, followed by the map induced by
`Ω[D⁄C] → Ω[D⁄A]` inverse to the splitting, is the pullback of forms along `B → D`. -/
private theorem map_inl_isBaseChange_left (p : ℕ) (α : Forms A B p) :
    haveI : Algebra.IsPushout A C B D := .symm inferInstance
    exteriorPower.map p ((prodEquivOfIsPushout A B C D).symm.toLinearMap ∘ₗ
        LinearMap.inl D Ω[D⁄C] Ω[D⁄B])
      ((isBaseChange_map A C B D).exteriorPowerEquiv p (1 ⊗ₜ α)) =
      pullback (IsScalarTower.toAlgHom A B D) p α := by
  have : Algebra.IsPushout A C B D := .symm inferInstance
  suffices h : (exteriorPower.map p ((prodEquivOfIsPushout A B C D).symm.toLinearMap ∘ₗ
        LinearMap.inl D Ω[D⁄C] Ω[D⁄B])).restrictScalars B ∘ₗ
      ((isBaseChange_map A C B D).exteriorPowerEquiv p).toLinearMap.restrictScalars B ∘ₗ
        TensorProduct.mk B D (Forms A B p) 1 = pullbackTowerLinear A B D p by
    simpa using LinearMap.congr_fun h α
  have hω (ω : Ω[B⁄A]) : (prodEquivOfIsPushout A B C D).symm (map A C B D ω, 0) =
      mapSemilinear (IsScalarTower.toAlgHom A B D) ω := by
    rw [prodEquivOfIsPushout_symm_inl_map, mapSemilinear_toAlgHom_apply]
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m => ?_)
  simp [Function.comp_def, hω]

/-- The base change of `Ω^q_(C/A)` into `⋀^q_D Ω[D⁄B]`, followed by the map induced by
`Ω[D⁄B] → Ω[D⁄A]` inverse to the splitting, is the pullback of forms along `C → D`. -/
private theorem map_inr_isBaseChange_right (q : ℕ) (β : Forms A C q) :
    exteriorPower.map q ((prodEquivOfIsPushout A B C D).symm.toLinearMap ∘ₗ
        LinearMap.inr D Ω[D⁄C] Ω[D⁄B])
      ((isBaseChange_map A B C D).exteriorPowerEquiv q (1 ⊗ₜ β)) =
      pullback (IsScalarTower.toAlgHom A C D) q β := by
  suffices h : (exteriorPower.map q ((prodEquivOfIsPushout A B C D).symm.toLinearMap ∘ₗ
        LinearMap.inr D Ω[D⁄C] Ω[D⁄B])).restrictScalars C ∘ₗ
      ((isBaseChange_map A B C D).exteriorPowerEquiv q).toLinearMap.restrictScalars C ∘ₗ
        TensorProduct.mk C D (Forms A C q) 1 = pullbackTowerLinear A C D q by
    simpa using LinearMap.congr_fun h β
  have hω (ω : Ω[C⁄A]) : (prodEquivOfIsPushout A B C D).symm (0, map A B C D ω) =
      mapSemilinear (IsScalarTower.toAlgHom A C D) ω := by
    rw [prodEquivOfIsPushout_symm_inr_map, mapSemilinear_toAlgHom_apply]
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m => ?_)
  simp [Function.comp_def, hω]

/-- The Künneth map is the composite of the bidegree comparison, the wedge product into the
exterior powers of `Ω[D⁄C] × Ω[D⁄B]`, and the splitting of `Ω[D⁄A]`. -/
private theorem kunnethMap_eq (p q n : ℕ) (h : p + q = n) (t : Forms A B p ⊗[A] Forms A C q) :
    kunnethMap A B C D p q n h t = (prodEquivOfIsPushout A B C D).symm.exteriorPower n
      (TauCeti.exteriorPower.wedgeTensor D Ω[D⁄C] Ω[D⁄B] p q n h
        ((bidegreeEquiv A B C D p q).symm t)) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul α β =>
    have : Algebra.IsPushout A C B D := .symm inferInstance
    have hαβ : (bidegreeEquiv A B C D p q).symm (α ⊗ₜ β) =
        (isBaseChange_map A C B D).exteriorPowerEquiv p (1 ⊗ₜ α) ⊗ₜ
          (isBaseChange_map A B C D).exteriorPowerEquiv q (1 ⊗ₜ β) :=
      IsBaseChange.tensorEquivOfIsPushout_symm_tmul (isBaseChange_left p) (isBaseChange_right q)
        α β
    apply Subtype.ext
    rw [hαβ, coe_kunnethMap_tmul, LinearEquiv.coe_exteriorPower_apply]
    rw [TauCeti.exteriorPower.coe_wedgeTensor_tmul, map_mul, ← map_inl_isBaseChange_left (C := C),
      ← map_inr_isBaseChange_right (B := B), exteriorPower.coe_map, exteriorPower.coe_map,
      ← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      ExteriorAlgebra.map_comp_map]

variable (A B C D) in
/-- **The Künneth formula for differential forms.** For a pushout `D = B ⊗[A] C`, the `A`-linear
equivalence `⨁_(i ≤ n) Ωⁱ_(B/A) ⊗[A] Ω^(n - i)_(C/A) ≃ Ωⁿ_(D/A)`, whose restriction to each
summand is the Künneth map `α ⊗ β ↦ α ∧ β` (`kunnethEquiv_lof`). -/
def kunnethEquiv (n : ℕ) :
    (⨁ i : Fin (n + 1), Forms A B i ⊗[A] Forms A C (n - i)) ≃ₗ[A] Forms A D n :=
  (DFinsupp.mapRange.linearEquiv fun i => (bidegreeEquiv A B C D i (n - i)).symm) ≪≫ₗ
    ((TauCeti.exteriorPower.prodEquivTensor D Ω[D⁄C] Ω[D⁄B] n).symm.restrictScalars A) ≪≫ₗ
    (((prodEquivOfIsPushout A B C D).symm.exteriorPower n).restrictScalars A)

/-- On the summand of bidegree `(i, n - i)`, the Künneth equivalence is the Künneth map. -/
@[simp]
theorem kunnethEquiv_lof (n : ℕ) (i : Fin (n + 1)) (t : Forms A B i ⊗[A] Forms A C (n - i)) :
    kunnethEquiv A B C D n (DirectSum.lof A _ _ i t) =
      kunnethMap A B C D i (n - i) n (by omega) t := by
  rw [kunnethMap_eq, ← TauCeti.exteriorPower.prodEquivTensor_symm_lof]
  simp only [kunnethEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  congr 2
  simp only [DirectSum.lof_eq_of]
  exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)

end Pushout

end TauCeti.DeRham
