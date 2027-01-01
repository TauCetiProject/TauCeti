/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Localization
public import TauCeti.RingTheory.DeRham.KoszulFiltration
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
* `TauCeti.DeRham.kunnethMap_zero_right`, `TauCeti.DeRham.kunnethMap_zero_left`: on `α ⊗ 1` and
  `1 ⊗ β`, the Künneth map restricts to pullback along `B → D` and `C → D`.
* `TauCeti.DeRham.kunnethEquiv_lof`: the Künneth equivalence restricts to the Künneth map on each
  summand.

The constant-family calculation `TauCeti.DeRham.koszulGradedMap_d_kunnethMap`
computes the boundary of a tensor cycle by differentiating the base factor.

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
  rw [← exteriorPower.coe_eq_algebraMap_zeroEquiv, coe_kunnethMap_tmul]
  simp [exteriorPower.coe_eq_algebraMap_zeroEquiv, zeroEquiv_pullback]

/-- On `α ⊗ 1`, the Künneth map restricts to pullback along `B → D`. -/
@[simp]
theorem kunnethMap_zero_right (p : ℕ) (α : Forms A B p) :
    kunnethMap A B C D p 0 p (add_zero p) (α ⊗ₜ (exteriorPower.zeroEquiv C Ω[C⁄A]).symm 1) =
      pullback (IsScalarTower.toAlgHom A B D) p α := by
  apply Subtype.ext
  rw [coe_kunnethMap_tmul, exteriorPower.coe_eq_algebraMap_zeroEquiv, zeroEquiv_pullback]
  simp

/-- On `1 ⊗ β`, the Künneth map restricts to pullback along `C → D`. -/
@[simp]
theorem kunnethMap_zero_left (q : ℕ) (β : Forms A C q) :
    kunnethMap A B C D 0 q q (zero_add q) ((exteriorPower.zeroEquiv B Ω[B⁄A]).symm 1 ⊗ₜ β) =
      pullback (IsScalarTower.toAlgHom A C D) q β := by
  apply Subtype.ext
  rw [coe_kunnethMap_tmul, exteriorPower.coe_eq_algebraMap_zeroEquiv, zeroEquiv_pullback]
  simp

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
    -- The graded Leibniz rule `d_leibniz` for the wedge of the two pullbacks, and `pullback_d`
    -- to move `d` inside each pullback.
    subst h
    have hαβ : kunnethMap A B C D p q (p + q) rfl (α ⊗ₜ β) =
        exteriorPower.wedge D Ω[D⁄A] p q (pullback (IsScalarTower.toAlgHom A B D) p α)
          (pullback (IsScalarTower.toAlgHom A C D) q β) :=
      Subtype.ext (by simp)
    rw [hαβ, d_leibniz]
    simp [pullback_d]

variable (A B C D) in
/-- For a tensor killed by the fibre differential, the absolute differential
of its Künneth image is represented in the Koszul graded piece by differentiating
the base factor and projecting the pulled-back fibre factor to relative forms.
This works for any common target algebra, including the constant family. -/
theorem koszulGradedMap_d_kunnethMap {p q : ℕ} (t : Forms A B p ⊗[A] Forms A C q)
    (ht : (d A C q).lTensor (Forms A B p) t = 0) :
    let g := (exteriorPower.map q (KaehlerDifferential.map A B D D)).restrictScalars A ∘ₗ
      pullbackLinear (IsScalarTower.toAlgHom A C D) q
    let F := TensorProduct.mapOfCompatibleSMul B A A (Forms A B (p + 1)) (Forms B D q) ∘ₗ
      TensorProduct.map (d A B p) g
    let ω := d A D (p + q) (kunnethMap A B C D p q (p + q) rfl t)
    koszulGradedMap A B D (p + 1) q (F t) =
      Submodule.Quotient.mk (⟨ω.val, by rw [Nat.add_right_comm]; exact ω.property⟩ :
        Forms A D (p + 1 + q)) := by
  intro g F ω
  have he : (⟨ω.val, by rw [Nat.add_right_comm]; exact ω.property⟩ : Forms A D (p + 1 + q)) =
      kunnethMap A B C D (p + 1) q (p + 1 + q) rfl ((d A B p).rTensor _ t) := by
    apply Subtype.ext
    dsimp only [ω]
    rw [coe_d_kunnethMap, ht, map_zero, Submodule.coe_zero, smul_zero, add_zero]
    simp only [kunnethMap, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofEq_apply]
  rw [he]
  clear he ht ω
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, Submodule.Quotient.mk_add]
  | tmul a b =>
    simp only [F, g, LinearMap.comp_apply, TensorProduct.map_tmul,
      TensorProduct.mapOfCompatibleSMul_tmul,
      LinearMap.coe_restrictScalars, pullbackLinear_apply, LinearMap.rTensor_tmul,
      koszulGradedMap_tmul_map]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    rw [exteriorPower.coe_wedge, coe_kunnethMap_tmul]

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

/-- Let `g : Ω[D⁄B] → Ω[D⁄A]` send the image of `ω` in `Ω[D⁄B] ≃ D ⊗[C] Ω[C⁄A]` to the image of
`ω` under `C → D`. Then the base change of `Ω^q_(C/A)` into `⋀^q_D Ω[D⁄B]`, followed by the map
induced by `g`, is the pullback of forms along `C → D`. -/
private theorem map_isBaseChange (g : Ω[D⁄B] →ₗ[D] Ω[D⁄A])
    (hg : ∀ ω : Ω[C⁄A], g (map A B C D ω) = mapSemilinear (IsScalarTower.toAlgHom A C D) ω)
    (q : ℕ) (β : Forms A C q) :
    exteriorPower.map q g ((isBaseChange_map A B C D).exteriorPowerEquiv q (1 ⊗ₜ β)) =
      pullback (IsScalarTower.toAlgHom A C D) q β := by
  suffices h : (exteriorPower.map q g).restrictScalars C ∘ₗ
      ((isBaseChange_map A B C D).exteriorPowerEquiv q).toLinearMap.restrictScalars C ∘ₗ
        TensorProduct.mk C D (Forms A C q) 1 = pullbackTowerLinear A C D q by
    simpa using LinearMap.congr_fun h β
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m => ?_)
  simp [Function.comp_def, hg]

/-- The base change of `Ωᵖ_(B/A)` into `⋀ᵖ_D Ω[D⁄C]`, followed by the map induced by
`Ω[D⁄C] → Ω[D⁄A]` inverse to the splitting, is the pullback of forms along `B → D`. -/
private theorem map_inl_isBaseChange_left (p : ℕ) (α : Forms A B p) :
    haveI : Algebra.IsPushout A C B D := .symm inferInstance
    exteriorPower.map p ((prodEquivOfIsPushout A B C D).symm.toLinearMap ∘ₗ
        LinearMap.inl D Ω[D⁄C] Ω[D⁄B])
      ((isBaseChange_map A C B D).exteriorPowerEquiv p (1 ⊗ₜ α)) =
      pullback (IsScalarTower.toAlgHom A B D) p α :=
  haveI : Algebra.IsPushout A C B D := .symm inferInstance
  map_isBaseChange (B := C) (C := B) _ (fun ω =>
    (prodEquivOfIsPushout_symm_inl_map ..).trans (mapSemilinear_toAlgHom_apply ω).symm) p α

/-- The base change of `Ω^q_(C/A)` into `⋀^q_D Ω[D⁄B]`, followed by the map induced by
`Ω[D⁄B] → Ω[D⁄A]` inverse to the splitting, is the pullback of forms along `C → D`. -/
private theorem map_inr_isBaseChange_right (q : ℕ) (β : Forms A C q) :
    exteriorPower.map q ((prodEquivOfIsPushout A B C D).symm.toLinearMap ∘ₗ
        LinearMap.inr D Ω[D⁄C] Ω[D⁄B])
      ((isBaseChange_map A B C D).exteriorPowerEquiv q (1 ⊗ₜ β)) =
      pullback (IsScalarTower.toAlgHom A C D) q β :=
  map_isBaseChange _ (fun ω =>
    (prodEquivOfIsPushout_symm_inr_map ..).trans (mapSemilinear_toAlgHom_apply ω).symm) q β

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
    rw [← map_inl_isBaseChange_left (C := C), ← map_inr_isBaseChange_right (B := B)]
    simp [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]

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
  simp only [kunnethEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    ← DirectSum.single_eq_lof]
  rw [DFinsupp.mapRange.linearEquiv_apply]
  simp only [DFinsupp.mapRange_single]

end Pushout

end TauCeti.DeRham
