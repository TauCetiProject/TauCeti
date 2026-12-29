/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ideal.Reduction
public import TauCeti.RingTheory.WittVector.BaseChange
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Regular.ReductionMod
import TauCeti.LinearAlgebra.TensorProduct.Rearrange
import TauCeti.LinearAlgebra.TensorProduct.ReductionMod
import TauCeti.RingTheory.WittVector.Defs

/-!
# Reduction of tensor products with Witt ideals

Let `B` and `A` be rings of characteristic `p` with surjective Frobenius (for instance perfect
rings), `I` a radical ideal of `B`, and suppose that `W(B)` acts on `A` and on `W(A)`. For a
ring `Λ` which is a `W(B)`-algebra, the zeroth coordinates on both factors give a `Λ`-linear map
`(Λ ⊗ W(I)) ⊗ W(A) → (Λ ⊗ I) ⊗ A`. Both coordinates are reductions modulo `p`, so by
`TauCeti.IsSMulReductionMod.tensorMap` it is a reduction modulo `p` as well. The primitive period
comparison uses it to reduce period coefficients built from Witt ideals to coefficients over the
residue rings.

* `WittVector.idealTensorConstantCoeff`: the simultaneous zeroth coordinates.
* `WittVector.idealTensorConstantCoeff_tmul`: its value on pure tensors.
* `WittVector.isSMulReductionMod_idealTensorConstantCoeff`: it is a reduction modulo `p`.

If `A` is a `B`-algebra, the target is `A ⊗_B (B ⊗ Λ) ⊗_B I`, the almost coefficients of the
primitive comparison when `I` is the maximal ideal of a valuation ring `B`.

* `WittVector.almostReduction`: the map `(Λ ⊗ W(I)) ⊗ W(A) → A ⊗_B (B ⊗ Λ) ⊗_B I`.
* `WittVector.almostReduction_tmul`: its value on pure tensors.
* `WittVector.almostReduction_lTensor`: it is natural in `A`.
* `WittVector.isSMulReductionMod_almostReduction`: it is a reduction modulo `p`.

## Provenance

Adapted from `New.Variety.exists_isReductionMod_tensor_wittOfMaxIdeal` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

open TensorProduct LinearMap

namespace WittVector

open TauCeti

variable {p : ℕ} [Fact p.Prime]
  {B A Λ : Type*} [CommRing B] [CommRing A] [Ring Λ]

local notation "W" => WittVector p B

variable [Algebra (WittVector p B) B] [Module (WittVector p B) A]
  [Algebra (WittVector p B) Λ] [Module (WittVector p B) (WittVector p A)]

open TensorProduct.AlgebraTensorModule in
/-- Simultaneous zeroth-coordinate reduction on a Witt ideal tensored with Witt vectors. -/
noncomputable def idealTensorConstantCoeff (I : Ideal B)
    (hB : algebraMap W B = constantCoeff)
    (hA : ∀ (a : W) (x : WittVector p A), (a • x).coeff 0 = a • x.coeff 0) :
    (Λ ⊗[W] ideal p I) ⊗[W] WittVector p A →ₗ[Λ] (Λ ⊗[W] I) ⊗[W] A :=
  AlgebraTensorModule.map ((idealConstantCoeffLinearMap p I hB).baseChange Λ)
    (constantCoeffLinearMap p hA)

/-- On a tensor of a Witt-ideal coefficient and a Witt vector, reduce each factor. -/
@[simp]
theorem idealTensorConstantCoeff_tmul (I : Ideal B) (hB : algebraMap W B = constantCoeff)
    (hA : ∀ (a : W) (x : WittVector p A), (a • x).coeff 0 = a • x.coeff 0)
    (v : Λ ⊗[W] ideal p I) (x : WittVector p A) :
    idealTensorConstantCoeff I hB hA (v ⊗ₜ[W] x) =
      ((idealConstantCoeffLinearMap p I hB).baseChange Λ) v ⊗ₜ[W] x.coeff 0 := by
  rw [idealTensorConstantCoeff, AlgebraTensorModule.map_tmul, constantCoeffLinearMap_apply]

/-- Let `B` and `A` have characteristic `p` and surjective Frobenius (for instance, be perfect).
For a radical ideal `I` of `B`, the simultaneous zeroth coordinates are a reduction modulo `p`. -/
theorem isSMulReductionMod_idealTensorConstantCoeff [CharP B p] [CharP A p]
    (hfrobB : Function.Surjective (_root_.frobenius B p))
    (hfrobA : Function.Surjective (_root_.frobenius A p)) (I : Ideal B)
    (hI : I.IsRadical) (hB : algebraMap W B = constantCoeff)
    (hA : ∀ (a : W) (x : WittVector p A), (a • x).coeff 0 = a • x.coeff 0) :
    IsSMulReductionMod (p : Λ) (idealTensorConstantCoeff (Λ := Λ) I hB hA) := by
  have h :=
    ((isSMulReductionMod_idealConstantCoeffLinearMap p hfrobB hI hB).lTensor (N := Λ)).tensorMap
      (isSMulReductionMod_constantCoeffLinearMap p hA hfrobA)
  have hf : ⇑(idealTensorConstantCoeff (Λ := Λ) I hB hA) =
      TensorProduct.map ((idealConstantCoeffLinearMap p I hB).lTensor Λ)
        (constantCoeffLinearMap p hA) := by
    -- `AlgebraTensorModule.map` and `baseChange` have `TensorProduct.map` and `lTensor` as
    -- underlying maps.
    rfl
  rw [hf]
  exact isSMulReductionMod_natCast_iff.2 (isSMulReductionMod_natCast_iff.1 h)

section AlmostReduction

variable (p) {B : Type*} [CommRing B] [Algebra (WittVector p B) B]
  (Λ : Type*) [Ring Λ] [Algebra (WittVector p B) Λ] (I : Ideal B)
  (hB : algebraMap (WittVector p B) B = constantCoeff)
  (A : Type*) [CommRing A] [Algebra B A] [Algebra (WittVector p B) (WittVector p A)]
  (hA : ∀ r, algebraMap (WittVector p B) (WittVector p A) r = map (algebraMap B A) r)

/-- Zeroth coordinates on `W(I)` and `W(A)`, as a map
`(Λ ⊗ W(I)) ⊗ W(A) → A ⊗_B (B ⊗ Λ) ⊗_B I`. -/
noncomputable def almostReduction :
    (Λ ⊗[WittVector p B] ideal p I) ⊗[WittVector p B] WittVector p A →+
      A ⊗[B] ((B ⊗[WittVector p B] Λ) ⊗[B] I) :=
  letI : Algebra (WittVector p B) A := Algebra.compHom A (algebraMap (WittVector p B) B)
  haveI : IsScalarTower (WittVector p B) B A := .of_algebraMap_eq' rfl
  (rearrangeOfSurjective (hB ▸ constantCoeff_surjective p) Λ I A).toAddMonoidHom.comp
    (idealTensorConstantCoeff (Λ := Λ) I hB (coeff_zero_smul_of_algebraMap_eq_map p hA
      (congrArg ((algebraMap B A).comp ·) hB))).toAddMonoidHom

/-- `almostReduction` sends `(l ⊗ i) ⊗ x` to `x₀ ⊗ (1 ⊗ l) ⊗ i₀`. -/
@[simp]
theorem almostReduction_tmul (l : Λ) (i : ideal p I) (x : WittVector p A) :
    almostReduction p Λ I hB A hA ((l ⊗ₜ i) ⊗ₜ x) =
      x.coeff 0 ⊗ₜ[B] ((1 ⊗ₜ[WittVector p B] l) ⊗ₜ[B] idealConstantCoeff p I i) := by
  let : Algebra (WittVector p B) A := Algebra.compHom A (algebraMap (WittVector p B) B)
  have : IsScalarTower (WittVector p B) B A := .of_algebraMap_eq' rfl
  -- `almostReduction` is `idealTensorConstantCoeff` followed by `rearrangeOfSurjective`, by
  -- definition.
  exact (congrArg (rearrangeOfSurjective (hB ▸ constantCoeff_surjective p) Λ I A)
    ((idealTensorConstantCoeff_tmul (Λ := Λ) I hB _ _ _).trans <| by
      rw [LinearMap.baseChange_tmul, idealConstantCoeffLinearMap_apply])).trans
        (rearrangeOfSurjective_tmul ..)

/-- `almostReduction` is natural in `A`: a map `F : W(A) → W(A')` that is `f : A → A'` on zeroth
coordinates corresponds to `f` on the reductions. -/
theorem almostReduction_lTensor {A' : Type*} [CommRing A'] [Algebra B A']
    [Algebra (WittVector p B) (WittVector p A')]
    (hA' : ∀ r, algebraMap (WittVector p B) (WittVector p A') r = map (algebraMap B A') r)
    (f : A →ₗ[B] A') (F : WittVector p A →ₗ[WittVector p B] WittVector p A')
    (hF : ∀ x, (F x).coeff 0 = f (x.coeff 0))
    (z : (Λ ⊗[WittVector p B] ideal p I) ⊗[WittVector p B] WittVector p A) :
    almostReduction p Λ I hB A' hA' (F.lTensor _ z) =
      f.rTensor _ (almostReduction p Λ I hB A hA z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v x =>
    induction v with
    | add v w hv hw => simp only [add_tmul, map_add, hv, hw]
    | tmul l i =>
      rw [LinearMap.lTensor_tmul, almostReduction_tmul, almostReduction_tmul, hF,
        LinearMap.rTensor_tmul]

/-- Let `B` have characteristic `p` and surjective Frobenius, and let the `p`-th power map of `A` be
surjective (for instance, let `B` and `A` be perfect). If `I` is radical, `almostReduction` is a
reduction modulo `p`. The algebra `A` may be zero. -/
theorem isSMulReductionMod_almostReduction [CharP B p]
    (hfrobB : Function.Surjective (_root_.frobenius B p))
    (hfrobA : Function.Surjective fun a : A ↦ a ^ p) (hI : I.IsRadical) :
    IsSMulReductionMod (p : Λ) (almostReduction p Λ I hB A hA) := by
  let : Algebra (WittVector p B) A := Algebra.compHom A (algebraMap (WittVector p B) B)
  have : IsScalarTower (WittVector p B) B A := .of_algebraMap_eq' rfl
  let e := rearrangeOfSurjective (hB ▸ constantCoeff_surjective p) Λ I A
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton (WittVector p A) := inferInstance
    exact isSMulReductionMod_of_subsingleton _ _
  have : CharP A p := TauCeti.charP_of_ringHom_of_prime (algebraMap B A) p
  obtain ⟨hsurj, hexact⟩ := (isSMulReductionMod_iff _ _).1 <|
    isSMulReductionMod_idealTensorConstantCoeff (Λ := Λ) hfrobB
      (fun a ↦ (hfrobA a).imp fun x hx ↦ (_root_.frobenius_def p x).trans hx) I hI hB
      (coeff_zero_smul_of_algebraMap_eq_map p hA
        (congrArg ((algebraMap B A).comp ·) hB))
  -- `almostReduction` is `idealTensorConstantCoeff` followed by `e`, by definition.
  exact (isSMulReductionMod_iff _ _).2 ⟨e.surjective.comp hsurj,
    fun x ↦ (e.map_eq_zero_iff).trans (hexact x)⟩

end AlmostReduction

end WittVector
