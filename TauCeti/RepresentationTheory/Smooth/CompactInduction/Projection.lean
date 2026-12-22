/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Projection
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.AlgebraicInduction

/-!
# The projection formula for compact induction

Let `H` be an open subgroup of a topological group `G`, `σ` a smooth representation of `H` and `π` a
smooth representation of `G`, over a commutative ring `A`. This file proves the **projection
formula**

`(c-Ind_H^G σ) ⊗ π ≅ c-Ind_H^G (σ ⊗ π|_H)`,

which sends `f ⊗ v` to the function `g ↦ f(g) ⊗ π(g) v`. It is the projection formula
`TauCeti.indProjectionEquiv` for algebraic induction, under the identification
`Representation.compactInductionEquivInd` of compact induction from an open subgroup with algebraic
induction.

## Main definitions

* `Representation.compactInductionTprodEquiv`: the projection formula, as an equivalence of
  representations of `G`.

## Main results

* `Representation.compactInductionTprodEquiv_tmul_val_val`: the equivalence sends `f ⊗ v` to
  `g ↦ f(g) ⊗ π(g) v`.
* `Representation.compactInductionTprodEquiv_symm_compactInductionUnit`: the inverse sends the
  identity-coset vector of `w ⊗ v` to the tensor product of the identity-coset vector of `w`
  with `v`.
* `Representation.compactInductionTprodEquiv_natural`: naturality in `σ` and `π`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §2.4, Proposition 2.4.5.
-/

public section

open TensorProduct TauCeti

namespace Representation

variable {A G V V' W W' : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A V']
  [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  [SeparatelyContinuousMul G] {H : Subgroup G}
  (σ : Representation A H V) [IsSmooth σ] (π : Representation A G W) [IsSmooth π]

/-- The linear equivalence underlying `compactInductionTprodEquiv`. -/
private noncomputable def compactInductionTprodLEquiv (hH : IsOpen (H : Set G))
    [IsSmooth (π.comp H.subtype)] :
    σ.compactInduction.toSubmodule ⊗[A] W ≃ₗ[A]
      (σ.tprod (π.comp H.subtype)).compactInduction.toSubmodule :=
  (TensorProduct.congr (compactInductionEquivInd (σ := σ) hH).toLinearEquiv (.refl A W)) ≪≫ₗ
    (indProjectionLEquiv H.subtype σ π).symm ≪≫ₗ
    (compactInductionEquivInd (σ := σ.tprod (π.comp H.subtype)) hH).symm.toLinearEquiv

omit [IsSmooth π] in
private theorem compactInductionTprodLEquiv_tmul (hH : IsOpen (H : Set G))
    [IsSmooth (π.comp H.subtype)] (f : σ.compactInduction.toSubmodule) (v : W) :
    compactInductionTprodLEquiv σ π hH (f ⊗ₜ v) = indToCompactInduction hH
      (indProjectionInv H.subtype σ π (compactInductionToInd hH f ⊗ₜ v)) :=
  have h : TensorProduct.congr (compactInductionEquivInd (σ := σ) hH).toLinearEquiv (.refl A W)
      (f ⊗ₜ v) = compactInductionToInd hH f ⊗ₜ v :=
    congrArg (· ⊗ₜ[A] v) (congrFun (coe_compactInductionEquivInd hH) f)
  (congrFun (coe_compactInductionEquivInd_symm (σ := σ.tprod (π.comp H.subtype)) hH) _).trans <|
    congrArg _ <| (indProjectionLEquiv_symm_apply H.subtype σ π _).trans (congrArg _ h)

omit [IsSmooth π] in
private theorem compactInductionTprodLEquiv_tmul_val_val (hH : IsOpen (H : Set G))
    [IsSmooth (π.comp H.subtype)] (f : σ.compactInduction.toSubmodule) (v : W) (g : G) :
    (compactInductionTprodLEquiv σ π hH (f ⊗ₜ v)).val.val g = f.val.val g ⊗ₜ[A] π g v := by
  classical
  rw [compactInductionTprodLEquiv_tmul]
  conv_rhs => rw [← indToCompactInduction_compactInductionToInd hH f]
  generalize compactInductionToInd hH f = z
  -- Both sides are linear in `z`, so it suffices to compare them on the classes `⟦x ⊗ w⟧`.
  let ev : σ.compactInduction.toSubmodule →ₗ[A] V :=
    LinearMap.proj g ∘ₗ (σ.coindV H.subtype).subtype ∘ₗ σ.compactInduction.toSubmodule.subtype
  let ev' : (σ.tprod (π.comp H.subtype)).compactInduction.toSubmodule →ₗ[A] V ⊗[A] W :=
    LinearMap.proj g ∘ₗ ((σ.tprod (π.comp H.subtype)).coindV H.subtype).subtype ∘ₗ
      (σ.tprod (π.comp H.subtype)).compactInduction.toSubmodule.subtype
  suffices h : ev' ∘ₗ (indToCompactInduction hH).toLinearMap ∘ₗ
      indProjectionInv H.subtype σ π ∘ₗ (TensorProduct.mk A _ W).flip v =
      (TensorProduct.mk A V W).flip (π g v) ∘ₗ ev ∘ₗ
        (indToCompactInduction (σ := σ) hH).toLinearMap from LinearMap.congr_fun h z
  refine IndV.hom_ext H.subtype σ fun x ↦ LinearMap.ext fun w ↦ ?_
  have h₁ := indToCompactInduction_mk (σ := σ) hH x w
  have h₂ := (congrArg (indToCompactInduction hH) (indProjectionInv_apply_mk H.subtype σ π x w v)
    ).trans (indToCompactInduction_mk hH x (w ⊗ₜ[A] π x v))
  refine (congrArg ev' h₂).trans
    (Eq.trans ?_ (congrArg (fun u ↦ ev u ⊗ₜ[A] π g v) h₁).symm)
  change ((σ.tprod (π.comp H.subtype)).compactInduction.toRepresentation x⁻¹
      (compactInductionUnit hH (w ⊗ₜ[A] π x v))).val.val g =
    (σ.compactInduction.toRepresentation x⁻¹ (compactInductionUnit hH w)).val.val g ⊗ₜ[A] π g v
  rw [compactInduction_apply_apply, compactInduction_apply_apply,
    compactInductionUnit_apply_val_val, compactInductionUnit_apply_val_val]
  split_ifs with hx
  · simp [← mul_apply_eq_comp, ← map_mul]
  · rw [zero_tmul]

/-- **The projection formula for compact induction** from an open subgroup `H` of `G`: for smooth
representations `σ` of `H` and `π` of `G`, the representations `(c-Ind_H^G σ) ⊗ π` and
`c-Ind_H^G (σ ⊗ π|_H)` are equivalent. The equivalence sends `f ⊗ v` to `g ↦ f(g) ⊗ π(g) v`. -/
noncomputable def compactInductionTprodEquiv (hH : IsOpen (H : Set G)) :
    (σ.compactInduction.toRepresentation.tprod π).Equiv
      (σ.tprod (π.comp H.subtype)).compactInduction.toRepresentation :=
  have : IsSmooth (π.comp H.subtype) := .comp continuous_subtypeVal
  Representation.Equiv.mk (compactInductionTprodLEquiv σ π hH) fun x ↦
    TensorProduct.ext' fun f v ↦ Subtype.ext <| Subtype.ext <| funext fun g ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tprod_apply,
        TensorProduct.map_tmul, compactInduction_apply_apply,
        compactInductionTprodLEquiv_tmul_val_val, map_mul, mul_apply_eq_comp]

/-- **The projection formula on pure tensors**: `f ⊗ v` is sent to `g ↦ f(g) ⊗ π(g) v`. -/
@[simp]
theorem compactInductionTprodEquiv_tmul_val_val (hH : IsOpen (H : Set G))
    (f : σ.compactInduction.toSubmodule) (v : W) (g : G) :
    (compactInductionTprodEquiv σ π hH (f ⊗ₜ v)).val.val g = f.val.val g ⊗ₜ[A] π g v :=
  have : IsSmooth (π.comp H.subtype) := .comp continuous_subtypeVal
  compactInductionTprodLEquiv_tmul_val_val σ π hH f v g

/-- The projection formula sends the tensor product of the identity-coset vector of `w` with `v` to
the identity-coset vector of `w ⊗ v`. -/
theorem compactInductionTprodEquiv_compactInductionUnit_tmul (hH : IsOpen (H : Set G))
    [IsSmooth (π.comp H.subtype)] (w : V) (v : W) :
    compactInductionTprodEquiv σ π hH (compactInductionUnit hH w ⊗ₜ v) =
      compactInductionUnit hH (w ⊗ₜ[A] v) := by
  classical
  refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  rw [compactInductionTprodEquiv_tmul_val_val, compactInductionUnit_apply_val_val,
    compactInductionUnit_apply_val_val]
  split_ifs with hg
  · simp
  · rw [zero_tmul]

/-- The inverse of the projection formula sends the identity-coset vector of `w ⊗ v` to the tensor
product of the identity-coset vector of `w` with `v`. -/
@[simp]
theorem compactInductionTprodEquiv_symm_compactInductionUnit (hH : IsOpen (H : Set G))
    [IsSmooth (π.comp H.subtype)] (w : V) (v : W) :
    (compactInductionTprodEquiv σ π hH).symm (compactInductionUnit hH (w ⊗ₜ[A] v)) =
      compactInductionUnit hH w ⊗ₜ v := by
  rw [← compactInductionTprodEquiv_compactInductionUnit_tmul, Equiv.symm_apply_apply]

/-- The projection formula corresponds to the projection formula for algebraic induction. -/
theorem compactInductionToInd_compactInductionTprodEquiv (hH : IsOpen (H : Set G))
    [IsSmooth (π.comp H.subtype)] (z : σ.compactInduction.toSubmodule ⊗[A] W) :
    indProjectionEquiv H.subtype σ π
        (compactInductionToInd hH (compactInductionTprodEquiv σ π hH z)) =
      TensorProduct.map (compactInductionToInd hH).toLinearMap .id z := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f v =>
    have h : compactInductionToInd hH (compactInductionTprodEquiv σ π hH (f ⊗ₜ v)) =
        indProjectionInv H.subtype σ π (compactInductionToInd hH f ⊗ₜ v) :=
      (congrArg (compactInductionToInd hH) (compactInductionTprodLEquiv_tmul σ π hH f v)).trans
        (compactInductionToInd_indToCompactInduction hH _)
    rw [h, indProjectionEquiv_apply, ← indProjectionLEquiv_symm_apply, ← indProjectionLEquiv_apply,
      LinearEquiv.apply_symm_apply]
    rfl

variable {σ π} {σ' : Representation A H V'} [IsSmooth σ'] {π' : Representation A G W'}
  [IsSmooth π']

/-- The projection formula is natural in `σ` and `π`. The map `ψ'` is `ψ`, seen as an intertwining
map of the restrictions to `H`. -/
theorem compactInductionTprodEquiv_natural (hH : IsOpen (H : Set G)) (φ : σ.IntertwiningMap σ')
    (ψ : π.IntertwiningMap π') (ψ' : IntertwiningMap (π.comp H.subtype) (π'.comp H.subtype))
    (hψ : ∀ v, ψ' v = ψ v) (z : σ.compactInduction.toSubmodule ⊗[A] W) :
    compactInductionTprodEquiv σ' π' hH ((compactInductionMap φ).tensor ψ z) =
      compactInductionMap (φ.tensor ψ') (compactInductionTprodEquiv σ π hH z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f v =>
    refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
    rw [IntertwiningMap.tensor_apply, compactInductionTprodEquiv_tmul_val_val,
      compactInductionMap_apply_apply, compactInductionMap_apply_apply,
      compactInductionTprodEquiv_tmul_val_val, IntertwiningMap.tensor_apply, hψ,
      IntertwiningMap.isIntertwining]

end Representation
