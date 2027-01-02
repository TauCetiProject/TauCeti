/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Permutation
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

* `Representation.compactInductionProjectionEquiv`: the projection formula, as an equivalence of
  representations of `G`.
* `Representation.compactInductionResEquiv`: the case of the trivial representation of `H`, the
  equivalence `c-Ind_H^G (π|_H) ≅ A[G ⧸ H] ⊗ π`, natural in `π`
  (`Representation.compactInductionResEquiv_natural`).

## Main results

* `Representation.compactInductionProjectionEquiv_tmul_val_val`: the equivalence sends `f ⊗ v` to
  `g ↦ f(g) ⊗ π(g) v`.
* `Representation.compactInductionProjectionEquiv_symm_compactInductionUnit`: the inverse sends the
  identity-coset vector of `w ⊗ v` to the tensor product of the identity-coset vector of `w`
  with `v`.
* `Representation.compactInductionProjectionEquiv_natural`: naturality in `σ` and `π`.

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

/-- **The projection formula for compact induction** from an open subgroup `H` of `G`: for smooth
representations `σ` of `H` and `π` of `G`, the representations `(c-Ind_H^G σ) ⊗ π` and
`c-Ind_H^G (σ ⊗ π|_H)` are equivalent. The equivalence sends `f ⊗ v` to `g ↦ f(g) ⊗ π(g) v`. It is
`TauCeti.indProjectionEquiv` transported along `Representation.compactInductionEquivInd`. -/
noncomputable def compactInductionProjectionEquiv (hH : IsOpen (H : Set G)) :
    (σ.compactInduction.toRepresentation.tprod π).Equiv
      (σ.tprod (π.comp H.subtype)).compactInduction.toRepresentation :=
  ((compactInductionEquivInd (σ := σ) hH).tprod (Representation.Equiv.refl π)).trans
    ((indProjectionEquiv H.subtype σ π).symm.trans
      (compactInductionEquivInd (σ := σ.tprod (π.comp H.subtype)) hH).symm)

private theorem compactInductionProjectionEquiv_tmul (hH : IsOpen (H : Set G))
    (f : σ.compactInduction.toSubmodule) (v : W) :
    compactInductionProjectionEquiv σ π hH (f ⊗ₜ v) = indToCompactInduction hH
      (indProjectionInv H.subtype σ π (compactInductionToInd hH f ⊗ₜ v)) := by
  rw [compactInductionProjectionEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.tprod_tmul,
    Equiv.refl_apply, coe_compactInductionEquivInd, indProjectionEquiv_symm_apply,
    coe_compactInductionEquivInd_symm]

/-- **The projection formula on pure tensors**: `f ⊗ v` is sent to `g ↦ f(g) ⊗ π(g) v`. -/
@[simp]
theorem compactInductionProjectionEquiv_tmul_val_val (hH : IsOpen (H : Set G))
    (f : σ.compactInduction.toSubmodule) (v : W) (g : G) :
    (compactInductionProjectionEquiv σ π hH (f ⊗ₜ v)).val.val g = f.val.val g ⊗ₜ[A] π g v := by
  classical
  rw [compactInductionProjectionEquiv_tmul]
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
        (indToCompactInduction (σ := σ) hH).toLinearMap by
    simpa only [ev, ev', LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.proj_apply, Submodule.subtype_apply, IntertwiningMap.toLinearMap_apply]
      using LinearMap.congr_fun h z
  suffices h : ∀ x w, (indToCompactInduction hH (indProjectionInv H.subtype σ π
      (IndV.mk H.subtype σ x w ⊗ₜ v))).val.val g =
      (indToCompactInduction hH (IndV.mk H.subtype σ x w)).val.val g ⊗ₜ[A] π g v from
    IndV.hom_ext H.subtype σ fun x ↦ LinearMap.ext fun w ↦ by
      simpa only [ev, ev', LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        LinearMap.proj_apply, Submodule.subtype_apply, IntertwiningMap.toLinearMap_apply]
        using h x w
  intro x w
  rw [indProjectionInv_apply_mk, indToCompactInduction_mk, indToCompactInduction_mk,
    compactInduction_apply_apply, compactInduction_apply_apply,
    compactInductionUnit_apply_val_val, compactInductionUnit_apply_val_val]
  split_ifs with hx
  · simp [← mul_apply_eq_comp, ← map_mul]
  · rw [zero_tmul]

/-- The projection formula sends the tensor product of the identity-coset vector of `w` with `v` to
the identity-coset vector of `w ⊗ v`. -/
@[simp]
theorem compactInductionProjectionEquiv_compactInductionUnit_tmul (hH : IsOpen (H : Set G))
    (w : V) (v : W) :
    compactInductionProjectionEquiv σ π hH (compactInductionUnit hH w ⊗ₜ v) =
      compactInductionUnit hH (w ⊗ₜ[A] v) := by
  classical
  refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  rw [compactInductionProjectionEquiv_tmul_val_val, compactInductionUnit_apply_val_val,
    compactInductionUnit_apply_val_val]
  split_ifs with hg
  · simp
  · rw [zero_tmul]

/-- The inverse of the projection formula sends the identity-coset vector of `w ⊗ v` to the tensor
product of the identity-coset vector of `w` with `v`. -/
@[simp]
theorem compactInductionProjectionEquiv_symm_compactInductionUnit (hH : IsOpen (H : Set G))
    (w : V) (v : W) :
    (compactInductionProjectionEquiv σ π hH).symm (compactInductionUnit hH (w ⊗ₜ[A] v)) =
      compactInductionUnit hH w ⊗ₜ v := by
  rw [← compactInductionProjectionEquiv_compactInductionUnit_tmul, Equiv.symm_apply_apply]

/-- The projection formula corresponds to the projection formula for algebraic induction. -/
theorem indProjectionEquiv_compactInductionToInd_compactInductionProjectionEquiv
    (hH : IsOpen (H : Set G)) (z : σ.compactInduction.toSubmodule ⊗[A] W) :
    indProjectionEquiv H.subtype σ π
        (compactInductionToInd hH (compactInductionProjectionEquiv σ π hH z)) =
      TensorProduct.map (compactInductionToInd hH).toLinearMap .id z := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f v =>
    have h : compactInductionToInd hH (compactInductionProjectionEquiv σ π hH (f ⊗ₜ v)) =
        indProjectionInv H.subtype σ π (compactInductionToInd hH f ⊗ₜ v) :=
      (congrArg (compactInductionToInd hH) (compactInductionProjectionEquiv_tmul σ π hH f v)).trans
        (compactInductionToInd_indToCompactInduction hH _)
    rw [h, ← indProjectionEquiv_symm_apply, Equiv.apply_symm_apply, TensorProduct.map_tmul,
      IntertwiningMap.toLinearMap_apply, LinearMap.id_apply]

variable {σ π} {σ' : Representation A H V'} [IsSmooth σ'] {π' : Representation A G W'}
  [IsSmooth π']

/-- The projection formula is natural in `σ` and `π`. -/
theorem compactInductionProjectionEquiv_natural (hH : IsOpen (H : Set G)) (φ : σ.IntertwiningMap σ')
    (ψ : π.IntertwiningMap π') (z : σ.compactInduction.toSubmodule ⊗[A] W) :
    compactInductionProjectionEquiv σ' π' hH ((compactInductionMap φ).tensor ψ z) =
      compactInductionMap (φ.tensor (ψ.res H.subtype))
        (compactInductionProjectionEquiv σ π hH z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f v =>
    refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
    rw [IntertwiningMap.tensor_apply, compactInductionProjectionEquiv_tmul_val_val,
      compactInductionMap_apply_apply, compactInductionMap_apply_apply,
      compactInductionProjectionEquiv_tmul_val_val, IntertwiningMap.tensor_apply,
      IntertwiningMap.coe_res, IntertwiningMap.isIntertwining]

section Restriction

variable (π) (hH : IsOpen (H : Set G))

/-- **Compact induction of a restriction.** For an open subgroup `H` of `G` and a smooth
representation `π` of `G`, the compact induction of `π|_H` is the tensor product of the permutation
representation `A[G ⧸ H]` with `π`. -/
noncomputable def compactInductionResEquiv :
    (compactInduction (π.comp H.subtype)).toRepresentation.Equiv
      ((ofMulAction A G (G ⧸ H)).tprod π) :=
  (compactInductionEquivInd hH).trans (indResEquiv π)

/-- The equivalence `c-Ind_H^G (π|_H) ≅ A[G ⧸ H] ⊗ π` sends the identity-coset vector of `w` to
`H ⊗ w`. -/
@[simp]
theorem compactInductionResEquiv_compactInductionUnit (w : W) :
    compactInductionResEquiv π hH (compactInductionUnit hH w) =
      MonoidAlgebra.single ((1 : G) : G ⧸ H) 1 ⊗ₜ[A] w := by
  rw [compactInductionResEquiv, Equiv.trans_apply, coe_compactInductionEquivInd,
    compactInductionToInd_compactInductionUnit, indResEquiv_apply_mk, inv_one, map_one,
    one_apply_eq_self]

/-- The inverse of `c-Ind_H^G (π|_H) ≅ A[G ⧸ H] ⊗ π` sends `a g H ⊗ w` to the translate by `g` of
the identity-coset vector of `a π(g⁻¹) w`. -/
theorem compactInductionResEquiv_symm_apply_single_tmul (g : G) (a : A) (w : W) :
    (compactInductionResEquiv π hH).symm (MonoidAlgebra.single (g : G ⧸ H) a ⊗ₜ[A] w) =
      (compactInduction (π.comp H.subtype)).toRepresentation g
        (compactInductionUnit hH (a • π g⁻¹ w)) := by
  have h : compactInductionResEquiv π hH
      ((compactInduction (π.comp H.subtype)).toRepresentation g
        (compactInductionUnit hH (a • π g⁻¹ w))) =
      MonoidAlgebra.single (g : G ⧸ H) a ⊗ₜ[A] w := by
    rw [← Equiv.coe_toIntertwiningMap, IntertwiningMap.isIntertwining,
      Equiv.coe_toIntertwiningMap, compactInductionResEquiv_compactInductionUnit]
    simp [ofMulAction_single, TensorProduct.smul_tmul']
  rw [← h, Equiv.symm_apply_apply]

variable {π}

/-- The equivalence `c-Ind_H^G (π|_H) ≅ A[G ⧸ H] ⊗ π` is natural in `π`. -/
theorem compactInductionResEquiv_natural (ψ : π.IntertwiningMap π')
    (f : (compactInduction (π.comp H.subtype)).toSubmodule) :
    compactInductionResEquiv π' hH (compactInductionMap (ψ.res H.subtype) f) =
      ψ.toLinearMap.lTensor _ (compactInductionResEquiv π hH f) := by
  obtain ⟨z, rfl⟩ : ∃ z, (compactInductionResEquiv π hH).symm z = f :=
    ⟨compactInductionResEquiv π hH f, Equiv.symm_apply_apply _ f⟩
  rw [Equiv.apply_symm_apply]
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a w =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | single q a =>
      induction q using QuotientGroup.induction_on with
      | H g =>
        have h : compactInductionMap (ψ.res H.subtype) ((compactInductionResEquiv π hH).symm
            (MonoidAlgebra.single (g : G ⧸ H) a ⊗ₜ[A] w)) =
              (compactInductionResEquiv π' hH).symm
                (MonoidAlgebra.single (g : G ⧸ H) a ⊗ₜ[A] ψ w) := by
          rw [compactInductionResEquiv_symm_apply_single_tmul,
            compactInductionResEquiv_symm_apply_single_tmul, IntertwiningMap.isIntertwining,
            compactInductionMap_compactInductionUnit, IntertwiningMap.coe_res, map_smul,
            IntertwiningMap.isIntertwining]
        rw [h, Equiv.apply_symm_apply, LinearMap.lTensor_tmul, IntertwiningMap.toLinearMap_apply]

end Restriction

end Representation
