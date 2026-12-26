/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import TauCeti.LinearAlgebra.Exact

/-!
# Quotients of two-term presentations along bicartesian squares

A linear map `i : E₁ → E₀` into a topological module presents the algebraic quotient
`E₀ ⧸ range i`, with the quotient topology. No closure of the range is taken, so this quotient
need not be Hausdorff. Consider a commutative square

```
E₁ --i--> E₀
|         |
f₁        f₀
v         v
F₁ --j--> F₀
```

and its mapping cone `E₁ → F₁ × E₀ → F₀`, given by `e ↦ (f₁ e, i e)` and `(z, x) ↦ j z - f₀ x`,
in the convention of `Function.Exact.bijective_mapQ_range_of_prod_coprod`. The square is
*bicartesian* when the mapping cone is strictly exact. We show that the algebraic comparison
`Function.Exact.quotientRangeLinearEquiv : E₀ ⧸ range i ≃ F₀ ⧸ range j` induced by `f₀` is then
a continuous linear equivalence (`Function.Exact.quotientRangeContinuousLinearEquiv`). The proof
uses only part of strict exactness: algebraic exactness of the cone in the middle, which also
encodes the commutativity of the square, and that its second map is an open surjection. Neither
`i` nor `j` has to be injective, and `E₁` needs no topology.

Consequently boundedness in the quotient does not depend on the presentation: a subset of `E₀`
has von Neumann bounded image in `E₀ ⧸ range i` exactly when its image under `f₀` has von Neumann
bounded image in `F₀ ⧸ range j` (`Function.Exact.isVonNBounded_image_mkQ_image_iff`). This is the
form in which Colmez and Nizioł impose uniform boundedness on functors with values in the left
heart of locally convex spaces, whose objects are injective two-term presentations up to
bicartesian squares.

## Main definitions

* `Function.Exact.quotientRangeContinuousLinearEquiv`: the continuous linear equivalence
  `E₀ ⧸ range i ≃L[R] F₀ ⧸ range j` induced by a square whose mapping cone is exact in the middle
  and has an open surjective second map.

## Main results

* `Function.Exact.continuous_quotientRangeLinearEquiv` and
  `Function.Exact.isOpenMap_quotientRangeLinearEquiv`: the algebraic comparison is continuous
  when `f₀` is, and open when the cone's second map is.
* `Function.Exact.quotientRangeContinuousLinearEquiv_mk`: the equivalence sends the class of `x`
  to the class of `f₀ x`.
* `Function.Exact.toLinearEquiv_quotientRangeContinuousLinearEquiv`: its underlying linear
  equivalence is the algebraic comparison `Function.Exact.quotientRangeLinearEquiv`.
* `Function.Exact.isVonNBounded_image_mkQ_image_iff`: von Neumann boundedness of images in the
  quotient is the same in both presentations.

## References

* P. Colmez and W. Nizioł, *On the cohomology of `p`-adic analytic spaces, II: The
  `C_st`-conjecture* (2025), Definition 4.1 and Remark 4.3.
* J.-P. Schneiders, *Quasi-abelian categories and sheaves*, Mém. Soc. Math. Fr. 76 (1999),
  Corollary 1.2.21.
-/

public section

open Set
open scoped Pointwise

namespace Function.Exact

section Ring

variable {R E₁ E₀ F₁ F₀ : Type*} [Ring R]
  [AddCommGroup E₁] [Module R E₁]
  [AddCommGroup E₀] [Module R E₀] [TopologicalSpace E₀]
  [AddCommGroup F₁] [Module R F₁] [TopologicalSpace F₁]
  [AddCommGroup F₀] [Module R F₀] [TopologicalSpace F₀]
  {i : E₁ →ₗ[R] E₀} {f₁ : E₁ →ₗ[R] F₁} {f₀ : E₀ →L[R] F₀} {j : F₁ →ₗ[R] F₀}

omit [TopologicalSpace F₁] in
/-- The algebraic comparison of the quotients of a square with exact mapping cone is continuous
for the quotient topologies when `f₀` is continuous. -/
theorem continuous_quotientRangeLinearEquiv
    (h : Exact (f₁.prod i) (j.coprod (-(f₀ : E₀ →ₗ[R] F₀))))
    (hsurj : Surjective (j.coprod (-(f₀ : E₀ →ₗ[R] F₀)))) :
    Continuous (h.quotientRangeLinearEquiv hsurj) :=
  (LinearMap.range i).isQuotientMap_mkQ.continuous_iff.2 <|
    ((LinearMap.range j).continuous_mkQ.comp f₀.continuous).congr fun x ↦
      (h.quotientRangeLinearEquiv_mk hsurj x).symm

/-- If the second map of the mapping cone is open, the algebraic comparison of the quotients is
open for the quotient topologies. -/
theorem isOpenMap_quotientRangeLinearEquiv
    (h : Exact (f₁.prod i) (j.coprod (-(f₀ : E₀ →ₗ[R] F₀))))
    (hsurj : Surjective (j.coprod (-(f₀ : E₀ →ₗ[R] F₀))))
    (hopen : IsOpenMap (j.coprod (-(f₀ : E₀ →ₗ[R] F₀)))) :
    IsOpenMap (h.quotientRangeLinearEquiv hsurj) := by
  set e := h.quotientRangeLinearEquiv hsurj
  -- The saturation of the image of `-U` is the image under the cone's second map of the pairs
  -- `(z, x)` with the class of `x` in `U`.
  have hneg (U : Set (E₀ ⧸ LinearMap.range i)) (hU : IsOpen U) : IsOpen (e '' (-U)) := by
    rw [← (LinearMap.range j).isQuotientMap_mkQ.isOpen_preimage]
    convert hopen _ ((hU.preimage (LinearMap.range i).continuous_mkQ).preimage continuous_snd)
      using 1
    ext y
    constructor
    · rintro ⟨u, hu, hy⟩
      induction u using Submodule.Quotient.induction_on with | _ x
      rw [quotientRangeLinearEquiv_mk, Submodule.mkQ_apply, Submodule.Quotient.eq] at hy
      obtain ⟨z, hz⟩ := hy
      exact ⟨(-z, -x), by simpa using hu, by simp [hz]⟩
    · rintro ⟨⟨z, x⟩, hx, rfl⟩
      refine ⟨Submodule.Quotient.mk (-x), by simpa using hx, ?_⟩
      rw [quotientRangeLinearEquiv_mk, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact ⟨-z, by simp⟩
  -- Since `e` is a continuous injection, negation preserves open sets of the quotient.
  intro U hU
  have hU' : IsOpen (-U) := by
    rw [← e.injective.preimage_image (-U)]
    exact (hneg U hU).preimage (h.continuous_quotientRangeLinearEquiv hsurj)
  simpa using hneg (-U) hU'

/-- **Quotients along a bicartesian square.** Let `f₀ ∘ i = j ∘ f₁` be a square of linear maps
`i : E₁ → E₀`, `j : F₁ → F₀` and continuous `f₀ : E₀ → F₀`, whose mapping cone
`E₁ → F₁ × E₀ → F₀`, `e ↦ (f₁ e, i e)`, `(z, x) ↦ j z - f₀ x`, is exact in the middle (this
includes the commutativity of the square) and has an open surjective second map. Then `f₀`
induces a continuous linear equivalence between the algebraic quotients `E₀ ⧸ range i` and
`F₀ ⧸ range j`, each with its quotient topology. These hypotheses hold when the square is
bicartesian, that is, when its mapping cone is strictly exact. -/
noncomputable def quotientRangeContinuousLinearEquiv
    (h : Exact (f₁.prod i) (j.coprod (-(f₀ : E₀ →ₗ[R] F₀))))
    (hsurj : Surjective (j.coprod (-(f₀ : E₀ →ₗ[R] F₀))))
    (hopen : IsOpenMap (j.coprod (-(f₀ : E₀ →ₗ[R] F₀)))) :
    (E₀ ⧸ LinearMap.range i) ≃L[R] F₀ ⧸ LinearMap.range j where
  toLinearEquiv := h.quotientRangeLinearEquiv hsurj
  continuous_toFun := h.continuous_quotientRangeLinearEquiv hsurj
  continuous_invFun := (h.quotientRangeLinearEquiv hsurj).toEquiv.continuous_symm_iff.2
    (h.isOpenMap_quotientRangeLinearEquiv hsurj hopen)

variable (h : Exact (f₁.prod i) (j.coprod (-(f₀ : E₀ →ₗ[R] F₀))))
  (hsurj : Surjective (j.coprod (-(f₀ : E₀ →ₗ[R] F₀))))
  (hopen : IsOpenMap (j.coprod (-(f₀ : E₀ →ₗ[R] F₀))))

/-- The comparison of quotients along a bicartesian square is the algebraic comparison
`Function.Exact.quotientRangeLinearEquiv`. -/
@[simp]
theorem toLinearEquiv_quotientRangeContinuousLinearEquiv :
    (h.quotientRangeContinuousLinearEquiv hsurj hopen).toLinearEquiv =
      h.quotientRangeLinearEquiv hsurj :=
  (rfl)

/-- The comparison of quotients along a bicartesian square sends the class of `x` to the class
of `f₀ x`. -/
@[simp]
theorem quotientRangeContinuousLinearEquiv_mk (x : E₀) :
    h.quotientRangeContinuousLinearEquiv hsurj hopen (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f₀ x) := by
  rw [← ContinuousLinearEquiv.coe_toLinearEquiv, toLinearEquiv_quotientRangeContinuousLinearEquiv,
    quotientRangeLinearEquiv_mk, ContinuousLinearMap.coe_coe]

/-- The inverse comparison of quotients along a bicartesian square sends the class of `f₀ x` to
the class of `x`. -/
@[simp]
theorem quotientRangeContinuousLinearEquiv_symm_mk (x : E₀) :
    (h.quotientRangeContinuousLinearEquiv hsurj hopen).symm (Submodule.Quotient.mk (f₀ x)) =
      Submodule.Quotient.mk x := by
  rw [ContinuousLinearEquiv.symm_apply_eq, quotientRangeContinuousLinearEquiv_mk]

/-- The comparison of quotients along a bicartesian square, composed with the projection of `E₀`,
is the projection of `F₀` composed with `f₀`. -/
theorem quotientRangeContinuousLinearEquiv_comp_mkQ :
    ⇑(h.quotientRangeContinuousLinearEquiv hsurj hopen) ∘ (LinearMap.range i).mkQ =
      (LinearMap.range j).mkQ ∘ f₀ :=
  funext (h.quotientRangeContinuousLinearEquiv_mk hsurj hopen)

end Ring

section NormedDivisionRing

variable {𝕜 E₁ E₀ F₁ F₀ : Type*} [NormedDivisionRing 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁]
  [AddCommGroup E₀] [Module 𝕜 E₀] [TopologicalSpace E₀]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₀] [Module 𝕜 F₀] [TopologicalSpace F₀]
  {i : E₁ →ₗ[𝕜] E₀} {f₁ : E₁ →ₗ[𝕜] F₁} {f₀ : E₀ →L[𝕜] F₀} {j : F₁ →ₗ[𝕜] F₀}

/-- **Boundedness does not depend on the presentation.** Along a bicartesian square, a subset `S`
of `E₀` has von Neumann bounded image in the quotient `E₀ ⧸ range i` exactly when `f₀ '' S` has
von Neumann bounded image in `F₀ ⧸ range j`, both quotients carrying the quotient topology. -/
theorem isVonNBounded_image_mkQ_image_iff
    (h : Exact (f₁.prod i) (j.coprod (-(f₀ : E₀ →ₗ[𝕜] F₀))))
    (hsurj : Surjective (j.coprod (-(f₀ : E₀ →ₗ[𝕜] F₀))))
    (hopen : IsOpenMap (j.coprod (-(f₀ : E₀ →ₗ[𝕜] F₀)))) {S : Set E₀} :
    Bornology.IsVonNBounded 𝕜 ((LinearMap.range j).mkQ '' (f₀ '' S)) ↔
      Bornology.IsVonNBounded 𝕜 ((LinearMap.range i).mkQ '' S) := by
  rw [← image_comp, ← h.quotientRangeContinuousLinearEquiv_comp_mkQ hsurj hopen, image_comp]
  set e := h.quotientRangeContinuousLinearEquiv hsurj hopen
  have he : Topology.IsInducing (e : (E₀ ⧸ LinearMap.range i) →ₗ[𝕜] F₀ ⧸ LinearMap.range j) := by
    simpa [ContinuousLinearEquiv.coe_toHomeomorph] using e.toHomeomorph.isInducing
  simpa using he.isVonNBounded_iff.symm

end NormedDivisionRing

end Function.Exact
