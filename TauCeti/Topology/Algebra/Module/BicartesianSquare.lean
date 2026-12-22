/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Analysis.LocallyConvex.Bounded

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

and its mapping cone `E₁ → E₀ × F₁ → F₀`, given by `e ↦ (i e, -f₁ e)` and `(x, z) ↦ f₀ x + j z`.
The square is *bicartesian* when the mapping cone is strictly exact. We show that the comparison
map `E₀ ⧸ range i → F₀ ⧸ range j` induced by `f₀` is then a continuous linear equivalence
(`Function.Exact.quotientRangeContinuousLinearEquiv`). The proof uses only part of strict
exactness: algebraic exactness of the cone in the middle, which also encodes the commutativity of
the square, and that its second map is an open surjection. Neither `i` nor `j` has to be
injective, and `E₁` needs no topology.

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

* `Function.Exact.injective_mapQ`, `Function.Exact.surjective_mapQ` and
  `Function.Exact.isOpenMap_mapQ`: the comparison map `E₀ ⧸ range i → F₀ ⧸ range j` is injective
  when the cone is exact in the middle, and surjective, respectively open, when the cone's second
  map is.
* `Function.Exact.quotientRangeContinuousLinearEquiv_mk`: the equivalence sends the class of `x`
  to the class of `f₀ x`.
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

namespace Function.Exact

section Algebra

variable {R E₁ E₀ F₁ F₀ : Type*} [Ring R] [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₀]
  [Module R E₀] [AddCommGroup F₁] [Module R F₁] [AddCommGroup F₀] [Module R F₀]
  {i : E₁ →ₗ[R] E₀} {f₁ : E₁ →ₗ[R] F₁} {f₀ : E₀ →ₗ[R] F₀} {j : F₁ →ₗ[R] F₀}

/-- Exactness of the mapping cone at its first map gives the commutativity of the square, so `f₀`
carries the range of `i` into the range of `j`. -/
theorem range_le_comap_range (h : Exact (i.prod (-f₁)) (f₀.coprod j)) :
    LinearMap.range i ≤ (LinearMap.range j).comap f₀ := by
  rintro _ ⟨e, rfl⟩
  refine ⟨f₁ e, ?_⟩
  have : f₀ (i e) + j (-f₁ e) = 0 := h.apply_apply_eq_zero e
  rw [map_neg, add_neg_eq_zero] at this
  exact this.symm

/-- The comparison map between the quotients of the two presentations of a square whose mapping
cone is exact in the middle is injective. -/
theorem injective_mapQ (h : Exact (i.prod (-f₁)) (f₀.coprod j)) :
    Injective ((LinearMap.range i).mapQ (LinearMap.range j) f₀ h.range_le_comap_range) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  induction q using Submodule.Quotient.induction_on with | _ x
  rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨z, hz⟩ := hq
  obtain ⟨e, he⟩ := (h (x, -z)).1 (by simp [hz])
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨e, congrArg Prod.fst he⟩

/-- The classes in `F₀ ⧸ range j` lying over the image of a set `U` of classes of `E₀ ⧸ range i`
under the comparison map are the images under the cone's second map `(x, z) ↦ f₀ x + j z` of the
pairs `(x, z)` with the class of `x` in `U`. -/
theorem preimage_mkQ_image_mapQ (h : Exact (i.prod (-f₁)) (f₀.coprod j))
    (U : Set (E₀ ⧸ LinearMap.range i)) :
    (LinearMap.range j).mkQ ⁻¹'
        ((LinearMap.range i).mapQ (LinearMap.range j) f₀ h.range_le_comap_range '' U) =
      f₀.coprod j '' (Prod.fst ⁻¹' ((LinearMap.range i).mkQ ⁻¹' U)) := by
  ext y
  constructor
  · rintro ⟨u, hu, hy⟩
    induction u using Submodule.Quotient.induction_on with | _ x
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).1 hy
    exact ⟨(x, -z), hu, by simp [hz]⟩
  · rintro ⟨⟨x, z⟩, hx, rfl⟩
    refine ⟨_, hx, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq]
    simp

/-- If the second map of the mapping cone is surjective, so is the comparison map between the
quotients of the two presentations. -/
theorem surjective_mapQ (h : Exact (i.prod (-f₁)) (f₀.coprod j))
    (hsurj : Surjective (f₀.coprod j)) :
    Surjective ((LinearMap.range i).mapQ (LinearMap.range j) f₀ h.range_le_comap_range) :=
  fun y ↦ by
    induction y using Submodule.Quotient.induction_on with | _ y
    have hy : y ∈ (LinearMap.range j).mkQ ⁻¹'
        ((LinearMap.range i).mapQ (LinearMap.range j) f₀ h.range_le_comap_range '' univ) := by
      rw [h.preimage_mkQ_image_mapQ]
      exact ⟨_, trivial, (hsurj y).choose_spec⟩
    obtain ⟨u, -, hu⟩ := hy
    exact ⟨u, hu⟩

end Algebra

section Ring

variable {R E₁ E₀ F₁ F₀ : Type*} [Ring R]
  [AddCommGroup E₁] [Module R E₁]
  [AddCommGroup E₀] [Module R E₀] [TopologicalSpace E₀]
  [AddCommGroup F₁] [Module R F₁] [TopologicalSpace F₁]
  [AddCommGroup F₀] [Module R F₀] [TopologicalSpace F₀]
  {i : E₁ →ₗ[R] E₀} {f₁ : E₁ →ₗ[R] F₁} {f₀ : E₀ →L[R] F₀} {j : F₁ →ₗ[R] F₀}

/-- If the second map of the mapping cone is open, so is the comparison map between the quotients
of the two presentations, each with its quotient topology. -/
theorem isOpenMap_mapQ {f₀ : E₀ →ₗ[R] F₀} (h : Exact (i.prod (-f₁)) (f₀.coprod j))
    (hopen : IsOpenMap (f₀.coprod j)) :
    IsOpenMap ((LinearMap.range i).mapQ (LinearMap.range j) f₀ h.range_le_comap_range) :=
  fun U hU ↦ by
    rw [← (LinearMap.range j).isQuotientMap_mkQ.isOpen_preimage, h.preimage_mkQ_image_mapQ]
    exact hopen _ ((hU.preimage continuous_quot_mk).preimage continuous_fst)

/-- **Quotients along a bicartesian square.** Let `f₀ ∘ i = j ∘ f₁` be a square of linear maps
`i : E₁ → E₀`, `j : F₁ → F₀` and continuous `f₀ : E₀ → F₀`, whose mapping cone
`E₁ → E₀ × F₁ → F₀`, `e ↦ (i e, -f₁ e)`, `(x, z) ↦ f₀ x + j z`, is exact in the middle (this
includes the commutativity of the square) and has an open surjective second map. Then `f₀`
induces a continuous linear equivalence between the algebraic quotients `E₀ ⧸ range i` and
`F₀ ⧸ range j`, each with its quotient topology. These hypotheses hold when the square is
bicartesian, that is, when its mapping cone is strictly exact. -/
noncomputable def quotientRangeContinuousLinearEquiv
    (h : Exact (i.prod (-f₁)) ((f₀ : E₀ →ₗ[R] F₀).coprod j))
    (hsurj : Surjective ((f₀ : E₀ →ₗ[R] F₀).coprod j))
    (hopen : IsOpenMap ((f₀ : E₀ →ₗ[R] F₀).coprod j)) :
    (E₀ ⧸ LinearMap.range i) ≃L[R] F₀ ⧸ LinearMap.range j :=
  let φ := (LinearMap.range i).mapQ (LinearMap.range j) (f₀ : E₀ →ₗ[R] F₀) h.range_le_comap_range
  let e := LinearEquiv.ofBijective φ ⟨h.injective_mapQ, h.surjective_mapQ hsurj⟩
  { toLinearEquiv := e
    continuous_toFun := (LinearMap.range i).isQuotientMap_mkQ.continuous_iff.2
      (continuous_quot_mk.comp f₀.continuous)
    continuous_invFun := e.toEquiv.continuous_symm_iff.2 (h.isOpenMap_mapQ hopen) }

variable (h : Exact (i.prod (-f₁)) ((f₀ : E₀ →ₗ[R] F₀).coprod j))
  (hsurj : Surjective ((f₀ : E₀ →ₗ[R] F₀).coprod j))
  (hopen : IsOpenMap ((f₀ : E₀ →ₗ[R] F₀).coprod j))

/-- The comparison of quotients along a bicartesian square sends the class of `x` to the class
of `f₀ x`. -/
@[simp]
theorem quotientRangeContinuousLinearEquiv_mk (x : E₀) :
    h.quotientRangeContinuousLinearEquiv hsurj hopen (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f₀ x) :=
  (rfl)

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
  (rfl)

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
    (h : Exact (i.prod (-f₁)) ((f₀ : E₀ →ₗ[𝕜] F₀).coprod j))
    (hsurj : Surjective ((f₀ : E₀ →ₗ[𝕜] F₀).coprod j))
    (hopen : IsOpenMap ((f₀ : E₀ →ₗ[𝕜] F₀).coprod j)) {S : Set E₀} :
    Bornology.IsVonNBounded 𝕜 ((LinearMap.range j).mkQ '' (f₀ '' S)) ↔
      Bornology.IsVonNBounded 𝕜 ((LinearMap.range i).mkQ '' S) := by
  rw [← image_comp, ← h.quotientRangeContinuousLinearEquiv_comp_mkQ hsurj hopen, image_comp,
    ContinuousLinearEquiv.isVonNBounded_image_iff]

end NormedDivisionRing

end Function.Exact
