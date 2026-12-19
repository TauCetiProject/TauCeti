/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.DegreeThree
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The transgression of a 3-cocycle along conjugation

Let a group `G` act trivially on a commutative group `M`, and let `f` be a multiplicative
`3`-cocycle of `G` with values in `M`. The transgression of `f` is the function

`b_a(h, g) = f(a, h, g) * f(h, h⁻¹ah, g)⁻¹ * f(h, g, (hg)⁻¹ahg)`.

It satisfies `b_a(g, h) * b_a(gh, l) = b_a(g, hl) * b_{g⁻¹ag}(h, l)`. Thus `b` is a `2`-cocycle of
`G` with values in the functions on `G`, where `G` acts on itself by conjugation. These scalars
appear in the multiplication of the twisted double of a finite group.

## Main definitions

* `TauCeti.groupCohomology.conjTransgression`: the function `b_a(h, g)`.

## Main results

* `TauCeti.groupCohomology.IsMulCocycle₃.conjTransgression_mul_conjTransgression`: the twisted
  `2`-cocycle identity.
* `TauCeti.groupCohomology.IsMulCocycle₃.conjTransgression_one_left` and `_one_right`: if `f` is
  normalized, then `b_a(1, g) = 1` and `b_a(h, 1) = 1`.
* `TauCeti.groupCohomology.conjTransgression_one`, `_mul`, `_inv`, `_div`: the transgression is
  compatible with the pointwise operations on `f`.
* `TauCeti.groupCohomology.IsMulCocycle₃.conjTransgression_one_conj`: if `f` is normalized, then
  `b_1(h, g) = 1`.

## References

* C. Goff and G. Mason, *Generalized Twisted Quantum Doubles and the McKay Correspondence*,
  arXiv:0912.0300 (2009), §2.
-/

public section

namespace TauCeti.groupCohomology

variable {G M : Type*} [Group G] [CommGroup M]

/-- The transgression `b_a(h, g) = f(a, h, g) * f(h, h⁻¹ah, g)⁻¹ * f(h, g, (hg)⁻¹ahg)` of a
function `f` of three group variables along conjugation. -/
def conjTransgression (f : G × G × G → M) (a h g : G) : M :=
  f (a, h, g) / f (h, h⁻¹ * a * h, g) * f (h, g, (h * g)⁻¹ * a * (h * g))

/-- The defining formula of the transgression. -/
theorem conjTransgression_apply (f : G × G × G → M) (a h g : G) :
    conjTransgression f a h g =
      f (a, h, g) / f (h, h⁻¹ * a * h, g) * f (h, g, (h * g)⁻¹ * a * (h * g)) := by
  rw [conjTransgression]

/-- The transgression of the constant function `1` is `1`. -/
@[simp]
theorem conjTransgression_one (a h g : G) : conjTransgression (1 : G × G × G → M) a h g = 1 := by
  simp [conjTransgression_apply]

/-- The transgression of a product is the product of the transgressions. -/
@[simp]
theorem conjTransgression_mul (f f' : G × G × G → M) (a h g : G) :
    conjTransgression (f * f') a h g = conjTransgression f a h g * conjTransgression f' a h g := by
  simp only [conjTransgression_apply, Pi.mul_apply]
  rw [mul_div_mul_comm, mul_mul_mul_comm]

/-- The transgression of an inverse is the inverse of the transgression. -/
@[simp]
theorem conjTransgression_inv (f : G × G × G → M) (a h g : G) :
    conjTransgression f⁻¹ a h g = (conjTransgression f a h g)⁻¹ := by
  simp only [conjTransgression_apply, Pi.inv_apply, mul_inv, inv_div, inv_div_inv]

/-- The transgression of a quotient is the quotient of the transgressions. -/
@[simp]
theorem conjTransgression_div (f f' : G × G × G → M) (a h g : G) :
    conjTransgression (f / f') a h g = conjTransgression f a h g / conjTransgression f' a h g := by
  rw [div_eq_mul_inv, conjTransgression_mul, conjTransgression_inv, ← div_eq_mul_inv]

namespace IsMulCocycle₃

variable {f : G × G × G → M}

/-- **The transgression is a twisted `2`-cocycle**: for a `3`-cocycle with trivial action on the
coefficients, `b_a(g, h) * b_a(gh, l) = b_a(g, hl) * b_{g⁻¹ag}(h, l)`. -/
theorem conjTransgression_mul_conjTransgression [SMul G M] (hf : IsMulCocycle₃ f)
    (htriv : ∀ (g : G) (x : M), g • x = x) (a g h l : G) :
    conjTransgression f a g h * conjTransgression f a (g * h) l =
      conjTransgression f a g (h * l) * conjTransgression f (g⁻¹ * a * g) h l := by
  -- Name the conjugates of `a`, so that the cocycle identities use the same arguments.
  obtain ⟨y, hy⟩ : ∃ y, y = g⁻¹ * a * g := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = h⁻¹ * y * h := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = l⁻¹ * z * l := ⟨_, rfl⟩
  have hz' : (g * h)⁻¹ * a * (g * h) = z := by rw [hz, hy]; group
  have hw' : (g * h * l)⁻¹ * a * (g * h * l) = w := by rw [hw, hz, hy]; group
  have hw'' : (h * l)⁻¹ * y * (h * l) = w := by rw [hw, hz]; group
  have hgy : g * y = a * g := by rw [hy]; group
  have hhz : h * z = y * h := by rw [hz]; group
  have hlw : l * w = z * l := by rw [hw]; group
  simp only [conjTransgression_apply, ← hy, ← hz, ← mul_assoc g h l, hz', hw', hw'']
  -- The identity is the combination of four instances of the cocycle identity.
  have e₁ := congrArg Additive.ofMul ((isMulCocycle₃_iff f).1 hf a g h l)
  have e₂ := congrArg Additive.ofMul ((isMulCocycle₃_iff f).1 hf g y h l)
  have e₃ := congrArg Additive.ofMul ((isMulCocycle₃_iff f).1 hf g h z l)
  have e₄ := congrArg Additive.ofMul ((isMulCocycle₃_iff f).1 hf g h l w)
  simp only [htriv, hgy, hhz, hlw, ofMul_mul] at e₁ e₂ e₃ e₄
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  linear_combination (norm := abel) e₂ + e₄ - e₁ - e₃

/-- A trivial scalar action on a commutative group is an action by automorphisms. The normalization
lemmas below use it to apply the general facts on `3`-cocycles. -/
private abbrev mulDistribMulActionOfTrivial [SMul G M] (htriv : ∀ (g : G) (x : M), g • x = x) :
    MulDistribMulAction G M where
  one_smul := htriv 1
  mul_smul g h x := by rw [htriv, htriv, htriv]
  smul_mul g x y := by rw [htriv, htriv, htriv]
  smul_one g := htriv g 1

/-- If the `3`-cocycle `f` is normalized, then its transgression satisfies `b_a(1, g) = 1`. -/
theorem conjTransgression_one_left [SMul G M] (hf : IsMulCocycle₃ f)
    (htriv : ∀ (g : G) (x : M), g • x = x) (h1 : ∀ g j : G, f (g, 1, j) = 1) (a g : G) :
    conjTransgression f a 1 g = 1 := by
  let _ := mulDistribMulActionOfTrivial htriv
  simp [conjTransgression_apply, h1, map_one_fst_of_isMulCocycle₃ hf]

/-- If the `3`-cocycle `f` is normalized, then its transgression satisfies `b_a(h, 1) = 1`. -/
theorem conjTransgression_one_right [SMul G M] (hf : IsMulCocycle₃ f)
    (htriv : ∀ (g : G) (x : M), g • x = x) (h1 : ∀ g j : G, f (g, 1, j) = 1) (a h : G) :
    conjTransgression f a h 1 = 1 := by
  let _ := mulDistribMulActionOfTrivial htriv
  simp [conjTransgression_apply, h1, map_one_thd_of_isMulCocycle₃ hf]

/-- If the `3`-cocycle `f` is normalized, then its transgression satisfies `b_1(h, g) = 1`. -/
theorem conjTransgression_one_conj [SMul G M] (hf : IsMulCocycle₃ f)
    (htriv : ∀ (g : G) (x : M), g • x = x) (h1 : ∀ g j : G, f (g, 1, j) = 1) (h g : G) :
    conjTransgression f 1 h g = 1 := by
  let _ := mulDistribMulActionOfTrivial htriv
  simp [conjTransgression_apply, h1, map_one_fst_of_isMulCocycle₃ hf,
    map_one_thd_of_isMulCocycle₃ hf]

end IsMulCocycle₃

end TauCeti.groupCohomology
