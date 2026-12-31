/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorSquare
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RepresentationTheory.Tensor.Power

/-!
# Tensor-square decompositions of representations

When `2` is invertible, the tensor square of a representation splits into its symmetric and
exterior squares. This file lifts the natural linear decomposition to representations. The
corresponding character identities hold on free modules of any rank over a commutative ring,
without assuming that `2` is invertible.

In finite rank the two identities read the same exact sequence `⋀²M → M ⊗ M → Sym²M` twice.
Reading it against `g` acting diagonally gives the sum `χ(g)² = χ_{Sym²}(g) + χ_{Λ²}(g)`. The
same diagonal action *composed with the swap of the two tensor factors* gives the difference:
the swap is `-1` on the exterior square and `+1` on the symmetric square, while its composite
with the diagonal action has trace `χ(g²)`. So `χ_{Sym²}(g) - χ_{Λ²}(g) = χ(g²)`, and adding and
subtracting the two identities gives the doubled formulas `2·χ_{Sym²}(g) = χ(g)² + χ(g²)` and
`2·χ_{Λ²}(g) = χ(g)² - χ(g²)`. In characteristic two the left sides vanish and the sum and
difference identities coincide, so these formulas do not determine the individual characters.

## Main definitions

* `Representation.tensorSquareEquivSymmetricExterior` splits the second tensor power.
* `Representation.tprodSelfEquivSymmetricExterior` splits the binary tensor product
  of a representation with itself.

## Main results

* `Representation.char_tensorSquare` is the tensor-square character identity, the sum
  `χ(g)² = χ_{Sym²}(g) + χ_{Λ²}(g)`.
* `Representation.char_symmetricSquare_sub_char_exteriorSquare` is the companion difference
  `χ_{Sym²}(g) - χ_{Λ²}(g) = χ(g²)`.
* `Representation.two_mul_char_symmetricSquare` and
  `Representation.two_mul_char_exteriorSquare` are the doubled formulas.
* `Representation.char_symmetricSquare` and `Representation.char_exteriorSquare` are the
  halved forms over a field of characteristic different from two.

## Implementation notes

We specialize `LinearMap.trace_piTensorProduct_map_two` and
`LinearMap.trace_symmetricPower_sub_trace_exteriorPower` to the action of a representation.
In infinite rank the bases of both squares are infinite as well, so all three characters vanish
by the convention for `LinearMap.trace`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Lecture 6 and Exercise 2.2.
* J.-P. Serre, *Linear Representations of Finite Groups*, §2.1 and §13.2.
* Mathlib's exterior-power universal-property, pairing, and basis APIs, by Sophie Morel,
  Joël Riou, and Daniel Morrison.
-/

public section

open scoped TensorProduct

universe u v w

variable {R : Type u} {G : Type v} {M : Type w}

namespace Representation

section Splitting

variable [CommRing R] [Invertible (2 : R)] [Monoid G]
variable [AddCommGroup M] [Module R M]

/-- The tensor square of a representation is equivalent to the product of its symmetric and
exterior squares when `2` is invertible. -/
noncomputable def tensorSquareEquivSymmetricExterior (ρ : Representation R G M) :
    (ρ.tensorPower 2).Equiv ((ρ.symmetricPower 2).prod (ρ.exteriorPower 2)) :=
  .mk (TauCeti.tensorSquareEquivSymmetricExterior R M) fun g ↦ by
    apply LinearMap.ext_on (PiTensorProduct.span_tprod_eq_top (R := R))
    rintro _ ⟨f, rfl⟩
    simp only [LinearMap.comp_apply, tensorPower_apply, PiTensorProduct.map_tprod]
    -- Unfold the representation action and product wrappers to compare their pure-tensor values.
    change TauCeti.tensorSquareEquivSymmetricExterior R M
        (PiTensorProduct.tprod R fun i ↦ ρ g (f i)) =
      ((ρ.symmetricPower 2).prod (ρ.exteriorPower 2)) g
        (TauCeti.tensorSquareEquivSymmetricExterior R M (PiTensorProduct.tprod R f))
    have h₁ := TauCeti.tensorSquareEquivSymmetricExterior_tprod R M
      (fun i ↦ ρ g (f i))
    have h₂ := TauCeti.tensorSquareEquivSymmetricExterior_tprod R M f
    rw [h₁, h₂]
    simp only [prod_apply_apply, symmetricPower_apply, SymmetricPower.map_tprod,
      exteriorPower_apply, exteriorPower.map_apply_ιMulti, Prod.mk.injEq, true_and]
    apply congrArg (exteriorPower.ιMulti R 2)
    funext i
    rfl

/-- The underlying linear equivalence of the tensor-square decomposition is the natural
linear-algebraic decomposition. -/
@[simp]
theorem tensorSquareEquivSymmetricExterior_toLinearEquiv (ρ : Representation R G M) :
    ρ.tensorSquareEquivSymmetricExterior.toLinearEquiv =
      TauCeti.tensorSquareEquivSymmetricExterior R M :=
  (rfl)

variable (ρ : Representation R G M)

/-- The symmetric and alternating quotient maps split the binary tensor square
of a representation when `2` is invertible. -/
noncomputable def tprodSelfEquivSymmetricExterior :
    (ρ.tprod ρ).Equiv ((ρ.symmetricPower 2).prod (ρ.exteriorPower 2)) :=
  .trans (.mk (TauCeti.tensorProductEquivTensorSquare R M) fun g ↦ by
    simpa only [tprod_apply, tensorPower_apply] using
      TauCeti.tensorProductEquivTensorSquare_comp_map R M (ρ g))
    ρ.tensorSquareEquivSymmetricExterior

/-- The underlying linear map uses the binary tensor comparison followed by the
canonical splitting of the second tensor power. -/
@[simp]
theorem tprodSelfEquivSymmetricExterior_toLinearEquiv :
    ρ.tprodSelfEquivSymmetricExterior.toLinearEquiv =
      TauCeti.tensorProductEquivTensorSquare R M ≪≫ₗ
        TauCeti.tensorSquareEquivSymmetricExterior R M :=
  (rfl)

/-- A pure tensor maps to its symmetric class and its wedge. -/
@[simp]
theorem tprodSelfEquivSymmetricExterior_tmul (x y : M) :
    ρ.tprodSelfEquivSymmetricExterior (x ⊗ₜ[R] y) =
      (SymmetricPower.tprod R ![x, y], exteriorPower.ιMulti R 2 ![x, y]) := by
  rw [← Equiv.coe_toIntertwiningMap, ← Equiv.toLinearEquiv_apply,
    tprodSelfEquivSymmetricExterior_toLinearEquiv, LinearEquiv.trans_apply,
    TauCeti.tensorProductEquivTensorSquare_tmul, TauCeti.tensorSquareEquivSymmetricExterior_tprod]

/-- The inverse splitting adds the symmetric and antisymmetric representatives. -/
@[simp]
theorem tprodSelfEquivSymmetricExterior_symm_apply (z : (Sym[R]^2M) × (⋀[R]^2 M)) :
    ρ.tprodSelfEquivSymmetricExterior.symm z =
      (TauCeti.tensorProductEquivTensorSquare R M).symm
        (SymmetricPower.toTensorSquare R M z.1 + exteriorPower.toTensorSquare R M z.2) := by
  rw [← Equiv.coe_symm, tprodSelfEquivSymmetricExterior_toLinearEquiv,
    LinearEquiv.symm_trans_apply, TauCeti.tensorSquareEquivSymmetricExterior_symm_apply]

end Splitting

section Characters

variable [CommRing R] [Monoid G]
variable [AddCommGroup M] [Module R M] [Module.Free R M]

/-- On a free module over a commutative ring, the square of the character is the sum of the
symmetric-square and exterior-square characters. -/
theorem char_tensorSquare (ρ : Representation R G M) (g : G) : (ρ.character g) ^ 2 =
      (ρ.symmetricPower 2).character g + (ρ.exteriorPower 2).character g := by
  rw [← char_tensorPower ρ 2 g]
  simpa only [character, tensorPower_apply, symmetricPower_apply, exteriorPower_apply] using
    (ρ g).trace_piTensorProduct_map_two

/-- **The difference of the two square characters is the character at the square.**
Like `Representation.char_tensorSquare`, this holds even in characteristic two. -/
theorem char_symmetricSquare_sub_char_exteriorSquare (ρ : Representation R G M) (g : G) :
    (ρ.symmetricPower 2).character g - (ρ.exteriorPower 2).character g
      = ρ.character (g * g) := by
  simpa only [character, symmetricPower_apply, exteriorPower_apply, map_mul,
    Module.End.mul_eq_comp] using (ρ g).trace_symmetricPower_sub_trace_exteriorPower

/-- **The symmetric-square character, without dividing**: `2·χ_{Sym²}(g) = χ(g)² + χ(g²)`. -/
theorem two_mul_char_symmetricSquare (ρ : Representation R G M) (g : G) :
    2 * (ρ.symmetricPower 2).character g = ρ.character g ^ 2 + ρ.character (g * g) := by
  rw [char_tensorSquare ρ g, ← char_symmetricSquare_sub_char_exteriorSquare ρ g]
  ring

/-- **The exterior-square character, without dividing**: `2·χ_{Λ²}(g) = χ(g)² - χ(g²)`. -/
theorem two_mul_char_exteriorSquare (ρ : Representation R G M) (g : G) :
    2 * (ρ.exteriorPower 2).character g = ρ.character g ^ 2 - ρ.character (g * g) := by
  rw [char_tensorSquare ρ g, ← char_symmetricSquare_sub_char_exteriorSquare ρ g]
  ring

end Characters

section Field

variable [Field R] [Monoid G] [AddCommGroup M] [Module R M]

/-- **The character of the symmetric square**, `χ_{Sym²}(g) = ½(χ(g)² + χ(g²))`, away from
characteristic two. -/
theorem char_symmetricSquare (ρ : Representation R G M) (g : G) (h2 : (2 : R) ≠ 0) :
    (ρ.symmetricPower 2).character g = (ρ.character g ^ 2 + ρ.character (g * g)) / 2 :=
  eq_div_of_mul_eq h2 (by rw [mul_comm]; exact two_mul_char_symmetricSquare ρ g)

/-- **The character of the exterior square**, `χ_{Λ²}(g) = ½(χ(g)² - χ(g²))`, away from
characteristic two. -/
theorem char_exteriorSquare (ρ : Representation R G M) (g : G) (h2 : (2 : R) ≠ 0) :
    (ρ.exteriorPower 2).character g = (ρ.character g ^ 2 - ρ.character (g * g)) / 2 :=
  eq_div_of_mul_eq h2 (by rw [mul_comm]; exact two_mul_char_exteriorSquare ρ g)

end Field

end Representation
