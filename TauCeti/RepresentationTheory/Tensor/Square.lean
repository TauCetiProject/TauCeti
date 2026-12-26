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
import TauCeti.LinearAlgebra.Trace.Basic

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

* `Representation.tensorSquareEquivSymmetricExterior` is the natural representation equivalence.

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

In finite rank we specialize `LinearMap.trace_piTensorProduct_map_two` and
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

namespace Representation

section Splitting

variable {R : Type} {G : Type v} {M : Type w}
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

end Splitting

section Characters

open TauCeti.LinearMap (trace_eq_zero_of_not_finite)

variable {R : Type u} {G : Type v} {M : Type w} [CommRing R] [Monoid G]
variable [AddCommGroup M] [Module R M] [Module.Free R M]

/-- On a free module over a commutative ring, the square of the character is the sum of the
symmetric-square and exterior-square characters. -/
theorem char_tensorSquare (ρ : Representation R G M) (g : G) : (ρ.character g) ^ 2 =
      (ρ.symmetricPower 2).character g + (ρ.exteriorPower 2).character g := by
  by_cases hM : Module.Finite R M
  · rw [← char_tensorPower ρ 2 g]
    simpa only [character, tensorPower_apply, symmetricPower_apply, exteriorPower_apply] using
      (ρ g).trace_piTensorProduct_map_two
  nontriviality R
  obtain ⟨ι, b⟩ := Module.Free.exists_basis R M
  have : Infinite ι := not_finite_iff_infinite.mp fun _ ↦ hM (.of_basis b)
  have hS := Module.not_finite_of_infinite_basis (b.symmetricPower 2)
  have hE := exteriorPower.not_finite_of_not_finite (n := 2) hM (by decide)
  simp [character, trace_eq_zero_of_not_finite hM, trace_eq_zero_of_not_finite hS,
    trace_eq_zero_of_not_finite hE]

/-- **The difference of the two square characters is the character at the square.**
Like `Representation.char_tensorSquare`, this holds even in characteristic two. -/
theorem char_symmetricSquare_sub_char_exteriorSquare (ρ : Representation R G M) (g : G) :
    (ρ.symmetricPower 2).character g - (ρ.exteriorPower 2).character g
      = ρ.character (g * g) := by
  by_cases hM : Module.Finite R M
  · simpa only [character, symmetricPower_apply, exteriorPower_apply, map_mul,
      Module.End.mul_eq_comp] using (ρ g).trace_symmetricPower_sub_trace_exteriorPower
  nontriviality R
  have hE := exteriorPower.not_finite_of_not_finite (n := 2) hM (by decide)
  simpa [character, trace_eq_zero_of_not_finite hM, trace_eq_zero_of_not_finite hE] using
    (char_tensorSquare ρ g).symm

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

variable {R : Type} {G : Type v} {M : Type w}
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
