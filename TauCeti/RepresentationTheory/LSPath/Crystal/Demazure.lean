/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
public import TauCeti.RepresentationTheory.LSPath.Crystal.Character

/-!
# The character of `B(λ)` is the longest Demazure character

Let `λ` be a dominant weight of a finite reduced root datum with weight lattice `X`, and let
`ω = (i₁, …, iᵣ)` be a reduced word of the longest element `w₀` of the Weyl group. Write
`D_{w₀} = D_{i₁} ⋯ D_{iᵣ}` for the product of the integral Demazure operators
(`RootPairing.demazureOperator`) along `ω`; it does not depend on the reduced word
(`RootPairing.prod_map_demazureOperator_eq_of_wordProd_eq`). This file proves that the
character of Littelmann's crystal `B(λ)` of Lakshmibai–Seshadri paths is

`char B(λ) = D_{w₀}(e^λ)`

in the group ring `ℤ[X]`
(`TauCeti.LSPath.formalCharacter_crystal_eq_prod_map_demazureOperator_single`).
Both sides become the dot alternatization `J(e^λ)` after multiplication by the Weyl denominator
`Δ = ∏_{α > 0} (1 - e^{-α})`: the left side by Littelmann's character formula
(`TauCeti.LSPath.weylDenominator_mul_formalCharacter_crystal`), the right side by Demazure's
formula for the longest element (`RootPairing.weylDenominator_mul_prod_map_demazureOperator`).
Multiplication by `Δ` is injective on `ℤ[X]` (`TauCeti.isRegular_weylDenominator`).

The same identity is stated on the lattice weights of the paths, and coefficientwise: the
multiplicity of a weight `ν` in `D_{w₀}(e^λ)` is the number of Lakshmibai–Seshadri paths of
shape `λ` ending at `ν`. In particular the coefficients of `D_{w₀}(e^λ)` are nonnegative, which
is not visible from the signed root strings defining the Demazure operators.

## Main results

* `TauCeti.LSPath.formalCharacter_crystal_eq_prod_map_demazureOperator_single`:
  `char B(λ) = D_{w₀}(e^λ)`.
* `TauCeti.LSPath.finsum_single_weight_eq_prod_map_demazureOperator_single`: the same identity
  on the lattice weights of the paths, `∑_π e^{wt π} = D_{w₀}(e^λ)`.
* `TauCeti.LSPath.coeff_prod_map_demazureOperator_single_eq_natCard`: the coefficient of `e^ν`
  in `D_{w₀}(e^λ)` is the number of paths of shape `λ` and weight `ν`.

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995),
  499--525, Theorem 9.1.
* M. Demazure, *Désingularisation des variétés de Schubert généralisées*, Ann. Sci. École
  Norm. Sup. (4) 7 (1974), §2.
-/

public section

open RootPairing

namespace TauCeti.LSPath

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} [Finite ι] [P.IsReduced] {lam : X}
  (hlam : lam ∈ dominantChamber P b) {ω : List b.support}
  (hω : (weylCoxeterSystem P b).IsReduced ω)
  (hdesc : ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i)

include hlam hω hdesc

/-- **The character of `B(λ)` is the longest Demazure character.** For a dominant weight `λ` and
a reduced word `ω` of the longest element `w₀` (an element of which every simple reflection is a
left descent), the formal character of the crystal `B(λ)` of Lakshmibai–Seshadri paths is the
product of the Demazure operators along `ω` applied to `e^λ`:

`char B(λ) = D_{w₀}(e^λ)`. -/
theorem formalCharacter_crystal_eq_prod_map_demazureOperator_single
    [Fintype (LSPath P b lam)] :
    (crystal hlam).formalCharacter =
      (ω.map fun i : b.support ↦ P.demazureOperator i).prod (AddMonoidAlgebra.single lam 1) := by
  have := P.finite_weylGroup_of_isCrystallographic
  have := Fintype.ofFinite P.weylGroup
  exact (isRegular_weylDenominator P b).left
    ((weylDenominator_mul_formalCharacter_crystal hlam).trans
      (weylDenominator_mul_prod_map_demazureOperator P b hω hdesc _).symm)

/-- **The longest Demazure character on lattice weights**: for a dominant weight `λ` and a
reduced word `ω` of the longest element `w₀`, summing `e^{wt π}` over the Lakshmibai–Seshadri
paths `π` of shape `λ` gives `∑_π e^{wt π} = D_{w₀}(e^λ)`. -/
theorem finsum_single_weight_eq_prod_map_demazureOperator_single :
    ∑ᶠ π : LSPath P b lam, AddMonoidAlgebra.single π.weight (1 : ℤ) =
      (ω.map fun i : b.support ↦ P.demazureOperator i).prod (AddMonoidAlgebra.single lam 1) := by
  have := finite hlam
  have := Fintype.ofFinite (LSPath P b lam)
  rw [finsum_single_weight_eq_formalCharacter_crystal hlam,
    formalCharacter_crystal_eq_prod_map_demazureOperator_single hlam hω hdesc]

/-- **Weight multiplicities of the longest Demazure character**: for a dominant weight `λ` and a
reduced word `ω` of the longest element `w₀`, the coefficient of `e^ν` in `D_{w₀}(e^λ)` is the
number of Lakshmibai–Seshadri paths of shape `λ` and weight `ν`. In particular it is
nonnegative. -/
theorem coeff_prod_map_demazureOperator_single_eq_natCard (ν : X) :
    ((ω.map fun i : b.support ↦ P.demazureOperator i).prod
        (AddMonoidAlgebra.single lam 1)).coeff ν =
      (Nat.card {π : LSPath P b lam // π.weight = ν} : ℤ) := by
  have := finite hlam
  have := Fintype.ofFinite (LSPath P b lam)
  rw [← formalCharacter_crystal_eq_prod_map_demazureOperator_single hlam hω hdesc,
    NormalCrystal.coeff_formalCharacter]
  simp only [crystal_wt]

end TauCeti.LSPath
