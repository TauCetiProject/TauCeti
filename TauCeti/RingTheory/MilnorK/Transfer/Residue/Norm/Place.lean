/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.ResidueField
public import TauCeti.RingTheory.MilnorK.Residue
public import TauCeti.RingTheory.MilnorK.Transfer.Finite
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.RingTheory.MilnorK.Transfer.Residue.Norm.Basic

/-!
# The residue formula for the Milnor norm at the places of a function field

Let `F / k` be a function field, let `F' / F` be a finite extension, and let `P` be a place of
`F / k` with residue field `F_P`. For the places `P'` of `F'` over `P`, the residues and the Milnor
norms satisfy

`∂_P ∘ N_{F'/F} = Σ_{P' ∣ P} N_{F'_{P'}/F_P} ∘ ∂_{P'} : K_{n+1}ᴹ(F') → K_nᴹ(F_P)`

(`TauCeti.Place.degreeMilnorResidue_transfer_eq_sum`). The places of `F'` may be taken over any
algebraic extension `k'` of `k` inside `F'`, and neither `F' / F` nor the extensions of residue
fields need to be separable. This is `Valuation.degreeMilnorResidue_transfer_eq_sum` for the
valuation of `P`, whose ring has a finite integral closure in `F'`
(`TauCeti.Place.moduleFinite_integralClosure_of_isFunctionField`).

The case of a normal extension of prime degree, stated for transfers along lists of generators in
`TauCeti.RingTheory.MilnorK.Transfer.Residue.Place`, comes before this one: the proof that the norm
does not depend on the generators uses it.

## Main results

* `TauCeti.Place.degreeMilnorResidue_transfer_eq_sum`: the residue formula.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Exercise III.7.9 (for constant extensions of rational function fields,
  normal of prime degree).
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Corollary 7.4.3.
-/

public section

open Module TauCeti.MilnorK

open scoped WithZero

universe u

namespace TauCeti.Place

variable {k k' : Type*} {F F' : Type u} [Field k] [Field k'] [Field F] [Field F'] [Algebra k F]
  [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] [Algebra.IsIntegral k k'] [FiniteDimensional F F']

/-- **The residue formula for the Milnor norm at a place of a function field.** Let `F' / F` be a
finite extension of the function field `F / k`, let `k' / k` be algebraic, and let `P` be a place of
`F / k`. Then `∂_P(N_{F'/F} x) = Σ_{P' ∣ P} N_{F'_{P'}/F_P}(∂_{P'} x)` for every
`x ∈ K_{n+1}ᴹ(F')`, where the sum runs over the places of `F' / k'` over `P`. There are finitely
many such places by `TauCeti.Place.finite_setOf_restrict_eq`. -/
theorem degreeMilnorResidue_transfer_eq_sum (hF : IsFunctionField k F) (P : Place k F)
    [Fintype {P' : Place k' F' // P'.restrict k F = P}] (t : Fˣ)
    (ht : P.valuation.ord (t : F) = 1) (s : {P' : Place k' F' // P'.restrict k F = P} → F'ˣ)
    (hs : ∀ P', P'.val.valuation.ord (s P' : F') = 1) {n : ℕ} (x : MilnorK.degree F' (n + 1)) :
    P.valuation.degreeMilnorResidue t ht n (transfer F F' (n + 1) x) =
      ∑ P' : {P' : Place k' F' // P'.restrict k F = P},
        transfer (IsLocalRing.ResidueField P.valuation.valuationSubring)
          (IsLocalRing.ResidueField P'.val.valuation.valuationSubring) n
          (P'.val.valuation.degreeMilnorResidue (s P') (hs P') n x) := by
  have : Module.Finite P.valuation.valuationSubring
      (integralClosure P.valuation.valuationSubring F') :=
    P.integers_def ▸ moduleFinite_integralClosure_of_isFunctionField F' P hF
  exact Valuation.degreeMilnorResidue_transfer_eq_sum P.valuation
    (fun P' : {P' : Place k' F' // P'.restrict k F = P} ↦ P'.val.valuation)
    (fun A hA ↦ by
      simpa only [integers_def] using
        existsUnique_restrict_eq_and_integers_eq (k' := k') P (hA.trans P.integers_def.symm))
    t ht s hs x

end TauCeti.Place
