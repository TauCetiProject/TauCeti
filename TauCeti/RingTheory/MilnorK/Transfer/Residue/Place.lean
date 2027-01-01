/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.ResidueField
public import TauCeti.RingTheory.MilnorK.Transfer.Residue.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# The residue formula for transfers at the places of a function field

Let `F / k` be a function field, let `F' / F` be a normal extension of prime degree, and let `P` be
a place of `F / k` with residue field `F_P`. For the places `P'` of `F'` over `P`, the residues and
transfers of Milnor K-theory satisfy

`∂_P ∘ N_{F'/F} = Σ_{P' ∣ P} N_{F'_{P'}/F_P} ∘ ∂_{P'} : K_{n+1}ᴹ(F') → K_nᴹ(F_P)`

(`TauCeti.Place.degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime`). The places of `F'` may
be taken over any algebraic extension `k'` of `k` inside `F'`, and neither `F' / F` nor the
extensions of residue fields need to be separable. This is
`Valuation.degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime` for the valuation of `P`: the
places over `P` are the extensions of its valuation ring to `F'`
(`TauCeti.Place.existsUnique_restrict_eq_and_integers_eq`), and the integral closure of that ring in
`F'` is a finite module (`TauCeti.Place.moduleFinite_integralClosure_of_isFunctionField`).

## Main results

* `TauCeti.Place.degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime`: the residue formula.
* `TauCeti.Place.degreeMilnorResidue_towerTransfer_eq_of_forall_ne_of_finrank_prime`: the same
  formula for a class whose residues vanish at all the places over `P` but one.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Exercise III.7.9 (for constant extensions of rational function
  fields).
-/

public section

open Module TauCeti.MilnorK

open scoped WithZero

universe u

namespace TauCeti.Place

variable {k k' : Type*} {F F' : Type u} [Field k] [Field k'] [Field F] [Field F'] [Algebra k F]
  [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] [Algebra.IsIntegral k k'] [FiniteDimensional F F']

/-- **The residue formula at a place of a function field.** Let `F' / F` be a normal extension of
prime degree of the function field `F / k`, let `k' / k` be algebraic, and let `P` be a place of
`F / k`. Then
`∂_P(N_{F'/F} x) = Σ_{P' ∣ P} N_{F'_{P'}/F_P}(∂_{P'} x)` for every `x ∈ K_{n+1}ᴹ(F')`, where the sum
runs over the places of `F' / k'` over `P` and the transfers are taken along any generating lists.
There are finitely many such places by `TauCeti.Place.finite_setOf_restrict_eq`. -/
theorem degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime [Normal F F']
    (hF : IsFunctionField k F) (hp : (finrank F F').Prime) (P : Place k F)
    [Fintype {P' : Place k' F' // P'.restrict k F = P}]
    (t : Fˣ) (ht : P.valuation.ord (t : F) = 1)
    (s : {P' : Place k' F' // P'.restrict k F = P} → F'ˣ)
    (hs : ∀ P', P'.val.valuation.ord (s P' : F') = 1)
    {l : List F'} (h : IntermediateField.adjoin F {b | b ∈ l} = ⊤)
    {l' : ∀ P' : {P' : Place k' F' // P'.restrict k F = P},
      List (IsLocalRing.ResidueField P'.val.valuation.valuationSubring)}
    (h' : ∀ P', IntermediateField.adjoin (IsLocalRing.ResidueField P.valuation.valuationSubring)
      {b | b ∈ l' P'} = ⊤) {n : ℕ} (x : MilnorK.degree F' (n + 1)) :
    P.valuation.degreeMilnorResidue t ht n (towerTransfer h (n + 1) x) =
      ∑ P', towerTransfer (h' P') n
        (P'.val.valuation.degreeMilnorResidue (s P') (hs P') n x) := by
  have : Module.Finite P.valuation.valuationSubring
      (integralClosure P.valuation.valuationSubring F') :=
    P.integers_def ▸ moduleFinite_integralClosure_of_isFunctionField F' P hF
  exact Valuation.degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime P.valuation
    (fun P' : {P' : Place k' F' // P'.restrict k F = P} ↦ P'.val.valuation)
    (fun A hA ↦ by
      simpa only [integers_def] using
        existsUnique_restrict_eq_and_integers_eq (k' := k') P
          (hA.trans P.integers_def.symm))
    t ht s hs h h' hp x

/-- **The residue formula at a place of a function field, with a single contribution.** Let
`F' / F` be a normal extension of prime degree of the function field `F / k`, let `k' / k` be
algebraic, and let `P'` be a place of `F' / k'` over the place `P` of `F / k`. If the residues of
`x ∈ K_{n+1}ᴹ(F')` vanish at all the other places over `P`, then
`∂_P(N_{F'/F} x) = N_{F'_{P'}/F_P}(∂_{P'} x)`, the transfers being taken along any generating
lists. -/
theorem degreeMilnorResidue_towerTransfer_eq_of_forall_ne_of_finrank_prime [Normal F F']
    (hF : IsFunctionField k F) (hp : (finrank F F').Prime) (P : Place k F)
    (t : Fˣ) (ht : P.valuation.ord (t : F) = 1)
    (s : {P' : Place k' F' // P'.restrict k F = P} → F'ˣ)
    (hs : ∀ P', P'.val.valuation.ord (s P' : F') = 1)
    {l : List F'} (h : IntermediateField.adjoin F {b | b ∈ l} = ⊤)
    (P' : {P' : Place k' F' // P'.restrict k F = P})
    {l' : List (IsLocalRing.ResidueField P'.val.valuation.valuationSubring)}
    (h' : IntermediateField.adjoin (IsLocalRing.ResidueField P.valuation.valuationSubring)
      {b | b ∈ l'} = ⊤) {n : ℕ} (x : MilnorK.degree F' (n + 1))
    (hx : ∀ Q, Q ≠ P' → Q.val.valuation.degreeMilnorResidue (s Q) (hs Q) n x = 0) :
    P.valuation.degreeMilnorResidue t ht n (towerTransfer h (n + 1) x) =
      towerTransfer h' n (P'.val.valuation.degreeMilnorResidue (s P') (hs P') n x) := by
  classical
  have : Finite {P' : Place k' F' // P'.restrict k F = P} := finite_setOf_restrict_eq k F P
  let := Fintype.ofFinite {P' : Place k' F' // P'.restrict k F = P}
  -- Generating lists of all the residue fields, with the transfer along `l'` at `P'`.
  have hex (Q : {P' : Place k' F' // P'.restrict k F = P}) :
      ∃ (m : List (IsLocalRing.ResidueField Q.val.valuation.valuationSubring))
        (hm : IntermediateField.adjoin (IsLocalRing.ResidueField P.valuation.valuationSubring)
          {b | b ∈ m} = ⊤),
        Q = P' → towerTransfer hm n (Q.val.valuation.degreeMilnorResidue (s Q) (hs Q) n x) =
          towerTransfer h' n (P'.val.valuation.degreeMilnorResidue (s P') (hs P') n x) := by
    by_cases hQ : Q = P'
    · subst hQ
      exact ⟨l', h', fun _ ↦ rfl⟩
    · obtain ⟨m, hm⟩ := IntermediateField.exists_adjoin_list_eq_top
        (IsLocalRing.ResidueField P.valuation.valuationSubring)
        (IsLocalRing.ResidueField Q.val.valuation.valuationSubring)
      exact ⟨m, hm, fun h ↦ absurd h hQ⟩
  choose m hm hmP using hex
  rw [degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime hF hp P t ht s hs h hm x,
    Finset.sum_eq_single P' (fun Q _ hQ ↦ by rw [hx Q hQ, map_zero]) (by simp), hmP P' rfl]

end TauCeti.Place
