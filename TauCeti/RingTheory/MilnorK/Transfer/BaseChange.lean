/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Span.Comap
public import TauCeti.RingTheory.MilnorK.Transfer
public import TauCeti.RingTheory.Polynomial.Factors

/-!
# Base change of the simple transfer

Let `F' / F` be a field extension, not necessarily finite or algebraic, and let `π` be a monic
irreducible polynomial over `F`. Over `F'` it factors as `π = ∏ᵢ πᵢ ^ eᵢ` with distinct monic
irreducible `πᵢ`, indexed by `Polynomial.Factors`. The transfer
`N_π : K_nᴹ(F[t]/(π)) → K_nᴹ(F)` at the place `π` of `F(t)` (`TauCeti.MilnorK.ratFuncPlaceTransfer`)
satisfies the **base change formula**

`res_{F'/F} ∘ N_π = Σᵢ eᵢ · N_{πᵢ} ∘ resᵢ`,

where `res_{F'/F}` is the map `K_nᴹ(F) → K_nᴹ(F')` and `resᵢ` is induced by the map
`F[t]/(π) → F'[t]/(πᵢ)` applying `F → F'` to the coefficients
(`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer`). When `π` stays irreducible over
`F'` there is a single term, `res_{F'/F} ∘ N_π = N_π ∘ res`
(`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_irreducible`). When `π` is
separable, as it always is in characteristic zero, the multiplicities `eᵢ` are all one, over every
extension `F'`, such as a completion of `F`
(`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_separable`).

For a finite simple extension `F⟮a⟯ / F` with minimal polynomial `π`, the field `F'[t]/(πᵢ)` is
`F'(aᵢ)` for the root `aᵢ` of `πᵢ` given by the class of `t`, and the formula reads
`res_{F'/F} ∘ N_{a/F} = Σᵢ eᵢ · N_{aᵢ/F'} ∘ resᵢ`, with `resᵢ` induced by the `F`-embedding
`F⟮a⟯ → F'(aᵢ)` sending `a` to `aᵢ` (`TauCeti.MilnorK.degreeMap_algebraMap_simpleTransfer`).

The proof goes through Weil's formula. Choose `y ∈ K_{n+1}ᴹ(F(t))` with residue `x` at `π` and zero
at the other finite places, so that `N_π(x) = -∂_∞(y)`. The image of `y` in `K_{n+1}ᴹ(F'(t))` has
residue at infinity the image of `∂_∞ y`, residue `eᵢ resᵢ(x)` at `πᵢ`, and residue zero at every
other monic irreducible `q` over `F'`: the monic irreducible polynomials over `F` whose images `q`
divides all differ from `π`, so `y` has residue zero at each of them
(`TauCeti.MilnorK.ratFuncInftyResidue_map_ratFuncMapRingHom`,
`TauCeti.MilnorK.ratFuncResidue_map_ratFuncMapRingHom` and
`TauCeti.MilnorK.ratFuncResidue_map_ratFuncMapRingHom_eq_zero`). Weil's formula over `F'`
(`TauCeti.MilnorK.neg_ratFuncInftyResidue_eq_finsum`) then expresses the image of `N_π(x)` as the
sum of the terms `eᵢ N_{πᵢ}(resᵢ x)`.

## Main results

* `TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer`: the base change formula
  `res_{F'/F} ∘ N_π = Σᵢ eᵢ · N_{πᵢ} ∘ resᵢ` for the transfer at a finite place of `F(t)`.
* `TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_irreducible`: the case where `π`
  stays irreducible over `F'`.
* `TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_separable`: the case where `π` is
  separable, so that all the multiplicities `eᵢ` are one.
* `TauCeti.MilnorK.degreeMap_algebraMap_simpleTransfer`: the base change formula
  `res_{F'/F} ∘ N_{a/F} = Σᵢ eᵢ · N_{aᵢ/F'} ∘ resᵢ` for the simple transfer.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Exercise III.7.7.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti.MilnorK

variable {F F' : Type*} [Field F] [Field F'] [Algebra F F']

/-- **Base change of the transfer at a finite place.** Let `F' / F` be a field extension, not
necessarily finite or algebraic, and `π` a monic irreducible polynomial over `F`, with factorization
`π = ∏ᵢ πᵢ ^ eᵢ` over `F'` into distinct monic irreducible `πᵢ`. Then for `x ∈ K_nᴹ(F[t]/(π))` the
image of `N_π(x)` in `K_nᴹ(F')` is `Σᵢ eᵢ N_{πᵢ}(resᵢ x)`, where `resᵢ x` is the image of `x` under
the map `F[t]/(π) → F'[t]/(πᵢ)` induced by `F → F'`. -/
theorem degreeMap_algebraMap_ratFuncPlaceTransfer {n : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    degreeMap (algebraMap F F') n (ratFuncPlaceTransfer F n π x) =
      ∑ᶠ q : ((π : F[X]).map (algebraMap F F')).Factors,
        multiplicity (q : F'[X]) ((π : F[X]).map (algebraMap F F')) •
          ratFuncPlaceTransfer F' n ⟨q, q.monic, q.irreducible⟩
            (degreeMap (Ideal.quotientMap (Ideal.span {(q : F'[X])}) (mapRingHom (algebraMap F F'))
              (Ideal.span_singleton_le_comap_span_singleton_iff.2 q.dvd)) n x) := by
  classical
  have := Factors.finite ((Polynomial.map_ne_zero_iff (algebraMap F F').injective).2
    π.property.2.ne_zero)
  let _ := Fintype.ofFinite ((π : F[X]).map (algebraMap F F')).Factors
  -- A class `y` with residue `x` at `π` and zero at the other finite places.
  obtain ⟨y, hπ, hp⟩ := exists_ratFuncResidue_eq_and_eq_zero π x
  -- The factors `q` of `π` over `F'`, as places of `F'(t)`.
  let ι (q : ((π : F[X]).map (algebraMap F F')).Factors) :
      {π : F'[X] // π.Monic ∧ Irreducible π} := ⟨q, q.monic, q.irreducible⟩
  have hι : Function.Injective ι := fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)
  -- Weil's formula over `F'` for the image of `y`, whose residues vanish away from the `ι q`.
  apply Subtype.ext
  rw [finsum_eq_sum_of_fintype, Submodule.coe_sum, coe_degreeMap,
    coe_ratFuncPlaceTransfer_eq_neg_ratFuncInftyResidue hπ hp, map_neg,
    ← ratFuncInftyResidue_map_ratFuncMapRingHom, ← coe_degreeMap,
    neg_ratFuncInftyResidue_eq_finsum, finsum_eq_sum_of_support_subset _ (s := Finset.univ.image ι),
    Finset.sum_image hι.injOn]
  · -- At `ι q` the residue is `e_q res_q(x)`.
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hres : ratFuncTotalResidue F' n (degreeMap (ratFuncMapRingHom F F') (n + 1) y) (ι q) =
        multiplicity (q : F'[X]) ((π : F[X]).map (algebraMap F F')) •
          degreeMap (Ideal.quotientMap (Ideal.span {(q : F'[X])}) (mapRingHom (algebraMap F F'))
            (Ideal.span_singleton_le_comap_span_singleton_iff.2 q.dvd)) n x :=
      Subtype.ext (by
        rw [coe_ratFuncTotalResidue_apply, coe_degreeMap, ratFuncResidue_map_ratFuncMapRingHom
          π.property.2 q.irreducible, hπ, Submodule.coe_smul_of_tower, coe_degreeMap])
    rw [hres, map_nsmul, Submodule.coe_smul_of_tower]
  · -- Away from the `ι q` the residue vanishes: such a place divides the image of no monic
    -- irreducible polynomial over `F` at which `y` has nonzero residue.
    intro q' hq'
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    by_contra hne
    have hdvd : ¬(q' : F'[X]) ∣ (π : F[X]).map (algebraMap F F') :=
      fun h ↦ hne ⟨⟨q', q'.property.2, q'.property.1, h⟩, rfl⟩
    have h0 : ratFuncTotalResidue F' n (degreeMap (ratFuncMapRingHom F F') (n + 1) y) q' = 0 :=
      Subtype.ext (by
        rw [coe_ratFuncTotalResidue_apply, coe_degreeMap, ZeroMemClass.coe_zero]
        exact ratFuncResidue_map_ratFuncMapRingHom_eq_zero q'.property.2 fun p hqp ↦
          hp p (by rintro rfl; exact hdvd hqp))
    exact hq' (by simp only [h0, map_zero, ZeroMemClass.coe_zero])

/-- **Base change of the transfer at a place that stays irreducible.** If the monic irreducible
polynomial `π` over `F` stays irreducible over `F'`, then `res_{F'/F} ∘ N_π = N_π ∘ res`, where
`res` is induced by the map `F[t]/(π) → F'[t]/(π)` applying `F → F'` to the coefficients. -/
theorem degreeMap_algebraMap_ratFuncPlaceTransfer_of_irreducible {n : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π})
    (hπ : Irreducible ((π : F[X]).map (algebraMap F F')))
    (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    degreeMap (algebraMap F F') n (ratFuncPlaceTransfer F n π x) =
      ratFuncPlaceTransfer F' n ⟨(π : F[X]).map (algebraMap F F'), π.property.1.map _, hπ⟩
        (degreeMap (Ideal.quotientMap (Ideal.span {(π : F[X]).map (algebraMap F F')})
          (mapRingHom (algebraMap F F'))
          (Ideal.span_singleton_le_comap_span_singleton_iff.2 dvd_rfl)) n x) := by
  -- The image of `π` is its own unique factor over `F'`, with multiplicity one.
  let q₀ : ((π : F[X]).map (algebraMap F F')).Factors := ⟨_, hπ, π.property.1.map _, dvd_rfl⟩
  have huniq (q : ((π : F[X]).map (algebraMap F F')).Factors) : q = q₀ :=
    Subtype.ext (eq_of_monic_of_associated q.monic q₀.monic
      (q.irreducible.associated_of_dvd hπ q.dvd))
  rw [degreeMap_algebraMap_ratFuncPlaceTransfer,
    finsum_eq_single _ q₀ fun q hq ↦ (hq (huniq q)).elim,
    multiplicity_self (.of_not_isUnit hπ.not_isUnit hπ.ne_zero), one_smul]

/-- **Base change of the transfer at a separable place.** If the monic irreducible polynomial `π`
over `F` is separable, its monic irreducible factors `πᵢ` over `F'` all have multiplicity one, so
that `res_{F'/F} ∘ N_π = Σᵢ N_{πᵢ} ∘ resᵢ`. -/
theorem degreeMap_algebraMap_ratFuncPlaceTransfer_of_separable {n : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (hπ : (π : F[X]).Separable)
    (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    degreeMap (algebraMap F F') n (ratFuncPlaceTransfer F n π x) =
      ∑ᶠ q : ((π : F[X]).map (algebraMap F F')).Factors,
        ratFuncPlaceTransfer F' n ⟨q, q.monic, q.irreducible⟩
          (degreeMap (Ideal.quotientMap (Ideal.span {(q : F'[X])}) (mapRingHom (algebraMap F F'))
            (Ideal.span_singleton_le_comap_span_singleton_iff.2 q.dvd)) n x) := by
  rw [degreeMap_algebraMap_ratFuncPlaceTransfer]
  refine finsum_congr fun q ↦ ?_
  -- The image of `π` is separable, hence squarefree, so `q ^ 2` does not divide it.
  have hsq : ¬(q : F'[X]) ^ (1 + 1) ∣ (π : F[X]).map (algebraMap F F') := fun h ↦
    q.irreducible.not_isUnit (hπ.map.squarefree _ (by rwa [← sq]))
  rw [multiplicity_eq_of_dvd_of_not_dvd (by rw [pow_one]; exact q.dvd) hsq, one_smul]

/-- **Base change of the simple transfer** (Weibel, *K-book*, Exercise III.7.7). Let `F' / F` be a
field extension, `a` integral over `F` with minimal polynomial `π`, and `π = ∏ᵢ πᵢ ^ eᵢ` the
factorization over `F'` into distinct monic irreducible `πᵢ`. Let `aᵢ` be the class of `t` in
`F'[t]/(πᵢ)`, a root of `πᵢ`, so that `N_{πᵢ}` is the simple transfer `N_{aᵢ/F'}`. Then
`res_{F'/F} ∘ N_{a/F} = Σᵢ eᵢ · N_{aᵢ/F'} ∘ resᵢ` on `K_nᴹ(F⟮a⟯)`, where `resᵢ` is induced by the
`F`-embedding `F⟮a⟯ → F'[t]/(πᵢ)` sending `a` to `aᵢ`: the identification `F⟮a⟯ ≅ F[t]/(π)` followed
by the map `F[t]/(π) → F'[t]/(πᵢ)` applying `F → F'` to the coefficients. As in
`TauCeti.MilnorK.simpleTransfer`, the identification lands in `AdjoinRoot π`, which is by
definition `F[t]/(π)`. -/
theorem degreeMap_algebraMap_simpleTransfer {E : Type*} [Field E] [Algebra F E] {a : E}
    (h : IsIntegral F a) {n : ℕ} (x : degree F⟮a⟯ n) :
    degreeMap (algebraMap F F') n (simpleTransfer h n x) =
      ∑ᶠ q : ((minpoly F a).map (algebraMap F F')).Factors,
        multiplicity (q : F'[X]) ((minpoly F a).map (algebraMap F F')) •
          ratFuncPlaceTransfer F' n ⟨q, q.monic, q.irreducible⟩
            (degreeMap (Ideal.quotientMap (Ideal.span {(q : F'[X])}) (mapRingHom (algebraMap F F'))
              (Ideal.span_singleton_le_comap_span_singleton_iff.2 q.dvd)) n
              (degreeMap ((IntermediateField.adjoinRootEquivAdjoin F h).symm :
                F⟮a⟯ →+* AdjoinRoot (minpoly F a)) n x)) := by
  rw [simpleTransfer_apply]
  exact degreeMap_algebraMap_ratFuncPlaceTransfer (minpolyPlace h) _

end TauCeti.MilnorK
