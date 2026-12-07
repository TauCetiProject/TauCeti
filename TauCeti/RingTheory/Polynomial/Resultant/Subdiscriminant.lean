/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import TauCeti.Data.Multiset.Powerset

/-!
# Subdiscriminants of a multiset of roots

For a multiset `s = {x₁, …, x_m}` of elements of a commutative ring and `d : ℕ`, the `d`-th
subdiscriminant (in root form) is

`subdiscr d s = ∑_{I ⊆ {1, …, m}, #I = d} ∏_{i < j ∈ I} (x_i - x_j)²`,

the sum of the discriminants of `∏_{i ∈ I} (X - x_i)` over the sub-multisets of `d` elements of `s`,
counted with multiplicity (`Multiset.subdiscr`). For `d = m` it is the discriminant of
`∏_{w ∈ s} (X - w)` (`Multiset.subdiscr_card`).

The subdiscriminants detect the number of distinct elements of `s`. A sub-multiset with a repeated
element has discriminant zero (`Multiset.discr_prod_X_sub_C_eq_zero_of_not_nodup`), so
`subdiscr d s = 0` when `s` has fewer than `d` distinct elements
(`Multiset.subdiscr_eq_zero_of_card_toFinset_lt`). When `s` has exactly `d` distinct elements, the
only sub-multisets of `d` elements without repetition are copies of the set of distinct elements,
one for each choice of a copy of every element, so

`subdiscr d s = (∏_{a} count a s) · discr ∏_{a ∈ s.toFinset} (X - a)`

(`Multiset.subdiscr_map_card_toFinset`, stated more generally for the image of a multiset under a
map, which need not be injective). The count of the choices is
`Multiset.count_powersetCard_of_nodup`. Over a domain of characteristic zero this is nonzero, so the
number of distinct elements of `s` is the largest `d` with `subdiscr d s ≠ 0`
(`Multiset.subdiscr_ne_zero_iff`).

The subdiscriminant is a symmetric function of the elements of `s`, so for multisets of a fixed
cardinality `m` it is a universal polynomial with integer coefficients in the elementary symmetric
functions `e₁(s), …, e_m(s)` (`Multiset.exists_subdiscr_eq_aeval_esymm`), by the fundamental theorem
of symmetric polynomials (`MvPolynomial.esymmAlgEquiv`). Thus, like the discriminant, it is a
polynomial in the coefficients of `∏_{w ∈ s} (X - w)`, and the number of distinct roots of a monic
polynomial is read off polynomial functions of its coefficients.

## Main definitions

* `Multiset.subdiscr d s`: the `d`-th subdiscriminant of the multiset `s`.

## Main results

* `Multiset.subdiscr_map_card_toFinset`: the subdiscriminant at the number of distinct elements.
* `Multiset.subdiscr_ne_zero_iff`: below or at the number of distinct elements, the subdiscriminant
  is nonzero exactly at that number.
* `Multiset.exists_subdiscr_eq_aeval_esymm`: the subdiscriminant is a polynomial in the elementary
  symmetric functions.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Section 4.2 (subdiscriminants, defined through the roots).
-/

public section

open Polynomial

namespace Multiset

variable {K : Type*} [CommRing K]

/-- The discriminant of `∏_{w ∈ s} (X - w)` vanishes when `s` has a repeated element. -/
theorem discr_prod_X_sub_C_eq_zero_of_not_nodup {s : Multiset K} (h : ¬ s.Nodup) :
    (s.map fun w ↦ X - C w).prod.discr = 0 := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, 1 < s.count w := by
    simpa [Multiset.nodup_iff_count_le_one] using h
  -- The product of the differences `w - u`, `u ∈ s ∖ w`, contains the factor `w - w`.
  have h0 : (s.map fun w ↦ ((s.erase w).map fun u ↦ w - u).prod).prod = 0 :=
    prod_eq_zero (mem_map.2 ⟨w, count_pos.1 (by omega), prod_eq_zero (mem_map.2
      ⟨w, count_pos.1 (by rw [count_erase_self]; omega), sub_self w⟩)⟩)
  rw [prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr] at h0
  have h1 := congrArg ((-1) ^ (card s * (card s - 1) / 2) * ·) h0
  simpa [← mul_assoc, ← mul_pow] using h1

/-- The **`d`-th subdiscriminant** of a multiset `s`: the sum of the discriminants of
`∏_{w ∈ t} (X - w)` over the sub-multisets `t ≤ s` of cardinality `d`, counted with multiplicity.
For `s = {x₁, …, x_m}` it is `∑_{#I = d} ∏_{i < j ∈ I} (x_i - x_j)²`. -/
noncomputable def subdiscr (d : ℕ) (s : Multiset K) : K :=
  ((s.powersetCard d).map fun t ↦ (t.map fun w ↦ X - C w).prod.discr).sum

theorem subdiscr_def (d : ℕ) (s : Multiset K) :
    s.subdiscr d = ((s.powersetCard d).map fun t ↦ (t.map fun w ↦ X - C w).prod.discr).sum :=
  (rfl)

/-- The top subdiscriminant is the discriminant. -/
@[simp]
theorem subdiscr_card (s : Multiset K) :
    s.subdiscr (card s) = (s.map fun w ↦ X - C w).prod.discr := by
  have h : s.powersetCard (card s) = {s} := by
    obtain ⟨t, ht⟩ := card_eq_one.1 (by simp : card (s.powersetCard (card s)) = 1)
    have hs : s ∈ s.powersetCard (card s) := mem_powersetCard.2 ⟨le_rfl, rfl⟩
    rw [ht, mem_singleton] at hs
    rw [ht, hs]
  simp [subdiscr, h]

/-- The subdiscriminants commute with ring homomorphisms. -/
theorem map_subdiscr {L : Type*} [CommRing L] (φ : K →+* L) (d : ℕ) (s : Multiset K) :
    φ (s.subdiscr d) = (s.map φ).subdiscr d := by
  rw [subdiscr, subdiscr, map_multiset_sum, powersetCard_map, map_map, map_map]
  refine congrArg sum (map_congr rfl fun t _ ↦ ?_)
  simp only [Function.comp_apply, map_map]
  rw [← (monic_multisetProd_X_sub_C t).discr_map, Polynomial.map_multiset_prod, map_map]
  simp

/-- The `d`-th subdiscriminant vanishes when `s` has fewer than `d` distinct elements. -/
theorem subdiscr_eq_zero_of_card_toFinset_lt [DecidableEq K] {d : ℕ} {s : Multiset K}
    (h : s.toFinset.card < d) : s.subdiscr d = 0 := by
  refine sum_eq_zero fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := mem_map.1 hx
  obtain ⟨hts, rfl⟩ := mem_powersetCard.1 ht
  refine discr_prod_X_sub_C_eq_zero_of_not_nodup fun hnd ↦ h.not_ge ?_
  rw [← toFinset_card_of_nodup hnd]
  exact Finset.card_le_card (toFinset_subset.2 (subset_of_le hts))

/-- **The subdiscriminant at the number of distinct elements.** If `s` has `d` distinct elements,
then for every map `f`,

`subdiscr d (s.map f) = (∏_{a ∈ s.toFinset} count a s) · discr ∏_{a ∈ s.toFinset} (X - f a)`.

The image `s.map f` may have fewer than `d` distinct elements, and then both sides vanish. -/
theorem subdiscr_map_card_toFinset {ι : Type*} [DecidableEq ι] (s : Multiset ι) (f : ι → K) :
    (s.map f).subdiscr s.toFinset.card =
      (∏ a ∈ s.toFinset, s.count a : ℕ) * (∏ a ∈ s.toFinset, (X - C (f a))).discr := by
  set G := (∏ a ∈ s.toFinset, (X - C (f a))).discr
  -- A sub-multiset of `s` of `#s.toFinset` elements without repetition is `s.dedup`; one with a
  -- repetition has a repeated image, hence discriminant zero.
  have hterm : ∀ u ∈ s.powersetCard s.toFinset.card,
      ((u.map f).map fun w ↦ X - C w).prod.discr = if u = s.dedup then G else 0 := by
    intro u hu
    obtain ⟨hus, hcard⟩ := mem_powersetCard.1 hu
    split_ifs with h
    · subst h
      simp [G, Finset.prod_eq_multiset_prod, map_map]
    · refine discr_prod_X_sub_C_eq_zero_of_not_nodup fun hnd ↦ h ?_
      refine eq_of_le_of_card_le (le_dedup.2 ⟨hus, hnd.of_map f⟩) ?_
      rw [hcard, ← toFinset_val, Finset.card_val]
  rw [subdiscr, powersetCard_map, map_map, Function.comp_def, map_congr rfl hterm]
  have hsum : ∀ P : Multiset (Multiset ι),
      (P.map fun u ↦ if u = s.dedup then G else 0).sum = (P.count s.dedup : K) * G := by
    intro P
    induction P using Multiset.induction_on with
    | empty => simp
    | cons u P ih =>
      by_cases h : u = s.dedup
      · subst h
        simp [ih, add_mul, add_comm]
      · simp [ih, h, count_cons_of_ne (Ne.symm h)]
  rw [hsum, show s.toFinset.card = card s.dedup by rw [← toFinset_val, Finset.card_val],
    count_powersetCard_of_nodup (nodup_dedup s), Finset.prod_eq_multiset_prod, toFinset_val,
    Nat.cast_multiset_prod, map_map]

/-- The subdiscriminant at the number of distinct elements does not vanish, over a domain of
characteristic zero. -/
theorem subdiscr_card_toFinset_ne_zero [DecidableEq K] [IsDomain K] [CharZero K] (s : Multiset K) :
    s.subdiscr s.toFinset.card ≠ 0 := by
  have h := subdiscr_map_card_toFinset s id
  rw [map_id] at h
  rw [h]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a ha ↦
    (count_pos.2 (mem_toFinset.1 ha)).ne')) ?_
  have hnd := (discr_prod_X_sub_C_ne_zero_iff s.toFinset.val).2 s.toFinset.nodup
  simpa [Finset.prod_eq_multiset_prod] using hnd

/-- **The subdiscriminants count the distinct elements.** Over a domain of characteristic zero, if
`s` has at most `d` distinct elements, then `subdiscr d s ≠ 0` exactly when it has `d` of them. -/
theorem subdiscr_ne_zero_iff [DecidableEq K] [IsDomain K] [CharZero K] {d : ℕ} {s : Multiset K}
    (h : s.toFinset.card ≤ d) : s.subdiscr d ≠ 0 ↔ s.toFinset.card = d := by
  refine ⟨fun h0 ↦ h.eq_of_not_lt fun hlt ↦ h0 (subdiscr_eq_zero_of_card_toFinset_lt hlt), ?_⟩
  rintro rfl
  exact subdiscr_card_toFinset_ne_zero s

/-- **The subdiscriminant is a polynomial in the elementary symmetric functions.** For all `m` and
`d` there is a polynomial `q` in `m` variables with integer coefficients such that every multiset
`s` of `m` elements has `subdiscr d s = q(e₁(s), …, e_m(s))`. -/
theorem exists_subdiscr_eq_aeval_esymm (K : Type*) [CommRing K] (m d : ℕ) :
    ∃ q : MvPolynomial (Fin m) ℤ, ∀ s : Multiset K, card s = m →
      s.subdiscr d = MvPolynomial.aeval (fun i : Fin m ↦ s.esymm (i + 1)) q := by
  -- The subdiscriminant `P` of the variables is symmetric, so it is a polynomial `q` in their
  -- elementary symmetric functions.
  set P : MvPolynomial (Fin m) ℤ := (Finset.univ.val.map MvPolynomial.X).subdiscr d
  have hP : P.IsSymmetric := fun e ↦ by
    rw [← AlgHom.coe_toRingHom, map_subdiscr, map_map]
    simp only [Function.comp_def, AlgHom.coe_toRingHom, MvPolynomial.rename_X]
    rw [← Function.comp_def MvPolynomial.X e, ← map_map, Multiset.map_univ_val_equiv]
  obtain ⟨q, hq⟩ := (MvPolynomial.esymmAlgEquiv (Fin m) ℤ (Fintype.card_fin m)).surjective ⟨P, hP⟩
  have hq' : MvPolynomial.aeval (fun i : Fin m ↦ MvPolynomial.esymm (Fin m) ℤ (i + 1)) q = P := by
    rw [← MvPolynomial.esymmAlgHom_apply]
    exact congrArg Subtype.val hq
  refine ⟨q, fun s hs ↦ ?_⟩
  classical
  -- Enumerate `s` as `f : Fin m → K` and evaluate the identity `q(e(X)) = P` at `f`.
  have hcard : Fintype.card (Fin m) = Fintype.card s.ToType := by simp [hs]
  set f : Fin m → K := fun i ↦ ((Fintype.equivOfCardEq hcard i : s.ToType) : K)
  have hf : Finset.univ.val.map f = s := by
    rw [← Multiset.map_univ_coe s, ← Multiset.map_univ_val_equiv (Fintype.equivOfCardEq hcard),
      map_map, Function.comp_def]
  have h := congrArg (MvPolynomial.aeval (R := ℤ) f) hq'
  rw [MvPolynomial.comp_aeval_apply] at h
  simp only [MvPolynomial.aeval_esymm_eq_multiset_esymm, hf] at h
  rw [h, ← AlgHom.coe_toRingHom, map_subdiscr, map_map]
  simp only [Function.comp_def, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
  exact congrArg _ hf.symm

end Multiset
