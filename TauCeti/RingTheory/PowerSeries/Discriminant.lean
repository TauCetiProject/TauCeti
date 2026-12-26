/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.Polynomial.Resultant.Product
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# The discriminant and power-series roots

Let `P` be a polynomial over `R⟦t⟧` whose leading coefficient has unit constant term. If the
reduction of `P` modulo `t` is separable and splits into linear factors over `R`, then `P` splits
into linear factors over `R⟦t⟧`, because `(R⟦t⟧, (t))` is a Henselian pair
(`Polynomial.Splits.of_splits_map_constantCoeff_of_separable_map`).

Over a field `K` the separability of the reduction is read off the discriminant: since the leading
coefficient survives reduction, `disc P` reduces to the discriminant of the reduction, so the
hypothesis is that `disc P` has nonzero constant term. Then `P = c ∏ (Y - g)` for power series `g`
with pairwise distinct constant terms, and so every root of `P` in a domain over `K⟦t⟧` is a power
series. If `K` is algebraically closed, of any characteristic, every reduction splits, and the only
hypotheses are those on the leading coefficient and the discriminant.

The hypothesis on the discriminant cannot be dropped: `Y ^ 2 - t` has discriminant `4 t`, and its
roots `± t ^ (1 / 2)` are not power series.

## Main results

* `Polynomial.Splits.of_constantCoeff_discr_ne_zero`: if the leading coefficient and the
  discriminant have nonzero constant terms and the reduction splits, the polynomial splits over
  `K⟦t⟧`.
* `Polynomial.Splits.exists_finset_eq_C_mul_prod_X_sub_C_of_constantCoeff_discr_ne_zero`: under
  the same hypotheses, the factorization into linear factors over `K⟦t⟧`.
* `Polynomial.Splits.mem_range_algebraMap_of_constantCoeff_discr_ne_zero`: under the same
  hypotheses, every root in a domain over `K⟦t⟧` is a power series.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Proposition 6.1.9.
* The results over a field are adapted from the Lean formalization
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Apache-2.0), file `EnumerativeCombinatorics/AlgebraicSeries/Discriminant.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, by Colin Defant.
-/

public section

open scoped PowerSeries

namespace Polynomial

variable {K : Type*} [Field K] {P : K⟦X⟧[X]}

/-- If the reduction modulo `t` of a polynomial `P` over `K⟦t⟧` splits into linear factors over `K`,
and the leading coefficient and the discriminant of `P` have nonzero constant terms, then `P`
splits into linear factors over `K⟦t⟧`. -/
theorem Splits.of_constantCoeff_discr_ne_zero (hs : (P.map PowerSeries.constantCoeff).Splits)
    (hlead : PowerSeries.constantCoeff P.leadingCoeff ≠ 0)
    (hdisc : PowerSeries.constantCoeff P.discr ≠ 0) : P.Splits :=
  hs.of_splits_map_constantCoeff_of_separable_map
    ((separable_map_iff_map_discr_ne_zero P _ hlead).mpr hdisc) hlead.isUnit

/-- **Power-series roots from the discriminant** (Stanley, EC2, Proposition 6.1.9). Let `P` be a
polynomial over `K⟦t⟧` whose leading coefficient `c` and whose discriminant have nonzero constant
terms, and whose reduction modulo `t` splits over `K`; the last condition is automatic if `K` is
algebraically closed (`IsAlgClosed.splits`). Then `P = c ∏ (Y - g)`, the product over a set of
`P.natDegree` power series `g` with pairwise distinct constant terms. -/
theorem Splits.exists_finset_eq_C_mul_prod_X_sub_C_of_constantCoeff_discr_ne_zero
    (hs : (P.map PowerSeries.constantCoeff).Splits)
    (hlead : PowerSeries.constantCoeff P.leadingCoeff ≠ 0)
    (hdisc : PowerSeries.constantCoeff P.discr ≠ 0) :
    ∃ s : Finset K⟦X⟧, Set.InjOn PowerSeries.constantCoeff (s : Set K⟦X⟧) ∧
      s.card = P.natDegree ∧ P = C P.leadingCoeff * ∏ g ∈ s, (X - C g) := by
  have hP := hs.of_constantCoeff_discr_ne_zero hlead hdisc
  have hnodup := P.nodup_map_roots_of_map_discr_ne_zero _ hdisc
  refine ⟨⟨P.roots, hnodup.of_map _⟩, Multiset.inj_on_of_nodup_map hnodup, ?_, ?_⟩
  · rw [Finset.card_mk, hP.natDegree_eq_card_roots]
  · rw [Finset.prod_mk]
    exact hP.eq_prod_roots

/-- **Every root is a power series** (Stanley, EC2, Proposition 6.1.9). Let `P` be a polynomial over
`K⟦t⟧` whose leading coefficient and discriminant have nonzero constant terms, and whose reduction
modulo `t` splits over `K`, as it does if `K` is algebraically closed. Then every root of `P` in a
domain `L` over `K⟦t⟧`, for instance in an extension field of `K⸨t⸩`, is the image of a power
series. -/
theorem Splits.mem_range_algebraMap_of_constantCoeff_discr_ne_zero {L : Type*} [CommRing L]
    [IsDomain L] [Algebra K⟦X⟧ L] (hs : (P.map PowerSeries.constantCoeff).Splits)
    (hlead : PowerSeries.constantCoeff P.leadingCoeff ≠ 0)
    (hdisc : PowerSeries.constantCoeff P.discr ≠ 0) {η : L} (hη : aeval η P = 0) :
    η ∈ (algebraMap K⟦X⟧ L).range := by
  have hmap : P.map (algebraMap K⟦X⟧ L) ≠ 0 := by
    have hu := (PowerSeries.isUnit_iff_constantCoeff.mpr hlead.isUnit).map (algebraMap K⟦X⟧ L)
    rw [← leadingCoeff_ne_zero, leadingCoeff_map_of_leadingCoeff_ne_zero _ hu.ne_zero]
    exact hu.ne_zero
  have hroot : η ∈ (P.map (algebraMap K⟦X⟧ L)).roots := by
    rwa [mem_roots hmap, IsRoot, eval_map_algebraMap]
  rw [(hs.of_constantCoeff_discr_ne_zero hlead hdisc).roots_map_of_ne_zero hmap,
    Multiset.mem_map] at hroot
  exact hroot.imp fun _ ↦ And.right

end Polynomial
