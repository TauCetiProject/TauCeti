/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Abhyankar
public import TauCeti.RingTheory.Valuation.Composite.Basic
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.RingTheory.Valuation.Height

/-!
# Length of chains of valuation refinements

For a valuation subring `A` of a field and a subfield of its residue field, the
transcendence degree bounds the length of strict chains of refinements trivial on
that subfield in the residue field.

## Main results

* `LTSeries.length_le_toENat_trdeg_of_comap_eq_top` bounds the length of a chain of valuation
  subrings of a field extension when the least member is trivial on the base field.

* `LTSeries.length_le_toENat_trdeg_of_comap_mapResidue_eq_top` applies the bound to refinements
  when the residue valuation of the smallest subring in the chain is trivial on
  the base field.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact
  unitary Shimura varieties* (2017), §4.2, Proposition 4.2.19, pp. 711–712,
  for the application to a rank-one closure.
* `ValuationSubring.comapResidueOrderIso` and
  `ValuationSubring.ringKrullDim_le_ringKrullDim_comap_add` for the
  residue correspondence and the height bound.
-/

public section

open IsLocalRing Order

open ValuationSubring

namespace LTSeries

/-- A strict chain of valuation subrings of `L` whose least member is trivial on
`k` has length at most the transcendence degree of `L` over `k`. -/
theorem length_le_toENat_trdeg_of_comap_eq_top
    {k L : Type*} [Field k] [Field L] [Algebra k L] (p : LTSeries (ValuationSubring L))
    (h : p.head.comap (algebraMap k L) = ⊤) :
    (p.length : ℕ∞) ≤ (Algebra.trdeg k L).toENat := by
  have hlen : (p.length : ℕ∞) ≤ coheight p.head := length_le_coheight_head
  have hdim : (p.length : WithBot ℕ∞) ≤ (coheight p.head : WithBot ℕ∞) := by
    exact_mod_cast hlen
  rw [coheight_eq_krullDim_Ici, ← ringKrullDim_eq_krullDim_overring] at hdim
  have hd := p.head.ringKrullDim_le_ringKrullDim_comap_add (K := k)
  rw [h, ringKrullDim_eq_zero_of_field (⊤ : ValuationSubring k), zero_add] at hd
  exact_mod_cast hdim.trans hd

/-- Let `A` be a valuation subring of a field `K` and let `k` be a field mapping
to its residue field. If the residue valuation of the smallest member of a strict
chain of refinements of `A` is trivial on `k`, the chain has length at most
the transcendence degree of the residue field over `k`. -/
theorem length_le_toENat_trdeg_of_comap_mapResidue_eq_top
    {K k : Type*} [Field K] [Field k] {A : ValuationSubring K}
    [Algebra k (ResidueField A)] (p : LTSeries (Set.Iic A))
    (h : (A.mapResidue p.head.property).comap (algebraMap k (ResidueField A)) = ⊤) :
    (p.length : ℕ∞) ≤ (Algebra.trdeg k (ResidueField A)).toENat := by
  let e := (comapResidueOrderIso A).symm
  apply (p.map e e.strictMono).length_le_toENat_trdeg_of_comap_eq_top (k := k)
  rw [LTSeries.head_map, comapResidueOrderIso_symm_apply]
  exact h

end LTSeries
