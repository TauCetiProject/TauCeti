/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Abhyankar
public import TauCeti.RingTheory.Valuation.Composite.Basic

/-!
# Length of chains of valuation refinements

For a valuation subring `A` of a field and a subfield of its residue field, the
transcendence degree bounds the length of strict chains of refinements trivial on
that subfield in the residue field.

## Main result

* `LTSeries.length_le_toENat_trdeg_of_comap_mapResidue_eq_top` applies
  `LTSeries.length_le_toENat_trdeg_of_comap_eq_top` to the residue field
  using the order isomorphism for refinements of `A`.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact
  unitary Shimura varieties* (2017), §4.2, Proposition 4.2.19, pp. 711–712,
  for the application to a rank-one closure.
* `ValuationSubring.comapResidueOrderIso` and
  `ValuationSubring.ringKrullDim_le_ringKrullDim_comap_add` for the
  residue correspondence and the height bound.
-/

public section

open IsLocalRing ValuationSubring

namespace LTSeries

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
