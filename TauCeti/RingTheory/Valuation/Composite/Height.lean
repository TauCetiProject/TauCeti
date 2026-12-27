/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Abhyankar
public import TauCeti.RingTheory.Valuation.Composite.Basic
import TauCeti.RingTheory.Valuation.Height

/-!
# Length of chains of valuation refinements

For a valuation subring `A` of a field and a subfield of its residue field, the
transcendence degree bounds the length of strict chains of refinements trivial on
that subfield in the residue field.

## Main result

* `ValuationSubring.length_le_toENat_trdeg_of_mapResidue_eq_top` gives this bound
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

namespace ValuationSubring

/-- Let `A` be a valuation subring of a field `K` and let `k` be a field mapping
to its residue field. If the residue valuation of the smallest member of a strict
chain of refinements of `A` is trivial on `k`, the chain has length at most
the transcendence degree of the residue field over `k`. -/
theorem length_le_toENat_trdeg_of_mapResidue_eq_top
    {K k : Type*} [Field K] [Field k] {A : ValuationSubring K}
    [Algebra k (ResidueField A)] (p : LTSeries (Set.Iic A))
    (h : (A.mapResidue p.head.property).comap (algebraMap k (ResidueField A)) = ⊤) :
    (p.length : ℕ∞) ≤ (Algebra.trdeg k (ResidueField A)).toENat := by
  let e := (comapResidueOrderIso A).symm
  let q := LTSeries.mk p.length
    (fun i ↦ (⟨e (p i), e.monotone (p.head_le i)⟩ : Set.Ici (e p.head)))
    (fun _ _ hij ↦ e.strictMono (p.strictMono hij))
  have hlen := q.length_le_krullDim
  have hq : q.length = p.length := (rfl)
  rw [hq] at hlen
  rw [← ringKrullDim_eq_krullDim_overring, comapResidueOrderIso_symm_apply] at hlen
  have hd := (A.mapResidue p.head.property).ringKrullDim_le_ringKrullDim_comap_add (K := k)
  have : Subsingleton (Set.Ici (⊤ : ValuationSubring k)) :=
    ⟨fun x y ↦ Subtype.ext ((top_le_iff.mp x.property).trans (top_le_iff.mp y.property).symm)⟩
  rw [h, ringKrullDim_eq_krullDim_overring (⊤ : ValuationSubring k),
    krullDim_eq_zero, zero_add] at hd
  exact_mod_cast hlen.trans hd

end ValuationSubring

