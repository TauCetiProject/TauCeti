/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Localization.ReflexiveHull
public import TauCeti.RingTheory.Splinter.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.SplitAlgebra.Descent
import Mathlib.RingTheory.Flat.Localization

/-!
# The direct summand theorem in dimension at most two

Let `A` be a regular local ring of dimension at most two. Every finite `A`-algebra `S` whose
structure map is injective is split: some `A`-linear map `S → A` takes `1` to `1`. Consequently
every regular ring of dimension at most two is a splinter. This holds in every characteristic; in
higher dimension it is the direct summand theorem of Hochster, Heitmann and André.

The proof reduces to the case where `S` is a domain, by passing to `S ⧸ q` for a prime `q` lying
over `0`. Then the reflexive hull `S**` of `S` in its fraction field (`TauCeti.reflexiveHull`) is a
finite `A`-algebra containing `S`, and a regular sequence `x, y` generating the maximal ideal of
`A` is weakly regular on it, as on every dual module. Such a module is free
(`TauCeti.IsRegularLocalRing.free_of_isWeaklyRegular`); in dimension at most one `A` is a
discrete valuation ring or a field and `S**` is free because it is torsion free. A nonzero finite
free algebra is split, and a splitting of `S**` restricts to one of `S`.

## Main results

* `TauCeti.IsRegularLocalRing.free_reflexiveHull`: over a regular local ring of dimension at most
  two, the reflexive hull of a finite extension domain is free.
* `TauCeti.IsRegularLocalRing.splitAlgebra_of_ringKrullDim_le_two`: **the direct summand theorem
  in dimension at most two**, every finite algebra with injective structure map over a regular
  local ring of dimension at most two is split.
* `TauCeti.Splinter.of_isRegularRing_of_ringKrullDim_le_two`: a regular ring of dimension at most
  two is a splinter.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), §0.2.
* B. Bhatt, *On the direct summand conjecture and its derived variant*, Invent. Math. 212
  (2018), §1.
* M. Hochster, *Contracted ideals from integral extensions of regular rings*, Nagoya Math. J. 51
  (1973), 25–43.
-/

public section

open IsLocalRing Ideal RingTheory.Sequence

namespace TauCeti

namespace IsRegularLocalRing

variable {A : Type*} [CommRing A] [IsRegularLocalRing A]

/-- Over a regular local ring `A` of dimension at most two, the reflexive hull of a finite
extension domain `S` of `A` is a free `A`-module. -/
theorem free_reflexiveHull (hdim : ringKrullDim A ≤ 2) (K S L : Type*) [Field K] [Algebra A K]
    [IsFractionRing A K] [CommRing S] [IsDomain S] [Algebra A S] [FaithfulSMul A S]
    [Module.Finite A S] [Field L] [Algebra S L] [IsFractionRing S L] [Algebra A L]
    [IsScalarTower A S L] [Algebra K L] [IsScalarTower A K L] :
    Module.Free A (reflexiveHull A K S L) := by
  rcases hdim.lt_or_eq with hlt | hdim
  · -- In dimension at most one, `A` is a principal ideal domain and the hull is torsion free.
    have := valuationRing_of_ringKrullDim_le_one (Order.le_of_lt_succ hlt)
    infer_instance
  obtain ⟨x, y, hxy⟩ := exists_span_pair_eq_maximalIdeal hdim
  have hreg : IsRegular A [x, y] := isRegular_of_ofList_eq_maximalIdeal
    (by simpa [ofList_cons, ofList_singleton, ← span_insert] using hxy)
    (by simp [spanFinrank_maximalIdeal_eq_two hdim])
  exact free_of_isWeaklyRegular hxy (reflexiveHull.isWeaklyRegular hreg.toIsWeaklyRegular)

/-- The direct summand theorem for finite extension domains of a regular local ring of dimension
at most two. -/
private theorem splitAlgebra_of_isDomain (hdim : ringKrullDim A ≤ 2) {S : Type*} [CommRing S]
    [IsDomain S] [Algebra A S] [Module.Finite A S] (h : Function.Injective (algebraMap A S)) :
    SplitAlgebra A S := by
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).2 h
  let := FractionRing.liftAlgebra A (FractionRing S)
  have := free_reflexiveHull hdim (FractionRing A) S (FractionRing S)
  exact splitAlgebra_of_free.of_algHom (toReflexiveHull A (FractionRing A) S (FractionRing S))

/-- **The direct summand theorem in dimension at most two.** Over a regular local ring `A` of
dimension at most two, every finite `A`-algebra `S` whose structure map is injective is split:
some `A`-linear map `S → A` takes `1` to `1`. -/
theorem splitAlgebra_of_ringKrullDim_le_two (hdim : ringKrullDim A ≤ 2) {S : Type*} [CommRing S]
    [Algebra A S] [Module.Finite A S] (h : Function.Injective (algebraMap A S)) :
    SplitAlgebra A S := by
  obtain ⟨q, hq, hinj⟩ := exists_isPrime_algebraMap_quotient_injective h
  exact (splitAlgebra_of_isDomain hdim hinj).of_algHom (Ideal.Quotient.mkₐ A q)

end IsRegularLocalRing

/-- **Regular rings of dimension at most two are splinters.** Splitting of a finite injective
algebra is checked at the maximal ideals, where it is the direct summand theorem in dimension at
most two. -/
theorem Splinter.of_isRegularRing_of_ringKrullDim_le_two {R : Type*} [CommRing R]
    [IsRegularRing R] (hdim : ringKrullDim R ≤ 2) : Splinter R := by
  refine ⟨inferInstance, inferInstance, fun S _ _ _ hinj ↦ ?_⟩
  have := Module.finitePresentation_of_finite R S
  refine splitAlgebra_iff_localized_maximal.2 fun m _ ↦ ?_
  have hm : ringKrullDim (Localization.AtPrime m) ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
    exact m.height_le_ringKrullDim_of_ne_top IsPrime.ne_top' |>.trans hdim
  exact IsRegularLocalRing.splitAlgebra_of_ringKrullDim_le_two hm
    (Algebra.TensorProduct.includeLeft_injective (S := Localization.AtPrime m) hinj)

end TauCeti
