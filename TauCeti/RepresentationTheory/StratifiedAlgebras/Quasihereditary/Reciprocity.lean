/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Reciprocity
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Comparison
import TauCeti.RingTheory.Length.Free

/-!
# BGG reciprocity for quasihereditary orders

The multiplicity of the standard at `j` in the projective at `i` and that of the simple at
`i` in the costandard at `j` agree after weighting by the endomorphism lengths of the
standard and the simple, respectively. Over a field these weights are dimensions. They
are both one in the split case.

For an Artin algebra, `isFiniteLength_costandard` in
`TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.ArtinAlgebra` supplies
the finite length required to count composition factors.

In `IsPrestandardlyStratified.weighted_reciprocity` the costandard is proper and the
first weight comes from the simple head. For a quasihereditary order the comparison
with the ordinary costandard is an isomorphism, and the head map identifies the two
endomorphism spaces at `j`.

## References

* I. Ágoston, V. Dlab and E. Lukács, [Stratified algebras](
  https://agostoni.web.elte.hu/papers/stratified.pdf), Theorem 2.5, for the field weights.
-/

public section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace TauCeti.StratifiedAlgebras.IsQuasihereditary

universe u v w

variable {A : Type u} [Ring A] {I : Type w} [PartialOrder I] {D : LabelledCovers.{u, v} A I}
  {E : I → ModuleCat.{v} A} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]
  (h : IsQuasihereditary D)
  (R : Type*) [CommRing R] [Algebra R A] (k : Type*) [Field k] [Algebra k A]
  (hι : ∀ i, IsEssentialMono (ι i)) (i j : I)
  [IsNoetherian A (costandard E j)] [IsArtinian A (costandard E j)]

include hι

/-- **Weighted BGG reciprocity** over a commutative base. Only the costandard at `j`
needs finite length over the algebra. The weights may be infinite over the base. -/
theorem weighted_reciprocity :
    (((isQuasihereditary_def D).mp h).1.hasFiniteFlag_standardQuotient_P i).multiplicities j *
      Module.length R (Module.End A (standardQuotient D.P j)) =
      jordanHolderMultiplicity A (costandard E j) (D.L i) *
        Module.length R (Module.End A (D.L i)) := by
  obtain ⟨hs, hd⟩ := (isQuasihereditary_def D).mp h
  have hj := ((hasDivisionStandardEnds_def D).mp hd j).2
  let e := (hd.properCostandardIsoCostandard hι j).toLinearEquiv
  have := isNoetherian_of_injective e.toLinearMap e.injective
  have := isArtinian_of_injective e.toLinearMap e.injective
  rw [(standardHeadEndLinearEquiv D j le_rfl hj R).length_eq,
    ← jordanHolderMultiplicity_eq_of_linearEquiv e]
  exact hs.weighted_reciprocity R hι i j

/-- Over a field the two weights are dimensions of division algebras.
As usual, `Module.finrank` counts an infinite dimension as zero. -/
theorem weighted_reciprocity_finrank :
    (((isQuasihereditary_def D).mp h).1.hasFiniteFlag_standardQuotient_P i).multiplicities j *
      Module.finrank k (Module.End A (standardQuotient D.P j)) =
      jordanHolderMultiplicity A (costandard E j) (D.L i) *
        Module.finrank k (Module.End A (D.L i)) := by
  simpa only [ENat.toNat_mul, ENat.toNat_natCast, Module.toNat_length_eq_finrank] using
    congrArg ENat.toNat (h.weighted_reciprocity k hι i j)

/-- **Split BGG reciprocity.** Surjectivity of the scalar maps on the two
simples makes each endomorphism ring simple over the base, of length one. -/
theorem reciprocity_of_surjective_algebraMap
    (hi : Function.Surjective (algebraMap R (Module.End A (D.L i))))
    (hj : Function.Surjective (algebraMap R (Module.End A (D.L j)))) :
    (((isQuasihereditary_def D).mp h).1.hasFiniteFlag_standardQuotient_P i).multiplicities j =
      jordanHolderMultiplicity A (costandard E j) (D.L i) := by
  have hd := ((hasDivisionStandardEnds_def D).mp ((isQuasihereditary_def D).mp h).2 j).2
  have weight (a : I) (ha : Function.Surjective (algebraMap R (Module.End A (D.L a)))) :
      Module.length R (Module.End A (D.L a)) = 1 := by
    rw [Module.length_eq_one_iff, isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective ha]
    infer_instance
  simpa only [(standardHeadEndLinearEquiv D j le_rfl hd R).length_eq,
    weight i hi, weight j hj, mul_one, Nat.cast_inj] using h.weighted_reciprocity R hι i j

end TauCeti.StratifiedAlgebras.IsQuasihereditary
