/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Basis
public import TauCeti.RepresentationTheory.KLR.Graded.Finite
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Dimension
import TauCeti.Algebra.Module.GradedModule.Basis

/-!
# Graded dimensions of quiver Hecke algebras

Fix a reduced expression `ω w` for each permutation `w`. The basis vector `ψ_(ω w) y^a e(i)`
of the quiver Hecke algebra is homogeneous of degree `deg(w, i) + ∑ r, 2 a_r d_(i_r)`, where
`deg(w, i) = SymmetrizableDatum.permutationDegree w i` is the degree of the crossing word on the
sequence `i`. When the word spans form a direct-sum decomposition, in particular for homogeneous
parameters, a homogeneous basis restricts to a basis of each piece, so:

* every homogeneous piece is free over the coefficient ring
  (`QuiverHeckeAlgebra.instFreeGradedPiece`), of rank over a nonzero coefficient ring the number
  of normal forms of that degree (`QuiverHeckeAlgebra.finrank_gradedPiece`);
* over a nonzero ring the Laurent-series graded dimension is
  `∑_(w, i) q ^ deg(w, i) * ∏ r, (1 - q ^ (2 d_(i_r)))⁻¹`
  (`QuiverHeckeAlgebra.gradedDimensionSeries_gradedPiece_eq_sum`).

The same basis shows that the pieces form a family with Laurent-series support
(`QuiverHeckeAlgebra.hasLaurentSeriesSupport_gradedPiece`). The support and Laurent-series
computations are shared with the fixed-content algebras through
`QuiverHeckeAlgebra.hasLaurentSeriesSupport_of_normalFormBasis` and
`QuiverHeckeAlgebra.gradedDimensionSeries_eq_sum_of_normalFormBasis`, for any homogeneous basis
indexed by normal forms over a finite family of sequences.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

section NormalFormBasis

variable {I k : Type*} [Ring k] {A : SymmetrizableDatum I} (n : ℕ)

/-- Regroup a normal-form index `(w, a, j)` as `((w, j), a)`, the shape of a polynomial-type
basis index. -/
private def normalFormIndexEquiv (J : Type*) :
    Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × J ≃ (Equiv.Perm (Fin n) × J) × (Fin n →₀ ℕ) :=
  ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm

/-- A normal-form homogeneous basis, regrouped by `normalFormIndexEquiv`, is a polynomial-type
homogeneous basis. -/
private theorem reindex_normalFormIndexEquiv_mem {M J : Type*} [AddCommGroup M] [Module k M]
    (ℳ : ℤ → Submodule k M) (ι : J → Fin n → I)
    (b : Module.Basis (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × J) k M)
    (hb : ∀ x, b x ∈ ℳ (A.permutationDegree x.1 (ι x.2.2) +
      Finsupp.weight (fun r => 2 * A.symmetrizer (ι x.2.2 r)) x.2.1))
    (x : (Equiv.Perm (Fin n) × J) × (Fin n →₀ ℕ)) :
    b.reindex (normalFormIndexEquiv n J) x ∈ ℳ (A.permutationDegree x.1.1 (ι x.1.2) +
      Finsupp.weight (fun r => 2 * A.symmetrizer (ι x.1.2 r)) x.2) := by
  rw [Module.Basis.reindex_apply]
  exact hb ((normalFormIndexEquiv n J).symm x)

/-- **Graded dimension of a normal-form basis.** Let `M` be a graded module over a coefficient
ring with the strong rank condition, with a basis indexed by triples `(w, a, j)` of a permutation,
a dot exponent and a label `j` in a finite type, where `j` carries the sequence `ι j`, whose vector
at `(w, a, j)` has the degree `deg(w, ι j) + ∑ r, 2 a_r d_(ι j r)` of the normal form
`ψ_w y^a e(ι j)`. Then its Laurent-series graded dimension is
`∑_(w, j) q ^ deg(w, ι j) * ∏ r, (1 - q ^ (2 d_(ι j r)))⁻¹`. -/
theorem gradedDimensionSeries_eq_sum_of_normalFormBasis {M J : Type*} [AddCommGroup M]
    [Module k M] [Fintype J] [StrongRankCondition k] (ℳ : ℤ → Submodule k M)
    [DirectSum.Decomposition ℳ]
    (ι : J → Fin n → I) (b : Module.Basis (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × J) k M)
    (hb : ∀ x, b x ∈ ℳ (A.permutationDegree x.1 (ι x.2.2) +
      Finsupp.weight (fun r => 2 * A.symmetrizer (ι x.2.2 r)) x.2.1))
    (h : HasLaurentSeriesSupport k (fun d => ℳ d)) :
    gradedDimensionSeries k _ h = ∑ w : Equiv.Perm (Fin n), ∑ j : J,
      HahnSeries.single (A.permutationDegree w (ι j)) 1 *
        ∏ r, Ring.inverse (1 - HahnSeries.single (2 * A.symmetrizer (ι j r) : ℤ) (1 : ℤ)) := by
  rw [gradedDimensionSeries_eq_sum_of_basis ℳ (b.reindex (normalFormIndexEquiv n J))
    (fun x => A.permutationDegree x.1 (ι x.2)) (fun x r => 2 * A.symmetrizer (ι x.2 r))
    (fun _ _ => Nat.mul_pos two_pos (A.symmetrizer_pos _))
    (reindex_normalFormIndexEquiv_mem n ℳ ι b hb) h, Fintype.sum_prod_type]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

/-- **Laurent-series support from a normal-form basis.** A graded module with a basis indexed by
triples `(w, a, j)` of a permutation, a dot exponent and a label `j` in a finite type, whose vector
at `(w, a, j)` has the degree `deg(w, ι j) + ∑ r, 2 a_r d_(ι j r)` of the normal form
`ψ_w y^a e(ι j)`, has finite free pieces that vanish in sufficiently negative degree. -/
theorem hasLaurentSeriesSupport_of_normalFormBasis {M J : Type*} [AddCommGroup M] [Module k M]
    [Finite J] (ℳ : ℤ → Submodule k M) [DirectSum.Decomposition ℳ] (ι : J → Fin n → I)
    (b : Module.Basis (Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × J) k M)
    (hb : ∀ x, b x ∈ ℳ (A.permutationDegree x.1 (ι x.2.2) +
      Finsupp.weight (fun r => 2 * A.symmetrizer (ι x.2.2 r)) x.2.1)) :
    HasLaurentSeriesSupport k (fun d => ℳ d) :=
  hasLaurentSeriesSupport_of_basis ℳ (b.reindex (normalFormIndexEquiv n J))
    (fun x => A.permutationDegree x.1 (ι x.2)) (fun x r => 2 * A.symmetrizer (ι x.2 r))
    (fun _ _ => Nat.mul_pos two_pos (A.symmetrizer_pos _))
    (reindex_normalFormIndexEquiv_mem n ℳ ι b hb)

end NormalFormBasis

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ)

/-- A vector of the quiver Hecke basis for reduced expressions `ω` is homogeneous of the degree of
its crossing permutation on its source sequence plus the degree of its dots. -/
theorem basisOfReducedWords_mem_gradedPiece (ω : Equiv.Perm (Fin n) → List (Fin (n - 1)))
    (hω : ∀ w, (permCoxeterSystem n).IsReduced (ω w))
    (hprod : ∀ w, (permCoxeterSystem n).wordProd (ω w) = w)
    (x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I)) :
    basisOfReducedWords P n ω hω hprod x ∈ gradedPiece P n
      (A.permutationDegree x.1 x.2.2 +
        Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1) := by
  have hx := psi_prod_mul_monomial_mul_e_mem_gradedPiece P (ω x.1) x.2.1 x.2.2
  rwa [A.wordDegree_eq_permutationDegree _ (hω x.1), hprod, ← basisOfReducedWords_apply P n ω hω
    hprod] at hx

variable [DirectSum.Decomposition (gradedPiece P n)]

/-- When the word spans form a decomposition, the normal forms `ψ_w y^a e(i)` of degree `d`, for
the chosen reduced expressions of `permCoxeterSystem n`, form a basis of the piece of degree `d`
of the quiver Hecke algebra. -/
def gradedPieceBasis (d : ℤ) :
    Module.Basis {x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) //
      A.permutationDegree x.1 x.2.2 +
        Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1 = d} k
      (gradedPiece P n d) :=
  let cs := permCoxeterSystem n
  InternalGrading.basisDecompositionPiece
    (basisOfReducedWords P n cs.reducedWord cs.isReduced_reducedWord cs.wordProd_reducedWord) _ _
    (basisOfReducedWords_mem_gradedPiece P n _ _ _) d

/-- The basis of a homogeneous piece consists of the quiver Hecke basis vectors of that degree. -/
@[simp]
theorem coe_gradedPieceBasis_apply (d : ℤ) (x) :
    (gradedPieceBasis P n d x : QuiverHeckeAlgebra P n) =
      basisOfReducedWords P n (permCoxeterSystem n).reducedWord
        (permCoxeterSystem n).isReduced_reducedWord (permCoxeterSystem n).wordProd_reducedWord
        x.val :=
  InternalGrading.coe_basisDecompositionPiece_apply _ _ _ _ _ _

/-- When the word spans form a decomposition, every homogeneous piece of the quiver Hecke algebra
is free over the coefficient ring. -/
instance instFreeGradedPiece (d : ℤ) : Module.Free k (gradedPiece P n d) :=
  .of_basis (gradedPieceBasis P n d)

/-- When the word spans form a decomposition, the rank of the piece of degree `d` over a nonzero
coefficient ring is the number of triples `(w, a, i)` whose normal form `ψ_w y^a e(i)` has
degree `d`. -/
theorem finrank_gradedPiece [Nontrivial k] (d : ℤ) :
    Module.finrank k (gradedPiece P n d) =
      Nat.card {x : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) × (Fin n → I) //
        A.permutationDegree x.1 x.2.2 +
          Finsupp.weight (fun r => 2 * A.symmetrizer (x.2.2 r)) x.2.1 = d} :=
  Module.finrank_eq_nat_card_basis (gradedPieceBasis P n d)

/-- When the word spans form a decomposition, the homogeneous pieces of the quiver Hecke algebra
are finite free and vanish in sufficiently negative degree. -/
theorem hasLaurentSeriesSupport_gradedPiece :
    HasLaurentSeriesSupport k (fun d => gradedPiece P n d) :=
  let cs := permCoxeterSystem n
  hasLaurentSeriesSupport_of_normalFormBasis _ _ id
    (basisOfReducedWords P n cs.reducedWord cs.isReduced_reducedWord cs.wordProd_reducedWord)
    (basisOfReducedWords_mem_gradedPiece P n _ _ _)

/-- **Graded dimension of the quiver Hecke algebra.** When the word spans form a decomposition,
in particular for homogeneous parameters, the Laurent-series graded dimension over a nonzero
coefficient ring is `∑_(w, i) q ^ deg(w, i) * ∏ r, (1 - q ^ (2 d_(i_r)))⁻¹`, where `deg(w, i)` is
the degree of the crossing permutation `w` on the source sequence `i`. -/
theorem gradedDimensionSeries_gradedPiece_eq_sum [Nontrivial k]
    (h : HasLaurentSeriesSupport k (fun d => gradedPiece P n d)) :
    gradedDimensionSeries k _ h = ∑ w : Equiv.Perm (Fin n), ∑ i : Fin n → I,
      HahnSeries.single (A.permutationDegree w i) 1 *
        ∏ r, Ring.inverse (1 - HahnSeries.single (2 * A.symmetrizer (i r) : ℤ) (1 : ℤ)) := by
  let cs := permCoxeterSystem n
  exact gradedDimensionSeries_eq_sum_of_normalFormBasis _ _ id
    (basisOfReducedWords P n cs.reducedWord cs.isReduced_reducedWord cs.wordProd_reducedWord)
    (basisOfReducedWords_mem_gradedPiece P n _ _ _) h

end TauCeti.KLR.QuiverHeckeAlgebra
