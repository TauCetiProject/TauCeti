/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.GradedFinite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.OneStrand.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Graded ranks of one-strand cyclotomic blocks

The one-strand block of colour `c` at level `Λ c` has a basis of dot powers with exponents
strictly below `Λ c`. Its graded dimension is the geometric sum in the dot degree.
Shifting by `d_c (1 - Λ c)` gives the quantum integer `[Λ c]_c`, the one-strand contribution
to the normalized cyclotomic induction and restriction calculation.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §§4–6.
-/

public section

noncomputable section

open Polynomial LaurentPolynomial

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (c : I)

local notation "blockIdem" =>
  isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := 1) (Λ := Λ) (Finsupp.single c 1)

/-- Bounded powers of the dot form a basis of the one-strand block. -/
def oneStrandContentBasis [Nontrivial k] :
    Module.Basis (Fin (Λ c)) k (blockIdem).Corner :=
  -- AdjoinRoot f is definitionally k[X] ⧸ Ideal.span {f}.
  (AdjoinRoot.rootPowBasis (monic_X_pow (Λ c)) (natDegree_X_pow (Λ c))).map
    (oneStrandContentEquiv P Λ c).symm.toLinearEquiv

/-- The basis vector of index `a` is the `a`-th power of the dot on the colour idempotent. -/
@[simp]
theorem val_oneStrandContentBasis_apply [Nontrivial k] (a : Fin (Λ c)) :
    (oneStrandContentBasis P Λ c a).val =
      mkAlgHom (y (P := P) (0 : Fin 1) ^ (a : ℕ) * e (fun _ ↦ c)) := by
  have hb : oneStrandContentBasis P Λ c a = (oneStrandContentEquiv P Λ c).symm
      (Ideal.Quotient.mk (Ideal.span {(X ^ Λ c : k[X])}) X ^ (a : ℕ)) := by
    -- The quotient map in AdjoinRoot is Ideal.Quotient.mk for the defining ideal.
    change oneStrandContentBasis P Λ c a =
      (oneStrandContentEquiv P Λ c).symm (AdjoinRoot.mk (X ^ Λ c) X ^ (a : ℕ))
    rw [AdjoinRoot.mk_X]
    exact (Module.Basis.map_apply _ _ a).trans
      (congrArg (oneStrandContentEquiv P Λ c).symm (AdjoinRoot.rootPowBasis_apply _ _ a))
  apply (oneStrandEquiv P Λ).injective
  rw [hb, oneStrandEquiv_val_oneStrandContentEquiv_symm]
  funext j
  by_cases hj : j = c
  · subst j
    simp [map_mul, map_pow]
  · simp [hj, map_mul, map_pow]

/-- The `a`-th dot power on colour `c` has degree `2 a d_c`. -/
theorem oneStrandContentBasis_mem_contentGradedPiece [Nontrivial k] (a : Fin (Λ c)) :
    oneStrandContentBasis P Λ c a ∈
      contentGradedPiece P Λ (n := 1) (Finsupp.single c 1)
        ((a : ℕ) • (2 * A.symmetrizer c : ℤ)) := by
  rw [mem_contentGradedPiece_iff, val_oneStrandContentBasis_apply]
  exact mkAlgHom_mem_gradedPiece (y_pow_mul_e_mem_gradedPiece P 0 (fun _ ↦ c) a)

/-- In each degree the one-strand block has the basis of bounded dot powers of that degree. -/
def oneStrandContentGradedPieceBasis [Nontrivial k] [Fact P.IsHomogeneous] (p : ℤ) :
    Module.Basis {a : Fin (Λ c) // (a : ℕ) • (2 * A.symmetrizer c : ℤ) = p} k
      (contentGradedPiece P Λ (n := 1) (Finsupp.single c 1) p) :=
  (oneStrandContentBasis P Λ c).decompositionPiece _ _
    (oneStrandContentBasis_mem_contentGradedPiece P Λ c) p

/-- The basis of a degree piece has the same dot powers as the basis of the whole block. -/
@[simp]
theorem val_oneStrandContentGradedPieceBasis_apply [Nontrivial k] [Fact P.IsHomogeneous]
    (p : ℤ) (a : {a : Fin (Λ c) // (a : ℕ) • (2 * A.symmetrizer c : ℤ) = p}) :
    (oneStrandContentGradedPieceBasis P Λ c p a).val.val =
      mkAlgHom (y (P := P) (0 : Fin 1) ^ (a.val : ℕ) * e (fun _ ↦ c)) := by
  simp [oneStrandContentGradedPieceBasis]

/-- The rank in a given degree counts the bounded powers of the dot in that degree. -/
theorem finrank_oneStrandContentGradedPiece [Nontrivial k] [Fact P.IsHomogeneous] (p : ℤ) :
    Module.finrank k (contentGradedPiece P Λ (n := 1) (Finsupp.single c 1) p) =
      Nat.card {a : Fin (Λ c) // (a : ℕ) • (2 * A.symmetrizer c : ℤ) = p} :=
  Module.finrank_eq_nat_card_basis (oneStrandContentGradedPieceBasis P Λ c p)

section Dimension

variable {K : Type*} [Field K] (Q : Parameters A K) [Fact Q.IsHomogeneous]

/-- The graded dimension of the one-strand block is the sum of the monomials of its
bounded dot powers. -/
theorem gradedDimension_oneStrandContentGradedPiece :
    gradedDimension K _
        (hasFiniteLaurentSupport_contentGradedPiece Q Λ (n := 1) (Finsupp.single c 1)) =
      ∑ a : Fin (Λ c), T ((a : ℕ) • (2 * A.symmetrizer c : ℤ)) := by
  let G := InternalGrading.ofDecomposition
    (contentGradedPiece Q Λ (n := 1) (Finsupp.single c 1))
  have hg : G.piece = _ := InternalGrading.ofDecomposition_piece _
  have hd := G.gradedDimension_eq_sum_basis (oneStrandContentBasis Q Λ c)
    (fun a ↦ (a : ℕ) • (2 * A.symmetrizer c : ℤ))
  rw [hg] at hd
  exact hd (oneStrandContentBasis_mem_contentGradedPiece Q Λ c)
    (hasFiniteLaurentSupport_contentGradedPiece Q Λ (n := 1) (Finsupp.single c 1))

/-- Shifting the one-strand block by the normalized restriction shift at the highest weight
gives graded dimension [Λ c] evaluated at T raised to the symmetrizer of c. -/
theorem gradedDimension_oneStrandContentGradedPiece_normalized :
    gradedDimension K _
      ((hasFiniteLaurentSupport_contentGradedPiece Q Λ (n := 1) (Finsupp.single c 1)).reindex_add
        (-(A.symmetrizer c * (1 - (Λ c : ℤ))))) =
        AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (A.symmetrizer c : ℤ))
          (laurentQuantumInteger (Λ c)) := by
  let h := hasFiniteLaurentSupport_contentGradedPiece Q Λ (n := 1) (Finsupp.single c 1)
  rw [gradedDimension_reindex_add h, neg_neg, gradedDimension_oneStrandContentGradedPiece,
    Finset.mul_sum, laurentQuantumInteger_natCast_eq_sum, ← Fin.sum_univ_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← T_add, mapDomainAlgHom_mulRight_T, nsmul_eq_mul]
  congr 1
  ring

end Dimension

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
