/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Basis
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Grading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.OneStrand.Basic
import Mathlib.RingTheory.AdjoinRoot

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

private theorem oneStrandEquiv_corner_val_of_ne {j : I} (hj : j ≠ c)
    (z : (blockIdem).Corner) :
    oneStrandEquiv P Λ z.val j = 0 := by
  have hz := congrArg (fun a ↦ oneStrandEquiv P Λ a j) ((blockIdem).mul_corner_val z)
  simpa [map_mul, hj] using hz.symm

/-- Evaluation at the colour of a one-strand block identifies it with its truncated
polynomial factor. -/
def oneStrandContentEquiv :
    (blockIdem).Corner ≃ₐ[k] k[X] ⧸ Ideal.span {(X ^ Λ c : k[X])} := by
  let f := (Pi.evalAlgHom k (fun i ↦ k[X] ⧸ Ideal.span {(X ^ Λ i : k[X])}) c).comp
    (oneStrandEquiv P Λ).toAlgHom
  have hf : f (mkAlgHom (contentIdempotent (n := 1) (Finsupp.single c 1))) = 1 := by
    simp [f]
  let g := (blockIdem).restrictCorner f hf
  have hbij : Function.Bijective g := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply (oneStrandEquiv P Λ).injective
      funext j
      by_cases hj : j = c
      · subst j
        simpa [g, f] using hxy
      · rw [oneStrandEquiv_corner_val_of_ne P Λ c hj x,
          oneStrandEquiv_corner_val_of_ne P Λ c hj y]
    · intro p
      let z := (oneStrandEquiv P Λ).symm (Pi.single c p)
      refine ⟨(blockIdem).compressAlgHom k (isMulCentral_mkAlgHom_contentIdempotent _) z, ?_⟩
      dsimp only [g]
      rw [(blockIdem).restrictCorner_compressAlgHom]
      simp [f, z]
  exact AlgEquiv.ofBijective g hbij

/-- On a block element the one-strand identification evaluates the corresponding component of
the one-strand polynomial product. -/
@[simp]
theorem oneStrandContentEquiv_apply (x : (blockIdem).Corner) :
    oneStrandContentEquiv P Λ c x = oneStrandEquiv P Λ x.val c := by
  unfold oneStrandContentEquiv
  exact (AlgEquiv.ofBijective_apply _ _ _).trans (IsIdempotentElem.restrictCorner_apply _ _ _ _)

/-- The inverse one-strand identification embeds the truncated polynomial in its colour
component of the product. -/
@[simp]
theorem oneStrandEquiv_val_oneStrandContentEquiv_symm
    (p : k[X] ⧸ Ideal.span {(X ^ Λ c : k[X])}) :
    oneStrandEquiv P Λ ((oneStrandContentEquiv P Λ c).symm p).val = Pi.single c p := by
  let z := (oneStrandContentEquiv P Λ c).symm p
  funext j
  by_cases hj : j = c
  · subst j
    rw [Pi.single_eq_same, ← oneStrandContentEquiv_apply, AlgEquiv.apply_symm_apply]
  · rw [oneStrandEquiv_corner_val_of_ne P Λ c hj z, Pi.single_eq_of_ne hj]

omit [Fintype I] [DecidableEq I] in
private def oneStrandTruncatedBasis [Nontrivial k] :
    Module.Basis (Fin (Λ c)) k (k[X] ⧸ Ideal.span {(X ^ Λ c : k[X])}) :=
  (AdjoinRoot.powerBasis' (monic_X_pow (Λ c) : (X ^ Λ c : k[X]).Monic)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow]))

omit [Fintype I] [DecidableEq I] in
private theorem oneStrandTruncatedBasis_apply [Nontrivial k] (a : Fin (Λ c)) :
    oneStrandTruncatedBasis (k := k) Λ c a =
      (Ideal.Quotient.mk (Ideal.span {(X ^ Λ c : k[X])}) X) ^ (a : ℕ) := by
  let b := AdjoinRoot.powerBasis' (monic_X_pow (Λ c) : (X ^ Λ c : k[X]).Monic)
  have hd : b.dim = Λ c := by
    simpa only [b, AdjoinRoot.powerBasis'_dim] using natDegree_X_pow (R := k) (Λ c)
  exact (Module.Basis.reindex_apply b.basis (finCongr hd) a).trans
    (b.basis_eq_pow ((finCongr hd).symm a))

/-- Bounded powers of the dot form a basis of the one-strand block. -/
def oneStrandContentBasis [Nontrivial k] :
    Module.Basis (Fin (Λ c)) k (blockIdem).Corner :=
  (oneStrandTruncatedBasis Λ c).map (oneStrandContentEquiv P Λ c).symm.toLinearEquiv

/-- The basis vector of index `a` is the `a`-th power of the dot on the colour idempotent. -/
@[simp]
theorem val_oneStrandContentBasis_apply [Nontrivial k] (a : Fin (Λ c)) :
    (oneStrandContentBasis P Λ c a).val =
      mkAlgHom (y (P := P) (0 : Fin 1) ^ (a : ℕ) * e (fun _ ↦ c)) := by
  apply (oneStrandEquiv P Λ).injective
  rw [oneStrandContentBasis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
    oneStrandEquiv_val_oneStrandContentEquiv_symm, oneStrandTruncatedBasis_apply]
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

/-- The one-strand block has finite Laurent support, including at level zero. -/
theorem hasFiniteLaurentSupport_oneStrandContentGradedPiece :
    HasFiniteLaurentSupport K (fun p ↦ contentGradedPiece Q Λ (n := 1) (Finsupp.single c 1) p) := by
  let := Module.Finite.of_basis (oneStrandContentBasis Q Λ c)
  let G := InternalGrading.ofDecomposition
    (contentGradedPiece Q Λ (n := 1) (Finsupp.single c 1))
  have hg : G.piece = _ := InternalGrading.ofDecomposition_piece _
  have hs := G.hasFiniteLaurentSupport
  rw [hg] at hs
  exact hs

/-- The graded dimension of the one-strand block is the sum of the monomials of its
bounded dot powers. -/
theorem gradedDimension_oneStrandContentGradedPiece
    (h : HasFiniteLaurentSupport K
      (fun p ↦ contentGradedPiece Q Λ (n := 1) (Finsupp.single c 1) p)) :
    gradedDimension K _ h = ∑ a : Fin (Λ c), T ((a : ℕ) • (2 * A.symmetrizer c : ℤ)) := by
  ext p
  rw [coeff_gradedDimension, finrank_oneStrandContentGradedPiece]
  classical
  simp [LaurentPolynomial.T_apply, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm]

/-- Shifting the one-strand block by the normalized restriction shift at the highest weight
gives graded dimension [Λ c] evaluated at T raised to the symmetrizer of c. -/
theorem gradedDimension_oneStrandContentGradedPiece_normalized
    (h : HasFiniteLaurentSupport K
      (fun p ↦ contentGradedPiece Q Λ (n := 1) (Finsupp.single c 1) p)) :
    gradedDimension K _
      (h.reindex_add (-(A.symmetrizer c * (1 - (Λ c : ℤ))))) =
        AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (A.symmetrizer c : ℤ))
          (laurentQuantumInteger (Λ c)) := by
  rw [gradedDimension_reindex_add h, neg_neg, gradedDimension_oneStrandContentGradedPiece,
    Finset.mul_sum, laurentQuantumInteger_natCast_eq_sum, ← Fin.sum_univ_eq_sum_range, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← T_add, mapDomainAlgHom_mulRight_T, nsmul_eq_mul]
  congr 1
  ring

end Dimension

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
