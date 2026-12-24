/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restrict
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Nilpotence of cyclotomic dots

For homogeneous parameters over a commutative ring, the dots in the cyclotomic quotient
are nilpotent, with a common positive exponent for all strand positions. Although the degree
of a dot depends on the colour of its strand, it is positive on every sequence idempotent.
Finite generation of the quotient bounds its nonzero degrees from above.

The fixed-content result works for arbitrary colour types. In type A this is the
nilpotence needed to evaluate power series in the dots in the reverse direction of the
Brundan–Kleshchev isomorphism.

## References

* J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda
  algebras*, Invent. Math. **178** (2009), Lemma 2.1 and §2.1.
-/

public section

namespace TauCeti.KLR

open QuiverHeckeAlgebra

namespace CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ}

/-- For homogeneous parameters a single positive exponent kills every dot in the
cyclotomic quotient. -/
theorem exists_pos_pow_mkAlgHom_y_eq_zero (hP : P.IsHomogeneous) :
    ∃ N : ℕ, 0 < N ∧ ∀ r : Fin n, (mkAlgHom (Λ := Λ) (y (P := P) r)) ^ N = 0 := by
  let : Fact P.IsHomogeneous := ⟨hP⟩
  have hfinite : {d | gradedPiece P n Λ d ≠ ⊥}.Finite := by
    simpa only [InternalGrading.ofDecomposition_piece] using
      (InternalGrading.ofDecomposition (gradedPiece P n Λ)).finite_piece_ne_bot
  obtain ⟨b, hb⟩ := hfinite.bddAbove
  let N := b.toNat + 1
  have hN : 0 < N := by dsimp [N]; omega
  have hbN : b < (N : ℤ) := by dsimp [N]; omega
  refine ⟨N, hN, fun r => ?_⟩
  -- On each sequence, the dot power has degree at least N, beyond the support.
  have hcolour (i : Fin n → I) :
      (mkAlgHom (Λ := Λ) (y (P := P) r)) ^ N * mkAlgHom (e i) = 0 := by
    have hdeg : (1 : ℤ) ≤ 2 * A.symmetrizer (i r) := by
      have := A.symmetrizer_pos (i r)
      omega
    have hbig : b < N • (2 * (A.symmetrizer (i r) : ℤ)) := by
      rw [nsmul_eq_mul]
      calc
        b < (N : ℤ) := hbN
        _ = (N : ℤ) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hdeg (Int.natCast_nonneg _)
    have hz : gradedPiece P n Λ (N • (2 * (A.symmetrizer (i r) : ℤ))) = ⊥ :=
      of_not_not fun h => hbig.not_ge (hb h)
    have hp := SetLike.pow_mem_graded N
      (mkAlgHom_y_mul_mkAlgHom_e_mem_gradedPiece (P := P) (Λ := Λ) r i)
    rw [hz, Submodule.mem_bot] at hp
    rwa [((commute_y_e (P := P) r i).map (mkAlgHom (Λ := Λ))).mul_pow,
      ((isIdempotentElem_e P n i).map (mkAlgHom (Λ := Λ))).pow_eq hN.ne'] at hp
  -- The sum of the sequence idempotents is the unit.
  rw [← mul_one ((mkAlgHom (Λ := Λ) (y (P := P) r)) ^ N), ← map_one (mkAlgHom (Λ := Λ)),
    ← sum_e, map_sum, Finset.mul_sum]
  exact Finset.sum_eq_zero fun i _ => hcolour i

/-- Every dot in a cyclotomic quotient with homogeneous parameters is nilpotent. -/
theorem isNilpotent_mkAlgHom_y_of_isHomogeneous (hP : P.IsHomogeneous) (r : Fin n) :
    IsNilpotent (mkAlgHom (Λ := Λ) (y (P := P) r)) :=
  let ⟨N, _, hN⟩ := exists_pos_pow_mkAlgHom_y_eq_zero (Λ := Λ) (n := n) hP
  ⟨N, hN r⟩

end CyclotomicQuiverHeckeAlgebra

namespace ContentCyclotomicQuiverHeckeAlgebra

open CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {ν : I →₀ ℕ}

/-- Every dot of the fixed-content cyclotomic algebra with homogeneous parameters is
nilpotent, even for an infinite colour type. -/
theorem isNilpotent_compress_mkAlgHom_y (hP : P.IsHomogeneous) (r : Fin ν.degree) :
    IsNilpotent (((isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P.restrict (Function.Embedding.subtype (· ∈ ν.support)))
      (Λ := fun c => Λ c) (ν.subtypeDomain (· ∈ ν.support))).compress
        (mkAlgHom (y r))) : ContentCyclotomicQuiverHeckeAlgebra P Λ ν) := by
  simpa only [IsIdempotentElem.compressAlgHom_apply] using
    (isNilpotent_mkAlgHom_y_of_isHomogeneous
      (hP.restrict (Function.Embedding.subtype (· ∈ ν.support))) r).map
        ((isIdempotentElem_mkAlgHom_contentIdempotent _).compressAlgHom k
          (isMulCentral_mkAlgHom_contentIdempotent _))

end ContentCyclotomicQuiverHeckeAlgebra

end TauCeti.KLR
