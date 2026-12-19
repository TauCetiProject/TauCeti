/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.Spanning
public import TauCeti.RepresentationTheory.KLR.PBW
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Map

/-!
# Compression of crossing symbols to fixed content

Compression from the quiver Hecke algebra `Rₙ` onto its content summand `R(ν)` is
surjective in every crossing filtration degree. It therefore induces a surjective graded
algebra map `gr Rₙ → gr R(ν)`. This module constructs that map, computes it on symbols,
and identifies its homogeneous kernel: the symbol of `x` in degree `p` vanishes after
compression precisely when `e(ν)x` has crossing degree at most `p - 1`.

Composing with the polynomial–nilCoxeter comparison gives a surjection onto `gr R(ν)`.
Normal forms with source content different from `ν` vanish under this map. These results
provide the target and the content cut for the fixed-content PBW comparison. They do not
assert linear independence or a PBW isomorphism.

All statements hold over arbitrary commutative coefficient rings and for all parameters.
The finite-colour corner is used at any strand count; the definitions also cover contents
of the wrong height, for which the corner is zero.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3.
-/

public section

noncomputable section

open MvPolynomial TauCeti.laurentCoeffSubalgebra

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- The integer crossing filtration on the content corner, zero in negative degrees. -/
def contentCrossingFiltrationInt (ν : I →₀ ℕ) (p : ℤ) :
    Submodule k (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner :=
  (isIdempotentElem_contentIdempotent ν).grading (crossingFiltrationInt P n) p

/-- Integer filtration membership in a content corner is ambient filtration membership. -/
@[simp]
theorem mem_contentCrossingFiltrationInt {ν : I →₀ ℕ} {p : ℤ}
    {x : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner} :
    x ∈ contentCrossingFiltrationInt (P := P) (n := n) ν p ↔
      x.val ∈ crossingFiltrationInt P n p :=
  IsIdempotentElem.mem_grading_iff _ _ _ _

/-- In nonnegative degrees this is the original content crossing filtration. -/
@[simp]
theorem contentCrossingFiltrationInt_natCast (ν : I →₀ ℕ) (m : ℕ) :
    contentCrossingFiltrationInt (P := P) (n := n) ν m = contentCrossingFiltration ν m := by
  ext x
  simp only [mem_contentCrossingFiltrationInt, crossingFiltrationInt_natCast,
    mem_contentCrossingFiltration]

/-- The integer content crossing filtration vanishes in negative degrees. -/
theorem contentCrossingFiltrationInt_of_neg (ν : I →₀ ℕ) {p : ℤ} (hp : p < 0) :
    contentCrossingFiltrationInt (P := P) (n := n) ν p = ⊥ := by
  ext x
  simp only [mem_contentCrossingFiltrationInt, crossingFiltrationInt_of_neg hp,
    Submodule.mem_bot]
  exact ⟨fun hx => Subtype.ext (hx.trans IsIdempotentElem.Corner.val_zero.symm),
    fun hx => hx ▸ IsIdempotentElem.Corner.val_zero⟩

/-- The integer content crossing filtration is multiplicative, with unit in degree zero. -/
instance (ν : I →₀ ℕ) :
    SetLike.GradedMonoid (contentCrossingFiltrationInt (P := P) (n := n) ν) :=
  (isIdempotentElem_contentIdempotent ν).gradedMonoid (crossingFiltrationInt P n)
    (mem_crossingFiltrationInt_of_mem le_rfl (contentIdempotent_mem_crossingFiltration ν))

/-- The unit in degree one supplies the parameter of the Rees algebra of the content corner. -/
theorem one_mem_contentCrossingFiltrationInt_one (ν : I →₀ ℕ) :
    (1 : (isIdempotentElem_contentIdempotent (P := P) (n := n) ν).Corner) ∈
      contentCrossingFiltrationInt (P := P) (n := n) ν 1 := by
  rw [mem_contentCrossingFiltrationInt, IsIdempotentElem.Corner.val_one]
  exact mem_crossingFiltrationInt_of_mem zero_le_one
    (contentIdempotent_mem_crossingFiltration ν)

/-- The associated graded algebra of the crossing filtration on `R(ν)`. -/
abbrev ContentCrossingAssociatedGraded (P : Parameters A k) (n : ℕ)
    (ν : I →₀ ℕ) : Type _ :=
  AssociatedGraded (contentCrossingFiltrationInt (P := P) (n := n) ν)
    (one_mem_contentCrossingFiltrationInt_one (P := P) (n := n) ν)

/-- Compression preserves integer crossing degree. -/
theorem compress_mem_contentCrossingFiltrationInt (ν : I →₀ ℕ) {p : ℤ}
    {x : QuiverHeckeAlgebra P n} (hx : x ∈ crossingFiltrationInt P n p) :
    (isIdempotentElem_contentIdempotent ν).compress x ∈
      contentCrossingFiltrationInt (P := P) (n := n) ν p :=
  (isIdempotentElem_contentIdempotent ν).compress_mem_grading (crossingFiltrationInt P n)
    (mem_crossingFiltrationInt_of_mem le_rfl (contentIdempotent_mem_crossingFiltration ν)) hx

/-- Compression induces a graded algebra homomorphism on crossing associated gradeds. -/
def compressCrossingAssociatedGraded (ν : I →₀ ℕ) :
    gradedPiece (crossingFiltrationInt P n) one_mem_crossingFiltrationInt_one →ₐᵍ[k]
      gradedPiece (contentCrossingFiltrationInt (P := P) (n := n) ν)
        (one_mem_contentCrossingFiltrationInt_one (P := P) (n := n) ν) :=
  ((isIdempotentElem_contentIdempotent ν).compressAlgHom k
    (isMulCentral_contentIdempotent ν)).mapAssociatedGradedHom
    (fun _ _ hx => by
      rw [IsIdempotentElem.compressAlgHom_apply]
      exact compress_mem_contentCrossingFiltrationInt ν hx) _ _

/-- Compression takes a crossing symbol to the symbol of the compressed element. -/
@[simp]
theorem compressCrossingAssociatedGraded_symbol (ν : I →₀ ℕ) (p : ℤ)
    (x : crossingFiltrationInt P n p) :
    compressCrossingAssociatedGraded (P := P) (n := n) ν
        (symbol _ one_mem_crossingFiltrationInt_one p x) =
      symbol (contentCrossingFiltrationInt (P := P) (n := n) ν)
        (one_mem_contentCrossingFiltrationInt_one (P := P) (n := n) ν) p
        ⟨(isIdempotentElem_contentIdempotent ν).compress x,
          compress_mem_contentCrossingFiltrationInt (P := P) (n := n) ν x.property⟩ := by
  simp only [compressCrossingAssociatedGraded, AlgHom.mapAssociatedGradedHom_apply,
    AlgHom.mapAssociatedGraded_symbol, IsIdempotentElem.compressAlgHom_apply]

/-- Every homogeneous content symbol lifts to an ambient symbol of the same degree. -/
theorem compressCrossingAssociatedGraded_gradedPiece_surjective (ν : I →₀ ℕ) (p : ℤ)
    {z : ContentCrossingAssociatedGraded P n ν}
    (hz : z ∈ gradedPiece (contentCrossingFiltrationInt (P := P) (n := n) ν)
      (one_mem_contentCrossingFiltrationInt_one (P := P) (n := n) ν) p) :
    ∃ x ∈ gradedPiece (crossingFiltrationInt P n) one_mem_crossingFiltrationInt_one p,
      compressCrossingAssociatedGraded (P := P) (n := n) ν x = z := by
  obtain ⟨x, rfl⟩ := (mem_gradedPiece_iff _).mp hz
  refine ⟨symbol _ one_mem_crossingFiltrationInt_one p
    ⟨x.val.val, mem_contentCrossingFiltrationInt.mp x.property⟩,
    (mem_gradedPiece_iff _).mpr ⟨_, rfl⟩, ?_⟩
  simp

/-- The homogeneous kernel of compression consists exactly of symbols whose content part
already has strictly smaller crossing degree. -/
theorem compressCrossingAssociatedGraded_symbol_eq_zero_iff (ν : I →₀ ℕ) (p : ℤ)
    (x : crossingFiltrationInt P n p) :
    compressCrossingAssociatedGraded (P := P) (n := n) ν
        (symbol _ one_mem_crossingFiltrationInt_one p x) = 0 ↔
      contentIdempotent ν * x.val ∈ crossingFiltrationInt P n (p - 1) := by
  rw [compressCrossingAssociatedGraded_symbol, symbol_eq_zero_iff,
    mem_contentCrossingFiltrationInt,
    (isIdempotentElem_contentIdempotent ν).val_compress_of_commute
      ((isMulCentral_contentIdempotent ν).comm _)]

/-- Compression is surjective on crossing associated graded algebras. -/
theorem compressCrossingAssociatedGraded_surjective (ν : I →₀ ℕ) :
    Function.Surjective (compressCrossingAssociatedGraded (P := P) (n := n) ν) := by
  unfold Function.Surjective
  simp only [compressCrossingAssociatedGraded, AlgHom.mapAssociatedGradedHom_apply]
  apply AlgHom.mapAssociatedGraded_surjective
  intro p x hx
  apply le_sup_left (α := Submodule k _)
    (b := contentCrossingFiltrationInt (P := P) (n := n) ν (p - 1))
  exact ⟨x.val, mem_contentCrossingFiltrationInt.mp hx, by simp⟩

/-- The ambient polynomial–nilCoxeter model maps onto the crossing associated graded of
`R(ν)` by following the PBW comparison with content compression. -/
def toContentCrossingAssociatedGraded (ν : I →₀ ℕ) :
    polynomialNilCoxeterAlgebra k I n →ₐ[k] ContentCrossingAssociatedGraded P n ν :=
  (compressCrossingAssociatedGraded (P := P) (n := n) ν).toAlgHom.comp
    (toCrossingAssociatedGraded P n)

/-- The polynomial–nilCoxeter comparison remains surjective after fixing the content. -/
theorem toContentCrossingAssociatedGraded_surjective (ν : I →₀ ℕ) :
    Function.Surjective (toContentCrossingAssociatedGraded (P := P) (n := n) ν) :=
  (compressCrossingAssociatedGraded_surjective ν).comp
    (toCrossingAssociatedGraded_surjective (P := P) (n := n))

/-- A polynomial–nilCoxeter term maps to the content compression of its usual PBW symbol. -/
theorem toContentCrossingAssociatedGraded_polynomialNilCoxeterTerm (ν : I →₀ ℕ)
    (i : Fin n → I) {ω : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) (p : MvPolynomial (Fin n) k) :
    toContentCrossingAssociatedGraded (P := P) ν
        (polynomialNilCoxeterTerm k I n i ((permCoxeterSystem n).wordProd ω) p) =
      totalSymbol (contentCrossingFiltrationInt (P := P) (n := n) ν)
        (one_mem_contentCrossingFiltrationInt_one ν) ω.length
        ((isIdempotentElem_contentIdempotent ν).compress
          (orderedProdEval y p * e i * (ω.map (psi (P := P))).prod)) := by
  have hx : orderedProdEval y p * e i * (ω.map (psi (P := P))).prod ∈
      crossingFiltrationInt P n ω.length := by
    apply mem_crossingFiltrationInt_of_mem le_rfl
    simpa using mul_mem_crossingFiltration
      (mul_mem_crossingFiltration (orderedProdEval_y_mem_crossingFiltration p)
        (e_mem_crossingFiltration i)) (psi_prod_mem_crossingFiltration ω)
  simp only [toContentCrossingAssociatedGraded, AlgHom.comp_apply, GradedAlgHom.coe_toAlgHom]
  rw [toCrossingAssociatedGraded_polynomialNilCoxeterTerm i hω,
    totalSymbol_of_mem _ hx, compressCrossingAssociatedGraded_symbol,
    totalSymbol_of_mem _ (compress_mem_contentCrossingFiltrationInt ν hx)]

/-- Terms supported at another content vanish in the fixed-content PBW comparison. -/
@[simp]
theorem toContentCrossingAssociatedGraded_polynomialNilCoxeterTerm_of_ne (ν : I →₀ ℕ)
    (i : Fin n → I) (hi : content i ≠ ν) (w : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) k) :
    toContentCrossingAssociatedGraded (P := P) ν (polynomialNilCoxeterTerm k I n i w p) = 0 := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [toContentCrossingAssociatedGraded_polynomialNilCoxeterTerm ν i hω]
  have hz : (isIdempotentElem_contentIdempotent ν).compress
      (orderedProdEval y p * e i * (ω.map (psi (P := P))).prod) = 0 := by
    apply Subtype.ext
    rw [(isIdempotentElem_contentIdempotent ν).val_compress_of_commute
      ((isMulCentral_contentIdempotent ν).comm _), ← mul_assoc, ← mul_assoc,
      (isMulCentral_contentIdempotent ν).comm (orderedProdEval y p),
      mul_assoc _ _ (e i), contentIdempotent_mul_e, ite_eq_right hi,
      mul_zero, zero_mul, IsIdempotentElem.Corner.val_zero]
  rw [hz, totalSymbol_zero]

end TauCeti.KLR.QuiverHeckeAlgebra
