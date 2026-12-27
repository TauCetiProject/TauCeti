/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.SingleColour.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Basic
public import TauCeti.Algebra.NilHecke.Cyclotomic.Grassmannian.Basic
import TauCeti.Algebra.NilHecke.Cyclotomic.Finite

/-!
# Grassmannian matrix models of single-colour cyclotomic KLR blocks

The fixed-content cyclotomic algebra `R^Λ(nα_c)` is a matrix algebra of size `n!` over
`Λₙ / (h_(Λ(c)-n+1), …, h_(Λ(c)))` when `n ≤ Λ(c)`. Its basis consists of matrix units
decorated by Schur classes in the `n × (Λ(c) - n)` rectangle. The block is free over the
coefficient ring, and its rank over a nonzero ring is `(n!)² * choose (Λ(c)) n`.
Over a nonzero coefficient ring it vanishes precisely when `Λ(c) < n`.

The model uses the fixed-content corner, rather than requiring the entire colour set to
have one element. Thus it applies inside any finite-colour KLR algebra, with arbitrary
parameters and over any commutative coefficient ring. Zero strands are included.

The construction transports `CyclotomicNilHeckeAlgebra.grassmannianMatrixAlgEquiv`
through the single-colour comparison and pulls back the matrix basis of
`grassmannianSchurBasis`. The
comparison sends dots to dots and crossings to negative divided differences.

## References

* A. D. Lauda, *An introduction to diagrammatic algebra and categorified quantum sl₂*,
  §5.4, for the cyclotomic nilHecke Grassmannian model.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for cyclotomic quiver Hecke algebras.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra _root_.MvPolynomial

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) (Λ : I → ℕ) (c : I)

/-- The fixed-content quotient `R^Λ(nα_c)` is the level `Λ(c)` cyclotomic nilHecke algebra.
The comparison sends dots to dots and crossings to negative divided differences. -/
def contentNilHeckeEquiv :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
      (Finsupp.single c n)).Corner ≃ₐ[k] CyclotomicNilHeckeAlgebra k n (Λ c) :=
  ((isIdempotentElem_mkAlgHom_contentIdempotent (Finsupp.single c n)).cornerAlgEquiv
    (isIdempotentElem_mkAlgHom_e P n Λ (fun _ => c)) (AlgEquiv.refl)
    (by simp)).trans (cornerNilHeckeEquiv P n Λ c)

/-- The content comparison is the single-colour projection on the underlying element. -/
@[simp]
theorem contentNilHeckeEquiv_apply
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
      (Finsupp.single c n)).Corner) :
    contentNilHeckeEquiv P n Λ c x = toNilHecke P n Λ c x.val := by
  simp [contentNilHeckeEquiv, cornerNilHeckeEquiv_apply,
    IsIdempotentElem.val_cornerAlgEquiv_apply]

/-- The constant-colour nilHecke comparisons commute with the cyclotomic quotient. -/
-- The generator lemmas below give the simp normal forms.
theorem val_contentNilHeckeEquiv_symm_mkAlgHom (x : NilHeckeAlgebra k n) :
    ((contentNilHeckeEquiv P n Λ c).symm
      (CyclotomicNilHeckeAlgebra.mkAlgHom x)).val =
        mkAlgHom ((QuiverHeckeAlgebra.cornerNilHeckeEquiv P n c).symm x).val := by
  let z := (QuiverHeckeAlgebra.cornerNilHeckeEquiv P n c).symm x
  let y := (QuiverHeckeAlgebra.isIdempotentElem_e P n (fun _ => c)).cornerAlgHom
    (isIdempotentElem_mkAlgHom_contentIdempotent (Λ := Λ) (Finsupp.single c n)) mkAlgHom
    (by rw [contentIdempotent_single]) z
  have hy : contentNilHeckeEquiv P n Λ c y = CyclotomicNilHeckeAlgebra.mkAlgHom x := by
    rw [contentNilHeckeEquiv_apply]
    simp only [y, z, IsIdempotentElem.val_cornerAlgHom_apply, toNilHecke_mkAlgHom,
      ← QuiverHeckeAlgebra.cornerNilHeckeEquiv_apply, AlgEquiv.apply_symm_apply]
  have heq := (contentNilHeckeEquiv P n Λ c).symm_apply_eq.mpr hy.symm
  exact (congrArg (fun q => q.val) heq).trans (IsIdempotentElem.val_cornerAlgHom_apply ..)

/-- The inverse content comparison sends a nilHecke dot to the corresponding block dot. -/
@[simp]
theorem val_contentNilHeckeEquiv_symm_mkAlgHom_x (r : Fin n) :
    ((contentNilHeckeEquiv P n Λ c).symm
        (CyclotomicNilHeckeAlgebra.mkAlgHom (NilHeckeAlgebra.x r))).val =
      mkAlgHom (e (fun _ => c) * y r) := by
  rw [val_contentNilHeckeEquiv_symm_mkAlgHom,
    QuiverHeckeAlgebra.val_cornerNilHeckeEquiv_symm_x]

/-- The inverse content comparison sends a divided difference to the negative block crossing. -/
@[simp]
theorem val_contentNilHeckeEquiv_symm_mkAlgHom_d (r : Fin (n - 1)) :
    ((contentNilHeckeEquiv P n Λ c).symm
        (CyclotomicNilHeckeAlgebra.mkAlgHom (NilHeckeAlgebra.d r))).val =
      -mkAlgHom (e (fun _ => c) * psi r) := by
  rw [val_contentNilHeckeEquiv_symm_mkAlgHom,
    QuiverHeckeAlgebra.val_cornerNilHeckeEquiv_symm_d, map_neg]

/-- The Grassmannian matrix model of `R^Λ(nα_c)`, with rows and columns indexed by
Artin exponents. -/
def contentGrassmannianMatrixEquiv (h : n ≤ Λ c) :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
      (Finsupp.single c n)).Corner ≃ₐ[k]
      Matrix (ArtinExponent n) (ArtinExponent n)
        (symmetricSubalgebra (Fin n) k ⧸ grassmannianIdeal n (Λ c - n) k) :=
  (contentNilHeckeEquiv P n Λ c).trans
    (CyclotomicNilHeckeAlgebra.grassmannianMatrixAlgEquiv k n (Λ c) h)

/-- The matrix comparison applies the nilHecke matrix model to the single-colour projection. -/
-- Not a simp lemma: expanding arbitrary inputs interferes with the basis-image normal form.
theorem contentGrassmannianMatrixEquiv_apply (h : n ≤ Λ c)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
      (Finsupp.single c n)).Corner) :
    contentGrassmannianMatrixEquiv P n Λ c h x =
      CyclotomicNilHeckeAlgebra.grassmannianMatrixAlgEquiv k n (Λ c) h
        (toNilHecke P n Λ c x.val) := by
  simp [contentGrassmannianMatrixEquiv]

/-- Matrix entries of a lifted element are its nilHecke Artin matrix entries modulo the
Grassmannian ideal. -/
@[simp]
theorem contentGrassmannianMatrixEquiv_contentMkAlgHom (h : n ≤ Λ c)
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n)
      (Finsupp.single c n)).Corner) (a b : ArtinExponent n) :
    contentGrassmannianMatrixEquiv P n Λ c h
        (contentMkAlgHom (Finsupp.single c n) x) a b =
      Ideal.Quotient.mk (grassmannianIdeal n (Λ c - n) k)
        (NilHeckeAlgebra.matrixAlgEquiv k n (QuiverHeckeAlgebra.toNilHecke P n c x.val) a b) := by
  simp [contentGrassmannianMatrixEquiv_apply]

/-- A basis of `R^Λ(nα_c)` indexed by two Artin exponents and a Young diagram in the
`n × (Λ(c) - n)` rectangle. -/
def contentGrassmannianBasis (h : n ≤ Λ c) :
    Module.Basis
      (ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n))) k
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
        (Finsupp.single c n)).Corner :=
  ((grassmannianSchurBasis n (Λ c - n) k).matrix (ArtinExponent n) (ArtinExponent n)).map
    (contentGrassmannianMatrixEquiv P n Λ c h).symm.toLinearEquiv

/-- The basis vectors are matrix units decorated by rectangular Schur classes. -/
@[simp]
theorem contentGrassmannianMatrixEquiv_contentGrassmannianBasis (h : n ≤ Λ c)
    (a b : ArtinExponent n) (μ : Set.Iic (YoungDiagram.rect n (Λ c - n))) :
    contentGrassmannianMatrixEquiv P n Λ c h
        (contentGrassmannianBasis P n Λ c h (a, b, μ)) =
      Matrix.single a b (Ideal.Quotient.mk (grassmannianIdeal n (Λ c - n) k)
        (symmetricDiagramSchurPoly n k μ)) := by
  simp [contentGrassmannianBasis]

/-- The content comparison identifies the Grassmannian basis of the block with that of the
cyclotomic nilHecke algebra. -/
@[simp]
theorem contentNilHeckeEquiv_symm_grassmannianBasis (h : n ≤ Λ c)
    (x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n))) :
    (contentNilHeckeEquiv P n Λ c).symm
        (CyclotomicNilHeckeAlgebra.grassmannianBasis k n (Λ c) h x) =
      contentGrassmannianBasis P n Λ c h x := by
  obtain ⟨a, b, μ⟩ := x
  apply (contentGrassmannianMatrixEquiv P n Λ c h).injective
  rw [contentGrassmannianMatrixEquiv_contentGrassmannianBasis, contentGrassmannianMatrixEquiv,
    AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    CyclotomicNilHeckeAlgebra.grassmannianMatrixAlgEquiv_grassmannianBasis]

/-- The single-colour projection sends the Grassmannian basis of the block to that of the
cyclotomic nilHecke algebra. -/
@[simp]
theorem toNilHecke_contentGrassmannianBasis (h : n ≤ Λ c)
    (x : ArtinExponent n × ArtinExponent n × Set.Iic (YoungDiagram.rect n (Λ c - n))) :
    toNilHecke P n Λ c (contentGrassmannianBasis P n Λ c h x).val =
      CyclotomicNilHeckeAlgebra.grassmannianBasis k n (Λ c) h x := by
  rw [← contentNilHeckeEquiv_apply, ← contentNilHeckeEquiv_symm_grassmannianBasis,
    AlgEquiv.apply_symm_apply]

/-- The coordinates of a single-colour block element are the Schur coordinates of its
Grassmannian matrix entries. -/
@[simp]
theorem contentGrassmannianBasis_repr (h : n ≤ Λ c)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
      (Finsupp.single c n)).Corner) :
    (contentGrassmannianBasis P n Λ c h).repr x =
      ((grassmannianSchurBasis n (Λ c - n) k).matrix (ArtinExponent n) (ArtinExponent n)).repr
        (contentGrassmannianMatrixEquiv P n Λ c h x) := by
  simp [contentGrassmannianBasis]

/-- Single-colour cyclotomic blocks are free over every commutative coefficient ring,
including the vanishing blocks above the level. -/
instance contentSingleModuleFree : Module.Free k
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
      (Finsupp.single c n)).Corner :=
  Module.Free.of_equiv (contentNilHeckeEquiv P n Λ c).symm.toLinearEquiv

/-- Single-colour cyclotomic blocks are finite over every commutative coefficient ring. -/
instance contentSingleModuleFinite : Module.Finite k
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
      (Finsupp.single c n)).Corner :=
  Module.Finite.equiv (contentNilHeckeEquiv P n Λ c).symm.toLinearEquiv

/-- The single-colour cyclotomic block has rank `(n!)² * choose (Λ(c)) n`, independently
of all KLR parameters and of the nonzero commutative coefficient ring. -/
theorem finrank_content_single [Nontrivial k] :
    Module.finrank k
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
        (Finsupp.single c n)).Corner = n.factorial ^ 2 * (Λ c).choose n := by
  rw [(contentNilHeckeEquiv P n Λ c).toLinearEquiv.finrank_eq,
    CyclotomicNilHeckeAlgebra.finrank]

/-- Over a nonzero coefficient ring the single-colour cyclotomic block vanishes exactly
above its level. In particular, the block on zero strands never vanishes. -/
theorem subsingleton_content_single_iff [Nontrivial k] :
    Subsingleton
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := n) (Λ := Λ)
        (Finsupp.single c n)).Corner ↔ Λ c < n :=
  (contentNilHeckeEquiv P n Λ c).toEquiv.subsingleton_congr.trans
    (CyclotomicNilHeckeAlgebra.subsingleton_iff k n (Λ c))

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
