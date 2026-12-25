/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Content.DisjointColours
import TauCeti.RepresentationTheory.KLR.DisconnectedColours
import TauCeti.RepresentationTheory.KLR.Content.Induction.Exact
import TauCeti.RepresentationTheory.KLR.Grading
import TauCeti.RingTheory.Idempotents.Corner.MatrixUnits

/-!
# Quiver Hecke algebras of disconnected contents are matrix algebras

Let `β` and `ν` be contents of heights `n` and `m` such that no colour of `β` is joined to a colour
of `ν` in the Dynkin diagram: `A.cartan c d = 0` for `c` in the support of `β` and `d` in the
support of `ν`. This file proves that

`R(β + ν) ≃ Mat(R(β) ⊗ R(ν))`,

square matrices indexed by the `(n, m)`-shuffles, so of size `(n + m).choose n`. The colour set
`I` is finite, the coefficient ring is any commutative ring, and the parameters are arbitrary.
For two single strands this gives the isomorphism of
`R(α_c + α_d)` with `2 × 2` matrices over a polynomial ring in two variables, which
`TauCeti.KLR.QuiverHeckeAlgebra.cornerMatrixEquiv` gives in explicit generators.

The proof has three steps.

* Disconnected colours are distinct, so concatenation identifies `R(β) ⊗ R(ν)` with the corner
  `e(β, ν) R(β + ν) e(β, ν)`
  (`TauCeti.KLR.QuiverHeckeAlgebra.contentConcatAlgEquiv`).
* The square of a crossing of two disconnected colours is a unit of the coefficient ring. Hence a
  reduced crossing word all of whose inversions are pairs of disconnected colours is invertible
  between the idempotents of its two colour sequences, the inverse being a multiple of the reversed
  word. An `(n, m)`-shuffle only inverts letters of different blocks, so this applies to the
  shuffle crossings `ψ_u e(β, ν)`.
* A sequence of content `β + ν` is `(ij) ∘ u⁻¹` for exactly one shuffle `u` and sequences `i` of
  content `β` and `j` of content `ν`. Therefore `e(β + ν)` is the sum over the shuffles `u` of
  orthogonal idempotents, each equivalent to `e(β, ν)` through `ψ_u e(β, ν)`.

An algebra whose unit decomposes in this way through an idempotent is a matrix algebra over the
corner of that idempotent (`IsIdempotentElem.algEquivMatrixCorner`).

## Main definitions

* `TauCeti.KLR.QuiverHeckeAlgebra.contentMatrixAlgEquiv`: the isomorphism of `R(β + ν)` with
  matrices over `R(β) ⊗ R(ν)`, for a choice of reduced words of the shuffles.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.contentMatrixAlgEquiv_apply_eq_iff`: the matrix of `x` is
  characterised by the coordinates of left multiplication by `x` on the shuffle crossings.
* `TauCeti.KLR.QuiverHeckeAlgebra.contentMatrixAlgEquiv_contentConcat` and
  `TauCeti.KLR.QuiverHeckeAlgebra.contentMatrixAlgEquiv_compress_e`: the matrices of concatenated
  elements and of sequence idempotents.
* `TauCeti.KLR.QuiverHeckeAlgebra.nonempty_algEquiv_matrix_choose`: the isomorphism with matrices
  of size `(n + m).choose n`.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.4.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1 and Proposition 2.16.
-/

public section

noncomputable section

open scoped TensorProduct

open MulOpposite

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup

variable {I k : Type*} [DecidableEq I] {n m : ℕ} {β ν : I →₀ ℕ}

/-- The inversions of a shuffle of a concatenation exchange only disconnected colours. -/
private theorem cartan_eq_zero_of_shuffle_inversion
    {A : SymmetrizableDatum I} (h : ∀ c ∈ β.support, ∀ d ∈ ν.support, A.cartan c d = 0)
    {u : Equiv.Perm (Fin (n + m))}
    (hu : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u)
    {i : Fin n → I} {j : Fin m → I} (hi : content i = β) (hj : content j = ν)
    {a b : Fin (n + m)} (hab : a < b) (hinv : u b < u a) :
    A.cartan (Fin.append i j a) (Fin.append i j b) = 0 := by
  obtain ⟨a, b, rfl, rfl⟩ :=
    exists_castAdd_natAdd_of_isMinimalCosetRep_blockParabolicSet hu hab hinv
  rw [Fin.append_left, Fin.append_right]
  exact h _ (by simp [← hi, support_content]) _ (by simp [← hj, support_content])

/-! ### Rows of shuffle crossings -/

section Rows

variable [Fintype I] [CommRing k] {A : SymmetrizableDatum I} (P : Parameters A k)

/-- **Shuffle crossings of disconnected contents have an inverse.** For a reduced word `ω` of an
`(n, m)`-shuffle `u`, the crossing `ψ_ω e(β, ν)` has a left inverse `r ∈ e(β, ν) Rₙ₊ₘ`, and
`ψ_ω e(β, ν) r` is the sum of the idempotents `e((ij) ∘ u⁻¹)`. -/
private theorem exists_row (h : ∀ c ∈ β.support, ∀ d ∈ ν.support, A.cartan c d = 0)
    {ω : List (Fin (n + m - 1))} (hω : (permCoxeterSystem (n + m)).IsReduced ω)
    {u : Equiv.Perm (Fin (n + m))} (hωu : (permCoxeterSystem (n + m)).wordProd ω = u)
    (hu : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u) :
    ∃ r : QuiverHeckeAlgebra P (n + m), concatIdempotent P n m β ν * r = r ∧
      r * ((ω.map psi).prod * concatIdempotent P n m β ν) = concatIdempotent P n m β ν ∧
      (ω.map psi).prod * concatIdempotent P n m β ν * r =
        ∑ i : Fin n → I with content i = β, ∑ j : Fin m → I with content j = ν,
          e (Fin.append i j ∘ u.symm) := by
  have hunit (i : Fin n → I) (j : Fin m → I) : ∃ c : kˣ, content i = β → content j = ν →
      (ω.map psi).reverse.prod * (ω.map psi).prod * e (P := P) (Fin.append i j) =
          (c : k) • e (Fin.append i j) ∧
        (ω.map psi).prod * (ω.map psi).reverse.prod * e (P := P) (Fin.append i j ∘ u.symm) =
          (c : k) • e (Fin.append i j ∘ u.symm) := by
    by_cases hij : content i = β ∧ content j = ν
    · obtain ⟨c, hc⟩ := exists_unit_psi_prod_mul_psi_prod_reverse P hω (l := Fin.append i j)
        fun _ _ hab hinv ↦ cartan_eq_zero_of_shuffle_inversion h hu hij.1 hij.2 hab (hωu ▸ hinv)
      exact ⟨c, fun _ _ ↦ hωu ▸ hc⟩
    · exact ⟨1, fun hi hj ↦ absurd ⟨hi, hj⟩ hij⟩
  choose c hc using hunit
  let ψ := (ω.map (psi (P := P))).prod
  let ψrev := (ω.map (psi (P := P))).reverse.prod
  let f := concatIdempotent P n m β ν
  -- The crossing words carry the sequence `l` to `l ∘ u⁻¹` and back.
  have hrev (l : Fin (n + m) → I) : e l * ψrev = ψrev * e (l ∘ u.symm) := by
    dsimp only [ψrev]
    rw [psi_prod_reverse_mul_e, hωu, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  have hfwd (l : Fin (n + m) → I) : e (l ∘ u.symm) * ψ = ψ * e l := by
    dsimp only [ψ]
    rw [e_mul_psi_prod_wordProd, hωu, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  refine ⟨∑ i : Fin n → I with content i = β, ∑ j : Fin m → I with content j = ν,
    ((c i j)⁻¹ : kˣ).val • (e (Fin.append i j) * ψrev), ?_, ?_, ?_⟩
  · simp only [Finset.mul_sum, mul_smul_comm, ← mul_assoc]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [concatIdempotent_mul_e_append, ite_eq_left
      ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩]
  · conv_rhs => rw [concatIdempotent_eq_sum]
    simp only [Finset.sum_mul, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    replace hi := (Finset.mem_filter.mp hi).2
    replace hj := (Finset.mem_filter.mp hj).2
    calc
      _ = ((c i j)⁻¹ : kˣ).val • (ψrev * (e (Fin.append i j ∘ u.symm) * ψ) * f) := by
        simp only [hrev, mul_assoc, ψ, f]
      _ = ((c i j)⁻¹ : kˣ).val • (ψrev * ψ * e (Fin.append i j)) := by
        rw [hfwd]
        simp only [mul_assoc, f, e_append_mul_concatIdempotent, ite_eq_left (And.intro hi hj)]
      _ = _ := by simp only [ψrev, ψ, (hc i j hi hj).1, smul_smul, Units.inv_mul, one_smul]
  · simp only [Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    replace hi := (Finset.mem_filter.mp hi).2
    replace hj := (Finset.mem_filter.mp hj).2
    calc
      _ = ((c i j)⁻¹ : kˣ).val • (ψ * (f * e (Fin.append i j)) * ψrev) := by
        simp only [mul_assoc, ψ, f]
      _ = ((c i j)⁻¹ : kˣ).val • (ψ * ψrev * e (Fin.append i j ∘ u.symm)) := by
        simp only [f, concatIdempotent_mul_e_append, ite_eq_left (And.intro hi hj), hrev, mul_assoc]
      _ = _ := by simp only [ψrev, ψ, (hc i j hi hj).2, smul_smul, Units.inv_mul, one_smul]

open scoped Classical in
/-- The shuffle crossings `ψ_(ω u) e(β, ν)` of disconnected contents are the columns of a
decomposition of `e(β + ν)` through `e(β, ν)`: there are rows `r_u` with
`r_u ψ_(ω v) e(β, ν) = δ_{uv} e(β, ν)` and `∑_u ψ_(ω u) e(β, ν) r_u = e(β + ν)`. -/
private theorem exists_rows (h : ∀ c ∈ β.support, ∀ d ∈ ν.support, A.cartan c d = 0)
    (hβ : β.degree = n) (hν : ν.degree = m)
    (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
    (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).IsReduced (ω u))
    (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
      (permCoxeterSystem (n + m)).wordProd (ω u) = u) :
    ∃ r : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
        QuiverHeckeAlgebra P (n + m),
      (∀ u v : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        r u * (((ω v).map psi).prod * concatIdempotent P n m β ν) =
        if u = v then concatIdempotent P n m β ν else 0) ∧
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        ((ω u).map psi).prod * concatIdempotent P n m β ν * r u =
        contentIdempotent (β + ν) := by
  have hdisj := A.disjoint_of_cartan_eq_zero h
  choose r hr hleft hright using
    fun u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} ↦
      exists_row P h (hω u u.property) (hprod u u.property) u.property
  refine ⟨r, fun u v ↦ ?_, ?_⟩
  · split_ifs with huv
    · rw [← huv, hleft]
    -- The row at `u` and the column at `v` pass through distinct shuffled sequences.
    have hrow : r u = r u * (((ω u).map psi).prod * concatIdempotent P n m β ν * r u) := by
      rw [← mul_assoc, hleft, hr]
    rw [hrow, hright, mul_assoc, Finset.sum_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i hi ↦ ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [e_append_comp_symm_mul_psi_prod_mul_concatIdempotent (P := P) hdisj (hprod v v.property)
      u.property v.property (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2,
      ite_eq_right (Subtype.coe_ne_coe.mpr huv)]
  · simp only [hright]
    exact sum_e_append_comp_symm_eq_contentIdempotent (P := P) hdisj hβ hν

end Rows

/-! ### The matrix algebra -/

section Matrix

variable [Fintype I] [CommRing k] {A : SymmetrizableDatum I} (P : Parameters A k)
  (h : ∀ c ∈ β.support, ∀ d ∈ ν.support, A.cartan c d = 0)
  (hβ : β.degree = n) (hν : ν.degree = m)
  (ω : Equiv.Perm (Fin (n + m)) → List (Fin (n + m - 1)))
  (hω : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
    (permCoxeterSystem (n + m)).IsReduced (ω u))
  (hprod : ∀ u, (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u →
    (permCoxeterSystem (n + m)).wordProd (ω u) = u)

open scoped Classical in
include h hβ hν hω hprod in
/-- The decomposition of `exists_rows`, inside `R(β + ν)`. -/
private theorem exists_corner_rows :
    ∃ r : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u} →
        (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner,
      (∀ u v : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        r u * (inductionBimoduleShuffleBasis P β ν ω hω hprod v).val =
          if u = v then contentConcatIdempotent P n m β ν else 0) ∧
      ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        (inductionBimoduleShuffleBasis P β ν ω hω hprod u).val * r u = 1 := by
  obtain ⟨r, hr, hsum⟩ := exists_rows P h hβ hν ω hω hprod
  let φ := (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).compressAlgHom k
    (isMulCentral_contentIdempotent (β + ν))
  have hf : φ (concatIdempotent P n m β ν) = contentConcatIdempotent P n m β ν :=
    Subtype.ext (by simp [φ])
  have hcol
      (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
      (inductionBimoduleShuffleBasis P β ν ω hω hprod u).val =
        φ (((ω u).map psi).prod * concatIdempotent P n m β ν) := by
    apply Subtype.ext
    rw [val_val_inductionBimoduleShuffleBasis, IsIdempotentElem.val_compressAlgHom, ← mul_assoc,
      (isMulCentral_contentIdempotent (β + ν)).comm (((ω u).map psi).prod), mul_assoc,
      contentIdempotent_add_mul_concatIdempotent]
  refine ⟨fun u ↦ φ (r u), fun u v ↦ ?_, ?_⟩
  · rw [hcol, ← map_mul, hr, apply_ite φ, map_zero, hf]
  · simp only [hcol, ← map_mul]
    rw [← map_sum, hsum, IsIdempotentElem.compressAlgHom_self]

open scoped Classical in
/-- **Quiver Hecke algebras of disconnected contents are matrix algebras.** Let `β` and `ν` be
contents of heights `n` and `m` such that `A.cartan c d = 0` for every colour `c` of `β` and every
colour `d` of `ν`. Then `R(β + ν)` is the algebra of square matrices over `R(β) ⊗ R(ν)` indexed by
the `(n, m)`-shuffles, of which there are `(n + m).choose n`
(`TauCeti.card_isMinimalCosetRep_blockParabolicSet`).

The isomorphism is left multiplication in coordinates: for a choice of reduced words `ω u` of the
shuffles, column `v` of the matrix of `x` consists of the coordinates of `x ψ_(ω v) e(β, ν)` on the
shuffle crossings `ψ_(ω u) e(β, ν)`
(`TauCeti.KLR.QuiverHeckeAlgebra.contentMatrixAlgEquiv_apply_eq_iff`). -/
def contentMatrixAlgEquiv :
    (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner ≃ₐ[k]
      Matrix {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}
        {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}
        ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
          (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :=
  haveI H := exists_corner_rows P h hβ hν ω hω hprod
  ((isIdempotentElem_contentConcatIdempotent P n m β ν).algEquivMatrixCorner k
    H.choose_spec.1 H.choose_spec.2).trans
  (contentConcatAlgEquiv P n m (A.disjoint_of_cartan_eq_zero h)).symm.mapMatrix

open scoped Classical in
private theorem contentConcat_contentMatrixAlgEquiv_apply
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner)
    (u v : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    contentConcat P n m β ν (contentMatrixAlgEquiv P h hβ hν ω hω hprod x u v) =
      (isIdempotentElem_contentConcatIdempotent P n m β ν).algEquivMatrixCorner k
        (exists_corner_rows P h hβ hν ω hω hprod).choose_spec.1
        (exists_corner_rows P h hβ hν ω hω hprod).choose_spec.2 x u v := by
  rw [contentMatrixAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.mapMatrix_apply, Matrix.map_apply,
    contentConcat_contentConcatAlgEquiv_symm]

open scoped Classical in
/-- The entries of the matrix of `x ∈ R(β + ν)` are the coordinates of left multiplication by `x`
on the shuffle crossings: `x ψ_(ω v) e(β, ν) = ∑_u ψ_(ω u) ι(x_{uv})`, where `ι` is
concatenation. -/
theorem sum_psi_mul_contentConcat_contentMatrixAlgEquiv
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner)
    (v : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}) :
    ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
      ((ω u).map psi).prod *
        (contentConcat P n m β ν (contentMatrixAlgEquiv P h hβ hν ω hω hprod x u v)).val.val =
      x.val * ((ω v).map psi).prod * concatIdempotent P n m β ν := by
  have H := (exists_corner_rows P h hβ hν ω hω hprod).choose_spec
  have hx := congrArg Subtype.val (IsIdempotentElem.sum_mul_algEquivMatrixCorner_apply (A := k)
    (isIdempotentElem_contentConcatIdempotent P n m β ν) H.1 H.2 x v)
  rw [IsIdempotentElem.Corner.val_sum, IsIdempotentElem.Corner.val_mul,
    val_val_inductionBimoduleShuffleBasis, ← mul_assoc] at hx
  rw [← hx]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [contentConcat_contentMatrixAlgEquiv_apply, IsIdempotentElem.Corner.val_mul,
    val_val_inductionBimoduleShuffleBasis, mul_assoc, ← val_contentConcatIdempotent,
    ← IsIdempotentElem.Corner.val_mul, IsIdempotentElem.mul_corner_val]

open scoped Classical in
/-- **Coordinates characterise the matrix.** A matrix `M` over `R(β) ⊗ R(ν)` is the matrix of
`x ∈ R(β + ν)` exactly when its columns are the coordinates of the elements `x ψ_(ω v) e(β, ν)` on
the shuffle crossings. In particular `contentMatrixAlgEquiv` depends only on the shuffle
crossings `ψ_(ω u) e(β, ν)`. -/
theorem contentMatrixAlgEquiv_apply_eq_iff
    (x : (isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner)
    (M : Matrix {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}
      {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u}
      ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
        (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)) :
    contentMatrixAlgEquiv P h hβ hν ω hω hprod x = M ↔
      ∀ v : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        x.val * ((ω v).map psi).prod * concatIdempotent P n m β ν =
          ∑ u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
            ((ω u).map psi).prod * (contentConcat P n m β ν (M u v)).val.val := by
  simp only [← sum_psi_mul_contentConcat_contentMatrixAlgEquiv P h hβ hν ω hω hprod x]
  refine ⟨fun hM v ↦ by rw [hM], fun hM ↦ Matrix.ext fun u v ↦ ?_⟩
  let b := inductionBimoduleShuffleBasis P β ν ω hω hprod
  have hsmul (w) (t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
      (op t • b w).val.val = ((ω w.val).map psi).prod * (contentConcat P n m β ν t).val.val := by
    dsimp only [b]
    rw [IsIdempotentElem.InductionBimodule.val_op_smul, IsIdempotentElem.Corner.val_mul,
      val_val_inductionBimoduleShuffleBasis, mul_assoc, ← val_contentConcatIdempotent,
      ← IsIdempotentElem.Corner.val_mul, IsIdempotentElem.mul_corner_val]
  have heq : ∑ w, op (contentMatrixAlgEquiv P h hβ hν ω hω hprod x w v) • b w =
      ∑ w, op (M w v) • b w := by
    apply IsIdempotentElem.InductionBimodule.ext
    apply Subtype.ext
    simp only [← IsIdempotentElem.InductionBimodule.coe_toIdeal, map_sum, Submodule.coe_sum,
      IsIdempotentElem.Corner.val_sum]
    simpa only [IsIdempotentElem.InductionBimodule.coe_toIdeal, hsmul] using hM v
  exact op_injective ((Fintype.linearIndependent_iffₛ.mp b.linearIndependent) _ _ heq u)

open scoped Classical in
/-- The shuffle expansion of column `v` of a single-entry matrix. -/
private theorem sum_psi_mul_contentConcat_single
    (u j v : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    ∑ w : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u},
        ((ω w).map psi).prod * (contentConcat P n m β ν (Matrix.single u j t w v)).val.val =
      if j = v then ((ω u).map psi).prod * (contentConcat P n m β ν t).val.val else 0 := by
  rw [Finset.sum_eq_single u (fun w _ hw ↦ ?_) (by simp)]
  · split_ifs with huv
    · rw [← huv, Matrix.single_apply_same]
    · rw [Matrix.single_apply_of_col_ne _ _ huv, map_zero]
      simp
  · rw [Matrix.single_apply_of_row_ne hw.symm, map_zero]
    simp

open scoped Classical in
/-- The isomorphism with matrices sends the idempotent `e((ij) ∘ u⁻¹)`, for a shuffle `u` and
sequences `i` of content `β` and `j` of content `ν`, to the diagonal matrix unit at `u` with entry
`e(i) ⊗ e(j)`. -/
@[simp]
theorem contentMatrixAlgEquiv_compress_e
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    {i : Fin n → I} {j : Fin m → I} (hi : content i = β) (hj : content j = ν) :
    contentMatrixAlgEquiv P h hβ hν ω hω hprod
        ((isIdempotentElem_contentIdempotent (β + ν)).compress
          (e (Fin.append i j ∘ u.val.symm))) =
      Matrix.single u u ((isIdempotentElem_contentIdempotent β).compress (e i) ⊗ₜ[k]
        (isIdempotentElem_contentIdempotent ν).compress (e j)) := by
  have hdisj := A.disjoint_of_cartan_eq_zero h
  refine (contentMatrixAlgEquiv_apply_eq_iff P h hβ hν ω hω hprod _ _).mpr fun v ↦ ?_
  have hval {q : Fin (n + m) → I} (hq : content q = β + ν) :
      ((isIdempotentElem_contentIdempotent (P := P) (β + ν)).compress (e q)).val = e q := by
    simp [hq]
  have hij : content (Fin.append i j) = β + ν := by rw [content_append, hi, hj]
  rw [sum_psi_mul_contentConcat_single, hval (by rw [content_comp_perm, hij]), mul_assoc,
    e_append_comp_symm_mul_psi_prod_mul_concatIdempotent (P := P) hdisj (hprod v v.property)
      u.property v.property hi hj, val_contentConcat_compress_e_tmul_compress_e hi hj, hval hij]
  split_ifs with h₁ h₂ h₂
  · rw [Subtype.ext h₁]
  · exact absurd (Subtype.ext h₁) h₂
  · exact absurd (congrArg Subtype.val h₂) h₁
  · rfl

open scoped Classical in
/-- A shuffle crossing followed by a concatenated tensor maps to the corresponding entry in
the identity column. -/
@[simp]
theorem contentMatrixAlgEquiv_compress_psi_prod_mul_contentConcat
    (u : {u // (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u})
    (t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    contentMatrixAlgEquiv P h hβ hν ω hω hprod
        ((isIdempotentElem_contentIdempotent (β + ν)).compress
          (((ω u).map psi).prod * (contentConcat P n m β ν t).val.val)) =
      Matrix.single u ⟨1, (permCoxeterSystem (n + m)).isMinimalCosetRep_one _⟩ t := by
  have hdisj := A.disjoint_of_cartan_eq_zero h
  let z := contentConcat P n m β ν t
  have hz : z.val.val * concatIdempotent P n m β ν = z.val.val := by
    rw [← val_contentConcatIdempotent, ← IsIdempotentElem.Corner.val_mul,
      IsIdempotentElem.corner_val_mul]
  have hcompress := (isIdempotentElem_contentIdempotent (β + ν)).val_compress_of_commute
    ((isMulCentral_contentIdempotent (β + ν)).comm (((ω u).map psi).prod * z.val.val))
  rw [← mul_assoc, (isMulCentral_contentIdempotent (β + ν)).comm (((ω u).map psi).prod),
    mul_assoc, (isIdempotentElem_contentIdempotent (β + ν)).mul_corner_val z.val] at hcompress
  refine (contentMatrixAlgEquiv_apply_eq_iff P h hβ hν ω hω hprod _ _).mpr fun v ↦ ?_
  rw [sum_psi_mul_contentConcat_single, hcompress]
  split_ifs with hv
  · rw [← hv]
    have hω₁ : ω 1 = [] := by
      let W := permCoxeterSystem (n + m)
      have hone := W.isMinimalCosetRep_one (blockParabolicSet n m)
      rw [← List.length_eq_zero_iff, ← (hω 1 hone).eq, hprod 1 hone, CoxeterSystem.length_one]
    rw [hω₁, List.map_nil, List.prod_nil, mul_one, mul_assoc, hz]
  · calc
      _ = ((ω u).map psi).prod * z.val.val *
          (concatIdempotent P n m β ν * ((ω v).map psi).prod *
            concatIdempotent P n m β ν) := by
        rw [show ((ω u).map psi).prod * z.val.val *
            (concatIdempotent P n m β ν * ((ω v).map psi).prod * concatIdempotent P n m β ν) =
          ((ω u).map psi).prod * (z.val.val * concatIdempotent P n m β ν) *
            ((ω v).map psi).prod * concatIdempotent P n m β ν by simp only [mul_assoc], hz]
      _ = 0 := by
        rw [concatIdempotent_mul_psi_prod_mul_concatIdempotent_eq_zero hdisj
          (by rw [hprod v v.property]; exact v.property)
          (by rw [hprod v v.property]; exact fun hv₁ ↦ hv (Subtype.ext hv₁.symm)), mul_zero]

open scoped Classical in
/-- The isomorphism with matrices sends the concatenation `ι(t)` of `t ∈ R(β) ⊗ R(ν)` to the
matrix with entry `t` at the identity shuffle and zero elsewhere. -/
@[simp]
theorem contentMatrixAlgEquiv_contentConcat
    (t : (isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
      (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner) :
    contentMatrixAlgEquiv P h hβ hν ω hω hprod (contentConcat P n m β ν t).val =
      Matrix.single ⟨1, (permCoxeterSystem (n + m)).isMinimalCosetRep_one _⟩
        ⟨1, (permCoxeterSystem (n + m)).isMinimalCosetRep_one _⟩ t := by
  have hone := (permCoxeterSystem (n + m)).isMinimalCosetRep_one (blockParabolicSet n m)
  have hω₁ : ω 1 = [] := by
    rw [← List.length_eq_zero_iff, ← (hω 1 hone).eq, hprod 1 hone, CoxeterSystem.length_one]
  simpa only [hω₁, List.map_nil, List.prod_nil, one_mul, IsIdempotentElem.compress_val] using
    contentMatrixAlgEquiv_compress_psi_prod_mul_contentConcat P h hβ hν ω hω hprod ⟨1, hone⟩ t

include h hβ hν in
/-- **Matrices of size a binomial coefficient.** For contents `β` and `ν` of heights `n` and `m`
with pairwise disconnected colours, `R(β + ν)` is isomorphic to the algebra of square matrices of
size `(n + m).choose n` over `R(β) ⊗ R(ν)`. -/
theorem nonempty_algEquiv_matrix_choose :
    Nonempty ((isIdempotentElem_contentIdempotent (P := P) (n := n + m) (β + ν)).Corner ≃ₐ[k]
      Matrix (Fin ((n + m).choose n)) (Fin ((n + m).choose n))
        ((isIdempotentElem_contentIdempotent (P := P) (n := n) β).Corner ⊗[k]
          (isIdempotentElem_contentIdempotent (P := P) (n := m) ν).Corner)) := by
  classical
  exact ⟨(contentMatrixAlgEquiv P h hβ hν (permCoxeterSystem (n + m)).reducedWord
    (fun u _ ↦ (permCoxeterSystem (n + m)).isReduced_reducedWord u)
    (fun u _ ↦ (permCoxeterSystem (n + m)).wordProd_reducedWord u)).trans
      (Matrix.reindexAlgEquiv k _
        (Finite.equivFinOfCardEq (card_isMinimalCosetRep_blockParabolicSet n m)))⟩

end Matrix

end TauCeti.KLR.QuiverHeckeAlgebra
