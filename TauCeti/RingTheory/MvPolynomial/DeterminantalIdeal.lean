/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.GroupTheory.Complement
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic
import TauCeti.Data.Fintype.Sort
import TauCeti.LinearAlgebra.Matrix.Determinant.PluckerRelation
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Alternating properties, sorted generators and Plücker relations for generic minors

The generic minors `Matrix.mvPolynomialMinor` of `Matrix.mvPolynomialX` are homogeneous of degree
`Fintype.card t`, alternate under row/column permutations, do not change when their rows and
columns are reindexed together (for minors on the first `k` columns, also across a propositional
equality `k = k'`), vanish on repeated indices, and satisfy the shuffle and exchange Plücker
relations. Consequently, `MvPolynomial.determinantalIdeal` is homogeneous, spanned by minors on
`OrderEmbedding`s for linearly ordered index types, and every sorted minor is monic under
`renameEquiv R toLex` for `MonomialOrder.lex` with diagonal leading term.

A generic minor is the generic determinant of its size with the variables renamed along its rows
and columns (`Matrix.mvPolynomialMinor_eq_rename`). So on injective rows and columns it is nonzero
over any nontrivial commutative ring (`Matrix.mvPolynomialMinor_ne_zero`) and a non-zero-divisor
over every commutative ring (`Matrix.mvPolynomialMinor_mem_nonZeroDivisors`), it is a polynomial in
the variables of its rows and columns (`Matrix.mvPolynomialMinor_mem_supported`), and transposing
the variables transposes it (`Matrix.rename_swap_mvPolynomialMinor`).

Since the generic determinant is monic for a monomial order, with a nonconstant leading monomial for
a nonempty index type, the quotient by `det X - r` for a constant `r` is a free module over the base
ring (`Matrix.free_quotient_span_det_mvPolynomialX_sub_C`). In particular, so are the coordinate
rings of the matrices of determinant zero (`Matrix.free_quotient_span_det_mvPolynomialX`) and of
determinant one (`Matrix.free_quotient_span_det_mvPolynomialX_sub_one`).
-/

public section

open Equiv MvPolynomial

namespace Matrix

section Alternating

variable (R : Type*) [CommRing R] {m n t : Type*} [Fintype t] [DecidableEq t]

/-- Every `t × t` minor of `Matrix.mvPolynomialX` is homogeneous of degree `Fintype.card t`. -/
theorem isHomogeneous_mvPolynomialMinor (r : t → m) (c : t → n) :
    (mvPolynomialMinor R r c).IsHomogeneous (Fintype.card t) := by
  rw [mvPolynomialMinor_eq_det_submatrix, det_apply, ← mem_homogeneousSubmodule]
  refine sum_mem fun σ _ ↦ by
    rw [Units.smul_def]
    refine zsmul_mem ((mem_homogeneousSubmodule _ _).2 ?_) _
    simpa using IsHomogeneous.prod Finset.univ (fun i ↦ X (r (σ i), c i)) (fun _ ↦ 1)
      fun i _ ↦ isHomogeneous_X R (r (σ i), c i)

/-- Permuting the rows of a generic minor multiplies it by the sign of the permutation. -/
theorem mvPolynomialMinor_comp_perm_left (r : t → m) (c : t → n) (σ : Perm t) :
    mvPolynomialMinor R (r ∘ σ) c = Perm.sign σ • mvPolynomialMinor R r c := by
  rw [mvPolynomialMinor_eq_det_submatrix, mvPolynomialMinor_eq_det_submatrix]
  exact (det_permute σ ((mvPolynomialX m n R).submatrix r c)).trans (by simp [Units.smul_def])

/-- Permuting the columns of a generic minor multiplies it by the sign of the permutation. -/
theorem mvPolynomialMinor_comp_perm_right (r : t → m) (c : t → n) (σ : Perm t) :
    mvPolynomialMinor R r (c ∘ σ) = Perm.sign σ • mvPolynomialMinor R r c := by
  rw [mvPolynomialMinor_eq_det_submatrix, mvPolynomialMinor_eq_det_submatrix]
  exact (det_permute' σ ((mvPolynomialX m n R).submatrix r c)).trans (by simp [Units.smul_def])

/-- A generic minor does not change when its rows and columns are both reindexed by the same
equivalence. -/
theorem mvPolynomialMinor_comp_equiv {t' : Type*} [Fintype t'] [DecidableEq t'] (e : t' ≃ t)
    (r : t → m) (c : t → n) :
    mvPolynomialMinor R (r ∘ e) (c ∘ e) = mvPolynomialMinor R r c := by
  rw [mvPolynomialMinor_eq_det_submatrix, mvPolynomialMinor_eq_det_submatrix,
    ← det_submatrix_equiv_self e, Matrix.submatrix_submatrix]

variable {R}

/-- Generic minors on the first columns agree when their lists of rows agree: the minor on the
rows `r` and the first `k` columns is the minor on the rows `r'` and the first `k'` columns when
`k = k'` (a propositional equality, such as one between two column lengths of a Young diagram)
and `r` lists the same rows as `r'`. -/
theorem mvPolynomialMinor_castLE_congr {p k k' : ℕ} (hk : k = k') {r : Fin k → m}
    {r' : Fin k' → m} (hr : ∀ a : Fin k, r a = r' (Fin.cast hk a)) (h₁ : k ≤ p) (h₂ : k' ≤ p) :
    mvPolynomialMinor R r (Fin.castLE h₁) = mvPolynomialMinor R r' (Fin.castLE h₂) := by
  subst hk
  congr 1
  exact funext fun a ↦ by simpa using hr a

/-- A generic minor with a repeated row index vanishes. -/
theorem mvPolynomialMinor_eq_zero_of_not_injective_left {r : t → m} (hr : ¬ Function.Injective r)
    (c : t → n) : mvPolynomialMinor R r c = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hr
  exact (mvPolynomialMinor_eq_det_submatrix (R := R) r c).trans <|
    det_zero_of_row_eq hne (funext fun _ ↦ by simp [hij])

/-- A generic minor with a repeated column index vanishes. -/
theorem mvPolynomialMinor_eq_zero_of_not_injective_right (r : t → m) {c : t → n}
    (hc : ¬ Function.Injective c) : mvPolynomialMinor R r c = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hc
  exact (mvPolynomialMinor_eq_det_submatrix (R := R) r c).trans <|
    det_zero_of_column_eq hne fun _ ↦ by simp [hij]

/-- On linearly ordered index types, an injective minor equals a sorted minor up to a sign. -/
theorem exists_orderEmbedding_mvPolynomialMinor_eq_units_smul [LinearOrder t] [LinearOrder m]
    [LinearOrder n] {r : t → m} {c : t → n} (hr : Function.Injective r)
    (hc : Function.Injective c) :
    ∃ (r' : t ↪o m) (c' : t ↪o n) (ε : ℤˣ),
      mvPolynomialMinor R r c = ε • mvPolynomialMinor R r' c' := by
  obtain ⟨σ, hσ, -⟩ := Perm.existsUnique_strictMono_comp hr
  obtain ⟨τ, hτ, -⟩ := Perm.existsUnique_strictMono_comp hc
  let r' := OrderEmbedding.ofStrictMono (r ∘ σ) hσ
  let c' := OrderEmbedding.ofStrictMono (c ∘ τ) hτ
  have hr' : ⇑r' ∘ ⇑σ⁻¹ = r := funext fun _ ↦ by simp [r', OrderEmbedding.coe_ofStrictMono]
  have hc' : ⇑c' ∘ ⇑τ⁻¹ = c := funext fun _ ↦ by simp [c', OrderEmbedding.coe_ofStrictMono]
  refine ⟨r', c', Perm.sign σ⁻¹ * Perm.sign τ⁻¹, ?_⟩
  rw [← hr', ← hc', mvPolynomialMinor_comp_perm_left, mvPolynomialMinor_comp_perm_right, mul_smul]

end Alternating

section Rename

variable {R : Type*} [CommRing R] {m n t : Type*} [Fintype t] [DecidableEq t]

/-- A generic minor is the generic determinant of its size, with the variables renamed along its
rows and columns. -/
theorem mvPolynomialMinor_eq_rename (r : t → m) (c : t → n) :
    mvPolynomialMinor R r c = rename (Prod.map r c) (mvPolynomialX t t R).det := by
  rw [mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det]
  congr 1
  ext i j
  simp

/-- A generic minor on injective rows and columns is not zero. -/
theorem mvPolynomialMinor_ne_zero [Nontrivial R] {r : t → m} {c : t → n}
    (hr : Function.Injective r) (hc : Function.Injective c) : mvPolynomialMinor R r c ≠ 0 := by
  rw [mvPolynomialMinor_eq_rename]
  exact (map_ne_zero_iff _ (rename_injective _ (hr.prodMap hc))).2 (det_mvPolynomialX_ne_zero t R)

/-- A generic minor on injective rows and columns is a non-zero-divisor over every commutative ring.
-/
theorem mvPolynomialMinor_mem_nonZeroDivisors {r : t → m} {c : t → n}
    (hr : Function.Injective r) (hc : Function.Injective c) :
    mvPolynomialMinor R r c ∈ nonZeroDivisors (MvPolynomial (m × n) R) := by
  rw [mvPolynomialMinor_eq_rename]
  exact MvPolynomial.rename_mem_nonZeroDivisors (hr.prodMap hc)
    det_mvPolynomialX_mem_nonZeroDivisors

/-- A generic minor is a polynomial in the variables of its rows and columns. -/
theorem mvPolynomialMinor_mem_supported (r : t → m) (c : t → n) :
    mvPolynomialMinor R r c ∈ supported R (Set.range r ×ˢ Set.range c) := by
  classical
  rw [mvPolynomialMinor_eq_rename, mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans fun x hx ↦ ?_
  obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩

/-- Renaming the variables `X (i, j)` of the generic matrix as `X (j, i)` carries its minor on the
rows `r` and the columns `c` to the minor of the transposed generic matrix on the rows `c` and the
columns `r`. -/
theorem rename_swap_mvPolynomialMinor (r : t → m) (c : t → n) :
    rename Prod.swap (mvPolynomialMinor R r c) = mvPolynomialMinor R c r := by
  rw [mvPolynomialMinor_eq_det_submatrix, mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det,
    ← det_transpose]
  congr 1
  ext i j
  simp

end Rename

section RenameToLex

variable (R : Type*) [CommRing R] {m n t : Type*} [Fintype t]

/-- Renaming the matrix variables along `toLex` expresses a generic minor as the corresponding
determinant in `MvPolynomial (m ×ₗ n) R`. -/
theorem renameEquiv_toLex_mvPolynomialMinor [DecidableEq t] (r : t → m) (c : t → n) :
    renameEquiv R (toLex : m × n ≃ m ×ₗ n) (mvPolynomialMinor R r c) =
      ((of fun i j ↦ (X (toLex (i, j)) : MvPolynomial (m ×ₗ n) R)).submatrix r c).det := by
  rw [renameEquiv_apply, mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det]
  congr 1; ext i j; simp

variable [LinearOrder t] [LinearOrder m] [LinearOrder n] [WellFoundedGT (m ×ₗ n)]

/-- Under row-major `MonomialOrder.lex`, a sorted generic minor is monic. -/
@[simp]
theorem monic_rename_toLex_mvPolynomialMinor {r : t → m} {c : t → n} (hr : StrictMono r)
    (hc : StrictMono c) : MonomialOrder.lex.Monic (rename toLex (mvPolynomialMinor R r c)) :=
  (mvPolynomialMinor_eq_det_submatrix (R := R) r c) ▸
    monic_rename_toLex_det_submatrix_mvPolynomialX hr hc

/-- Under row-major `MonomialOrder.lex`, the leading exponent of a sorted generic minor is its main
diagonal. -/
@[simp]
theorem degree_rename_toLex_mvPolynomialMinor [Nontrivial R] {r : t → m} {c : t → n}
    (hr : StrictMono r) (hc : StrictMono c) :
    MonomialOrder.lex.degree (rename toLex (mvPolynomialMinor R r c)) =
      ∑ i, Finsupp.single (toLex (r i, c i)) 1 :=
  (mvPolynomialMinor_eq_det_submatrix (R := R) r c) ▸
    degree_rename_toLex_det_submatrix_mvPolynomialX hr hc

variable {R}

/-- Under row-major `MonomialOrder.lex`, the leading term of a sorted generic minor is the product
of its diagonal entries. -/
@[simp]
theorem leadingTerm_rename_toLex_mvPolynomialMinor {r : t → m} {c : t → n} (hr : StrictMono r)
    (hc : StrictMono c) :
    MonomialOrder.lex.leadingTerm (rename toLex (mvPolynomialMinor R r c)) =
      ∏ i, X (toLex (r i, c i)) :=
  (mvPolynomialMinor_eq_det_submatrix (R := R) r c) ▸
    leadingTerm_rename_toLex_det_submatrix_mvPolynomialX hr hc

end RenameToLex

/-- For a nonempty index type and every constant `r`, the quotient of the ring of polynomials in
the entries of a square matrix by `det X - r` is a free module over the coefficient ring. A basis is
given by the monomials which are not divisible by the product of the diagonal entries. -/
theorem free_quotient_span_det_mvPolynomialX_sub_C (R : Type*) [CommRing R] (n : Type*)
    [Fintype n] [hn : DecidableEq n] [Nonempty n] (r : R) :
    Module.Free R (MvPolynomial (n × n) R ⧸ Ideal.span {(mvPolynomialX n n R).det - C r}) := by
  cases subsingleton_or_nontrivial R
  · exact .of_subsingleton' R _
  obtain ⟨i⟩ := ‹Nonempty n›
  -- Order `n`. The determinant is then monic for the lexicographic order of the variables, with a
  -- nonconstant leading monomial, so subtracting a constant keeps it monic.
  let : LinearOrder n := .lift' _ (Fintype.equivFin n).injective
  obtain rfl : hn = this.toDecidableEq := Subsingleton.elim _ _
  have hf := monic_rename_toLex_det_submatrix_mvPolynomialX (R := R) (strictMono_id (α := n))
    (strictMono_id (α := n))
  have hlt : MonomialOrder.lex.toSyn (MonomialOrder.lex.degree (C r : MvPolynomial (n ×ₗ n) R)) <
      MonomialOrder.lex.toSyn
        (MonomialOrder.lex.degree (rename toLex ((mvPolynomialX n n R).submatrix id id).det)) := by
    rw [MonomialOrder.degree_C, map_zero, MonomialOrder.toSyn_lt_iff_ne_zero, Ne,
      MonomialOrder.toSyn_eq_zero_iff, degree_rename_toLex_det_submatrix_mvPolynomialX
        (strictMono_id (α := n)) (strictMono_id (α := n)), Finset.sum_eq_zero_iff]
    exact fun h ↦ Finsupp.single_ne_zero.mpr one_ne_zero (h i (Finset.mem_univ i))
  have hg : MonomialOrder.lex.Monic
      (rename toLex ((mvPolynomialX n n R).submatrix id id).det - C r) := by
    rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff_sub_of_lt hlt, hf.leadingCoeff_eq_one]
  have := hg.free_quotient_span_singleton
  refine .of_equiv (Ideal.quotientEquivAlg (Ideal.span {(mvPolynomialX n n R).det - C r})
    (Ideal.span {rename toLex ((mvPolynomialX n n R).submatrix id id).det - C r})
    (renameEquiv R (toLex : n × n ≃ n ×ₗ n)) ?_).symm.toLinearEquiv
  simp [Ideal.map_span]

/-- The quotient of the ring of polynomials in the entries of a square matrix by the determinant is
a free module over the coefficient ring. A basis is given by the monomials which are not divisible
by the product of the diagonal entries. -/
instance free_quotient_span_det_mvPolynomialX (R : Type*) [CommRing R] (n : Type*) [Fintype n]
    [DecidableEq n] :
    Module.Free R (MvPolynomial (n × n) R ⧸ Ideal.span {(mvPolynomialX n n R).det}) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · -- The determinant of the empty matrix is `1`, so the quotient is zero.
    rw [det_isEmpty, Ideal.span_singleton_one]
    have := Ideal.Quotient.subsingleton_iff.mpr (rfl : (⊤ : Ideal (MvPolynomial (n × n) R)) = ⊤)
    exact .of_subsingleton R _
  · have := free_quotient_span_det_mvPolynomialX_sub_C R n 0
    rwa [map_zero, sub_zero] at this

/-- The quotient of the ring of polynomials in the entries of a square matrix by `det X - 1`, the
coordinate ring of the matrices of determinant one, is a free module over the coefficient ring. If
`n` is nonempty, a basis is given by the monomials which are not divisible by the product of the
diagonal entries; if `n` is empty, the ideal is zero and the quotient is the coefficient ring. -/
instance free_quotient_span_det_mvPolynomialX_sub_one (R : Type*) [CommRing R] (n : Type*)
    [Fintype n] [DecidableEq n] :
    Module.Free R (MvPolynomial (n × n) R ⧸ Ideal.span {(mvPolynomialX n n R).det - 1}) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · -- The determinant of the empty matrix is `1`.
    rw [det_isEmpty, sub_self, Ideal.span_singleton_eq_bot.mpr rfl]
    exact .of_equiv (AlgEquiv.quotientBot R _).symm.toLinearEquiv
  · have := free_quotient_span_det_mvPolynomialX_sub_C R n 1
    rwa [map_one] at this

section PluckerRelations

variable (R : Type*) [CommRing R] {m n t t₁ t₂ : Type*} [Fintype t] [DecidableEq t] [Fintype t₁]
  [DecidableEq t₁] [Fintype t₂] [DecidableEq t₂]
  {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]

omit [DecidableEq t] in
/-- **The shuffle relation** among minors of the generic matrix `Matrix.mvPolynomialX` on the
columns `c ∘ j₁` and `c ∘ j₂`; see
`Matrix.sum_sign_smul_det_submatrix_comp_mul_det_submatrix_comp_eq_zero`. -/
theorem sum_sign_smul_mvPolynomialMinor_comp_mul_mvPolynomialMinor_comp_eq_zero (c : t → n)
    (j₁ : t₁ → t) (j₂ : t₂ → t) (e₁ : t₁ ≃ ι₁ ⊕ κ₁) (e₂ : t₂ ≃ ι₂ ⊕ κ₂) (α : ι₁ → m) (β : ι₂ → m)
    (γ : κ₁ ⊕ κ₂ → m) (hcard : Fintype.card t < Fintype.card κ₁ + Fintype.card κ₂)
    {T : Finset (Perm (κ₁ ⊕ κ₂))}
    (hT : Subgroup.IsComplement (T : Set (Perm (κ₁ ⊕ κ₂))) (Perm.sumCongrHom κ₁ κ₂).range) :
    ∑ σ ∈ T, Perm.sign σ •
      (mvPolynomialMinor R (Sum.elim α (γ ∘ σ ∘ Sum.inl) ∘ e₁) (c ∘ j₁) *
        mvPolynomialMinor R (Sum.elim β (γ ∘ σ ∘ Sum.inr) ∘ e₂) (c ∘ j₂)) = 0 := by
  simp only [mvPolynomialMinor_eq_det_submatrix]
  exact sum_sign_smul_det_submatrix_comp_mul_det_submatrix_comp_eq_zero _ c j₁ j₂ e₁ e₂ α β γ
    hcard hT

/-- **The shuffle relation** among minors of the generic matrix `Matrix.mvPolynomialX`; see
`Matrix.sum_sign_smul_det_submatrix_mul_det_submatrix_eq_zero`. -/
theorem sum_sign_smul_mvPolynomialMinor_mul_mvPolynomialMinor_eq_zero (c : t → n)
    (e₁ : t ≃ ι₁ ⊕ κ₁) (e₂ : t ≃ ι₂ ⊕ κ₂) (α : ι₁ → m) (β : ι₂ → m) (γ : κ₁ ⊕ κ₂ → m)
    (hcard : Fintype.card t < Fintype.card κ₁ + Fintype.card κ₂)
    {T : Finset (Perm (κ₁ ⊕ κ₂))}
    (hT : Subgroup.IsComplement (T : Set (Perm (κ₁ ⊕ κ₂))) (Perm.sumCongrHom κ₁ κ₂).range) :
    ∑ σ ∈ T, Perm.sign σ •
      (mvPolynomialMinor R (Sum.elim α (γ ∘ σ ∘ Sum.inl) ∘ e₁) c *
        mvPolynomialMinor R (Sum.elim β (γ ∘ σ ∘ Sum.inr) ∘ e₂) c) = 0 :=
  sum_sign_smul_mvPolynomialMinor_comp_mul_mvPolynomialMinor_comp_eq_zero R c id id e₁ e₂ α β γ
    hcard hT

/-- **The exchange relation** between a minor of the generic matrix `Matrix.mvPolynomialX` on the
columns `c ∘ j` and one on the columns `c`; see
`Matrix.det_submatrix_comp_mul_det_submatrix_eq_sum`. -/
theorem mvPolynomialMinor_comp_mul_mvPolynomialMinor_eq_sum (r : t₁ → m) (s : t → m) (c : t → n)
    (j : t₁ → t) (i : t₁) :
    mvPolynomialMinor R r (c ∘ j) * mvPolynomialMinor R s c =
      ∑ k, mvPolynomialMinor R (Function.update r i (s k)) (c ∘ j) *
        mvPolynomialMinor R (Function.update s k (r i)) c := by
  simp only [mvPolynomialMinor_eq_det_submatrix]
  exact det_submatrix_comp_mul_det_submatrix_eq_sum _ r s c j i

/-- **The exchange relation** among minors of the generic matrix `Matrix.mvPolynomialX`; see
`Matrix.det_submatrix_mul_det_submatrix_eq_sum`. -/
theorem mvPolynomialMinor_mul_mvPolynomialMinor_eq_sum (r s : t → m) (c : t → n) (i : t) :
    mvPolynomialMinor R r c * mvPolynomialMinor R s c =
      ∑ k, mvPolynomialMinor R (Function.update r i (s k)) c *
        mvPolynomialMinor R (Function.update s k (r i)) c :=
  mvPolynomialMinor_comp_mul_mvPolynomialMinor_eq_sum R r s c id i

end PluckerRelations

end Matrix

namespace MvPolynomial

variable (R : Type*) [CommRing R] (m n t : Type*) [Fintype t]

/-- On linearly ordered index types, `determinantalIdeal` is spanned by the sorted minors. -/
theorem determinantalIdeal_eq_span_orderEmbedding [LinearOrder t] [LinearOrder m] [LinearOrder n] :
    determinantalIdeal R m n t =
      Ideal.span {f | ∃ (r : t ↪o m) (c : t ↪o n), Matrix.mvPolynomialMinor R r c = f} := by
  refine le_antisymm (determinantalIdeal_le_iff.2 fun r c ↦ ?_)
    (Ideal.span_le.2 fun _ ⟨r, c, h⟩ ↦ h ▸ mvPolynomialMinor_mem_determinantalIdeal r c)
  by_cases hr : Function.Injective r
  · by_cases hc : Function.Injective c
    · obtain ⟨r', c', ε, hε⟩ :=
        Matrix.exists_orderEmbedding_mvPolynomialMinor_eq_units_smul (R := R) hr hc
      rw [hε, Units.smul_def, zsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r', c', rfl⟩)
    · simp [Matrix.mvPolynomialMinor_eq_zero_of_not_injective_right r hc]
  · simp [Matrix.mvPolynomialMinor_eq_zero_of_not_injective_left hr c]

/-- Transporting `determinantalIdeal` along `renameEquiv R toLex` gives the ideal generated by the
`toLex`-renamed generic minors. -/
theorem map_renameEquiv_toLex_determinantalIdeal [DecidableEq t] :
    Ideal.map (renameEquiv R (toLex : m × n ≃ m ×ₗ n)).toRingHom (determinantalIdeal R m n t) =
      Ideal.span (rename toLex '' determinantalMinors R m n t) := by
  rw [determinantalIdeal_eq_span_determinantalMinors, Ideal.map_span]; rfl

/-- Pulling back the `toLex`-renamed determinantal ideal recovers `determinantalIdeal`. -/
@[simp]
theorem comap_rename_toLex_span_determinantalMinors [DecidableEq t] :
    Ideal.comap (rename (R := R) (toLex : m × n → m ×ₗ n))
        (Ideal.span (rename toLex '' determinantalMinors R m n t)) =
      determinantalIdeal R m n t :=
  map_renameEquiv_toLex_determinantalIdeal R m n t ▸
    Ideal.comap_map_of_bijective (f := (renameEquiv R (toLex : m × n ≃ m ×ₗ n)).toRingHom)
      (renameEquiv R (toLex : m × n ≃ m ×ₗ n)).bijective

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Every determinantal ideal is homogeneous for the standard total-degree grading. -/
theorem isHomogeneous_determinantalIdeal [DecidableEq t] :
    (determinantalIdeal R m n t).IsHomogeneous (homogeneousSubmodule (m × n) R) :=
  determinantalIdeal_eq_span_determinantalMinors R m n t ▸
    Ideal.homogeneous_span _ _ fun _ hf ↦ by
      obtain ⟨r, c, rfl⟩ := mem_determinantalMinors.1 hf
      exact ⟨Fintype.card t, Matrix.isHomogeneous_mvPolynomialMinor R r c⟩

end MvPolynomial
