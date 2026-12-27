/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import TauCeti.RingTheory.PowerSeries.CoeffProd

/-!
# Symmetric polynomials in disjoint unions of alphabets

The classical symmetric polynomials of the alphabet `σ ⊕ τ` split into the symmetric polynomials
of `σ` and of `τ`: the elementary and complete homogeneous polynomials by a convolution over the
antidiagonal, and the power sums additively. The elementary symmetric polynomials of the two
alphabets are moreover jointly algebraically independent.

These are the alphabet-splitting identities that make the ring of symmetric functions a bialgebra,
with `e_n` and `h_n` going to `∑_{i + j = n} e_i ⊗ e_j` and `∑_{i + j = n} h_i ⊗ h_j`, and the
power sums primitive.

The joint algebraic independence extends to an arbitrary, possibly infinite, family of disjoint
alphabets: the alphabet `ι × σ` is the disjoint union of the copies `{i} × σ` of a finite alphabet
`σ`. Consequently a polynomial in the elementary symmetric polynomials of such a family is
determined by its values in finite alphabets, so identities between such polynomials can be checked
there.

## Main results

* `TauCeti.esymm_sum_type`: `e_n(x, y) = ∑_{i + j = n} e_i(x) e_j(y)`.
* `TauCeti.hsymm_sum_type`: `h_n(x, y) = ∑_{i + j = n} h_i(x) h_j(y)`.
* `TauCeti.psum_sum_type`: `p_n(x, y) = p_n(x) + p_n(y)`.
* `AlgebraicIndependent.esymm_sumElim`: `e₁(x), …, e_m(x)` together with any algebraically
  independent family of polynomials in `y` are algebraically independent when `m ≤ card σ`.
* `TauCeti.algebraicIndependent_esymm_sum_type`: `e₁(x), …, e_m(x), e₁(y), …, e_n(y)` are
  algebraically independent when `m ≤ card σ` and `n ≤ card τ`.
* `TauCeti.algebraicIndependent_esymm_prod_type`: the polynomials `e₁, …, e_m` of all the alphabets
  `{i} × σ`, for `i` in an arbitrary type `ι`, are algebraically independent when `m ≤ card σ`.
* `TauCeti.eq_of_forall_aeval_rename_esymm`: polynomials in variables `X (i, r)` are equal if they
  agree, for every `d`, after substituting for `X (i, r)` the polynomial `e_(r + 1)` of the alphabet
  `{i} × Fin d`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Example 25: the generating functions `E(t)` and `H(t)` of a union of two alphabets.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- **The elementary symmetric polynomials of a disjoint union of alphabets**:
`e_n(x, y) = ∑_{i + j = n} e_i(x) e_j(y)`. -/
theorem esymm_sum_type (n : ℕ) :
    esymm (σ ⊕ τ) R n = ∑ p ∈ antidiagonal n,
      rename Sum.inl (esymm σ R p.1) * rename Sum.inr (esymm τ R p.2) := by
  have h := PowerSeries.coeff_prod_sum_type (rename Sum.inl).toRingHom (rename Sum.inr).toRingHom
    (fun i : σ => 1 + PowerSeries.C (X i : MvPolynomial σ R) * PowerSeries.X)
    (fun j : τ => 1 + PowerSeries.C (X j : MvPolynomial τ R) * PowerSeries.X)
    (fun k => 1 + PowerSeries.C (X k) * PowerSeries.X) (fun i => by simp) (fun j => by simp) n
  simpa only [← mk_esymm_eq_prod_one_add_X, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] using h

/-- **The complete homogeneous symmetric polynomials of a disjoint union of alphabets**:
`h_n(x, y) = ∑_{i + j = n} h_i(x) h_j(y)`. -/
theorem hsymm_sum_type [DecidableEq σ] [DecidableEq τ] (n : ℕ) :
    hsymm (σ ⊕ τ) R n = ∑ p ∈ antidiagonal n,
      rename Sum.inl (hsymm σ R p.1) * rename Sum.inr (hsymm τ R p.2) := by
  have h := PowerSeries.coeff_prod_sum_type (rename Sum.inl).toRingHom (rename Sum.inr).toRingHom
    (fun i : σ => PowerSeries.mk fun n => (X i : MvPolynomial σ R) ^ n)
    (fun j : τ => PowerSeries.mk fun n => (X j : MvPolynomial τ R) ^ n)
    (fun k => PowerSeries.mk fun n => X k ^ n) (fun i => by ext; simp) (fun j => by ext; simp) n
  simpa only [← mk_hsymm_eq_prod_mk_pow, PowerSeries.coeff_mk, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] using h

/-- **The power sums of a disjoint union of alphabets**: `p_n(x, y) = p_n(x) + p_n(y)`. -/
theorem psum_sum_type (n : ℕ) :
    psum (σ ⊕ τ) R n = rename Sum.inl (psum σ R n) + rename Sum.inr (psum τ R n) := by
  simp [psum, Fintype.sum_sum_type]

end CommSemiring

omit [Fintype τ] in
/-- **Elementary symmetric polynomials of a new alphabet stay algebraically independent**: if
`g` is an algebraically independent family of polynomials on `τ` and `m ≤ card σ`, the
polynomials `e₁(x), …, e_m(x)` of the variables of `σ` together with `g` form an algebraically
independent family of polynomials on `σ ⊕ τ`. The alphabet `τ` may be infinite. -/
theorem _root_.AlgebraicIndependent.esymm_sumElim {R ι : Type*} [CommRing R]
    {g : ι → MvPolynomial τ R} (hg : AlgebraicIndependent R g) {m : ℕ}
    (hm : m ≤ Fintype.card σ) :
    AlgebraicIndependent R (Sum.elim
      (fun i : Fin m => rename (Sum.inl : σ → σ ⊕ τ) (esymm σ R ((i : ℕ) + 1)))
      (fun j => rename (Sum.inr : τ → σ ⊕ τ) (g j))) := by
  -- move to polynomials in `σ` over polynomials in `τ`, where the elementary symmetric
  -- polynomials of `σ` form a tower over `g`
  refine AlgebraicIndependent.of_comp (sumAlgEquiv R σ τ).toAlgHom ?_
  convert hg.sumElim_comp (algebraicIndependent_esymm (MvPolynomial τ R) hm) using 1
  funext k
  cases k with
  | inl i =>
    have h := congr($(sumAlgEquiv_comp_rename_inl R σ τ) (esymm σ R ((i : ℕ) + 1)))
    simpa [map_esymm] using h
  | inr j => exact congr($(sumAlgEquiv_comp_rename_inr R σ τ) (g j))

/-- **The elementary symmetric polynomials of two disjoint alphabets are jointly algebraically
independent**: if `m ≤ card σ` and `n ≤ card τ`, the polynomials `e₁(x), …, e_m(x)` of the
variables of `σ` and `e₁(y), …, e_n(y)` of the variables of `τ` together form an algebraically
independent family of polynomials on `σ ⊕ τ`. -/
theorem algebraicIndependent_esymm_sum_type (R : Type*) [CommRing R] {m n : ℕ}
    (hm : m ≤ Fintype.card σ) (hn : n ≤ Fintype.card τ) :
    AlgebraicIndependent R (Sum.elim
      (fun i : Fin m => rename (Sum.inl : σ → σ ⊕ τ) (esymm σ R ((i : ℕ) + 1)))
      (fun j : Fin n => rename (Sum.inr : τ → σ ⊕ τ) (esymm τ R ((j : ℕ) + 1)))) :=
  (algebraicIndependent_esymm R hn).esymm_sumElim hm

/-- The case of finitely many alphabets of `TauCeti.algebraicIndependent_esymm_prod_type`. -/
private theorem algebraicIndependent_esymm_prod_type_of_finite (R : Type*) [CommRing R] {m : ℕ}
    (hm : m ≤ Fintype.card σ) (κ : Type*) [Finite κ] :
    AlgebraicIndependent R
      (fun v : κ × Fin m => rename (Prod.mk v.1 : σ → κ × σ) (esymm σ R ((v.2 : ℕ) + 1))) := by
  induction κ using Finite.induction_empty_option with
  | of_equiv e h =>
    refine (algebraicIndependent_equiv' (e.prodCongr (Equiv.refl _)) ?_).1
      (h.map' (f := rename (e.prodCongr (Equiv.refl σ))) (rename_injective _ (Equiv.injective _)))
    funext v
    simp [rename_rename, Function.comp_def]
  | h_empty => exact algebraicIndependent_empty_type_iff.2 (C_injective _ _)
  | h_option h =>
    refine (algebraicIndependent_equiv' optionProdEquiv.symm ?_).1
      ((h.esymm_sumElim hm).map' (f := rename optionProdEquiv.symm)
        (rename_injective _ (Equiv.injective _)))
    funext v
    obtain i | ⟨a, i⟩ := v <;> simp [rename_rename, Function.comp_def, optionProdEquiv]

/-- **The elementary symmetric polynomials of a family of disjoint alphabets are jointly
algebraically independent**: the alphabet `ι × σ` is the disjoint union of the copies `{i} × σ` of
`σ`, and if `m ≤ card σ`, the polynomials `e₁, …, e_m` of all these copies form an algebraically
independent family of polynomials on `ι × σ`. The family `ι` may be infinite. -/
theorem algebraicIndependent_esymm_prod_type (R ι : Type*) [CommRing R] {m : ℕ}
    (hm : m ≤ Fintype.card σ) :
    AlgebraicIndependent R
      (fun v : ι × Fin m => rename (Prod.mk v.1 : σ → ι × σ) (esymm σ R ((v.2 : ℕ) + 1))) := by
  -- a finite subfamily only involves finitely many of the alphabets
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  have := (ht.image Prod.fst).to_subtype
  have h := (algebraicIndependent_esymm_prod_type_of_finite R hm (Prod.fst '' t)).map'
    (f := rename (Prod.map Subtype.val id))
    (rename_injective _ (Subtype.val_injective.prodMap Function.injective_id))
  convert h.comp (fun v : t => (⟨v.val.1, v.val, v.property, rfl⟩, v.val.2)) fun v w hvw => ?_
  · simp [rename_rename, Function.comp_def]
  · simp only [Prod.mk.injEq] at hvw
    exact Subtype.ext (Prod.ext (congrArg Subtype.val hvw.1) hvw.2)

/-- **A polynomial in the elementary symmetric polynomials of a family of disjoint alphabets is
determined by its values**: let `p` and `q` be polynomials in variables `X (i, r)`, for `i` in an
arbitrary type `ι`. If for every `d` they agree after substituting for `X (i, r)` the elementary
symmetric polynomial `e_(r + 1)` of the variables `x_(i, 1), …, x_(i, d)`, they are equal. -/
theorem eq_of_forall_aeval_rename_esymm {R ι : Type*} [CommRing R] {p q : MvPolynomial (ι × ℕ) R}
    (h : ∀ d, aeval (fun v => rename (Prod.mk v.1) (esymm (Fin d) R (v.2 + 1))) p =
      (aeval (fun v => rename (Prod.mk v.1) (esymm (Fin d) R (v.2 + 1))) q :
        MvPolynomial (ι × Fin d) R)) :
    p = q := by
  classical
  -- both polynomials only involve variables `X (i, r)` with `r < N` for some `N`, so they are
  -- renamings of polynomials in `ι × Fin N`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ v ∈ p.vars ∪ q.vars, v.2 < N :=
    ⟨_, fun v hv => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hv)⟩
  have hinj : Function.Injective (Prod.map id Fin.val : ι × Fin N → ι × ℕ) :=
    Function.injective_id.prodMap Fin.val_injective
  obtain ⟨p, rfl⟩ := exists_rename_eq_of_vars_subset_range p _ hinj
    fun v hv => ⟨(v.1, ⟨v.2, hN v (mem_union_left _ hv)⟩), rfl⟩
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range q _ hinj
    fun v hv => ⟨(v.1, ⟨v.2, hN v (mem_union_right _ hv)⟩), rfl⟩
  have h := h N
  rw [aeval_rename, aeval_rename] at h
  exact congrArg _ (algebraicIndependent_iff_injective_aeval.mp
    (algebraicIndependent_esymm_prod_type R ι (σ := Fin N) (by simp)) h)

end TauCeti
