/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.Data.Finsupp.DivMod

/-!
# Monomial bases for root equations modulo a nilpotent

Let `e i` be polynomials over `R` with `e i ≡ X i ^ p` modulo a nilpotent scalar `t`, where
`p` is any positive integer. The monomials with exponents less than `p` form an `R`-basis
of the quotient by the equations `e i = 0` (`MvPolynomial.basisQuotientRootEquations`).
In particular, this quotient is faithfully flat even for infinitely many equations.

Write each exponent as `r + p • d` by division with remainder. Replacing the monomial
`X ^ (r + p • d)` by `X ^ r * e ^ d` gives a basis change congruent to the identity modulo
`t`. Its inverse exists by nilpotence. The ideal of equations is spanned by the new basis
vectors with `d ≠ 0`. The remaining basis vectors therefore give a basis of the quotient.

This calculation applies to the equations for adjoining Teichmüller representatives
when reducing modulo a power of the deformation parameter.
-/

public section

namespace MvPolynomial

open Module

variable {σ R : Type*} [CommRing R] (p : ℕ) [NeZero p] (e : σ → MvPolynomial σ R)
  {t : R}

/-- The products of residue monomials and monomials in the equations form a basis. -/
private theorem exists_basisRootEquations (ht : IsNilpotent t)
    (he : ∀ i, C t ∣ e i - X i ^ p) :
    ∃ b : Basis ((σ →₀ Fin p) × (σ →₀ ℕ)) R (MvPolynomial σ R), ∀ r d,
      b (r, d) = monomial (r.mapRange Fin.val (Fin.val_zero p)) 1 *
        aeval e (monomial d (1 : R)) := by
  let b := (basisMonomials σ R).reindex (Finsupp.modDivEquiv p)
  let v := fun i : (σ →₀ Fin p) × (σ →₀ ℕ) ↦
    monomial (i.1.mapRange Fin.val (Fin.val_zero p)) 1 * aeval e (monomial i.2 (1 : R))
  let q := Ideal.Quotient.mkₐ R (Ideal.span {(C t : MvPolynomial σ R)})
  have hq : q.comp (aeval e) = q.comp (expand p) := by
    refine algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, expand_X]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (he i))
  have hd (i) : C t ∣ v i - b i := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    rw [← Ideal.Quotient.mkₐ_eq_mk R]
    simp only [v, b, Basis.reindex_apply, Finsupp.modDivEquiv_symm_apply, coe_basisMonomials]
    rw [map_mul, ← AlgHom.comp_apply, hq, AlgHom.comp_apply, expand_monomial, ← map_mul,
      monomial_mul_monomial, one_mul]
  choose g hg using hd
  let T : End R (MvPolynomial σ R) := b.constr R g
  have hn : IsNilpotent (t • T) := by
    obtain ⟨n, hn⟩ := ht
    exact ⟨n, by rw [smul_pow, hn, zero_smul]⟩
  refine ⟨b.map (.ofBijective (1 + t • T) ((End.isUnit_iff _).mp hn.isUnit_one_add)),
    fun r d ↦ ?_⟩
  rw [Basis.map_apply, LinearEquiv.ofBijective_apply, LinearMap.add_apply, one_apply_eq_self,
    LinearMap.smul_apply]
  simp only [T, Basis.constr_basis, smul_eq_C_mul, ← hg, add_sub_cancel, v]

/-- Exactly the basis vectors with a nonzero exponent of an equation span the ideal. -/
private theorem span_rootEquations_eq
    (b : Basis ((σ →₀ Fin p) × (σ →₀ ℕ)) R (MvPolynomial σ R))
    (hb : ∀ r d, b (r, d) = monomial (r.mapRange Fin.val (Fin.val_zero p)) 1 *
      aeval e (monomial d (1 : R))) :
    (Ideal.span (Set.range e)).restrictScalars R =
      Submodule.span R (b '' (Set.range fun r ↦ (r, (0 : σ →₀ ℕ)))ᶜ) := by
  have hmul (r d i) : b (r, d + Finsupp.single i 1) = b (r, d) • e i := by
    rw [hb, hb, monomial_add_single, pow_one, map_mul, aeval_X, smul_eq_mul, mul_assoc]
  rw [← Ideal.submodule_span_eq]
  rw [← Submodule.span_smul_of_span_eq_top b.span_eq]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨⟨r, d⟩, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
    refine ⟨(r, d + Finsupp.single i 1), ?_, hmul r d i⟩
    rintro ⟨s, hs⟩
    have := congrArg (fun u ↦ u.2 i) hs
    simp at this
  · rintro ⟨⟨r, d⟩, h, rfl⟩
    have hd : d ≠ 0 := by
      rintro rfl
      exact h ⟨r, rfl⟩
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd
    refine ⟨_, ⟨(r, d - Finsupp.single i 1), rfl⟩, _, ⟨i, rfl⟩, ?_⟩
    dsimp only
    rw [← hmul, Finsupp.sub_add_single_one_cancel hi]

/-- Restrict to the complementary family indexed by pairs `(r, 0)` and pass to the quotient. -/
private theorem exists_basisQuotientRootEquations (ht : IsNilpotent t)
    (he : ∀ i, C t ∣ e i - X i ^ p) :
    ∃ b : Basis (σ →₀ Fin p) R (MvPolynomial σ R ⧸ Ideal.span (Set.range e)), ∀ r,
      b r = Ideal.Quotient.mk _ (monomial (r.mapRange Fin.val (Fin.val_zero p)) (1 : R)) := by
  obtain ⟨b, hb⟩ := exists_basisRootEquations p e ht he
  let f := fun r : σ →₀ Fin p ↦ (r, (0 : σ →₀ ℕ))
  let I := Ideal.span (Set.range e)
  have hc : IsCompl (I.restrictScalars R) (Submodule.span R (Set.range (b ∘ f))) := by
    rw [Set.range_comp, span_rootEquations_eq p e b hb]
    exact b.linearIndependent.isCompl_span_image b.span_eq isCompl_compl.symm
  let B := Basis.span (b.linearIndependent.comp f fun _ _ h ↦ congrArg Prod.fst h)
  let L := (Submodule.quotientEquivOfIsCompl _ _ hc).symm.trans
    (Submodule.Quotient.restrictScalarsEquiv R I)
  refine ⟨B.map L, fun r ↦ ?_⟩
  simp only [B, L, Basis.map_apply, Basis.span_apply, LinearEquiv.trans_apply,
    Submodule.quotientEquivOfIsCompl_symm_apply, Submodule.Quotient.restrictScalarsEquiv_mk]
  simp [hb, I, f, Ideal.Quotient.mk_eq_mk]

/-- The basis of the quotient by equations congruent to `X i ^ p` modulo a nilpotent scalar,
indexed by finitely supported vectors of exponents strictly below `p`. -/
noncomputable def basisQuotientRootEquations (ht : IsNilpotent t)
    (he : ∀ i, C t ∣ e i - X i ^ p) :
    Basis (σ →₀ Fin p) R (MvPolynomial σ R ⧸ Ideal.span (Set.range e)) :=
  (exists_basisQuotientRootEquations p e ht he).choose

/-- Each basis vector is the residue class of the corresponding monomial. -/
@[simp]
theorem basisQuotientRootEquations_apply (ht : IsNilpotent t) (he : ∀ i, C t ∣ e i - X i ^ p)
    (r : σ →₀ Fin p) :
    basisQuotientRootEquations p e ht he r =
      Ideal.Quotient.mk _ (monomial (r.mapRange Fin.val (Fin.val_zero p)) (1 : R)) :=
  (exists_basisQuotientRootEquations p e ht he).choose_spec r

end MvPolynomial
