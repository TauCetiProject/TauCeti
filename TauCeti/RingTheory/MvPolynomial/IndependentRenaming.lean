/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
public import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Independence of polynomial renaming operators

Distinct variable renamings are linearly independent over the target polynomial ring, even
when the coefficient ring has zero divisors. In particular, polynomial-weighted permutation
operators have unique coefficients. This is the independence input for triangular proofs of
faithfulness of polynomial representations of quiver Hecke algebras.

The proof uses the regularity of differences of distinct variables and Dedekind's character
independence argument. No fraction field or domain hypothesis is needed. The representation
theoretic application is described in Rouquier, *Quiver Hecke algebras and 2-Lie algebras*,
§3.2.3, Propositions 3.7–3.8.
-/

public section

namespace TauCeti

open MvPolynomial

variable (R σ τ : Type*) [CommRing R]

/-- All variable renamings are linearly independent over the target polynomial ring.
The source and target variable types may be infinite, and renamings need not be injective. -/
theorem linearIndependent_rename :
    LinearIndependent (MvPolynomial τ R)
      (fun f : σ → τ ↦ (rename f : MvPolynomial σ R → MvPolynomial τ R)) := by
  apply TauCeti.linearIndependent_monoidHom_of_isRegular
    (R := MvPolynomial τ R) (G := MvPolynomial σ R)
    (fun f : σ → τ ↦ (rename f).toRingHom.toMonoidHom)
  intro f g hfg
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hfg
  exact ⟨X i, by simpa using (TauCeti.isRegular_X_sub_X (R := R) hi)⟩

/-- Renaming operators, bundled as coefficient-linear maps, are independent over the
target polynomial ring acting by multiplication on their values. -/
theorem linearIndependent_rename_toLinearMap :
    LinearIndependent (MvPolynomial τ R)
      (fun f : σ → τ ↦ (rename f : MvPolynomial σ R →ₐ[R] MvPolynomial τ R).toLinearMap) := by
  apply LinearIndependent.of_comp (LinearMap.ltoFun R _ _ (MvPolynomial τ R))
  exact linearIndependent_rename R σ τ

/-- Variable permutations are independent over the polynomial ring, including over rings
with zero divisors. Scalars act by multiplying the output of each operator. -/
theorem linearIndependent_renameEquiv :
    LinearIndependent (MvPolynomial σ R)
      (fun w : Equiv.Perm σ ↦ (renameEquiv R w).toAlgHom.toLinearMap) := by
  exact (linearIndependent_rename_toLinearMap R σ σ).comp
    (fun w : Equiv.Perm σ ↦ (w : σ → σ)) Equiv.coe_fn_injective

/-- A pointwise vanishing finite combination of variable permutations has zero polynomial
coefficients, even when the coefficient ring has zero divisors. -/
theorem sum_mul_renameEquiv_eq_zero_iff [Fintype σ] [DecidableEq σ]
    (g : Equiv.Perm σ → MvPolynomial σ R) :
    (∀ f, ∑ w, g w * rename w f = 0) ↔ ∀ w, g w = 0 := by
  classical
  refine ⟨fun hg => ?_, fun hg f => by simp [hg]⟩
  apply Fintype.linearIndependent_iff.mp
    ((linearIndependent_rename R σ σ).comp
      (fun w : Equiv.Perm σ => (w : σ → σ)) Equiv.coe_fn_injective)
  funext f
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Function.comp_apply] using hg f

end TauCeti
