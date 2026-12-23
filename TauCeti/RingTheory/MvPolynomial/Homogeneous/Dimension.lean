/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction
public import TauCeti.RingTheory.KrullDimension.IndependentVariables
import TauCeti.Analysis.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.Polynomial.HilbertPoly

/-!
# Independent variables and growth of the Hilbert function

If `k[X] ⧸ I` has dimension at least `n`, then the forms in `n` independent variables inject
into its quotient pieces. Thus `Ideal.multichoose_le_hilbertFunction` bounds the Hilbert
function from below in every degree, not just asymptotically. In particular, if the Hilbert
function eventually agrees with a polynomial of degree less than `n`, the quotient has Krull
dimension at most `n` (`Ideal.ringKrullDim_quotient_le_of_degree_hilbertPolynomial_lt`).

Neither bound needs homogeneity of `I`: the quotient pieces need not form a direct sum for
these comparisons. Homogeneity matters for the reverse dimension bound.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., §9.3,
  Theorem 11 and §9.5, Corollary 4.
* B. Braams, `lean-POLY`, `POLY/Groebner/HilbertPolynomial.lean`, for a related monomial count.
-/

public section

namespace Ideal

open MvPolynomial Filter

variable {σ k : Type*} [Field k] [Finite σ] (I : Ideal (MvPolynomial σ k))

/-- In dimension at least `n`, the Hilbert function of the quotient dominates that of the
polynomial ring in `n` variables in every degree. -/
theorem multichoose_le_hilbertFunction {n : ℕ}
    (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ k ⧸ I)) (s : ℕ) :
    n.multichoose s ≤ I.hilbertFunction s := by
  obtain ⟨T, rfl, hT⟩ := I.natCast_le_ringKrullDim_mvPolynomial_quotient_iff.mp hn
  let := Fintype.ofFinite T
  -- Renaming into the ambient ring and passing to the quotient is evaluation at the
  -- independent classes. Restrict its image to the degree-s piece.
  have hinj : Function.Injective ((Quotient.mkₐ k I).comp (rename (Subtype.val : T → σ))) := by
    rw [mkₐ_eq_aeval, aeval_comp_rename]
    exact algebraicIndependent_iff_injective_aeval.mp
      (I.algebraicIndepOn_quotient_mk_X_iff.mpr hT)
  let e := Submodule.equivMapOfInjective
    ((Quotient.mkₐ k I).comp (rename (Subtype.val : T → σ))).toLinearMap hinj
    (homogeneousSubmodule T k s)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← TauCeti.finrank_homogeneousSubmodule_eq_multichoose T k, e.finrank_eq, hilbertFunction_def]
  apply Submodule.finrank_mono
  rintro _ ⟨p, hp, rfl⟩
  rw [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Quotient.mkₐ_eq_mk]
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I
    ((mem_homogeneousSubmodule s p).mp hp).rename_isHomogeneous

/-- If the Hilbert function of `I` eventually agrees with a polynomial `P` of degree less
than `n`, the quotient has dimension at most `n`. This includes the case `P = 0`, `n = 0`. -/
theorem ringKrullDim_quotient_le_of_degree_hilbertPolynomial_lt {P : Polynomial ℚ} {n : ℕ}
    (hP : ∀ᶠ s in atTop, (I.hilbertFunction s : ℚ) = P.eval (s : ℚ))
    (hdeg : P.degree < (n : WithBot ℕ)) : ringKrullDim (MvPolynomial σ k ⧸ I) ≤ n := by
  by_contra! hdim
  have hn : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ k ⧸ I) := by
    rw [Nat.cast_add, Nat.cast_one, ENat.WithBot.add_one_le_iff]
    exact hdim
  -- The Hilbert polynomial in `n + 1` independent variables already has degree `n`.
  apply hdeg.not_ge
  rw [← Polynomial.degree_hilbertPoly_one_succ (F := ℚ) n]
  apply Polynomial.degree_le_of_eventually_norm_eval_natCast_le
  filter_upwards [hP, hilbertPolynomial_bot (σ := Fin (n + 1)) (k := k)] with s hs hbot
  rw [Fintype.card_fin] at hbot
  rw [← hs, ← hbot, hilbertFunction_bot, Fintype.card_fin]
  simpa only [← Rat.norm_cast_real, Rat.cast_natCast, Real.norm_natCast, Nat.cast_le]
    using I.multichoose_le_hilbertFunction hn s

end Ideal
