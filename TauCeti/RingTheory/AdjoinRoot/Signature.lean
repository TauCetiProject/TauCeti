/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs
public import TauCeti.RingTheory.Trace.RealAlgebra
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Signatures of the trace forms of `ℝ[X] ⧸ (p)`

Let `p, h ∈ ℝ[X]`. The trace form of `A = ℝ[X] ⧸ (p)` twisted by `h` is the bilinear form
`(α, β) ↦ Tr_{A/ℝ} (α h β)`, whose quadratic form is `α ↦ Tr_{A/ℝ} (α² h)`. For `p ≠ 0` of
degree `n`, its Gram matrix in the basis `1, x, …, x^(n-1)` is Hermite's matrix
`(Tr_{A/ℝ} (x^(i+j) h))_(i, j)`. Its signature is the Tarski query `Polynomial.tarskiQuery p h`:
the number of distinct real roots of `p` at which `h` is positive minus the number at which `h` is
negative (`AdjoinRoot.sigPos_sub_sigNeg_traceForm_compl₂_lmul_mk`). Repeated roots are counted
once and non-real roots not at all. For `h = 1` this is Sylvester's theorem: the signature of the
trace form of `ℝ[X] ⧸ (p)` is the number of distinct real roots of `p`
(`AdjoinRoot.sigPos_sub_sigNeg_traceForm`).

The trace form of `h` is thus a second way, besides Sturm sequences, to compute the Tarski query
`Polynomial.tarskiQuery p h`. The Sturm–Tarski theorem
`Polynomial.tarskiQuery_eq_signVariationsAtBot_sub_signVariationsAtTop` computes the same number
by the sign variations at `±∞` of the Sturm sequence of `p` and `p' h`.

The statements hold for every `p`. For `p ≠ 0` they are the one-variable case of the signature of
a twisted trace form of a finite-dimensional real algebra,
`TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul`, since the `ℝ`-algebra maps `ℝ[X] ⧸ (p) → ℝ`
are the evaluations at the real roots of `p`. For `p = 0` the algebra `ℝ[X]` is
infinite-dimensional, both indices of inertia are `0` by Mathlib's convention, and so is the
Tarski query.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorem 5.3.
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, §2.4, Theorem 2.8.
* S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, Theorem 4.57 and Theorem 4.58.
-/

public section

open Polynomial Module QuadraticMap

namespace AdjoinRoot

/-- For `p ≠ 0`, the `ℝ`-algebra maps `AdjoinRoot p → ℝ` at which the class of `h` satisfies `P`
are counted by the distinct real roots of `p` at which `h` satisfies `P`. -/
private theorem natCard_algHom_eq_card_filter {p : ℝ[X]} (hp : p ≠ 0) (h : ℝ[X]) (P : ℝ → Prop)
    [DecidablePred P] :
    Nat.card {φ : AdjoinRoot p →ₐ[ℝ] ℝ // P (φ (mk p h))} =
      (p.roots.toFinset.filter fun r ↦ P (h.eval r)).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr <| ((algHomEquiv ℝ p).subtypeEquiv
      (q := fun x ↦ P (h.eval x.val)) fun φ ↦ ?_).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : ℝ ↦ aeval x p = 0)
      fun x ↦ P (h.eval x)).trans <| Equiv.subtypeEquivRight fun x ↦ ?_
  · rw [algHom_mk, coe_algHomEquiv_apply, coe_aeval_eq_eval]
  · simp [mem_roots hp]

/-- **The signature of the trace form of `h` on `ℝ[X] ⧸ (p)`** is the Tarski query of `h` at the
roots of `p`: the number of distinct real roots of `p` at which `h` is positive minus the number
at which `h` is negative. Repeated roots are counted once and non-real roots not at all. For
`p = 0` both sides are `0`. -/
theorem sigPos_sub_sigNeg_traceForm_compl₂_lmul_mk (p h : ℝ[X]) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap ((Algebra.traceForm ℝ (AdjoinRoot p)).compl₂
        (Algebra.lmul ℝ (AdjoinRoot p) (mk p h)))) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap ((Algebra.traceForm ℝ (AdjoinRoot p)).compl₂
          (Algebra.lmul ℝ (AdjoinRoot p) (mk p h)))) =
      p.tarskiQuery h := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- `AdjoinRoot 0` is `ℝ[X] ⧸ span {0}`, which is infinite-dimensional, so its `finrank` and
    -- both indices are `0`.
    have hfin : finrank ℝ (AdjoinRoot (0 : ℝ[X])) = 0 :=
      finrank_quotient_span_eq_natDegree.trans natDegree_zero
    simp [QuadraticForm.sigPos_eq_zero_of_finrank_eq_zero _ hfin,
      QuadraticForm.sigNeg_eq_zero_of_finrank_eq_zero _ hfin]
  have : Module.Finite ℝ (AdjoinRoot p) := (powerBasis hp).finite
  rw [TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul, tarskiQuery_eq_card_sub_card,
    natCard_algHom_eq_card_filter hp h (0 < ·), natCard_algHom_eq_card_filter hp h (· < 0)]

/-- **Sylvester's theorem.** The signature of the trace form of `ℝ[X] ⧸ (p)` is the number of
distinct real roots of `p`. For `p = 0` both sides are `0`. -/
theorem sigPos_sub_sigNeg_traceForm (p : ℝ[X]) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (Algebra.traceForm ℝ (AdjoinRoot p))) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap (Algebra.traceForm ℝ (AdjoinRoot p))) =
      p.roots.toFinset.card := by
  have := sigPos_sub_sigNeg_traceForm_compl₂_lmul_mk p 1
  rwa [map_one, map_one, Module.End.one_eq_id, LinearMap.compl₂_id, tarskiQuery_one_right] at this

end AdjoinRoot
