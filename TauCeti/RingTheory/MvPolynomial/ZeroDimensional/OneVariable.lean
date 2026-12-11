/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quotient.OneVariable
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Multiplicity
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Monogenic
import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# Point multiplicities in one variable

In a polynomial ring with one variable, the multiplicity of a point of the ideal `(f)` is
its root multiplicity for the corresponding univariate polynomial
(`MvPolynomial.pointMultiplicity_span_singleton`). Over a field, this includes the zero ideal,
for which both multiplicities are zero. For a linear factor `x - b`, the point `b` has
multiplicity one (`TauCeti.pointMultiplicity_span_X_sub_C`).

See D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, Theorem 1.2, and
B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS 97, AMS, 2002, §2.3.
-/

public section

namespace MvPolynomial

variable {σ K : Type*} [Field K] [Unique σ]

/-- The multiplicity of a point of `(f)` is its root multiplicity for the univariate polynomial
`uniqueAlgEquiv K σ f`. Both values are zero for the zero ideal or a point outside the zero
locus. For a point of a nonzero principal ideal, this specializes
`Ideal.pointMultiplicity_eq_rootMultiplicity_of_aeval_mk_surjective`. -/
theorem pointMultiplicity_span_singleton (f : MvPolynomial σ K) (a : σ → K) :
    pointMultiplicity (Ideal.span {f}) a =
      Polynomial.rootMultiplicity (a default) (uniqueAlgEquiv K σ f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  by_cases ha : a ∈ zeroLocus K (Ideal.span {f})
  · have := (f.moduleFinite_quotient_span_singleton_iff).mpr hf
    have hsurj := (Ideal.span {f}).aeval_surjective_of_forall_ne_quotient_mk_X_eq_zero
      (j := default) (fun i hi ↦ (hi (Subsingleton.elim i default)).elim)
    rw [Ideal.pointMultiplicity_eq_rootMultiplicity_of_aeval_mk_surjective _ hsurj ha,
      minpoly_mk_X_span_singleton, mul_comm, Polynomial.rootMultiplicity_C_mul
        (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2
          ((map_ne_zero_iff _ (uniqueAlgEquiv K σ).injective).2 hf)))]
  · rw [pointMultiplicity_eq_zero_of_notMem ha, eq_comm, Polynomial.rootMultiplicity_eq_zero]
    simpa only [mem_zeroLocus_span_singleton, Polynomial.coe_aeval_eq_eval,
      Polynomial.IsRoot.def] using ha

end MvPolynomial

namespace TauCeti

open MvPolynomial

/-- In one variable, the point `b` of `(x - b)` has multiplicity `1`. Every other point
has multiplicity `0`. -/
theorem pointMultiplicity_span_X_sub_C {σ K : Type*} [Field K] [Unique σ] [DecidableEq K]
    (b : K) (a : σ → K) :
    pointMultiplicity (Ideal.span {X default - C b}) a = if a default = b then 1 else 0 := by
  rw [pointMultiplicity_span_singleton, uniqueAlgEquiv_X_sub_C,
    Polynomial.rootMultiplicity_X_sub_C]

end TauCeti
