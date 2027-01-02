/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import TauCeti.RingTheory.IntegralClosure.Pi
import TauCeti.RingTheory.MvPolynomial.Groebner.ZeroDimensional
import TauCeti.RingTheory.MvPolynomial.Quotient.Variables
import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# The finiteness theorem for polynomial ideals

For an ideal in finitely many variables over a field, `MonomialOrder.finiteness_tfae` relates
finite dimension of the quotient to four tests. Two use a monomial order (finitely many
standard monomials, or a pure power of each variable among the leading monomials), one asks
for a nonzero univariate relation in each variable, and one tests finiteness of the points
over an algebraically closed extension. The unit ideal is allowed.

The standard monomial criterion is `MonomialOrder.finite_quotient_iff_finite_standardMonomials`.
The univariate relations express algebraicity of the variable classes by
`Ideal.isAlgebraic_quotient_mk_X_iff`. Over a field this is integrality, so
`Ideal.moduleFinite_quotient_of_forall_exists_ne_zero_and_toMvPolynomial_mem` follows
from `Ideal.moduleFinite_quotient_iff_forall_isIntegral`.

For the geometric test, `Ideal.finite_zeroLocus` gives finiteness over any extension in the
forward direction. Conversely, `Ideal.moduleFinite_quotient_of_finite_zeroLocus` uses
`Ideal.finite_zeroLocus_of_algHom` to deduce finiteness of the points over an algebraic
closure of the base field. For each variable, all its values at the algebraic
points satisfy a common equation over the base field by `TauCeti.isIntegral_pi_iff`.
The Nullstellensatz (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`) puts a power of each
equation in the ideal. The two directions are combined in
`Ideal.moduleFinite_quotient_iff_finite_zeroLocus`. For the corresponding statement about algebra
maps out of an arbitrary algebra of finite type, see `TauCeti.moduleFinite_iff_finite_algHom`.

As an application, a system `x i ^ d i = f i (x)` with `f i` of total degree less than `d i` has
finitely many solutions over any extension field
(`TauCeti.MvPolynomial.finite_setOf_forall_pow_eq_aeval`): for a graded monomial order the leading
monomials of the equations are pure powers of the variables.

Each hypothesis is needed. For `σ = ℕ`, the squares of the variables generate an ideal that has a
pure power of each variable as a leading monomial
(`MonomialOrder.exists_degree_eq_single_span_range_X_sq`) and a univariate relation in each
variable, whose only point is the origin, with an infinite-dimensional quotient
(`TauCeti.not_moduleFinite_quotient_span_range_X_sq`). Over a field `F` that is not algebraically
closed, some ideal of `F[X₀, X₁]` has the origin as its only point in `F²` and an
infinite-dimensional quotient (`TauCeti.exists_zeroLocus_eq_singleton_zero_and_not_moduleFinite`);
over `ℝ` the ideal `(x ^ 2 + y ^ 2)` is an example.

## References

* D. A. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 5, §3, Theorem 6.
* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, p. 1 (finite dimension and points).
* B. Sturmfels, *Solving Systems of Polynomial Equations*, Proposition 2.1 (standard monomials
  and points over an algebraically closed extension of `ℚ`).
-/

public section

open MvPolynomial

variable {σ k : Type*}

/-- In finitely many variables over a field, a nonzero univariate relation in the ideal for
each variable makes the quotient finite-dimensional. -/
theorem Ideal.moduleFinite_quotient_of_forall_exists_ne_zero_and_toMvPolynomial_mem
    [Field k] [Finite σ] (I : Ideal (MvPolynomial σ k))
    (h : ∀ i, ∃ p : Polynomial k, p ≠ 0 ∧ p.toMvPolynomial i ∈ I) :
    Module.Finite k (MvPolynomial σ k ⧸ I) :=
  I.moduleFinite_quotient_iff_forall_isIntegral.mpr fun i ↦
    isAlgebraic_iff_isIntegral.mp ((I.isAlgebraic_quotient_mk_X_iff i).mpr (h i))

/-- In finitely many variables, finitely many points over an algebraically closed extension
suffice for the quotient to be finite-dimensional over the base field. -/
theorem Ideal.moduleFinite_quotient_of_finite_zeroLocus [Field k] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K]
    (h : (zeroLocus K I).Finite) : Module.Finite k (MvPolynomial σ k ⧸ I) := by
  have : Finite (zeroLocus (AlgebraicClosure k) I) :=
    (I.finite_zeroLocus_of_algHom IsAlgClosed.lift h).to_subtype
  refine I.moduleFinite_quotient_of_forall_exists_ne_zero_and_toMvPolynomial_mem fun i ↦ ?_
  -- Each coordinate tuple satisfies one polynomial over k, even if K/k is transcendental.
  let x : zeroLocus (AlgebraicClosure k) I → AlgebraicClosure k := fun a ↦ a.val i
  have hx : IsIntegral k x :=
    TauCeti.isIntegral_pi_iff.mpr fun _ ↦ Algebra.IsIntegral.isIntegral _
  obtain ⟨p, hp, he⟩ := hx.isAlgebraic
  -- The equation vanishes on every algebraic point, so some power belongs to I.
  have hrad : p.toMvPolynomial i ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure k)]
    refine mem_vanishingIdeal_iff.mpr fun a ha ↦ ?_
    rw [aeval_toMvPolynomial]
    simpa only [Polynomial.aeval_pi_apply₂, Pi.zero_apply, x] using congrFun he ⟨a, ha⟩
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
  exact ⟨p ^ n, pow_ne_zero n hp, by rwa [map_pow]⟩

/-- **Finite dimension through points.** For finitely many variables, the quotient of
`MvPolynomial σ k` by an ideal `I` is finite-dimensional over `k` if and only if `I` has finitely
many points over an algebraically closed field `K` containing `k`. Algebraic closedness is needed:
`(x ^ 2 + y ^ 2)` in `ℝ[x, y]` has the single real point `(0, 0)` and an infinite-dimensional
quotient. -/
theorem Ideal.moduleFinite_quotient_iff_finite_zeroLocus [Field k] [Finite σ]
    (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K] (I : Ideal (MvPolynomial σ k)) :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔ (zeroLocus K I).Finite :=
  ⟨fun _ ↦ I.finite_zeroLocus K, I.moduleFinite_quotient_of_finite_zeroLocus⟩

/-- **The finiteness theorem.** For an ideal in finitely many variables over a field, the
following are equivalent for any monomial order and any algebraically closed extension.
They are finite dimension of the quotient, finitely many standard monomials, a pure power of each
variable (possibly of exponent zero) among the leading monomials of nonzero ideal members,
a nonzero univariate relation for each variable, and finitely many points over the extension. -/
theorem MonomialOrder.finiteness_tfae [Field k] [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ k)) (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K] :
    List.TFAE [
      Module.Finite k (MvPolynomial σ k ⧸ I),
      (m.standardMonomials I).Finite,
      ∀ i : σ, ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n,
      ∀ i : σ, ∃ p : Polynomial k, p ≠ 0 ∧ p.toMvPolynomial i ∈ I,
      (zeroLocus K I).Finite] := by
  tfae_have 1 ↔ 2 := m.finite_quotient_iff_finite_standardMonomials I
  tfae_have 2 ↔ 3 := m.finite_standardMonomials_iff_forall_exists_degree_eq_single
  tfae_have 1 → 4 := fun _ ↦ I.exists_ne_zero_and_toMvPolynomial_mem_of_finite_quotient
  tfae_have 4 → 1 := I.moduleFinite_quotient_of_forall_exists_ne_zero_and_toMvPolynomial_mem
  tfae_have 1 ↔ 5 := I.moduleFinite_quotient_iff_finite_zeroLocus K
  tfae_finish

/-- **Systems with pure power leading terms have finitely many solutions.** If each `f i` has total
degree less than `d i`, the equations `x i ^ d i = f i (x)`, one for each of finitely many
variables, have finitely many solutions over every extension field. -/
theorem TauCeti.MvPolynomial.finite_setOf_forall_pow_eq_aeval [Field k] [Finite σ]
    {L : Type*} [Field L] [Algebra k L] {d : σ → ℕ} {f : σ → MvPolynomial σ k}
    (hf : ∀ i, (f i).totalDegree < d i) :
    {x : σ → L | ∀ i, x i ^ d i = aeval x (f i)}.Finite := by
  let := (exists_wellFoundedGT σ).choose
  have := (exists_wellFoundedGT σ).choose_spec
  set I := Ideal.span (Set.range fun i ↦ X i ^ d i - f i)
  have hdeg (i : σ) :
      MonomialOrder.degLex.degree (X i ^ d i - f i) = Finsupp.single i (d i) := by
    rw [MonomialOrder.degree_sub_of_lt, MonomialOrder.degree_X_pow]
    refine lt_of_not_ge fun h ↦ (hf i).not_ge ?_
    simpa using degLex_totalDegree_monotone h
  have : Module.Finite k (MvPolynomial σ k ⧸ I) :=
    (MonomialOrder.degLex.finite_quotient_iff_finite_standardMonomials I).2 <|
      MonomialOrder.degLex.finite_standardMonomials_of_forall_exists_degree_eq_single fun i ↦
        ⟨d i, X i ^ d i - f i, Ideal.subset_span ⟨i, rfl⟩, fun h ↦ ?_, hdeg i⟩
  · refine (I.finite_zeroLocus L).subset fun x hx ↦ ?_
    rw [zeroLocus_span]
    rintro _ ⟨i, rfl⟩
    simpa [sub_eq_zero] using hx i
  · have h0 := hdeg i
    rw [h, MonomialOrder.degree_zero, eq_comm, Finsupp.single_eq_zero] at h0
    exact (Nat.zero_le _).not_gt (h0 ▸ hf i)

section Examples

/-- The unit ideal meets all five conditions even for infinitely many variables and arbitrary
field extensions. The leading powers can all have exponent zero. -/
example [Field k] (m : MonomialOrder σ) (K : Type*) [Field K] [Algebra k K] :
    Module.Finite k (MvPolynomial σ k ⧸ (⊤ : Ideal (MvPolynomial σ k))) ∧
    m.standardMonomials (⊤ : Ideal (MvPolynomial σ k)) = ∅ ∧
    (∀ i : σ, ∃ p ∈ (⊤ : Ideal (MvPolynomial σ k)), p ≠ 0 ∧ m.degree p = Finsupp.single i 0) ∧
    (∀ i : σ, ∃ p : Polynomial k, p ≠ 0 ∧ p.toMvPolynomial i ∈ (⊤ : Ideal (MvPolynomial σ k))) ∧
    zeroLocus K (⊤ : Ideal (MvPolynomial σ k)) = ∅ := by
  exact ⟨inferInstance, m.standardMonomials_top,
    fun _ ↦ ⟨1, Submodule.mem_top, one_ne_zero, by simp⟩,
    fun _ ↦ ⟨1, one_ne_zero, Submodule.mem_top⟩, by simp⟩

end Examples
