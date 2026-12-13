/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.ExtEuler.Betti
public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Idempotent.Matrix
public import TauCeti.Algebra.Category.GradedModuleCat.DualNumberResolution
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import TauCeti.RingTheory.TrivSqZeroExt

/-!
# The dual numbers with `ε` in degree one

Grade the dual numbers `A = k[ε]` with `ε` in degree one, the grading
`TauCeti.trivSqZeroExtGrading k k k` of the trivial square-zero extension `k ⊕ k`. The residue
module `S = A/(ε)` (`TauCeti.degreeOneDualNumberResidue`) is concentrated in degree zero, and
multiplication by `ε` gives the periodic graded projective resolution
(`TauCeti.degreeOneDualNumberResolution`)

```text
⋯ ⟶ A{2} --ε--> A{1} --ε--> A ⟶ S ⟶ 0
```

whose `n`th term `A{n}` is generated in internal degree `n`. So the resolution is linear
(`TauCeti.isLinear_degreeOneDualNumberResolution`), and in particular minimal. In the basis
`[A]` of `K₀^gr(proj A)` its Betti Poincaré series is `∑ₙ qⁿ tⁿ`: it is supported on the
diagonal and has infinitely many terms, and each coefficient is the class of a single term, so no
finite resolution is needed to define it. A definition read off a finite resolution would have no
value here: already the ungraded residue field has no finite projective resolution
(`TauCeti.not_admitsFiniteResolution_dualNumberResidue`).

In the bases `[A]` and `[S]` the graded Cartan matrix is the one-by-one matrix `1 + q`, because the
regular module has the graded composition factors `S` and `S{1}`; at `q = 1` it is the ungraded
Cartan matrix `2` of `TauCeti.cartanMatrix_dualNumber`. The alternating Euler identity
`C(q) · B(q, -1) = 1` of the graded Cartan map holds coefficientwise in `q`:
`(1 + q) · ∑ₙ (-q)ⁿ = 1` in `ℤ⟦q⟧`. Here `B(q, -1)` is a power series and not a polynomial, and at
`q = 1` the matrix `2` has no inverse over `ℤ` while `∑ₙ (-1)ⁿ` does not converge.

These are the dual-number checks of the Betti Poincaré series and of the Betti form of the
graded Cartan identity. With `ε` in degree two instead (`TauCeti.dualNumberIntegerGrade`), the
same periodic resolution has terms `A{2n}` (`TauCeti.dualNumberGradedResolution_termObj`),
generated in degree `2n` rather than `n`. Both are cases of
`TauCeti.dualNumberPeriodicResolution`.

## Main definitions

* `TauCeti.degreeOneDualNumberProjectiveBasis` and `TauCeti.degreeOneDualNumberResidueBasis`: the
  bases `[A]` of `K₀^gr(proj A)` and `[S]` of `G₀^gr(mod A)` over `ℤ[q,q⁻¹]`.

## Main results

* `TauCeti.bettiPoincarePowerSeries_degreeOneDualNumberResolution`: its Betti Poincaré series is
  `∑ₙ qⁿ tⁿ`.
* `TauCeti.gradedCartanMatrix_degreeOneDualNumber`: the graded Cartan matrix is `1 + q`.
* `gradedCartanMatrix_trunc_mul_diagonalBettiPoincarePowerSeries_eq_one_degreeOneDualNumber`, in
  the namespace `TauCeti`: the identity `C(q) · B(q, -1) = 1` in `ℤ⟦q⟧`, with `B(q, -1) = ∑ₙ (-q)ⁿ`.

## References

* A. Beilinson, V. Ginzburg and W. Soergel, "Koszul duality patterns in representation theory",
  *Journal of the AMS* 9 (1996), Sections 1.2 and 2.11, for linear resolutions and the
  identity between the Cartan matrix and the Poincaré series of the simple modules.
* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Section 2.5, for the periodic resolution of
  the residue field of the dual numbers.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory TrivSqZeroExt DualNumber LaurentPolynomial

universe u

section Field

variable (k : Type u) [Field k]

/-- The degree-zero piece is spanned by the idempotent `1`. -/
private theorem trivSqZeroExtGrading_zero_le_span :
    trivSqZeroExtGrading k k k 0 ≤
      Submodule.span k (Set.range fun _ : Unit => (1 : DualNumber k)) := by
  rw [Set.range_const, trivSqZeroExtGrading_zero_eq_span_one]

/-- The basis `[A]` of `K₀^gr(proj A)` over `ℤ[q,q⁻¹]`, for the dual numbers `A = k[ε]` with `ε`
in degree one. -/
def degreeOneDualNumberProjectiveBasis :
    Module.Basis Unit (LaurentPolynomial ℤ)
      (LaurentK0.{u} (gradedFiniteProjectiveModulesExactStructure (trivSqZeroExtGrading k k k))) :=
  gradedIdempotentProjectiveBasis (CompleteOrthogonalIdempotents.unique_iff.2 rfl)
    (fun _ => Ideal.isHomogeneous_span_singleton _ ⟨0, SetLike.one_mem_graded _⟩)
    (fun _ => trivSqZeroExtGrading_eq_bot_of_neg)
    (trivSqZeroExtGrading_zero_le_span k) (fun _ => one_ne_zero)

/-- The basis `[S]` of `G₀^gr(mod A)` over `ℤ[q,q⁻¹]` given by the graded residue field, for the
dual numbers `A = k[ε]` with `ε` in degree one. -/
def degreeOneDualNumberResidueBasis :
    Module.Basis Unit (LaurentPolynomial ℤ)
      (LaurentK0.{u} (gradedFiniteModulesExactStructure (trivSqZeroExtGrading k k k))) :=
  gradedIdempotentHeadBasis (fun _ => trivSqZeroExtGrading_eq_bot_of_neg)
    (CompleteOrthogonalIdempotents.unique_iff.2 rfl) (fun _ => SetLike.one_mem_graded _)
    (trivSqZeroExtGrading_zero_le_span k) (fun _ => one_ne_zero)

/-- The vector of `TauCeti.degreeOneDualNumberProjectiveBasis` is the class `[A]` of the regular
module, as the graded ideal generated by `1`. -/
@[simp]
theorem degreeOneDualNumberProjectiveBasis_apply (i : Unit) :
    degreeOneDualNumberProjectiveBasis k i =
      LaurentK0.of.{u} (gradedFiniteProjectiveModulesExactStructure (trivSqZeroExtGrading k k k))
        ⟨GradedModuleCat.ofIdeal (trivSqZeroExtGrading k k k) (Ideal.span {1})
            (Ideal.isHomogeneous_span_singleton _ ⟨0, SetLike.one_mem_graded _⟩),
          gradedFiniteProjectiveModules_ofIdeal_span_singleton IsIdempotentElem.one
            (Ideal.isHomogeneous_span_singleton _ ⟨0, SetLike.one_mem_graded _⟩)⟩ := by
  rw [degreeOneDualNumberProjectiveBasis, gradedIdempotentProjectiveBasis_apply]

/-- The vector of `TauCeti.degreeOneDualNumberResidueBasis` is the class `[S]` of the graded
residue field. -/
@[simp]
theorem degreeOneDualNumberResidueBasis_apply (i : Unit) :
    degreeOneDualNumberResidueBasis k i =
      LaurentK0.of.{u} (gradedFiniteModulesExactStructure (trivSqZeroExtGrading k k k))
        ⟨degreeOneDualNumberResidue k, gradedFiniteModules_gradedPositiveMulQuotient _ _⟩ := by
  rw [degreeOneDualNumberResidueBasis, gradedIdempotentHeadBasis_apply]

/-! ### The Betti Poincaré series -/

/-- **The Betti Poincaré series of the residue field is `∑ₙ qⁿ tⁿ`**, for the dual numbers with
`ε` in degree one, in the basis `[A]`. Its support is the diagonal, and it has infinitely many
terms. -/
theorem bettiPoincarePowerSeries_degreeOneDualNumberResolution (i : Unit) :
    (degreeOneDualNumberResolution k).bettiPoincarePowerSeries
        (degreeOneDualNumberProjectiveBasis k) i =
      PowerSeries.mk fun n => T (n : ℤ) := by
  -- the regular module is the graded ideal generated by `1`
  let e : GradedModuleCat.regular (𝒜 := trivSqZeroExtGrading k k k) ≅
      GradedModuleCat.ofIdeal (trivSqZeroExtGrading k k k) (Ideal.span {1})
        (Ideal.isHomogeneous_span_singleton _ ⟨0, SetLike.one_mem_graded _⟩) :=
    GradedModuleCat.isoMk (LinearEquiv.ofTop _ Ideal.span_singleton_one).symm fun p x => by
      rw [GradedModuleCat.mem_ofIdeal_piece_iff, GradedModuleCat.regular_grading_piece,
        LinearEquiv.coe_ofTop_symm_apply]
  ext n : 1
  rw [GradedProjectiveResolution.coeff_bettiPoincarePowerSeries_of_iso_shiftObj _ _
    (degreeOneDualNumberProjectiveBasis_apply k ())
    (eqToIso (degreeOneDualNumberResolution_termObj k n) ≪≫
      (GradedModuleCat.shiftFunctor (n : ℤ)).mapIso e) i, PowerSeries.coeff_mk]
  simp

/-! ### The graded Cartan matrix -/

/-- The degree-`p` piece of the dual numbers is one-dimensional in degrees `0` and `1`, and zero
otherwise. -/
private theorem finrank_trivSqZeroExtGrading_dualNumber (p : ℤ) :
    (Module.finrank k (trivSqZeroExtGrading k k k p) : ℤ) =
      (1 + T 1 : LaurentPolynomial ℤ).coeff p := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one, T_apply]
  rcases eq_or_ne p 0 with rfl | h0
  · simp [(trivSqZeroExtGradingZeroEquiv k k k).finrank_eq]
  rcases eq_or_ne p 1 with rfl | h1
  · simp [(trivSqZeroExtGradingOneEquiv k k k).finrank_eq]
  rw [trivSqZeroExtGrading_eq_bot h0 h1, finrank_bot]
  simp [h0, Ne.symm h1]

/-- **The graded Cartan matrix of the dual numbers with `ε` in degree one is `1 + q`**, in the
bases `[A]` and `[S]`: the regular module has the graded composition factors `S` and `S{1}`. At
`q = 1` this is the ungraded Cartan matrix `2` of `TauCeti.cartanMatrix_dualNumber`. -/
@[simp]
theorem gradedCartanMatrix_degreeOneDualNumber :
    gradedCartanMatrix (trivSqZeroExtGrading k k k) (degreeOneDualNumberProjectiveBasis k)
        (degreeOneDualNumberResidueBasis k) =
      Matrix.of fun _ _ : Unit => (1 + T 1 : LaurentPolynomial ℤ) := by
  ext i j p
  rw [degreeOneDualNumberProjectiveBasis, degreeOneDualNumberResidueBasis,
    coeff_gradedCartanMatrix_gradedIdempotentProjectiveBasis, Matrix.of_apply]
  have htop : cornerSubmodule k (1 : DualNumber k) 1 = ⊤ :=
    eq_top_iff.2 fun x _ => by simpa using mul_mul_mem_cornerSubmodule k 1 1 x
  rw [htop, top_inf_eq, finrank_trivSqZeroExtGrading_dualNumber]

/-! ### The Cartan–Betti identity -/

/-- **The Betti form of the graded Cartan identity for the dual numbers.** With `ε` in degree
one, the graded Cartan matrix `1 + q`, truncated into `ℤ⟦q⟧`, times the Betti Poincaré series
of the residue field evaluated at `t = -1`, the series `∑ₙ (-q)ⁿ` read off its diagonal, is `1`.
This is `TauCeti.gradedCartanMatrix_trunc_mul_diagonalBettiPoincarePowerSeries_eq_one` for the
linear periodic resolution (`TauCeti.isLinear_degreeOneDualNumberResolution`); by
`TauCeti.gradedCartanMatrix_degreeOneDualNumber` and
`TauCeti.bettiPoincarePowerSeries_degreeOneDualNumberResolution` it reads
`(1 + q) · ∑ₙ (-q)ⁿ = 1` in `ℤ⟦q⟧`. -/
theorem gradedCartanMatrix_trunc_mul_diagonalBettiPoincarePowerSeries_eq_one_degreeOneDualNumber :
    (gradedCartanMatrix (trivSqZeroExtGrading k k k) (degreeOneDualNumberProjectiveBasis k)
          (degreeOneDualNumberResidueBasis k)).map (fun p ↦ (p.trunc : PowerSeries ℤ)) *
        Matrix.of (fun i j : Unit ↦ PowerSeries.rescale (-1 : ℤ) (PowerSeries.mk fun n ↦
          (PowerSeries.coeff n (bettiPoincarePowerSeriesMatrix
            (fun _ : Unit ↦ degreeOneDualNumberResolution k)
            (degreeOneDualNumberProjectiveBasis k) i j)).coeff n)) = 1 := by
  have := hasExt_of_enoughProjectives.{u} (GradedModuleCat.{u} (trivSqZeroExtGrading k k k))
  have hneg : ∀ p < 0, trivSqZeroExtGrading k k k p = ⊥ :=
    fun _ => trivSqZeroExtGrading_eq_bot_of_neg
  have he : CompleteOrthogonalIdempotents fun _ : Unit => (1 : DualNumber k) :=
    CompleteOrthogonalIdempotents.unique_iff.2 rfl
  have he₀ : ∀ _ : Unit, (1 : DualNumber k) ∈ trivSqZeroExtGrading k k k 0 :=
    fun _ => SetLike.one_mem_graded _
  -- the residue basis is the simple-class basis of the general theorem
  have hself (i : Unit) : (degreeOneDualNumberResidue k).smulGradedDimension 1 ≠ 0 := by
    refine ne_of_eq_of_ne ?_ one_ne_zero
    simpa using smulGradedDimension_gradedIdempotentHead hneg he.toOrthogonalIdempotents he₀
      (trivSqZeroExtGrading_zero_le_span k) i i one_ne_zero
  have hS := isExhaustiveGradedSimpleFamily_gradedIdempotentHead (hcomplete := he) hneg he₀
    (trivSqZeroExtGrading_zero_le_span k)
  have hb : degreeOneDualNumberResidueBasis k = gradedSimpleClassBasisOfNeZero _
      (fun _ => IsIdempotentElem.one) he₀ Subsingleton.pairwise hself
      hS :=
    Module.Basis.eq_of_apply_eq fun i => by
      rw [degreeOneDualNumberResidueBasis_apply, gradedSimpleClassBasisOfNeZero_apply]
  rw [hb]
  exact gradedCartanMatrix_trunc_mul_diagonalBettiPoincarePowerSeries_eq_one _ _ he₀
    (fun _ => Ideal.isHomogeneous_span_singleton _ ⟨0, SetLike.one_mem_graded _⟩) _ hself hS _
    (degreeOneDualNumberProjectiveBasis_apply k) _
    (fun _ => isLinear_degreeOneDualNumberResolution k) hneg
    (fun _ _ hp => gradedPositiveMulQuotient_piece_eq_bot hneg IsIdempotentElem.one _ hp)

end Field

end TauCeti
