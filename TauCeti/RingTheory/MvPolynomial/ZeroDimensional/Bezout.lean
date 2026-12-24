/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction
public import TauCeti.RingTheory.MvPolynomial.Initial.Ideal
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Multiplicity
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.RegularSequence
import TauCeti.RingTheory.MvPolynomial.Initial.RegularSequence
import TauCeti.RingTheory.MvPolynomial.Initial.StandardMonomials
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.RingTheory.MvPolynomial.ZeroLocus
import TauCeti.RingTheory.PowerSeries.InvOneSubPow
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Bézout's theorem for `n` equations in `n` unknowns

Let `k` be a field and `f₁, …, fₙ` polynomials in `n` variables, of total degrees `d₁, …, dₙ`. The
*leading form* of `fᵢ` is its homogeneous component of degree `dᵢ`. If the leading forms generate an
ideal with finite-dimensional quotient, then `k[x₁, …, xₙ] ⧸ (f₁, …, fₙ)` is finite-dimensional, of
dimension `d₁ ⋯ dₙ` (`MvPolynomial.finrank_quotient_eq_prod_totalDegree`). Over an algebraically
closed field this counts the common zeros of the `fᵢ` with multiplicity, and over any extension
field it bounds their number.

The hypothesis says that the system has no solutions at infinity, and it cannot be dropped: `xy - 1`
and `xy + y - 2` have the single common zero `(1, 1)`, not four, and both leading forms are `xy`.
Zero polynomials and constants are allowed: with a nonzero constant among the `fᵢ` both sides are
`0`, and a zero polynomial among them is excluded by the hypothesis unless another is a nonzero
constant. For `n = 0` both sides are `1`.

The variables and the equations are indexed by finite types `σ` and `ι` of the same cardinality.

## Main results

* `MvPolynomial.hilbertFunction_span_range_eq_coeff`: the Hilbert function of the quotient by `n`
  forms of degrees `dᵢ`, when it is finite-dimensional, is the coefficient sequence of
  `∏ᵢ (1 + X + ⋯ + X ^ (dᵢ - 1))`.
* `MvPolynomial.finrank_quotient_eq_prod_of_isHomogeneous`: such a quotient has dimension `∏ᵢ dᵢ`.
* `MvPolynomial.weightInitialIdeal_span_range_eq`: if the leading forms of the `fᵢ` have a
  finite-dimensional quotient, they generate the ideal of leading forms of `(f₁, …, fₙ)`.
* `MvPolynomial.finrank_quotient_eq_prod_totalDegree`: Bézout's theorem.
* `MvPolynomial.finsum_mem_pointMultiplicity_eq_prod_totalDegree`: over an algebraically closed
  field the multiplicities of the common zeros add up to `∏ᵢ dᵢ`.
* `MvPolynomial.finite_zeroLocus_and_ncard_le_prod_totalDegree`: over any extension field there are
  at most `∏ᵢ dᵢ` common zeros.

## Implementation notes

The leading forms are a regular sequence (`MvPolynomial.isRegular_of_finite_quotient`), which gives
their Hilbert function. Regularity also shows that they generate the ideal of all leading forms of
`(f₁, …, fₙ)` (`Ideal.weightInitialIdeal_ofList`, for the weight `1`), and passing to that ideal
does not change the dimension of the quotient (`Ideal.finrank_quotient_weightInitialIdeal`).

## References

* D. Cox, J. Little, D. O'Shea, *Using Algebraic Geometry*, 2nd ed., Springer GTM 185, 2005,
  Chapter 3, Theorem (5.5), p. 115.
-/

public section

open MvPolynomial

namespace MvPolynomial

variable {k σ ι : Type*} [Field k]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- If the Hilbert function of a homogeneous ideal `I` is the coefficient sequence of a
polynomial `q`, the dimension of the quotient by `I` is `q(1)`, the sum of the coefficients. -/
private theorem finrank_quotient_eq_eval_one [Finite σ] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) {q : Polynomial ℤ}
    (hq : ∀ s, (I.hilbertFunction s : ℤ) = q.coeff s) :
    (Module.finrank k (MvPolynomial σ k ⧸ I) : ℤ) = q.eval 1 := by
  classical
  let V := TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k) I
  have hV (s : ℕ) : (Module.finrank k (V s) : ℤ) = q.coeff s := by
    rw [← hq s, Ideal.hilbertFunction_def]
  have hfin : {s | V s ≠ ⊥}.Finite := by
    refine q.support.finite_toSet.subset fun s hs ↦ Polynomial.mem_support_iff.mpr ?_
    rw [← hV s, Nat.cast_ne_zero]
    exact Submodule.finrank_eq_zero.not.mpr hs
  have hsupp : (Function.support fun s ↦ Module.finrank k (V s)) ⊆ q.support := fun s hs ↦
    Polynomial.mem_support_iff.mpr (hV s ▸ Nat.cast_ne_zero.mpr hs)
  rw [← TauCeti.finsum_finrank_eq_finrank_of_isInternal
      (TauCeti.GradedAlgebra.isInternal_quotientPiece (homogeneousSubmodule σ k) I hI) hfin,
    finsum_eq_sum_of_support_subset _ hsupp, Polynomial.eval_eq_sum, Polynomial.sum_def]
  push_cast
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hV s, one_pow, mul_one]

variable {g : ι → MvPolynomial σ k} {d : ι → ℕ}

/-- A form of degree zero that is not zero generates the unit ideal. -/
private theorem span_range_eq_top_of_isHomogeneous_zero {i : ι} (hi : (g i).IsHomogeneous 0)
    (hi0 : g i ≠ 0) : Ideal.span (Set.range g) = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) ?_
  rw [hi.eq_C_constantCoeff] at hi0 ⊢
  exact (IsUnit.mk0 _ (C_ne_zero.mp hi0)).map C

variable [Fintype σ] [Fintype ι]

/-- Forms of positive degree, as many as there are variables, with a finite-dimensional quotient
are a weakly regular sequence in any order. -/
private theorem isWeaklyRegular_ofFn_of_finite_quotient (hcard : Fintype.card ι = Fintype.card σ)
    (hg : ∀ i, (g i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i)
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))]
    (e : Fin (Fintype.card ι) ≃ ι) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k) (List.ofFn (g ∘ e)) := by
  have hspan : Ideal.ofList (List.ofFn (g ∘ e)) = Ideal.span (Set.range g) := by
    rw [Ideal.ofList_ofFn, EquivLike.range_comp]
  have : Module.Finite k (MvPolynomial σ k ⧸ Ideal.ofList (List.ofFn (g ∘ e))) := by
    rwa [hspan]
  refine (isRegular_of_finite_quotient ?_ ?_).toIsWeaklyRegular
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨d (e i), hd _, hg _⟩
  · rw [List.length_ofFn, hcard]

/-- The Hilbert function of a complete intersection of forms of positive degree. -/
private theorem hilbertFunction_span_range_eq_coeff_of_pos
    (hcard : Fintype.card ι = Fintype.card σ)
    (hg : ∀ i, (g i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i)
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] (s : ℕ) :
    ((Ideal.span (Set.range g)).hilbertFunction s : ℤ) =
      (∏ i, ∑ j ∈ Finset.range (d i), Polynomial.X ^ j : Polynomial ℤ).coeff s := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  -- The Hilbert series of the quotient is `(1 - X)⁻ⁿ ∏ᵢ (1 - X ^ dᵢ)`.
  have h := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ)
    (homogeneousSubmodule σ k) (List.ofFn fun i ↦ (g (e i), d (e i)))
    (by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hg (e i))
    (by
      rw [List.map_ofFn]
      exact isWeaklyRegular_ofFn_of_finite_quotient hcard hg hd e)
  have hspan : Ideal.ofList ((List.ofFn fun i ↦ (g (e i), d (e i))).map Prod.fst) =
      Ideal.span (Set.range g) := by
    rw [List.map_ofFn, Ideal.ofList_ofFn]
    exact congrArg _ (EquivLike.range_comp g e)
  rw [hspan, List.map_ofFn, List.prod_ofFn] at h
  simp only [Function.comp_def, TauCeti.finrank_homogeneousSubmodule_eq_multichoose] at h
  rw [PowerSeries.mk_multichoose_eq_invOneSubPow,
    Equiv.prod_comp e fun i ↦ (1 - PowerSeries.X ^ d i : PowerSeries ℤ)] at h
  -- Cancel `(1 - X)ⁿ`, using that there are as many forms as variables.
  have hprod : ∏ i, (1 - PowerSeries.X ^ d i : PowerSeries ℤ) =
      (1 - PowerSeries.X) ^ Fintype.card σ *
        ∏ i, ∑ j ∈ Finset.range (d i), PowerSeries.X ^ j := by
    rw [← hcard, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ (mul_neg_geom_sum _ _).symm
  rw [hprod, ← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.val_inv,
    one_mul] at h
  have hs := congrArg (PowerSeries.coeff s) h
  rw [PowerSeries.coeff_mk, ← Ideal.hilbertFunction_def] at hs
  rw [hs, ← Polynomial.coeff_coe, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_prod, map_sum, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X]

/-- Forms of positive degree, as many as there are variables, with a finite-dimensional quotient:
the dimension of the quotient is the product of the degrees. -/
private theorem finrank_quotient_eq_prod_of_pos (hcard : Fintype.card ι = Fintype.card σ)
    (hg : ∀ i, (g i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i)
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] :
    Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range g)) = ∏ i, d i := by
  have h := finrank_quotient_eq_eval_one
    (Ideal.homogeneous_span _ _ (Set.forall_mem_range.mpr fun i ↦ ⟨d i, hg i⟩))
    (hilbertFunction_span_range_eq_coeff_of_pos hcard hg hd)
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum, ← Nat.cast_prod] using h

/-- Forms, as many as there are variables, with a finite-dimensional quotient: either one of them
is a nonzero constant, or all their degrees are positive. -/
private theorem exists_degree_eq_zero_and_ne_zero_or_forall_pos
    (hcard : Fintype.card ι = Fintype.card σ) (hg : ∀ i, (g i).IsHomogeneous (d i))
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] :
    (∃ i, d i = 0 ∧ g i ≠ 0) ∨ ∀ i, 0 < d i := by
  classical
  by_contra! h
  obtain ⟨h0, i₀, hi₀⟩ := h
  -- A form of degree zero then vanishes, so it is also a form of degree one and of degree two;
  -- the two choices give different products of degrees for the same quotient.
  have key (c : ℕ) (hc : 0 < c) :
      Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range g)) =
        ∏ i, if d i = 0 then c else d i := by
    refine finrank_quotient_eq_prod_of_pos hcard (fun i ↦ ?_) fun i ↦ ?_
    · split_ifs with hi
      · exact h0 i hi ▸ isHomogeneous_zero σ k c
      · exact hg i
    · split_ifs with hi
      · exact hc
      · exact Nat.pos_of_ne_zero hi
  refine ((key 1 one_pos).symm.trans (key 2 two_pos)).not_lt
    (Finset.prod_lt_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩)
  · split_ifs <;> omega
  · split_ifs <;> omega
  · simp [Nat.le_zero.mp hi₀]

/-- **The Hilbert function of a complete intersection.** Let `gᵢ` be forms of degrees `dᵢ` over a
field, as many as there are variables, whose quotient is finite-dimensional. The dimension of the
degree-`s` part of the quotient is the coefficient of `Xˢ` in
`∏ᵢ (1 + X + ⋯ + X ^ (dᵢ - 1))`. -/
theorem hilbertFunction_span_range_eq_coeff (hcard : Fintype.card ι = Fintype.card σ)
    (hg : ∀ i, (g i).IsHomogeneous (d i))
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] (s : ℕ) :
    ((Ideal.span (Set.range g)).hilbertFunction s : ℤ) =
      (∏ i, ∑ j ∈ Finset.range (d i), Polynomial.X ^ j : Polynomial ℤ).coeff s := by
  obtain ⟨i, hi, hi0⟩ | hd := exists_degree_eq_zero_and_ne_zero_or_forall_pos hcard hg
  · rw [span_range_eq_top_of_isHomogeneous_zero (hi ▸ hg i) hi0,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp
  · exact hilbertFunction_span_range_eq_coeff_of_pos hcard hg hd s

/-- **Bézout's theorem for forms.** Let `gᵢ` be forms of degrees `dᵢ` over a field, as many as there
are variables, whose quotient is finite-dimensional. The dimension of the quotient is `∏ᵢ dᵢ`. -/
theorem finrank_quotient_eq_prod_of_isHomogeneous (hcard : Fintype.card ι = Fintype.card σ)
    (hg : ∀ i, (g i).IsHomogeneous (d i))
    [Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range g))] :
    Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range g)) = ∏ i, d i := by
  obtain ⟨i, hi, hi0⟩ | hd := exists_degree_eq_zero_and_ne_zero_or_forall_pos hcard hg
  · rw [span_range_eq_top_of_isHomogeneous_zero (hi ▸ hg i) hi0,
      Finset.prod_eq_zero (Finset.mem_univ i) hi]
    have : Subsingleton (MvPolynomial σ k ⧸ (⊤ : Ideal (MvPolynomial σ k))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  · exact finrank_quotient_eq_prod_of_pos hcard hg hd

variable {f : ι → MvPolynomial σ k}

/-- Let `fᵢ` be polynomials over a field, as many as there are variables, whose leading forms have
a finite-dimensional quotient. The leading forms generate the ideal of leading forms of the ideal
generated by the `fᵢ`. -/
theorem weightInitialIdeal_span_range_eq (hcard : Fintype.card ι = Fintype.card σ)
    (hlead : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span
      (Set.range fun i ↦ homogeneousComponent (f i).totalDegree (f i)))) :
    (Ideal.span (Set.range f)).weightInitialIdeal (1 : σ → ℕ) =
      Ideal.span (Set.range fun i ↦ homogeneousComponent (f i).totalDegree (f i)) := by
  have hg (i : ι) : (homogeneousComponent (f i).totalDegree (f i)).IsHomogeneous
      (f i).totalDegree := homogeneousComponent_isHomogeneous _ _
  obtain ⟨i, hi, hi0⟩ | hd := exists_degree_eq_zero_and_ne_zero_or_forall_pos hcard hg
  · -- Some `f i` is a nonzero constant, and both ideals are the unit ideal.
    rw [span_range_eq_top_of_isHomogeneous_zero (g := f)
        ((totalDegree_zero_iff_isHomogeneous σ).mp hi) fun h ↦ hi0 (by rw [h, map_zero]),
      span_range_eq_top_of_isHomogeneous_zero
        (g := fun i ↦ homogeneousComponent (f i).totalDegree (f i)) (hi ▸ hg i) hi0]
    simp
  · -- Otherwise the leading forms are a regular sequence.
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hmap : (List.ofFn (f ∘ e)).map (weightInitialForm (1 : σ → ℕ)) =
        List.ofFn ((fun i ↦ homogeneousComponent (f i).totalDegree (f i)) ∘ e) := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun i ↦ weightInitialForm_one_weight _)
    have h := Ideal.weightInitialIdeal_ofList (w := (1 : σ → ℕ)) (fs := List.ofFn (f ∘ e))
      (hmap ▸ isWeaklyRegular_ofFn_of_finite_quotient hcard hg hd e)
    rwa [hmap, Ideal.ofList_ofFn, Ideal.ofList_ofFn, EquivLike.range_comp,
      EquivLike.range_comp] at h

/-- **Bézout's theorem for `n` equations in `n` unknowns.** Let `fᵢ` be polynomials over a field, as
many as there are variables, whose leading forms have a finite-dimensional quotient. The quotient by
the `fᵢ` is finite-dimensional, and its dimension is the product of the total degrees. -/
theorem finrank_quotient_eq_prod_totalDegree (hcard : Fintype.card ι = Fintype.card σ)
    (hlead : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span
      (Set.range fun i ↦ homogeneousComponent (f i).totalDegree (f i)))) :
    Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ∧
      Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) =
        ∏ i, (f i).totalDegree := by
  have h := weightInitialIdeal_span_range_eq hcard hlead
  constructor
  · rwa [← Ideal.finite_quotient_weightInitialIdeal_iff (w := (1 : σ → ℕ)), h]
  · rw [← Ideal.finrank_quotient_weightInitialIdeal _ (1 : σ → ℕ), h]
    exact finrank_quotient_eq_prod_of_isHomogeneous hcard fun i ↦
      homogeneousComponent_isHomogeneous _ _

/-- **Bézout's theorem, counting points with multiplicity.** Over an algebraically closed field, let
`fᵢ` be polynomials, as many as there are variables, whose leading forms have a finite-dimensional
quotient. The multiplicities of the common zeros of the `fᵢ` add up to the product of the total
degrees. -/
theorem finsum_mem_pointMultiplicity_eq_prod_totalDegree [IsAlgClosed k]
    (hcard : Fintype.card ι = Fintype.card σ)
    (hlead : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span
      (Set.range fun i ↦ homogeneousComponent (f i).totalDegree (f i)))) :
    ∑ᶠ a ∈ zeroLocus k (Ideal.span (Set.range f)),
        pointMultiplicity (Ideal.span (Set.range f)) a = ∏ i, (f i).totalDegree := by
  obtain ⟨_, h⟩ := finrank_quotient_eq_prod_totalDegree hcard hlead
  rw [finsum_mem_pointMultiplicity_eq_finrank, h]

/-- **The Bézout bound.** Let `fᵢ` be polynomials over a field, as many as there are variables,
whose leading forms have a finite-dimensional quotient. Over every extension field the `fᵢ` have
finitely many common zeros, at most the product of the total degrees. -/
theorem finite_zeroLocus_and_ncard_le_prod_totalDegree (K : Type*) [Field K] [Algebra k K]
    (hcard : Fintype.card ι = Fintype.card σ)
    (hlead : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span
      (Set.range fun i ↦ homogeneousComponent (f i).totalDegree (f i)))) :
    (zeroLocus K (Ideal.span (Set.range f))).Finite ∧
      (zeroLocus K (Ideal.span (Set.range f))).ncard ≤ ∏ i, (f i).totalDegree := by
  obtain ⟨_, h⟩ := finrank_quotient_eq_prod_totalDegree hcard hlead
  refine ⟨Ideal.finite_zeroLocus K _, ?_⟩
  rw [← h, ← Nat.card_coe_set_eq, Nat.card_congr (Ideal.zeroLocusEquivAlgHom _)]
  exact card_algHom_le_finrank k _ K

end MvPolynomial
