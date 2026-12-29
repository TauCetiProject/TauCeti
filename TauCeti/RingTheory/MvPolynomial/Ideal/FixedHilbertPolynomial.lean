/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.RingTheory.MvPolynomial.Ideal.Monomial
public import TauCeti.RingTheory.MvPolynomial.Ideal.IrrelevantSaturated
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Order.Filter.Finite
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Data.Finsupp.MonomialOrder.Basic
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.MvPolynomial.Homogeneous.CoefficientMap
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPolynomial.Groebner.RegularCoordinate
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous

/-!
# Saturated ideals with fixed Hilbert polynomial

The saturated monomial ideals in finitely many variables with a fixed Hilbert polynomial form
a finite set. The monomials outside any ideal form a lower set for divisibility. The lower sets
are well-quasi-ordered by inclusion, so any infinite sequence of monomial ideals has a pair
comparable by reverse inclusion. For saturated monomial ideals with the same Hilbert polynomial,
inclusion forces equality: the ideal slices agree in all sufficiently large degrees by counting,
and saturation makes those slices determine the original ideal.

For saturated homogeneous ideals with a fixed Hilbert polynomial in finitely many variables,
the bounds on the Hilbert function and the generator degrees are independent of the field.
Over an infinite field, choose a linear coordinate
acting injectively on the quotient and refine a monomial
order by the weight which counts all other variables. In a homogeneous form, a term of highest
such weight has least exponent in that coordinate, so cancellation passes to the ideal of
leading terms. The exponent set of a saturated monomial ideal determines its saturation,
Hilbert function and generating degrees over any field. Thus the bounds can be chosen using
only the monomial ideals over `ℚ`. Scalar extension to an infinite field gives the same
bounds over an arbitrary field. Above the generation bound, the degree piece determines
containment in any saturated ideal.

`Ideal.exists_eq_span_and_hilbertFunction_eq_of_isIrrelevantSaturated` gives one degree bound for
both generation and agreement with the Hilbert polynomial.

## References

* D. Maclagan, *Antichains of monomial ideals are finite*, Proc. Amer. Math. Soc. 129 (2001),
  1609–1615.
* D. Bayer and M. Stillman, *A criterion for detecting m-regularity*, Invent. Math. 87 (1987),
  1–11, §2, for the passage of a regular coordinate to an ideal of leading terms.
-/

public section

open Filter Finset Finsupp MvPolynomial
open scoped Matrix

namespace Ideal

section Field

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ k : Type*} [Field k] {I J : Ideal (MvPolynomial σ k)}

/-- An inclusion of a saturated ideal into a homogeneous ideal is an equality if their Hilbert
functions agree in arbitrarily large degrees. -/
theorem IsHomogeneous.eq_of_le_of_frequently_hilbertFunction_eq [Finite σ]
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ k)) (hs : I.IsIrrelevantSaturated) (hIJ : I ≤ J)
    (h : ∃ᶠ d in atTop, I.hilbertFunction d = J.hilbertFunction d) : I = J := by
  refine hIJ.antisymm (hJ.le_iff_forall_homogeneous.2 ?_)
  rintro p ⟨n, hpn⟩ hp
  obtain ⟨m, hm, he⟩ := frequently_atTop.1 h n
  refine isIrrelevantSaturated_iff.1 hs _ fun i ↦ ⟨m - n, ?_⟩
  have hp' : (X i ^ (m - n) * p).IsHomogeneous m := by
    simpa only [one_mul, Nat.sub_add_cancel hm] using ((isHomogeneous_X k i).pow (m - n)).mul hpn
  exact mem_of_le_of_hilbertFunction_eq_of_isHomogeneous hIJ he hp' (J.mul_mem_left _ hp)

/-- There are finitely many saturated monomial ideals of a given Hilbert polynomial. -/
theorem finite_setOf_isMonomial_isIrrelevantSaturated_hilbertPolynomial [Finite σ]
    (P : Polynomial ℚ) :
    {I : Ideal (MvPolynomial σ k) | I.IsMonomial ∧ I.IsIrrelevantSaturated ∧
      ∀ᶠ d in atTop, (I.hilbertFunction d : ℚ) = P.eval (d : ℚ)}.Finite := by
  let S := {I : Ideal (MvPolynomial σ k) | I.IsMonomial ∧ I.IsIrrelevantSaturated ∧
    ∀ᶠ d in atTop, (I.hilbertFunction d : ℚ) = P.eval (d : ℚ)}
  have hanti : IsAntichain (· ≥ ·) S := by
    intro I hI J hJ hne hle
    have hh : ∀ᶠ d in atTop, J.hilbertFunction d = I.hilbertFunction d := by
      filter_upwards [hJ.2.2, hI.2.2] with d hj hi
      exact_mod_cast hj.trans hi.symm
    exact hne (hI.1.isHomogeneous.eq_of_le_of_frequently_hilbertFunction_eq hJ.2.1 hle
      hh.frequently).symm
  exact hanti.finite_of_partiallyWellOrderedOn (Set.partiallyWellOrderedOn_iff_exists_lt.2
    fun f hf ↦ exists_lt_ge_of_isMonomial f fun n ↦ (hf n).1)

private theorem exists_monomial_degree_bounds [Finite σ]
    (P : Polynomial ℚ) :
    ∃ N : ℕ, ∀ (I : Ideal (MvPolynomial σ ℚ)), I.IsMonomial → I.IsIrrelevantSaturated →
      (∀ᶠ d in atTop, (I.hilbertFunction d : ℚ) = P.eval (d : ℚ)) →
      I = span ((fun u ↦ monomial u (1 : ℚ)) '' {u | monomial u 1 ∈ I ∧ u.degree ≤ N}) ∧
        ∀ d ≥ N, (I.hilbertFunction d : ℚ) = P.eval (d : ℚ) := by
  let S := {I : Ideal (MvPolynomial σ ℚ) | I.IsMonomial ∧ I.IsIrrelevantSaturated ∧
    ∀ᶠ d in atTop, (I.hilbertFunction d : ℚ) = P.eval (d : ℚ)}
  have hS : S.Finite := finite_setOf_isMonomial_isIrrelevantSaturated_hilbertPolynomial P
  have h : ∀ᶠ n : ℕ in atTop, ∀ I ∈ S,
      I = span ((fun u ↦ monomial u (1 : ℚ)) '' {u | monomial u 1 ∈ I ∧ u.degree ≤ n}) ∧
        (I.hilbertFunction n : ℚ) = P.eval (n : ℚ) := hS.eventually_all.2 fun I hI ↦ by
    obtain ⟨N, hN⟩ := hI.1.exists_eq_span_degree_le
    filter_upwards [eventually_ge_atTop N, hI.2.2] with n hn hP
    refine ⟨le_antisymm ?_ (span_le.2 ?_), hP⟩
    · exact hN.le.trans (span_mono (Set.image_mono fun u hu ↦ ⟨hu.1, hu.2.trans hn⟩))
    · rintro _ ⟨u, hu, rfl⟩
      exact hu.1
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact ⟨N, fun I hI hs hP ↦ ⟨(hN N le_rfl I ⟨hI, hs, hP⟩).1,
    fun d hd ↦ (hN d hd I ⟨hI, hs, hP⟩).2⟩⟩

/-- Realize the exponent set over the rational field, preserving saturation and all counts. -/
private theorem exists_rat_model_of_isMonomial [Finite σ] (hI : I.IsMonomial)
    (hs : I.IsIrrelevantSaturated) :
    ∃ J : Ideal (MvPolynomial σ ℚ), J.IsMonomial ∧ J.IsIrrelevantSaturated ∧
      (∀ u, monomial u (1 : ℚ) ∈ J ↔ monomial u (1 : k) ∈ I) ∧
      ∀ d, J.hilbertFunction d = I.hilbertFunction d := by
  classical
  let := Fintype.ofFinite σ
  let D : Set (σ →₀ ℕ) := {u | monomial u (1 : k) ∈ I}
  let J : Ideal (MvPolynomial σ ℚ) := span ((fun u ↦ monomial u 1) '' D)
  have hJ : J.IsMonomial := isMonomial_span_monomial D
  have hm (u : σ →₀ ℕ) : monomial u (1 : ℚ) ∈ J ↔ monomial u (1 : k) ∈ I := by
    calc
      monomial u (1 : ℚ) ∈ J ↔ ∃ v ∈ D, v ≤ u :=
        monomial_one_mem_ideal_span_monomial_image_iff D u
      _ ↔ monomial u (1 : k) ∈ I := by
        have h := monomial_one_mem_ideal_span_monomial_image_iff (R := k) D u
        rw [← hI.eq_span] at h
        exact h.symm
  refine ⟨J, hJ, ?_, hm, ?_⟩
  · refine isIrrelevantSaturated_iff.2 fun p hp ↦ hJ.mem_iff.2 fun u hu ↦ ?_
    refine (hm u).2 (isIrrelevantSaturated_iff.1 hs _ fun i ↦ ?_)
    obtain ⟨n, hn⟩ := hp i
    have hsupport : single i n + u ∈ (X i ^ n * p).support := by
      rw [MvPolynomial.mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.1 hu
    exact ⟨n, by simpa only [monomial_single_add] using (hm _).1 (hJ.monomial_mem hn hsupport)⟩
  · intro d
    have hcount : J.monomialsOfDegree d = I.monomialsOfDegree d := by
      ext u
      simp only [mem_monomialsOfDegree, hm]
    rw [hI.hilbertFunction_eq, hJ.hilbertFunction_eq, hcount]

private theorem eq_span_monomial_degree_le_of_rat_model {J : Ideal (MvPolynomial σ ℚ)}
    (hI : I.IsMonomial) {N : ℕ} (hm : ∀ u, monomial u (1 : ℚ) ∈ J ↔ monomial u (1 : k) ∈ I)
    (hJ : J = span ((fun u ↦ monomial u (1 : ℚ)) ''
      {u | monomial u 1 ∈ J ∧ u.degree ≤ N})) :
    I = span ((fun u ↦ monomial u (1 : k)) '' {u | monomial u 1 ∈ I ∧ u.degree ≤ N}) := by
  refine le_antisymm (hI.le_iff.2 fun u hu ↦ ?_) (span_le.2 ?_)
  · have huJ := (hm u).2 hu
    rw [hJ, monomial_one_mem_ideal_span_monomial_image_iff] at huJ
    obtain ⟨v, ⟨hv, hd⟩, hvu⟩ := huJ
    exact (monomial_one_mem_ideal_span_monomial_image_iff _ _).2 ⟨v, ⟨(hm v).1 hv, hd⟩, hvu⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact hu.1

end Field

end Ideal

namespace MonomialOrder

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

universe u

variable {σ : Type u} {k : Type*} [Field k] {I : Ideal (MvPolynomial σ k)}

private theorem exists_isIrrelevantSaturated_span_leadingTerm (i : σ)
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hi : ∀ f : MvPolynomial σ k, X i * f ∈ I → f ∈ I) :
    ∃ n : MonomialOrder.{u, u} σ,
      let J := Ideal.span (n.leadingTerm '' (I : Set (MvPolynomial σ k)))
      J.IsMonomial ∧ J.IsIrrelevantSaturated ∧ ∀ d, J.hilbertFunction d = I.hilbertFunction d := by
  classical
  obtain ⟨m⟩ : Nonempty (MonomialOrder.{u, u} σ) := MonomialOrder.nonempty_of_small
  let n := m.weightRefinement (Function.update (1 : σ → ℕ) i 0)
  exact ⟨n, n.isMonomial_span_leadingTerm _, Ideal.isIrrelevantSaturated_of_X_mul_mem i
    (mem_span_leadingTerm_weightRefinement_update_zero_of_X_mul_mem m 1 i (by simp)
      (Ideal.isHomogeneous_weightedHomogeneousSubmodule_one_iff.2 hI) hi),
    n.hilbertFunction_span_leadingTerm hI⟩

end MonomialOrder

namespace Ideal

attribute [local instance] MvPolynomial.gradedAlgebra

universe v

variable {σ k : Type*} [Finite σ] [Field k]

private theorem exists_comap_regular_coordinate [Infinite k] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (hs : I.IsIrrelevantSaturated) (ht : I ≠ ⊤) :
    ∃ (i : σ) (e : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k),
      (∀ n p, p.IsHomogeneous n → (e p).IsHomogeneous n) ∧
      let J := I.comap (e : MvPolynomial σ k →+* MvPolynomial σ k)
      J.IsHomogeneous (homogeneousSubmodule σ k) ∧
        (∀ p, X i * p ∈ J → p ∈ J) ∧ ∀ n, J.hilbertFunction n = I.hilbertFunction n := by
  classical
  let := Fintype.ofFinite σ
  obtain ⟨l, hl, hl0, hreg⟩ := hs.exists_isHomogeneous_one_forall_mem_of_mul_mem ht
  obtain ⟨i, _⟩ := hl.exists_coeff_single_ne_zero hl0
  obtain ⟨M, he⟩ := hl.exists_linearSubst_X_eq hl0 i
  let e := linearSubstAlgEquiv M
  have hgrade (n : ℕ) (p : MvPolynomial σ k) (hp : p.IsHomogeneous n) : (e p).IsHomogeneous n := by
    simpa only [e, linearSubstAlgEquiv_apply] using hp.linearSubst M.val
  let J := I.comap (linearSubst M.val : MvPolynomial σ k →+* MvPolynomial σ k)
  have hsubst : M.valᵀ.polynomialActionGraded.toRingHom =
      (linearSubst M.val : MvPolynomial σ k →+* MvPolynomial σ k) := by
    refine RingHom.ext fun p ↦ ?_
    simp only [GradedRingHom.coe_toRingHom, RingHom.coe_coe, Matrix.polynomialActionGraded_apply,
      TauCeti.polynomialAction_eq_linearSubst_transpose, Matrix.transpose_transpose]
  have hJ : J.IsHomogeneous (homogeneousSubmodule σ k) := by
    have hcomap := (HomogeneousIdeal.comap M.valᵀ.polynomialActionGraded ⟨I, hI⟩).isHomogeneous
    rw [HomogeneousIdeal.toIdeal_comap, GradedRingHom.toRingHom_eq_toRingHom, hsubst] at hcomap
    exact hcomap
  have hx (f : MvPolynomial σ k) (hf : X i * f ∈ J) : f ∈ J := by
    have hf' := Ideal.mem_comap.1 hf
    refine Ideal.mem_comap.2 ?_
    rw [RingHom.coe_coe, map_mul, he] at hf'
    rw [RingHom.coe_coe]
    exact hreg _ hf'
  refine ⟨i, e, hgrade, ?_⟩
  have heHom : (e : MvPolynomial σ k →+* MvPolynomial σ k) =
      (linearSubst M.val : MvPolynomial σ k →+* MvPolynomial σ k) :=
    RingHom.ext fun p ↦ by simp only [e, RingHom.coe_coe, linearSubstAlgEquiv_apply]
  rw [heHom]
  exact ⟨hJ, hx, hilbertFunction_comap_linearSubst I M⟩

/-- Over an infinite field, regular coordinates give a saturated monomial model whose
Hilbert function agrees and whose generation bounds apply to the original ideal. -/
private theorem exists_monomial_model_of_infinite [Infinite k] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (hs : I.IsIrrelevantSaturated) :
    ∃ H : Ideal (MvPolynomial σ k), H.IsMonomial ∧ H.IsIrrelevantSaturated ∧
      (∀ d, H.hilbertFunction d = I.hilbertFunction d) ∧
      ∀ N, H = span ((fun u ↦ monomial u (1 : k)) ''
        {u | monomial u 1 ∈ H ∧ u.degree ≤ N}) →
        I = span {p | p ∈ I ∧ ∃ n ≤ N, p.IsHomogeneous n} := by
  by_cases ht : I = ⊤
  · subst I
    refine ⟨⊤, isMonomial_top, hs, fun _ ↦ rfl, fun N _ ↦ ?_⟩
    rw [eq_comm, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨Submodule.mem_top, 0, Nat.zero_le _, isHomogeneous_one σ k⟩
  obtain ⟨i, e, hgrade, hJ, hx, hH⟩ := exists_comap_regular_coordinate hI hs ht
  let J := I.comap (e : MvPolynomial σ k →+* MvPolynomial σ k)
  obtain ⟨n, hmon, hsat, he⟩ := MonomialOrder.exists_isIrrelevantSaturated_span_leadingTerm i hJ hx
  let H := span (n.leadingTerm '' (J : Set (MvPolynomial σ k)))
  refine ⟨H, hmon, hsat, fun d ↦ (he d).trans (hH d), fun N hN ↦ ?_⟩
  have hspan := n.eq_span_isWeightedHomogeneous_of_span_leadingTerm
    (isHomogeneous_weightedHomogeneousSubmodule_one_iff.2 hJ) (N := N)
    (by simpa only [Pi.one_def, ← degree_eq_weight_one] using hN)
  have hIMap : I = J.map (e : MvPolynomial σ k →+* MvPolynomial σ k) :=
    (map_comap_of_surjective _ e.surjective _).symm
  refine le_antisymm (hIMap.le.trans ?_) (span_le.2 fun p hp ↦ hp.1)
  refine (map_mono hspan.le).trans ?_
  rw [map_span]
  refine span_mono ?_
  rintro _ ⟨q, ⟨hq, t, ht, hqt⟩, rfl⟩
  exact ⟨hq, t, ht, hgrade t q hqt⟩

/-- For a fixed Hilbert polynomial, one degree bound works over every coefficient field for
both homogeneous generation of saturated ideals and agreement with the Hilbert polynomial. -/
theorem exists_eq_span_and_hilbertFunction_eq_of_isIrrelevantSaturated (P : Polynomial ℚ) :
    ∃ N : ℕ, ∀ (k : Type v) [Field k] (I : Ideal (MvPolynomial σ k)),
      I.IsHomogeneous (homogeneousSubmodule σ k) → I.IsIrrelevantSaturated →
      (∀ᶠ d in atTop, (I.hilbertFunction d : ℚ) = P.eval (d : ℚ)) →
      I = span {p | p ∈ I ∧ ∃ n ≤ N, p.IsHomogeneous n} ∧
        ∀ d ≥ N, (I.hilbertFunction d : ℚ) = P.eval (d : ℚ) := by
  obtain ⟨N, hN⟩ := exists_monomial_degree_bounds (σ := σ) P
  refine ⟨N, fun k _ I hI hs hP ↦ ?_⟩
  let K := FractionRing (Polynomial k)
  have : Infinite K := Infinite.of_injective _ (IsFractionRing.injective (Polynomial k) K)
  let J := I.map (MvPolynomial.map (algebraMap k K))
  have he (d : ℕ) : J.hilbertFunction d = I.hilbertFunction d :=
    hilbertFunction_map_map_algebraMap I d
  have hJ : J.IsHomogeneous (homogeneousSubmodule σ K) := hI.map_mvPolynomialMap (algebraMap k K)
  have hsJ : J.IsIrrelevantSaturated := hs.map_map_algebraMap (S := K)
  obtain ⟨H, hmon, hsat, hH, hgen⟩ := exists_monomial_model_of_infinite hJ hsJ
  obtain ⟨J₀, hmon₀, hsat₀, hm, hH₀⟩ := exists_rat_model_of_isMonomial (k := K) hmon hsat
  have he₀ (d : ℕ) : J₀.hilbertFunction d = I.hilbertFunction d :=
    (hH₀ d).trans ((hH d).trans (he d))
  have hP₀ : ∀ᶠ d in atTop, (J₀.hilbertFunction d : ℚ) = P.eval (d : ℚ) :=
    hP.mono fun d hd ↦ by rwa [he₀ d]
  obtain ⟨hspan, hpost⟩ := hN J₀ hmon₀ hsat₀ hP₀
  refine ⟨eq_span_homogeneous_degree_le_of_map_map_algebraMap (K := K) (N := N) I ?_,
    fun d hd ↦ by simpa only [he₀ d] using hpost d hd⟩
  exact hgen N (eq_span_monomial_degree_le_of_rat_model hmon hm hspan)

/-- For a fixed Hilbert polynomial `P`, there is a degree `N` that works over every field for
every saturated homogeneous ideal `I` with polynomial `P`. For each `d ≥ N`, the quotient piece
in degree `d` has dimension `P(d)`, and containment in any saturated ideal `J` is equivalent to
membership in `J` of every degree-`d` form in `I`. Thus two saturated homogeneous ideals in this
family are equal if their degree-`d` pieces agree. -/
theorem exists_hilbertFunction_eq_and_le_iff_of_isIrrelevantSaturated (P : Polynomial ℚ) :
    ∃ N : ℕ, ∀ (k : Type v) [Field k] (I : Ideal (MvPolynomial σ k)),
      I.IsHomogeneous (homogeneousSubmodule σ k) → I.IsIrrelevantSaturated →
      (∀ᶠ d in atTop, (I.hilbertFunction d : ℚ) = P.eval (d : ℚ)) →
      ∀ d ≥ N, (I.hilbertFunction d : ℚ) = P.eval (d : ℚ) ∧
        ∀ J : Ideal (MvPolynomial σ k), J.IsIrrelevantSaturated →
          (I ≤ J ↔ ∀ p ∈ I, p.IsHomogeneous d → p ∈ J) := by
  obtain ⟨N, hN⟩ := exists_eq_span_and_hilbertFunction_eq_of_isIrrelevantSaturated (σ := σ) P
  refine ⟨N, fun k _ I hI hs hP d hd ↦ ?_⟩
  obtain ⟨hspan, hpost⟩ := hN k I hI hs hP
  exact ⟨hpost d hd, fun _ hJ ↦
    ⟨fun h _ hp _ ↦ h hp, le_of_forall_isHomogeneous_mem hspan hJ hd⟩⟩

/-- For a fixed Hilbert polynomial there is a degree `N`, independent of the field, such that
for each `d ≥ N` two saturated homogeneous ideals over that field with that polynomial are
equal if and only if they contain the same forms of degree `d`. -/
theorem exists_eq_iff_forall_isHomogeneous_mem_iff_of_isIrrelevantSaturated (P : Polynomial ℚ) :
    ∃ N : ℕ, ∀ (k : Type v) [Field k] (I J : Ideal (MvPolynomial σ k)),
      I.IsHomogeneous (homogeneousSubmodule σ k) → J.IsHomogeneous (homogeneousSubmodule σ k) →
      I.IsIrrelevantSaturated → J.IsIrrelevantSaturated →
      (∀ᶠ d in atTop, (I.hilbertFunction d : ℚ) = P.eval (d : ℚ)) →
      (∀ᶠ d in atTop, (J.hilbertFunction d : ℚ) = P.eval (d : ℚ)) →
      ∀ d ≥ N, I = J ↔ ∀ p, p.IsHomogeneous d → (p ∈ I ↔ p ∈ J) := by
  obtain ⟨N, hN⟩ := exists_hilbertFunction_eq_and_le_iff_of_isIrrelevantSaturated (σ := σ) P
  refine ⟨N, fun k _ I J hI hJ hsI hsJ hPI hPJ d hd ↦ ⟨fun e ↦ e ▸ fun _ _ ↦ Iff.rfl, ?_⟩⟩
  intro h
  exact le_antisymm ((hN k I hI hsI hPI d hd).2 J hsJ |>.2 fun p hp hpd ↦ (h p hpd).1 hp)
    ((hN k J hJ hsJ hPJ d hd).2 I hsI |>.2 fun p hp hpd ↦ (h p hpd).2 hp)

end Ideal
