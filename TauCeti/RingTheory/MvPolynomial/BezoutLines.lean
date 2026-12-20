/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.LinearAlgebra.AffineSpace.Transverse
import TauCeti.RingTheory.MvPolynomial.Evaluation.Span
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The Bézout bound for lines

Two polynomials `P, Q` in three variables over an infinite field `K` without a common factor of
positive degree have at most `deg P · deg Q` common lines: at most that many lines of `K³` lie in
`Z(P) ∩ Z(Q)`. Consequently an irreducible `P` divides every polynomial `f` vanishing on more
than `deg P · deg f` lines of `Z(P)`, and in particular every `f` vanishing on infinitely many
lines of `Z(P)`.

A line of `K³` is an affine subspace whose direction has dimension `1`, and `Z(P)` is the zero
locus `zeroLocus K (Ideal.span {P})` of the ideal `(P)`.

## Main results

* `MvPolynomial.card_lines_subset_inter_le`: the Bézout bound for lines.
* `MvPolynomial.finite_setOf_lines_subset_inter`, `MvPolynomial.ncard_setOf_lines_subset_inter_le`:
  the same bound for the set of all common lines.
* `MvPolynomial.dvd_of_lines_subset`, `MvPolynomial.dvd_of_setOf_lines_infinite`: an irreducible
  `P` divides a polynomial vanishing on more than `deg P · deg f` lines, or on infinitely many
  lines, of `Z(P)`.

## Strategy

The proof compares two bounds for the rank of evaluation at a finite set `X ⊆ Z(P) ∩ Z(Q)` on the
space `V_m` of polynomials of total degree at most `m`.

* Upper bound. Evaluation at `X` kills `P V_{m - D} + Q V_{m - E}`, where `D = deg P` and
  `E = deg Q`, and the intersection of these two subspaces lies in `P Q V_{m - D - E}` because
  `P` and `Q` are relatively prime. In three variables and for `m ≥ D + E` the rank is
  therefore at most `D E m + 2 D E` (`MvPolynomial.finrank_map_restrictTotalDegree_add_le` in
  `TauCeti.RingTheory.MvPolynomial.Finrank`, stated in any finite number of variables).
* Lower bound. Given `L` lines and `N` values of a linear form that is nonconstant on each line,
  avoiding the values at the points where two of the lines meet, the `L N` points of the lines at
  these values are separated by products of `L - 1 + N - 1` affine forms. So evaluation at them
  maps `V_{L + N}` onto `K^X`, of dimension `L N`.

For `L > D E` and `N` large the lower bound beats the upper one.

## References

* L. Guth, *The polynomial method*, lecture notes for MIT 18.S997 (Fall 2012), lecture
  *Bezout theorem*, Lemmas 1.5 and 4.2 and Theorem 4.1.
* L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. 181 (2015), Lemma 3.1.
-/

public section

open Module Finset

namespace MvPolynomial

section Lines

variable {K : Type*} [Field K]

variable {σ : Type*} [Finite σ]

/-- Given finitely many lines in `Kⁿ` and `N`, there are a polynomial `Φ` of total degree at most
`1`, a set `H` of `N` values, and on each line `ℓ`, for each value `h`, a point `pt ℓ h` at which
`Φ` takes the value `h`, such that for `h ∈ H` the points `pt ℓ h` on distinct lines are distinct.
Take for `Φ` a linear form that does not vanish on the direction of any of the lines, and for `H`
values avoiding those of `Φ` at the points where two of the lines meet. -/
private theorem exists_levels_on_lines [Infinite K]
    {S : Finset (AffineSubspace K (σ → K))} (hS : ∀ ℓ ∈ S, finrank K ℓ.direction = 1) (N : ℕ) :
    ∃ (Φ : MvPolynomial σ K) (H : Finset K) (pt : S → K → σ → K),
      Φ ∈ restrictTotalDegree σ K 1 ∧ #H = N ∧
      (∀ (ℓ : S) h, pt ℓ h ∈ (ℓ : AffineSubspace K (σ → K))) ∧ (∀ ℓ h, eval (pt ℓ h) Φ = h) ∧
      ∀ ℓ ℓ' : S, ∀ h ∈ H, pt ℓ h = pt ℓ' h → ℓ = ℓ' := by
  classical
  have := Fintype.ofFinite σ
  have hv (ℓ : S) : ∃ v ∈ (ℓ : AffineSubspace K (σ → K)).direction, v ≠ 0 := by
    obtain ⟨⟨v, hvmem⟩, hv0, -⟩ := finrank_eq_one_iff'.mp (hS ℓ ℓ.property)
    exact ⟨v, hvmem, by simpa using hv0⟩
  choose v hvmem hv0 using hv
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) v hv0
  choose pt hptmem hptval using fun (ℓ : S) h ↦
    AffineSubspace.exists_mem_apply_eq_of_mem_direction (hvmem ℓ) φ (hφ ℓ) h
  have hbad : (⋃ ℓ : S, ⋃ ℓ' : S, ⋃ (_ : ℓ ≠ ℓ'),
      φ '' ((ℓ : Set (σ → K)) ∩ (ℓ' : AffineSubspace K (σ → K)))).Finite :=
    Set.finite_iUnion fun ℓ ↦ Set.finite_iUnion fun ℓ' ↦ Set.finite_iUnion fun hne ↦
      ((AffineSubspace.subsingleton_inter_of_finrank_direction_eq_one (hS ℓ ℓ.property)
        (hS ℓ' ℓ'.property)
        (fun h ↦ hne (Subtype.ext h))).image _).finite
  obtain ⟨H, hHbad, hHcard⟩ := hbad.infinite_compl.exists_subset_card_eq N
  refine ⟨∑ i, φ (Pi.single i 1) • X i, H, pt, Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ ((mem_restrictTotalDegree _ _ _).mpr (totalDegree_X i).le), hHcard,
    hptmem, fun ℓ h ↦ ?_, fun ℓ ℓ' h hh he ↦ ?_⟩
  · conv_rhs => rw [← hptval ℓ h, LinearMap.pi_apply_eq_sum_univ φ (pt ℓ h)]
    simp only [map_sum, smul_eval, eval_X, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  by_contra hℓ
  exact hHbad hh (Set.mem_iUnion.mpr ⟨ℓ, Set.mem_iUnion.mpr ⟨ℓ', Set.mem_iUnion.mpr ⟨hℓ,
    pt ℓ h, ⟨hptmem ℓ h, he ▸ hptmem ℓ' h⟩, hptval ℓ h⟩⟩⟩)

/-- Given `L` lines in `Kⁿ` and `N`, there are `L N` points on the lines, each of them separated
from the others by a polynomial of total degree at most `L + N`. With the points `pt ℓ h` of
`exists_levels_on_lines`, the point `pt ℓ h` is separated by the product of `Φ - h'` over
`h' ∈ H`, `h' ≠ h`, and of affine forms vanishing at the points `pt ℓ' h`, `ℓ' ≠ ℓ`. -/
private theorem exists_finset_separated [Infinite K]
    {S : Finset (AffineSubspace K (σ → K))} (hS : ∀ ℓ ∈ S, finrank K ℓ.direction = 1) (N : ℕ) :
    ∃ X : Finset (σ → K), #X = #S * N ∧ (∀ x ∈ X, ∃ ℓ ∈ S, x ∈ ℓ) ∧
      ∀ x ∈ X, ∃ F ∈ restrictTotalDegree σ K (#S + N), eval x F ≠ 0 ∧
        ∀ y ∈ X, y ≠ x → eval y F = 0 := by
  classical
  obtain ⟨Φ, H, pt, hΦdeg, hHcard, hptmem, hΦ, hpt⟩ := exists_levels_on_lines hS N
  -- Affine forms separating two points.
  have hsep (y x : σ → K) : ∃ F : MvPolynomial σ K, F.totalDegree ≤ 1 ∧
      eval x F ≠ 0 ∧ (y ≠ x → eval y F = 0) := by
    by_cases hyx : y = x
    · exact ⟨1, by simp, by simp, fun h ↦ (h hyx).elim⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hyx
    exact ⟨X i - C (y i), (totalDegree_sub_C_le _ _).trans (totalDegree_X i).le,
      by simpa [sub_eq_zero] using hi.symm, fun _ ↦ by simp⟩
  choose sep hsepdeg hsepx hsepy using hsep
  have hΦCdeg (h : K) : (Φ - C h).totalDegree ≤ 1 :=
    (mem_restrictTotalDegree _ _ _).mp (sub_mem hΦdeg ((mem_restrictTotalDegree _ _ _).mpr
      (by simp)))
  refine ⟨(S.attach ×ˢ H).image fun q ↦ pt q.1 q.2, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn, card_product, card_attach, hHcard]
    rintro ⟨ℓ, h⟩ hq ⟨ℓ', h'⟩ - he
    have hh : h = h' := by simpa [hΦ] using congrArg (eval · Φ) he
    subst hh
    rw [hpt ℓ ℓ' h (mem_product.mp hq).2 he]
  · simp only [mem_image]
    rintro _ ⟨⟨ℓ, h⟩, -, rfl⟩
    exact ⟨ℓ, ℓ.property, hptmem ℓ h⟩
  simp only [mem_image, mem_product, forall_exists_index, and_imp, Prod.forall]
  rintro _ ℓ h - hh rfl
  refine ⟨(∏ ℓ' ∈ S.attach.erase ℓ, sep (pt ℓ' h) (pt ℓ h)) * ∏ h' ∈ H.erase h, (Φ - C h'),
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans ?_), ?_, ?_⟩
  · have h₁ := (totalDegree_finsetProd (S.attach.erase ℓ) _).trans (by
      simpa using sum_le_card_nsmul _ _ 1 fun ℓ' _ ↦ hsepdeg (pt ℓ' h) (pt ℓ h))
    have h₂ := (totalDegree_finsetProd (H.erase h) _).trans (by
      simpa using sum_le_card_nsmul _ _ 1 fun h' _ ↦ hΦCdeg h')
    have h₃ := card_erase_le (s := S.attach) (a := ℓ)
    have h₄ := card_erase_le (s := H) (a := h)
    rw [card_attach] at h₃
    omega
  · rw [eval_mul, eval_prod, eval_prod]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun ℓ' _ ↦ hsepx _ _)
      (prod_ne_zero_iff.mpr fun h' hh' ↦ ?_)
    rw [eval_sub, hΦ, eval_C, sub_ne_zero]
    exact (ne_of_mem_erase hh').symm
  rintro _ ℓ' h' - hh' rfl hyx
  rw [eval_mul, eval_prod, eval_prod]
  rcases eq_or_ne h' h with rfl | hhh
  · exact mul_eq_zero_of_left (prod_eq_zero (mem_erase.mpr ⟨fun hℓ ↦ hyx (by rw [hℓ]),
      mem_attach _ _⟩) (hsepy _ _ hyx)) _
  · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨hhh, hh'⟩) ?_)
    rw [eval_sub, hΦ, eval_C, sub_self]

/-- **The Bézout bound for lines.** Over an infinite field, if `P, Q ∈ K[x₁, x₂, x₃]` have no
common factor of positive degree, then at most `deg P · deg Q` lines of `K³` lie in
`Z(P) ∩ Z(Q)`. -/
theorem card_lines_subset_inter_le [Infinite K] (P Q : MvPolynomial (Fin 3) K)
    (hPQ : IsRelPrime P Q) {S : Finset (AffineSubspace K (Fin 3 → K))}
    (hS : ∀ ℓ ∈ S, finrank K ℓ.direction = 1)
    (hSPQ : ∀ ℓ ∈ S, (ℓ : Set (Fin 3 → K)) ⊆
      zeroLocus K (Ideal.span {P}) ∩ zeroLocus K (Ideal.span {Q})) :
    #S ≤ P.totalDegree * Q.totalDegree := by
  by_contra! hlt
  set D := P.totalDegree
  set E := Q.totalDegree
  set L := #S
  obtain ⟨t, ht⟩ : ∃ t, t = D * E * L + 2 * D * E + 1 := ⟨_, rfl⟩
  obtain ⟨X, hXcard, hXS, hXsep⟩ := exists_finset_separated hS (t + D + E)
  -- Evaluation at `X` kills `P` and `Q`, since `X` lies on the lines.
  have hzero (x : X) : eval (x : Fin 3 → K) P = 0 ∧ eval (x : Fin 3 → K) Q = 0 := by
    obtain ⟨ℓ, hℓ, hxℓ⟩ := hXS x x.property
    simpa [zeroLocus_span] using hSPQ ℓ hℓ hxℓ
  have key := finrank_map_restrictTotalDegree_add_le hPQ
    (LinearMap.pi fun x : X ↦ (aeval (x : Fin 3 → K)).toLinearMap)
    (fun A ↦ funext fun x ↦ by simp [(hzero x).1]) (fun B ↦ funext fun x ↦ by simp [(hzero x).2])
    (L + t)
  rw [add_assoc L t D, add_assoc L (t + D) E, finrank_map_pi_aeval_eq_card hXsep, hXcard] at key
  simp only [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin] at key
  -- Compare: `L (t + D + E) ≤ D E (L + t) + D E (D + E) / 2 + 2 D E`, false for `L > D E`.
  have h6 := Nat.mul_le_mul_left 6 key
  simp only [mul_add, Nat.six_mul_choose_three] at h6
  have hL := Nat.mul_le_mul_right (t + D + E) hlt
  nlinarith

/-- Over an infinite field, two polynomials in three variables without a common factor of positive
degree have finitely many common lines. -/
theorem finite_setOf_lines_subset_inter [Infinite K] (P Q : MvPolynomial (Fin 3) K)
    (hPQ : IsRelPrime P Q) :
    {ℓ : AffineSubspace K (Fin 3 → K) | finrank K ℓ.direction = 1 ∧
      (ℓ : Set (Fin 3 → K)) ⊆
        zeroLocus K (Ideal.span {P}) ∩ zeroLocus K (Ideal.span {Q})}.Finite := by
  by_contra h
  obtain ⟨S, hS, hcard⟩ :=
    Set.Infinite.exists_subset_card_eq h (P.totalDegree * Q.totalDegree + 1)
  have := card_lines_subset_inter_le P Q hPQ (fun ℓ hℓ ↦ (hS hℓ).1) fun ℓ hℓ ↦ (hS hℓ).2
  omega

/-- The Bézout bound for lines, for the set of all common lines: over an infinite field, two
polynomials `P, Q` in three variables without a common factor of positive degree have at most
`deg P · deg Q` common lines. -/
theorem ncard_setOf_lines_subset_inter_le [Infinite K] (P Q : MvPolynomial (Fin 3) K)
    (hPQ : IsRelPrime P Q) :
    {ℓ : AffineSubspace K (Fin 3 → K) | finrank K ℓ.direction = 1 ∧
      (ℓ : Set (Fin 3 → K)) ⊆
        zeroLocus K (Ideal.span {P}) ∩ zeroLocus K (Ideal.span {Q})}.ncard ≤
      P.totalDegree * Q.totalDegree := by
  have hfin := finite_setOf_lines_subset_inter P Q hPQ
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact card_lines_subset_inter_le P Q hPQ (fun ℓ hℓ ↦ (hfin.mem_toFinset.mp hℓ).1)
    fun ℓ hℓ ↦ (hfin.mem_toFinset.mp hℓ).2

/-- Over an infinite field, an irreducible polynomial `P` in three variables divides every
polynomial `f` that vanishes on more than `deg P · deg f` lines contained in `Z(P)`. -/
theorem dvd_of_lines_subset [Infinite K] (P f : MvPolynomial (Fin 3) K) (hP : Irreducible P)
    {S : Finset (AffineSubspace K (Fin 3 → K))}
    (hS : ∀ ℓ ∈ S, finrank K ℓ.direction = 1)
    (hSf : ∀ ℓ ∈ S, (ℓ : Set (Fin 3 → K)) ⊆
      zeroLocus K (Ideal.span {P}) ∩ zeroLocus K (Ideal.span {f}))
    (hcard : P.totalDegree * f.totalDegree < #S) : P ∣ f := by
  by_contra h
  exact (card_lines_subset_inter_le P f (hP.isRelPrime_iff_not_dvd.mpr h) hS hSf).not_gt hcard

/-- Over an infinite field, an irreducible polynomial `P` in three variables divides every
polynomial `f` that vanishes on infinitely many lines contained in `Z(P)`. -/
theorem dvd_of_setOf_lines_infinite [Infinite K] (P f : MvPolynomial (Fin 3) K)
    (hP : Irreducible P)
    (h : {ℓ : AffineSubspace K (Fin 3 → K) | finrank K ℓ.direction = 1 ∧
      (ℓ : Set (Fin 3 → K)) ⊆
        zeroLocus K (Ideal.span {P}) ∩ zeroLocus K (Ideal.span {f})}.Infinite) :
    P ∣ f := by
  by_contra hdvd
  exact h (finite_setOf_lines_subset_inter P f (hP.isRelPrime_iff_not_dvd.mpr hdvd))

end Lines

end MvPolynomial
