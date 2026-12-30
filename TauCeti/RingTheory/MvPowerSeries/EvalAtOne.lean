/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Specialization of multivariate power series at one

Let `K` be a field and `σ` a finite type of variables. This file defines when a multivariate power
series `y` with coefficients in `K(t)` has a value at `(1, …, 1)` in `K((t))`: the coefficients of
`y`, read as Laurent series in `K((t))`, must form a summable family, and their sum is the value.
The main theorem says that if `y` is algebraic over `MvPolynomial σ K(t)` and this value exists,
then it is algebraic over `K(t)`.

The proof follows Stanley, *Enumerative Combinatorics*, Volume 2, Proposition 6.1.12. One sets the
variables to `1` one at a time. In the ring of series whose coefficients form a summable family,
specializing one variable to `1` is a ring homomorphism which preserves the sum of all coefficients,
and the factor `x_j - 1` is not a zero divisor. Dividing a polynomial relation by the largest power
of `x_j - 1` dividing all its coefficients keeps it nonzero after specializing, so induction on the
variables produces a univariate relation for the final value.

## Main definitions

* `MvPowerSeries.HasSumAtOne`: `y(1, …, 1)` is defined and equal to a Laurent series `z`.

## Main results

* `MvPowerSeries.isAlgebraic_of_hasSumAtOne`: specializing an algebraic multivariate power series
  at `(1, …, 1)` gives a Laurent series algebraic over `K(t)`.
* `MvPowerSeries.isAlgebraic_of_summable_coeff`: the general form with coefficients in `K((t))`
  and a polynomial relation over `K(t)[x_i]`, used in the induction.
* `MvPowerSeries.hasSumAtOne_coe`: every polynomial has a value at `(1, …, 1)`, the sum of its
  coefficients.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Proposition 6.1.12, p. 168.
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). The reduction to Hahn series, the
  pushforward along a monotone additive map and the specialization of a polynomial relation are
  adapted from `EnumerativeCombinatorics/AlgebraicSeries/EvalOne.lean`.
-/

public section

noncomputable section

open HahnSeries
open scoped LaurentSeries RatFunc

namespace MvPowerSeries

/-! ### Regrouping finite sums -/

section Finsum

variable {ι κ M : Type*} [AddCommMonoid M]

/-- Regrouping a finitely supported sum along the fibres of a map `p`, restricted to the fibres
over a set `Q`. -/
private theorem finsum_ite_fiber (F : ι → M) (hF : (Function.support F).Finite) (p : ι → κ)
    (Q : κ → Prop) [DecidablePred Q] [DecidableEq κ] :
    ∑ᶠ k, (if Q k then ∑ᶠ i, (if p i = k then F i else 0) else 0) =
      ∑ᶠ i, if Q (p i) then F i else 0 := by
  set T := hF.toFinset
  have hin : ∀ k, ∑ᶠ i, (if p i = k then F i else 0) = ∑ i ∈ T with p i = k, F i := by
    intro k
    rw [finsum_eq_sum_of_support_subset (s := T), Finset.sum_filter]
    intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hi
    simpa [T] using hi.2
  rw [finsum_eq_sum_of_support_subset (s := T.image p),
    finsum_eq_sum_of_support_subset (s := T)]
  · simp_rw [hin]
    rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := T.image p) (g := p)
      (fun i hi => Finset.mem_image_of_mem p hi)]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2, ite_eq_left hk]
    · symm
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2, ite_eq_right hk]
  · intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hi
    simpa [T] using hi.2
  · intro k hk
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
    obtain ⟨-, hk⟩ := hk
    rw [hin] at hk
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [Finset.mem_filter] at hi
    simpa [← hi.2] using Finset.mem_image_of_mem p hi.1

/-- Regrouping a finitely supported sum along the fibres of a map `p`. -/
private theorem finsum_fiber (F : ι → M) (hF : (Function.support F).Finite) (p : ι → κ)
    [DecidableEq κ] :
    ∑ᶠ k, ∑ᶠ i, (if p i = k then F i else 0) = ∑ᶠ i, F i := by
  simpa using finsum_ite_fiber F hF p (fun _ => True)

/-- A nonzero finite sum has a nonzero term. -/
private theorem exists_ne_zero_of_finsum_ne_zero {F : ι → M} (h : ∑ᶠ i, F i ≠ 0) :
    ∃ i, F i ≠ 0 := by
  by_contra! h'
  exact h (finsum_eq_zero_of_forall_eq_zero h')

end Finsum

/-! ### Series whose coefficients form a summable family -/

section Summable

variable {Γ Γ' Λ K : Type*}
  [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [AddCommMonoid Γ'] [PartialOrder Γ'] [IsOrderedCancelAddMonoid Γ']
  [AddCommMonoid Λ] [PartialOrder Λ] [IsOrderedCancelAddMonoid Λ] [CommRing K]

/-- The coefficients of a Hahn series with coefficients in `HahnSeries Λ K` form a summable
family. -/
private def HasSummableCoeff (f : HahnSeries Γ (HahnSeries Λ K)) : Prop :=
  ∃ s : SummableFamily Λ K Γ, ∀ a, s a = f.coeff a

omit [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ] [AddCommMonoid Λ]
  [IsOrderedCancelAddMonoid Λ] in
/-- A monomial `single a r` has summable coefficients. -/
private theorem hasSummableCoeff_single (a : Γ) (r : HahnSeries Λ K) :
    HasSummableCoeff (single a r) := by
  classical
  exact ⟨SummableFamily.single a r, fun b => by
    simp [SummableFamily.single_toFun, HahnSeries.coeff_single, Pi.single_apply]⟩

/-- The coefficient of `f * g` at `a`, coefficientwise, as a sum over pairs adding to `a`. -/
private theorem coeff_coeff_mul [DecidableEq Γ]
    (f g : HahnSeries Γ (HahnSeries Λ K)) (a : Γ) (n : Λ) :
    ((f * g).coeff a).coeff n =
      ∑ᶠ q : Γ × Γ, if q.1 + q.2 = a then (f.coeff q.1 * g.coeff q.2).coeff n else 0 := by
  rw [HahnSeries.coeff_mul, HahnSeries.coeff_sum]
  symm
  refine (finsum_eq_sum_of_support_subset _ ?_).trans (Finset.sum_congr rfl fun q hq => ?_)
  · intro q hq
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hq
    obtain ⟨hqa, hq⟩ := hq
    simp only [Finset.mem_coe, Finset.mem_antidiagonal, mem_support]
    refine ⟨fun h => hq ?_, fun h => hq ?_, hqa⟩
    · rw [h, zero_mul, HahnSeries.coeff_zero]
    · rw [h, mul_zero, HahnSeries.coeff_zero]
  · rw [ite_eq_left (Finset.mem_antidiagonal.1 hq).2.2]

/-- The product of two series with summable coefficients has summable coefficients. -/
private theorem HasSummableCoeff.mul {f g : HahnSeries Γ (HahnSeries Λ K)}
    (hf : HasSummableCoeff f) (hg : HasSummableCoeff g) : HasSummableCoeff (f * g) := by
  classical
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  have key : ∀ a n, ((f * g).coeff a).coeff n ≠ 0 →
      ∃ q : Γ × Γ, q.1 + q.2 = a ∧ (s q.1 * t q.2).coeff n ≠ 0 := by
    intro a n h
    rw [coeff_coeff_mul] at h
    obtain ⟨q, hq⟩ := exists_ne_zero_of_finsum_ne_zero h
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hq
    exact ⟨q, hq.1, by rw [hs, ht]; exact hq.2⟩
  refine ⟨⟨fun a => (f * g).coeff a, ?_, ?_⟩, fun a => rfl⟩
  · refine (SummableFamily.isPWO_iUnion_support_prod_mul s.isPWO_iUnion_support
      t.isPWO_iUnion_support).mono ?_
    intro n hn
    simp only [Set.mem_iUnion, mem_support] at hn ⊢
    obtain ⟨a, ha⟩ := hn
    obtain ⟨q, -, hq⟩ := key a n ha
    exact ⟨q, fun h => hq (by rw [h])⟩
  · intro n
    refine ((Set.finite_coe_iff.1 (SummableFamily.finite_co_support_prod_mul s t n)).image
      (fun q => q.1 + q.2)).subset ?_
    intro a ha
    obtain ⟨q, hq, hq'⟩ := key a n ha
    exact ⟨q, hq', hq⟩

variable (Γ Λ K) in
/-- The subring of Hahn series over `Γ` with coefficients in `HahnSeries Λ K` whose coefficients
form a summable family. -/
private def summableSubring : Subring (HahnSeries Γ (HahnSeries Λ K)) where
  carrier := {f | HasSummableCoeff f}
  mul_mem' := HasSummableCoeff.mul
  one_mem' := by
    rw [← HahnSeries.single_zero_one]
    exact hasSummableCoeff_single 0 1
  add_mem' := by
    rintro f g ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s + t, fun a => by simp [hs, ht]⟩
  zero_mem' := ⟨0, fun _ => by simp⟩
  neg_mem' := by
    rintro f ⟨s, hs⟩
    exact ⟨-s, fun a => by simp [hs]⟩

/-- A series lies in `summableSubring` if and only if its coefficients are summable. -/
private theorem mem_summableSubring {f : HahnSeries Γ (HahnSeries Λ K)} :
    f ∈ summableSubring Γ Λ K ↔ HasSummableCoeff f := Iff.rfl

/-- A monomial `single a r` lies in `summableSubring`. -/
private theorem single_mem_summableSubring (a : Γ) (r : HahnSeries Λ K) :
    single a r ∈ summableSubring Γ Λ K :=
  hasSummableCoeff_single a r

/-! #### Pushing forward along a monotone additive map -/

variable (π : Γ →+ Γ') (hπ : Monotone π)

/-- The pushforward of a Hahn series `f` whose coefficients form the summable family `s`: the
coefficient of `f` at `a` is moved to `π a`, and coefficients landing at the same point are added.
-/
private def pushSummableSeries (f : HahnSeries Γ (HahnSeries Λ K))
    (s : SummableFamily Λ K Γ) (hs : ∀ a, s a = f.coeff a) :
    HahnSeries Γ' (HahnSeries Λ K) := by
  classical
  exact
  { coeff := fun b => (s.smulFamily fun a => if π a = b then (1 : K) else 0).hsum
    isPWO_support' := (f.isPWO_support.image_of_monotone hπ).mono fun b hb => by
      by_contra h
      apply hb
      ext n
      rw [SummableFamily.coeff_hsum, HahnSeries.coeff_zero]
      refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
      rw [SummableFamily.smulFamily_toFun]
      split_ifs with hab
      · have : f.coeff a = 0 := by
          by_contra ha
          exact h ⟨a, ha, hab⟩
        rw [hs, this, smul_zero, HahnSeries.coeff_zero]
      · rw [zero_smul, HahnSeries.coeff_zero] }

omit [IsOrderedCancelAddMonoid Γ] [IsOrderedCancelAddMonoid Γ'] [AddCommMonoid Λ] in
/-- The `n`-th coefficient of the coefficient of `pushSummableSeries π hπ f s hs` at `b` is the
sum of the `n`-th coefficients of the coefficients of `f` at the points `a` with `π a = b`. -/
private theorem coeff_coeff_pushSummableSeries
    (f : HahnSeries Γ (HahnSeries Λ K)) (s : SummableFamily Λ K Γ)
    (hs : ∀ a, s a = f.coeff a) (b : Γ') (n : Λ) [DecidableEq Γ'] :
    ((pushSummableSeries π hπ f s hs).coeff b).coeff n =
      ∑ᶠ a, if π a = b then (f.coeff a).coeff n else 0 := by
  simp only [pushSummableSeries, SummableFamily.coeff_hsum, SummableFamily.smulFamily_toFun]
  refine finsum_congr fun a => ?_
  split_ifs <;> simp [hs]

/-- The pushforward `π_* f` of a series with summable coefficients. -/
private def pushSummable (f : summableSubring Γ Λ K) :
    HahnSeries Γ' (HahnSeries Λ K) :=
  pushSummableSeries π hπ f f.property.choose f.property.choose_spec

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The `n`-th coefficient of the coefficient of `pushSummable π hπ f` at `b` is the sum of the
`n`-th coefficients of the coefficients of `f` at the points `a` with `π a = b`. -/
private theorem coeff_coeff_pushSummable (f : summableSubring Γ Λ K) (b : Γ')
    (n : Λ) [DecidableEq Γ'] :
    ((pushSummable π hπ f).coeff b).coeff n =
      ∑ᶠ a, if π a = b then ((f : HahnSeries Γ (HahnSeries Λ K)).coeff a).coeff n else 0 :=
  coeff_coeff_pushSummableSeries π hπ _ _ _ b n

/-- For a series with summable coefficients, only finitely many of its coefficients have a
nonzero `n`-th coefficient. -/
private theorem finite_support_coeff_coeff (f : summableSubring Γ Λ K) (n : Λ) :
    (Function.support fun a => ((f : HahnSeries Γ (HahnSeries Λ K)).coeff a).coeff n).Finite := by
  obtain ⟨s, hs⟩ := f.property
  refine (s.finite_co_support' n).subset fun a ha => ?_
  simp only [Function.mem_support] at ha
  simp only [Set.mem_ofPred_eq]
  rw [show s.toFun a = (f : HahnSeries Γ (HahnSeries Λ K)).coeff a from hs a]
  exact ha

omit [PartialOrder Γ'] [IsOrderedCancelAddMonoid Γ'] in
/-- For a series with summable coefficients, only finitely many `a` with `π a = b` have a
coefficient with nonzero `n`-th coefficient. -/
private theorem finite_support_ite_coeff_coeff (f : summableSubring Γ Λ K) (b : Γ')
    (n : Λ) [DecidableEq Γ'] :
    (Function.support fun a =>
      if π a = b then ((f : HahnSeries Γ (HahnSeries Λ K)).coeff a).coeff n else 0).Finite :=
  (finite_support_coeff_coeff f n).subset fun a ha => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at ha
    exact ha.2

omit [IsOrderedCancelAddMonoid Γ'] in
/-- If the coefficient of `pushSummable π hπ f` at `b` is nonzero, then `f` has a nonzero
coefficient at some `a` with `π a = b`. -/
private theorem exists_of_coeff_pushSummable_ne_zero {f : summableSubring Γ Λ K}
    {b : Γ'} (h : (pushSummable π hπ f).coeff b ≠ 0) :
    ∃ a, π a = b ∧ (f : HahnSeries Γ (HahnSeries Λ K)).coeff a ≠ 0 := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, ((pushSummable π hπ f).coeff b).coeff n ≠ 0 := by
    by_contra! h'
    exact h (by ext n; simpa using h' n)
  rw [coeff_coeff_pushSummable] at hn
  obtain ⟨a, ha⟩ := exists_ne_zero_of_finsum_ne_zero hn
  simp only [ne_eq, ite_eq_right_iff, not_forall] at ha
  exact ⟨a, ha.1, fun h0 => ha.2 (by rw [h0, HahnSeries.coeff_zero])⟩

/-- The pushforward of a series with summable coefficients has summable coefficients. -/
private theorem pushSummable_mem (f : summableSubring Γ Λ K) :
    pushSummable π hπ f ∈ summableSubring Γ' Λ K := by
  classical
  obtain ⟨s, hs⟩ := f.property
  have key : ∀ b n, ((pushSummable π hπ f).coeff b).coeff n ≠ 0 →
      ∃ a, π a = b ∧ (s a).coeff n ≠ 0 := by
    intro b n h
    rw [coeff_coeff_pushSummable] at h
    obtain ⟨a, ha⟩ := exists_ne_zero_of_finsum_ne_zero h
    simp only [ne_eq, ite_eq_right_iff, not_forall] at ha
    exact ⟨a, ha.1, by rw [hs]; exact ha.2⟩
  refine ⟨⟨fun b => (pushSummable π hπ f).coeff b, ?_, ?_⟩, fun b => rfl⟩
  · refine s.isPWO_iUnion_support.mono ?_
    intro n hn
    simp only [Set.mem_iUnion, mem_support] at hn ⊢
    obtain ⟨b, hb⟩ := hn
    obtain ⟨a, -, ha⟩ := key b n hb
    exact ⟨a, ha⟩
  · intro n
    refine ((s.finite_co_support' n).image π).subset ?_
    intro b hb
    obtain ⟨a, hab, ha⟩ := key b n hb
    exact ⟨a, ha, hab⟩

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The pushforward preserves the sum of all coefficients. -/
private theorem hsum_eq_of_pushSummable (f : summableSubring Γ Λ K)
    (s : SummableFamily Λ K Γ) (hs : ∀ a, s a = (f : HahnSeries Γ (HahnSeries Λ K)).coeff a)
    (s' : SummableFamily Λ K Γ')
    (hs' : ∀ b, s' b = (pushSummable π hπ f).coeff b) : s'.hsum = s.hsum := by
  classical
  ext n
  rw [SummableFamily.coeff_hsum, SummableFamily.coeff_hsum]
  simp_rw [hs', coeff_coeff_pushSummable, hs]
  exact finsum_fiber _ (finite_support_coeff_coeff f n) π

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The pushforward of `0` is `0`. -/
private theorem pushSummable_zero :
    pushSummable π hπ (0 : summableSubring Γ Λ K) = 0 := by
  classical
  ext b n
  rw [coeff_coeff_pushSummable]
  simp

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The pushforward is additive. -/
private theorem pushSummable_add (f g : summableSubring Γ Λ K) :
    pushSummable π hπ (f + g) = pushSummable π hπ f + pushSummable π hπ g := by
  classical
  ext b n
  rw [coeff_coeff_pushSummable, HahnSeries.coeff_add, HahnSeries.coeff_add,
    coeff_coeff_pushSummable, coeff_coeff_pushSummable,
    ← finsum_add_distrib (finite_support_ite_coeff_coeff π f b n)
      (finite_support_ite_coeff_coeff π g b n)]
  refine finsum_congr fun a => ?_
  split_ifs <;> simp

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The pushforward of `1` is `1`. -/
private theorem pushSummable_one :
    pushSummable π hπ (1 : summableSubring Γ Λ K) = 1 := by
  classical
  ext b n
  rw [coeff_coeff_pushSummable, finsum_eq_single _ 0]
  · by_cases hb : b = 0
    · subst hb
      simp
    · simp [hb, Ne.symm hb]
  · intro a ha
    simp [ha]

omit [IsOrderedCancelAddMonoid Γ'] in
/-- The pushforward of the monomial `single a r` is `single (π a) r`. -/
private theorem pushSummable_single (a : Γ) (r : HahnSeries Λ K) :
    pushSummable π hπ ⟨single a r, single_mem_summableSubring a r⟩ = single (π a) r := by
  classical
  ext b n
  rw [coeff_coeff_pushSummable, finsum_eq_single _ a]
  · by_cases hb : π a = b
    · simp [hb]
    · simp [hb, Ne.symm hb]
  · intro a' ha'
    simp [ha']

/-- The pushforward is multiplicative. -/
private theorem pushSummable_mul (f g : summableSubring Γ Λ K) :
    pushSummable π hπ (f * g) = pushSummable π hπ f * pushSummable π hπ g := by
  classical
  obtain ⟨s, hs⟩ := f.property
  obtain ⟨t, ht⟩ := g.property
  have hF : ∀ n, (Function.support fun q : Γ × Γ =>
      ((f : HahnSeries Γ (HahnSeries Λ K)).coeff q.1 *
        (g : HahnSeries Γ (HahnSeries Λ K)).coeff q.2).coeff n).Finite := fun n =>
    (Set.finite_coe_iff.1 (SummableFamily.finite_co_support_prod_mul s t n)).subset
      fun q hq => by simpa [hs, ht] using hq
  have hB : ∀ c d n, ((pushSummable π hπ f).coeff c * (pushSummable π hπ g).coeff d).coeff n =
      ∑ᶠ q : Γ × Γ, if (π q.1, π q.2) = (c, d) then
        ((f : HahnSeries Γ (HahnSeries Λ K)).coeff q.1 *
          (g : HahnSeries Γ (HahnSeries Λ K)).coeff q.2).coeff n else 0 := by
    intro c d n
    simp only [pushSummable, pushSummableSeries]
    rw [← SummableFamily.hsum_mul, SummableFamily.coeff_hsum]
    refine finsum_congr fun q => ?_
    simp only [SummableFamily.mul_toFun, SummableFamily.smulFamily_toFun, Prod.mk.injEq]
    by_cases h1 : π q.1 = c <;> by_cases h2 : π q.2 = d <;>
      simp [h1, h2, f.property.choose_spec, g.property.choose_spec]
  ext b n
  rw [coeff_coeff_pushSummable, coeff_coeff_mul]
  simp_rw [Subring.coe_mul, coeff_coeff_mul, hB]
  have e1 := finsum_ite_fiber _ (hF n) (fun q : Γ × Γ => q.1 + q.2) (fun a => π a = b)
  have e2 := finsum_ite_fiber _ (hF n) (fun q : Γ × Γ => (π q.1, π q.2))
    (fun x : Γ' × Γ' => x.1 + x.2 = b)
  beta_reduce at e1 e2
  rw [e1, e2]
  simp [map_add]

/-- The pushforward `f ↦ π_* f` as a ring homomorphism on series with summable coefficients. -/
private def pushSummableHom : summableSubring Γ Λ K →+* HahnSeries Γ' (HahnSeries Λ K)
    where
  toFun := pushSummable π hπ
  map_one' := pushSummable_one π hπ
  map_mul' := pushSummable_mul π hπ
  map_zero' := pushSummable_zero π hπ
  map_add' := pushSummable_add π hπ

/-- `pushSummableHom π hπ` is given by `pushSummable π hπ`. -/
private theorem pushSummableHom_apply (f : summableSubring Γ Λ K) :
    pushSummableHom π hπ f = pushSummable π hπ f := rfl

omit [IsOrderedCancelAddMonoid Γ'] in
/-- If `f` is the monomial `single a r`, then its pushforward is `single (π a) r`. -/
private theorem pushSummable_of_eq_single {f : summableSubring Γ Λ K}
    {a : Γ} {r : HahnSeries Λ K}
    (h : (f : HahnSeries Γ (HahnSeries Λ K)) = single a r) :
    pushSummable π hπ f = single (π a) r := by
  obtain ⟨f, hf⟩ := f
  simp only at h
  subst h
  exact pushSummable_single π hπ a r

end Summable


/-! ### Embedding polynomials into Hahn series -/

section PolynomialEmbedding

variable {σ F S : Type*} [Finite σ] [CommSemiring F] [CommSemiring S]

/-- The image of a multivariate polynomial in the Hahn series in the same variables: coefficient
`c` goes to the constant Hahn series `φ c`, and the variable `i` to the monomial of exponent
`e_i`. -/
private noncomputable def mvPolynomialToHahn (φ : F →+* S) :
    MvPolynomial σ F →+* HahnSeries (σ →₀ ℕ) S :=
  (HahnSeries.toMvPowerSeries (σ := σ) (R := S)).symm.toRingHom.comp
    ((MvPowerSeries.map φ).comp (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := F)))

/-- The coefficient of `mvPolynomialToHahn φ p` at `m` is the image of the coefficient of `p` at
`m`. -/
private theorem coeff_mvPolynomialToHahn (φ : F →+* S) (p : MvPolynomial σ F)
    (m : σ →₀ ℕ) :
    HahnSeries.coeff (mvPolynomialToHahn (σ := σ) φ p) m = φ (p.coeff m) := by
  -- Unfold the composition to expose `toMvPowerSeries.symm` to `coeff_toMvPowerSeries_symm`.
  change HahnSeries.coeff ((HahnSeries.toMvPowerSeries (σ := σ) (R := S)).symm
      ((MvPowerSeries.map φ)
        (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := F) p))) m = _
  rw [HahnSeries.coeff_toMvPowerSeries_symm, MvPowerSeries.coeff_map,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe]

/-- `mvPolynomialToHahn` sends constants to constant Hahn series. -/
private theorem mvPolynomialToHahn_C (φ : F →+* S) (r : F) :
    mvPolynomialToHahn (σ := σ) φ (MvPolynomial.C r) = HahnSeries.C (φ r) := by
  classical
  ext m
  rw [coeff_mvPolynomialToHahn, MvPolynomial.coeff_C, HahnSeries.C_apply,
    HahnSeries.coeff_single]
  split_ifs with h
  · subst h
    simp
  · simp

/-- `mvPolynomialToHahn` sends the variable `i` to the monomial of exponent `e_i`. -/
private theorem mvPolynomialToHahn_X (φ : F →+* S) (i : σ) :
    mvPolynomialToHahn (σ := σ) φ (MvPolynomial.X i) =
      HahnSeries.single (Finsupp.single i 1) 1 := by
  classical
  ext m
  rw [coeff_mvPolynomialToHahn, MvPolynomial.coeff_X, HahnSeries.coeff_single]
  by_cases h : m = Finsupp.single i 1
  · subst h
    simp
  · simp

end PolynomialEmbedding

/-! ### Specializing one variable to one -/

section Specialize

variable {σ Λ K F : Type*} [DecidableEq σ] [CommRing K] [Field F]
  [AddCommMonoid Λ] [PartialOrder Λ] [IsOrderedCancelAddMonoid Λ]
  (φ₀ : F →+* HahnSeries Λ K)

/-- Setting the `j`-th coordinate of an exponent to `0`. -/
private def eraseAddHom (j : σ) : (σ →₀ ℕ) →+ (σ →₀ ℕ) where
  toFun a := a.erase j
  map_zero' := Finsupp.erase_zero j
  map_add' a b := by
    ext i
    by_cases hi : i = j <;> simp [hi]

/-- `eraseAddHom j` is monotone. -/
private theorem monotone_erase (j : σ) : Monotone (eraseAddHom j) := by
  intro a b hab i
  have h := Finsupp.le_def.1 hab i
  by_cases hi : i = j
  · subst hi
    simp [eraseAddHom]
  · simp [eraseAddHom, hi, h]

/-- The substitution `x_j ↦ 1` on multivariate polynomials. -/
private noncomputable def evalOneAt (j : σ) :
    MvPolynomial σ F →+* MvPolynomial σ F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Function.update MvPolynomial.X j 1)

omit [DecidableEq σ] in
/-- The image of a polynomial under `mvPolynomialToHahn φ₀` has summable coefficients. -/
private theorem mvPolynomialToHahn_mem [Finite σ] (p : MvPolynomial σ F) :
    mvPolynomialToHahn (σ := σ) φ₀ p ∈ summableSubring (σ →₀ ℕ) Λ K := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [mvPolynomialToHahn_C]
    exact single_mem_summableSubring _ _
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, mvPolynomialToHahn_X]
    exact mul_mem hp (single_mem_summableSubring _ _)

/-- `mvPolynomialToHahn` with values in the subring of series with summable coefficients. -/
private noncomputable def mvPolynomialToSummable [Finite σ] :
    MvPolynomial σ F →+* summableSubring (σ →₀ ℕ) Λ K :=
  (mvPolynomialToHahn (σ := σ) φ₀).codRestrict _ (mvPolynomialToHahn_mem φ₀)

/-- Specializing `x_j = 1` commutes with the embedding of polynomials. -/
private theorem pushSummableHom_comp_mvPolynomialToSummable [Finite σ] (j : σ) :
    (pushSummableHom (eraseAddHom j) (monotone_erase j)).comp
        (mvPolynomialToSummable φ₀) =
      (mvPolynomialToHahn (σ := σ) φ₀).comp (evalOneAt (F := F) j) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, pushSummableHom_apply,
      pushSummable_of_eq_single (eraseAddHom j) (monotone_erase j) (a := 0) (r := φ₀ r)]
    · simp [evalOneAt, mvPolynomialToHahn_C]
    · simp [mvPolynomialToSummable, mvPolynomialToHahn_C]
  · rw [RingHom.comp_apply, pushSummableHom_apply,
      pushSummable_of_eq_single (eraseAddHom j) (monotone_erase j)
        (a := Finsupp.single i 1) (r := 1)]
    · simp only [RingHom.comp_apply, evalOneAt, MvPolynomial.eval₂Hom_X']
      by_cases h : i = j
      · subst h
        have herase : Finsupp.erase i (Finsupp.single i 1) = 0 := Finsupp.erase_single
        simp [eraseAddHom, herase, Function.update_self]
      · have herase : Finsupp.erase j (Finsupp.single i 1) = Finsupp.single i 1 :=
          Finsupp.erase_single_ne (Ne.symm h)
        simp [eraseAddHom, herase, Function.update_of_ne h, mvPolynomialToHahn_X]
    · simp [mvPolynomialToSummable, mvPolynomialToHahn_X]

omit [DecidableEq σ] in
/-- Multiplying by the monomial `x_j` preserves the coefficient at an exponent whose `j`-th
coordinate is `0`. -/
private theorem coeff_single_mul_eq_zero_of_coord_eq_zero (j : σ)
    {R : Type*} [Ring R] {h : HahnSeries (σ →₀ ℕ) R} {a : σ →₀ ℕ} (haj : a j = 0) :
    (HahnSeries.single (Finsupp.single j 1) (1 : R) * h).coeff a = 0 := by
  classical
  by_contra hne_prod
  have hmem : a ∈ (HahnSeries.single (Finsupp.single j 1) (1 : R) * h).support :=
    (HahnSeries.mem_support _ a).2 hne_prod
  have hmem' := HahnSeries.support_mul_subset hmem
  rw [Set.mem_add] at hmem'
  obtain ⟨b, hb, c, _, hbc⟩ := hmem'
  have hb' : b = Finsupp.single j 1 := by
    simpa using HahnSeries.support_single_subset hb
  subst hb'
  have hval := congrArg (fun f : σ →₀ ℕ => f j) hbc
  simp [haj] at hval

omit [DecidableEq σ] in
/-- Multiplying by the monomial `x_j` has zero coefficient at a minimal support exponent whose
`j`-th coordinate is nonzero. -/
private theorem coeff_single_mul_eq_zero_of_minimal (j : σ)
    {R : Type*} [Ring R] {h : HahnSeries (σ →₀ ℕ) R} {a : σ →₀ ℕ}
    (ha : Minimal (fun x => x ∈ h.support) a) (haj : a j ≠ 0) :
    (HahnSeries.single (Finsupp.single j 1) (1 : R) * h).coeff a = 0 := by
  classical
  let c : σ →₀ ℕ := a.erase j + Finsupp.single j (a j - 1)
  have haj_pos : 0 < a j := Nat.pos_of_ne_zero haj
  have hc_add : c + Finsupp.single j 1 = a := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp [c, Finsupp.erase_same]
      omega
    · simp [c, Finsupp.erase_ne hi, hi]
  have hc_le : c ≤ a := by
    rw [Finsupp.le_def]
    intro i
    by_cases hi : i = j
    · subst hi
      simp [c, Finsupp.erase_same]
    · simp [c, Finsupp.erase_ne hi, hi]
  have hc_not_mem : c ∉ h.support := by
    intro hc_mem
    have hle : a ≤ c := ha.le_of_le hc_mem hc_le
    have hlej : a j ≤ c j := Finsupp.le_def.1 hle j
    simp [c, Finsupp.erase_same] at hlej
    omega
  have hcoeff : (HahnSeries.single (Finsupp.single j 1) (1 : R) * h).coeff a =
      h.coeff c := by
    conv_lhs => rw [← hc_add]
    rw [HahnSeries.coeff_single_mul_add]
    simp
  have hc0 : h.coeff c = 0 := by
    by_contra hc
    exact hc_not_mem ((HahnSeries.mem_support _ c).2 hc)
  exact hcoeff.trans hc0

omit [DecidableEq σ] in
/-- The series `x_j - 1` is not a zero divisor on Hahn series. -/
private theorem eq_zero_of_single_sub_one_mul_eq_zero (j : σ) {R : Type*} [Ring R]
    {h : HahnSeries (σ →₀ ℕ) R}
    (H : (HahnSeries.single (Finsupp.single j 1) (1 : R) - 1) * h = 0) : h = 0 := by
  by_contra hne
  have hcoeff_ne : h.coeff ≠ 0 := by
    intro hc
    apply hne
    ext a
    exact congrFun hc a
  have hsne : h.support.Nonempty := Function.support_nonempty_iff.2 hcoeff_ne
  obtain ⟨a, ha⟩ := h.isPWO_support.exists_minimal hsne
  have ha_nz : h.coeff a ≠ 0 := (HahnSeries.mem_support h a).1 ha.prop
  have hzero := congrArg (fun f : HahnSeries (σ →₀ ℕ) R => f.coeff a) H
  rw [sub_mul, one_mul, HahnSeries.coeff_sub, HahnSeries.coeff_zero] at hzero
  have hprod : (HahnSeries.single (Finsupp.single j 1) (1 : R) * h).coeff a = 0 := by
    by_cases haj : a j = 0
    · exact coeff_single_mul_eq_zero_of_coord_eq_zero j haj
    · exact coeff_single_mul_eq_zero_of_minimal j ha haj
  have : h.coeff a = 0 := by
    rw [hprod, zero_sub] at hzero
    exact neg_eq_zero.1 hzero
  exact ha_nz this

omit [DecidableEq σ] in
/-- No power of `x_j - 1` is a zero divisor on Hahn series. -/
private theorem eq_zero_of_single_sub_one_pow_mul_eq_zero (j : σ) (m : ℕ)
    {R : Type*} [Ring R] {h : HahnSeries (σ →₀ ℕ) R}
    (H : (HahnSeries.single (Finsupp.single j 1) (1 : R) - 1) ^ m * h = 0) : h = 0 := by
  induction m generalizing h with
  | zero => simpa using H
  | succ m ih =>
    rw [pow_succ, mul_assoc] at H
    exact eq_zero_of_single_sub_one_mul_eq_zero j (ih H)

/-- `x_j - 1` divides `q - q(x_j = 1)` for every polynomial `q`. -/
private theorem X_sub_one_dvd_sub_evalOneAt (j : σ) (q : MvPolynomial σ F) :
    (MvPolynomial.X j - 1) ∣ q - evalOneAt (F := F) j q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [evalOneAt]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul]
    have e : p * MvPolynomial.X i -
        evalOneAt (F := F) j p * evalOneAt (F := F) j (MvPolynomial.X i) =
        (p - evalOneAt (F := F) j p) * MvPolynomial.X i +
          evalOneAt (F := F) j p *
            (MvPolynomial.X i - evalOneAt (F := F) j (MvPolynomial.X i)) := by
      ring
    rw [e]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    by_cases h : i = j
    · subst h
      simp [evalOneAt]
    · simp [evalOneAt, Function.update_of_ne h]


/-- The key step: if `y` has summable coefficients and satisfies a nonzero polynomial relation
over `F[x_i : i ∈ σ]`, then so does its specialization `x_j = 1`. -/
private theorem exists_eval₂_pushSummable_eq_zero [Finite σ] (j : σ)
    (y : summableSubring (σ →₀ ℕ) Λ K)
    {P : Polynomial (MvPolynomial σ F)} (hP : P ≠ 0)
    (hPy : P.eval₂ (mvPolynomialToHahn (σ := σ) φ₀)
      (y : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)) = 0) :
    ∃ Q : Polynomial (MvPolynomial σ F), Q ≠ 0 ∧
      Q.eval₂ (mvPolynomialToHahn (σ := σ) φ₀)
        (pushSummableHom (eraseAddHom j) (monotone_erase j) y) = 0 := by
  have hc : ¬IsUnit (Polynomial.C (MvPolynomial.X j - 1 : MvPolynomial σ F)) := by
    rw [Polynomial.isUnit_C]
    intro hu
    have := hu.map (MvPolynomial.eval fun _ : σ => (1 : F))
    simp at this
  obtain ⟨m, Q, hQ, rfl⟩ := WfDvdMonoid.max_power_factor' hP hc
  have hQy : Q.eval₂ (mvPolynomialToHahn (σ := σ) φ₀)
      (y : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)) = 0 := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C] at hPy
    refine eq_zero_of_single_sub_one_pow_mul_eq_zero j m ?_
    simpa [map_sub, mvPolynomialToHahn_X] using hPy
  refine ⟨Q.map (evalOneAt (F := F) j), ?_, ?_⟩
  · intro h0
    apply hQ
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun p => p.coeff i) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    simpa [this] using X_sub_one_dvd_sub_evalOneAt j (Q.coeff i)
  · have h1 : Q.eval₂ (mvPolynomialToSummable (Λ := Λ) (K := K) φ₀) y = 0 := by
      apply Subtype.ext
      have hsub : ((summableSubring (σ →₀ ℕ) Λ K).subtype
          (Q.eval₂ (mvPolynomialToSummable (Λ := Λ) (K := K) φ₀) y)) =
          Q.eval₂ (mvPolynomialToHahn (σ := σ) φ₀)
            (y : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)) := by
        rw [Polynomial.hom_eval₂]
        rfl
      exact hsub.trans hQy
    have h2 := Polynomial.hom_eval₂ Q
      (mvPolynomialToSummable (Λ := Λ) (K := K) φ₀)
      (pushSummableHom (eraseAddHom j) (monotone_erase j)) y
    rw [h1, map_zero, pushSummableHom_comp_mvPolynomialToSummable (Λ := Λ) (K := K) φ₀ j] at h2
    simpa [Polynomial.eval₂_map] using h2.symm

omit [DecidableEq σ] in
/-- A relation `P(c) = 0` for a constant series `c` gives a nonzero polynomial over `F` vanishing
at `c`. -/
private theorem exists_eval₂_eq_zero_of_eval₂_C_eq_zero [Finite σ]
    {P : Polynomial (MvPolynomial σ F)} (hP : P ≠ 0) {w : HahnSeries Λ K}
    (h : P.eval₂ (mvPolynomialToHahn (σ := σ) φ₀) (HahnSeries.C w) = 0) :
    ∃ q : Polynomial F, q ≠ 0 ∧ q.eval₂ φ₀ w = 0 := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, P.coeff i ≠ 0 := by
    by_contra! h0
    apply hP
    apply AddMonoidAlgebra.ext
    exact Finsupp.ext fun i => by simpa using h0 i
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hi0
  let q : Polynomial F := ∑ i ∈ P.support, Polynomial.monomial i ((P.coeff i).coeff m)
  have hqcoeff : q.coeff i0 = (P.coeff i0).coeff m := by
    simp only [q, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact absurd (Polynomial.mem_support_iff.2 hi0) hnot
  refine ⟨q, ?_, ?_⟩
  · intro h0
    have : q.coeff i0 = 0 := by rw [h0]; simp
    exact hm (hqcoeff.symm.trans this)
  · have hPsum : P.eval₂ (mvPolynomialToHahn (σ := σ) φ₀) (HahnSeries.C w) =
        ∑ i ∈ P.support, mvPolynomialToHahn (σ := σ) φ₀ (P.coeff i) *
          (HahnSeries.C w) ^ i := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have hcoeff : (P.eval₂ (mvPolynomialToHahn (σ := σ) φ₀)
        (HahnSeries.C w)).coeff m = 0 := by
      rw [h, HahnSeries.coeff_zero]
    rw [Polynomial.eval₂_finsetSum]
    simp_rw [Polynomial.eval₂_monomial]
    rw [hPsum, HahnSeries.coeff_sum] at hcoeff
    rw [← hcoeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow (HahnSeries.C (R := HahnSeries Λ K)) w i, HahnSeries.C_apply,
      HahnSeries.coeff_mul_single_zero, coeff_mvPolynomialToHahn]

omit [DecidableEq σ] in
/-- Specializing the variables in a finite set `S` to `1` preserves the existence of a nonzero
polynomial relation, the summability of the coefficients and their sum. -/
private theorem exists_specialize_finset [Finite σ]
    {y : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)}
    (s : SummableFamily Λ K (σ →₀ ℕ)) (hs : ∀ a, s a = y.coeff a)
    {P : Polynomial (MvPolynomial σ F)} (hP : P ≠ 0)
    (hPy : P.eval₂ (mvPolynomialToHahn (σ := σ) φ₀) y = 0) (S : Finset σ) :
    ∃ y' : summableSubring (σ →₀ ℕ) Λ K, ∃ s' : SummableFamily Λ K (σ →₀ ℕ),
      (∀ a, s' a = (y' : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)).coeff a) ∧
      s'.hsum = s.hsum ∧
      (∀ a, (y' : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)).coeff a ≠ 0 →
        ∀ i ∈ S, a i = 0) ∧
      ∃ P' : Polynomial (MvPolynomial σ F), P' ≠ 0 ∧
        P'.eval₂ (mvPolynomialToHahn (σ := σ) φ₀)
          (y' : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⟨y, (mem_summableSubring).2 ⟨s, hs⟩⟩, s, hs, rfl, ?_, P, hP, hPy⟩
    simp
  | insert j S hj ih =>
    obtain ⟨y', s', hs', hsum, hsupp, P', hP', hP'y⟩ := ih
    obtain ⟨Q, hQ, hQy⟩ :=
      exists_eval₂_pushSummable_eq_zero (Λ := Λ) (K := K) φ₀ j y' hP' hP'y
    obtain ⟨t, ht⟩ := pushSummable_mem (eraseAddHom j) (monotone_erase j) y'
    refine ⟨⟨pushSummable (eraseAddHom j) (monotone_erase j) y', ⟨t, ht⟩⟩, t, ht, ?_, ?_,
      Q, hQ, hQy⟩
    · rw [hsum_eq_of_pushSummable (eraseAddHom j) (monotone_erase j) y' s' hs' t ht,
        hsum]
    · intro b hb i hi
      obtain ⟨a, rfl, ha⟩ :=
        exists_of_coeff_pushSummable_ne_zero (eraseAddHom j) (monotone_erase j) hb
      by_cases hij : i = j
      · subst hij
        simp [eraseAddHom]
      · have hb_eq : (eraseAddHom j a) i = a i := by
          simp [eraseAddHom, hij]
        rw [hb_eq]
        exact hsupp a ha i ((Finset.mem_insert.1 hi).resolve_left hij)

omit [DecidableEq σ] in
/-- If `y` has summable coefficients `s` and satisfies a nonzero polynomial relation over
`F[x_i : i ∈ σ]`, then `s.hsum` is a root of a nonzero polynomial over `F`. -/
private theorem exists_eval₂_hsum_eq_zero [Finite σ]
    {y : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)}
    (s : SummableFamily Λ K (σ →₀ ℕ)) (hs : ∀ a, s a = y.coeff a)
    {P : Polynomial (MvPolynomial σ F)} (hP : P ≠ 0)
    (hPy : P.eval₂ (mvPolynomialToHahn (σ := σ) φ₀) y = 0) :
    ∃ q : Polynomial F, q ≠ 0 ∧ q.eval₂ φ₀ s.hsum = 0 := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨y', s', hs', hsum, hsupp, P', hP', hP'y⟩ :=
    exists_specialize_finset (Λ := Λ) (K := K) φ₀ s hs hP hPy Finset.univ
  have hzero : ∀ a, a ≠ 0 →
      (y' : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)).coeff a = 0 := by
    intro a ha
    by_contra h
    refine ha (Finsupp.ext fun i => ?_)
    exact hsupp a h i (Finset.mem_univ i)
  have hy' : (y' : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)) =
      HahnSeries.C ((y' : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)).coeff 0) := by
    apply HahnSeries.ext
    funext a
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      rfl
    · exact hzero a h
  have hw : s.hsum = (y' : HahnSeries (σ →₀ ℕ) (HahnSeries Λ K)).coeff 0 := by
    rw [← hsum]
    ext n
    rw [SummableFamily.coeff_hsum, finsum_eq_single _ 0, hs']
    intro a ha
    rw [hs', hzero a ha, HahnSeries.coeff_zero]
  rw [hw]
  rw [hy'] at hP'y
  exact exists_eval₂_eq_zero_of_eval₂_C_eq_zero (Λ := Λ) (K := K) φ₀ hP' hP'y

end Specialize


/-! ### Specialization at one -/

section Public

variable {σ K : Type*} [Field K]

/-- `HasSumAtOne y z` says that the specialization `y(1, …, 1)` of a multivariate power series
with coefficients in `K(t)` is defined and equals `z` in `K((t))`: the coefficients of `y`, read
as Laurent series, form a summable family with sum `z`. -/
def HasSumAtOne (y : MvPowerSeries σ (RatFunc K)) (z : LaurentSeries K) : Prop :=
  ∃ s : SummableFamily ℤ K (σ →₀ ℕ),
    (∀ a, s a = algebraMap (RatFunc K) (LaurentSeries K) (coeff a y)) ∧ s.hsum = z

/-- The defining property of `HasSumAtOne`, in terms of a summable family. -/
theorem hasSumAtOne_iff {y : MvPowerSeries σ (RatFunc K)} {z : LaurentSeries K} :
    HasSumAtOne y z ↔
      ∃ s : SummableFamily ℤ K (σ →₀ ℕ),
        (∀ a, s a = algebraMap (RatFunc K) (LaurentSeries K) (coeff a y)) ∧ s.hsum = z :=
  Iff.rfl

/-- A multivariate power series has at most one value at `(1, …, 1)`. -/
theorem HasSumAtOne.unique {y : MvPowerSeries σ (RatFunc K)} {z z' : LaurentSeries K}
    (h : HasSumAtOne y z) (h' : HasSumAtOne y z') : z = z' := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  rw [SummableFamily.ext fun a => (hs a).trans (ht a).symm]

/-- Every polynomial, read as a power series, has a value at `(1, …, 1)`, namely the sum of its
coefficients read in `K((t))`. -/
theorem hasSumAtOne_coe (p : MvPolynomial σ (RatFunc K)) :
    HasSumAtOne (p : MvPowerSeries σ (RatFunc K))
      (∑ m ∈ p.support, algebraMap (RatFunc K) (LaurentSeries K) (p.coeff m)) := by
  classical
  let F : (σ →₀ ℕ) →₀ LaurentSeries K :=
    Finsupp.mapRange (algebraMap (RatFunc K) (LaurentSeries K)) (map_zero _) p.coeff
  refine ⟨SummableFamily.ofFinsupp F, fun a => ?_, ?_⟩
  · simp [F, SummableFamily.ofFinsupp]
  · rw [SummableFamily.hsum_ofFinsupp]
    simp [F, Finsupp.sum_mapRange_index]
    rfl

end Public

section General

variable {σ K : Type*} [Finite σ] [Field K]

/-- The generalized form of specialization at one: over coefficients in `K((t))`, if the
coefficients of `y` form the summable family `s` and `y` satisfies a nonzero polynomial relation
over `K(t)[x]`, then the sum of the coefficients is algebraic over `K(t)`. -/
theorem isAlgebraic_of_summable_coeff {y : MvPowerSeries σ (LaurentSeries K)}
    (s : SummableFamily ℤ K (σ →₀ ℕ)) (hs : ∀ a, s a = coeff a y)
    {P : Polynomial (MvPolynomial σ (RatFunc K))} (hP : P ≠ 0)
    (hPy : P.eval₂ (algebraMap (MvPolynomial σ (RatFunc K))
      (MvPowerSeries σ (LaurentSeries K))) y = 0) :
    IsAlgebraic (RatFunc K) s.hsum := by
  let φ : RatFunc K →+* LaurentSeries K := algebraMap (RatFunc K) (LaurentSeries K)
  let y' : HahnSeries (σ →₀ ℕ) (LaurentSeries K) :=
    (HahnSeries.toMvPowerSeries (σ := σ) (R := LaurentSeries K)).symm y
  have hs' : ∀ a, s a = y'.coeff a := by
    intro a
    rw [hs a]
    exact (HahnSeries.coeff_toMvPowerSeries_symm (R := LaurentSeries K)).symm
  have hcomp : (HahnSeries.toMvPowerSeries (σ := σ) (R := LaurentSeries K)).symm.toRingHom.comp
      (algebraMap (MvPolynomial σ (RatFunc K)) (MvPowerSeries σ (LaurentSeries K))) =
      mvPolynomialToHahn (σ := σ) φ :=
    rfl
  have hPy' : P.eval₂ (mvPolynomialToHahn (σ := σ) φ) y' = 0 := by
    have h := Polynomial.hom_eval₂ P
      (algebraMap (MvPolynomial σ (RatFunc K)) (MvPowerSeries σ (LaurentSeries K)))
      (HahnSeries.toMvPowerSeries (σ := σ) (R := LaurentSeries K)).symm.toRingHom y
    rw [hPy, map_zero, hcomp] at h
    simpa [y'] using h.symm
  obtain ⟨q, hq, hqz⟩ := exists_eval₂_hsum_eq_zero (Λ := ℤ) (K := K) φ s hs' hP hPy'
  exact ⟨q, hq, by rwa [Polynomial.aeval_def]⟩

/-- **Specialization at one.** If a multivariate power series over `K(t)` is algebraic over
`MvPolynomial σ K(t)` and its value `y(1, …, 1)` is defined in `K((t))`, then that value is
algebraic over `K(t)`. -/
theorem isAlgebraic_of_hasSumAtOne {y : MvPowerSeries σ (RatFunc K)} {z : LaurentSeries K}
    (hy : IsAlgebraic (MvPolynomial σ (RatFunc K)) y) (h : HasSumAtOne y z) :
    IsAlgebraic (RatFunc K) z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨P, hP, hPy⟩ := hy
  let φ : RatFunc K →+* LaurentSeries K := algebraMap (RatFunc K) (LaurentSeries K)
  let y' : MvPowerSeries σ (LaurentSeries K) := MvPowerSeries.map φ y
  have hcomp : (MvPowerSeries.map φ).comp
      (algebraMap (MvPolynomial σ (RatFunc K)) (MvPowerSeries σ (RatFunc K))) =
      algebraMap (MvPolynomial σ (RatFunc K)) (MvPowerSeries σ (LaurentSeries K)) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [φ, MvPowerSeries.algebraMap_apply']
    · simp [φ, MvPowerSeries.algebraMap_apply']
  rw [Polynomial.aeval_def] at hPy
  have hmap := Polynomial.hom_eval₂ P
    (algebraMap (MvPolynomial σ (RatFunc K)) (MvPowerSeries σ (RatFunc K)))
    (MvPowerSeries.map φ) y
  rw [hPy, map_zero, hcomp] at hmap
  have hPy' : P.eval₂ (algebraMap (MvPolynomial σ (RatFunc K))
      (MvPowerSeries σ (LaurentSeries K))) y' = 0 := by
    simpa [y'] using hmap.symm
  have hs' : ∀ a, s a = coeff a y' := by
    intro a
    rw [hs a]
    exact (MvPowerSeries.coeff_map φ a y).symm
  exact isAlgebraic_of_summable_coeff s hs' hP hPy'

end General

end MvPowerSeries
