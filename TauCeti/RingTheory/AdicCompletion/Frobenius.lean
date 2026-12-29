/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdicCompletion.Pi
public import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.AdicCompletion.Surjective

/-!
# Surjectivity of Frobenius in a `π`-adically complete ring

Let `p` be a prime and `A` a commutative ring that is `π`-adically complete and separated for an
element `π` with `π ^ p ∣ p`. Then the following are equivalent (Bhatt–Morrow–Scholze, *Integral
p-adic Hodge theory*, Lemma 3.9):

1. the relative Frobenius `A ⧸ π → A ⧸ π ^ p`, `[x] ↦ [x ^ p]`, is surjective, that is, every
   element of `A` is a `p`-th power modulo `π ^ p`;
2. Frobenius on `A ⧸ p` is surjective;
3. every element of `A ⧸ π p` is a `p`-th power.

The implications `3 → 2 → 1` only use `π ^ p ∣ p`. The implication `1 → 3` is a successive
approximation which does not use this divisibility: writing `x = y₀ ^ p + π ^ p z₁`,
`z₁ = y₁ ^ p + π ^ p z₂`, and so on, the partial sums `sₙ = y₀ + π y₁ + ⋯ + π ^ (n - 1) yₙ₋₁`
satisfy `x = sₙ ^ p + p bₙ + π ^ (p n) zₙ`, where `p bₙ` collects the cross terms of the binomial
expansions. These cross terms are divisible by `p π`, so `π ∣ bₙ`, and both `sₙ` and `bₙ`
converge `π`-adically. In the limit `x = s ^ p + p b` with `π ∣ b`.

For a perfectoid Tate ring `R` this applies to `A = R°` and a pseudouniformiser `ϖ ∈ R°` with
`ϖ ^ p ∣ p`, where `R°` is `ϖ`-adically complete; it shows that the perfectoid condition can be
tested modulo `p` and that it does not depend on the choice of `ϖ`. Condition 2 is the hypothesis
of Mathlib's `WittVector.surjective_fontaineTheta`, in the form of
`TauCeti.surjective_frobenius_modP_iff` (in `TauCeti.RingTheory.Ideal.Quotient.Frobenius`).

In a `π`-adically complete ring `R` of exponential characteristic `p`, on the other hand, the map
`c ↦ ∑ i < p, c i ^ p * π ^ i` is additive and carries multiplication by `π` to multiplication by
`π ^ p`. If every element of `R` is a `p`-th power modulo `π`, then this map is onto modulo `π ^ p`,
so by successive approximation it is onto `R`.

## Main results

* `TauCeti.exists_eq_sum_pow_mul_pow`: every element of a `π`-adically complete ring of exponential
  characteristic `p`, in which every element is a `p`-th power modulo `π`, is
  `∑ i < p, c i ^ p * π ^ i` for some `c`.
* `TauCeti.exists_mul_dvd_sub_pow`: in a `π`-adically complete ring in which every element is a
  `p`-th power modulo `π ^ p`, every element is a `p`-th power modulo `π p`.
* `TauCeti.tfae_forall_exists_dvd_sub_pow`: the equivalence of the three conditions above.
* `TauCeti.surjective_pow_modP_of_frobeniusModPow_surjective`,
  `TauCeti.surjective_frobenius_modP_of_frobeniusModPow_surjective`: surjective relative Frobenius
  `A ⧸ (π) → A ⧸ (π ^ p)` implies surjectivity of the `p`-th power map (Frobenius) on `ModP A p`.
* `TauCeti.frobeniusModPow_adicCompletion_bijective_iff`: the relative Frobenius of the
  `π`-adic completion of `A`, which need not be complete, is bijective exactly when that of `A` is.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Lemma 3.9.
* P. Scholze, *Étale cohomology of diamonds*, Remark 3.2.
-/

public section

namespace TauCeti

/-- **Frobenius expansions.** Let `R` be a commutative ring of exponential characteristic `p`,
adically complete for `π`, in which every element is a `p`-th power modulo `π`. Then every element
of `R` has the form `∑ i < p, c i ^ p * π ^ i`. -/
theorem exists_eq_sum_pow_mul_pow (p : ℕ) {R : Type*} [CommRing R] [ExpChar R p] {π : R}
    [IsAdicComplete (Ideal.span {π}) R] (h : ∀ x : R, ∃ y, π ∣ x - y ^ p) (x : R) :
    ∃ c : Fin p → R, x = ∑ i, c i ^ p * π ^ (i : ℕ) := by
  -- Modulo `π ^ n`, successive approximation gives `n` coefficients.
  have step (n : ℕ) (x : R) : ∃ (c : Fin n → R) (z : R),
      x - ∑ i, c i ^ p * π ^ (i : ℕ) = π ^ n * z := by
    induction n with
    | zero => exact ⟨0, x, by simp⟩
    | succ n ih =>
      obtain ⟨c, z, hz⟩ := ih
      obtain ⟨y, w, hw⟩ := h z
      refine ⟨Fin.snoc c y, w, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      linear_combination hz + π ^ n * hw
  -- `c ↦ ∑ i, c i ^ p * π ^ i` is additive and carries multiplication by `π` to that by `π ^ p`.
  let f : (Fin p → R) →+ R :=
    { toFun c := ∑ i, c i ^ p * π ^ (i : ℕ)
      map_zero' := by simp [expChar_ne_zero R p]
      map_add' c d := by simp [add_pow_expChar, add_mul, Finset.sum_add_distrib] }
  have : IsHausdorff (Ideal.span {π ^ p}) R := by
    rw [← Ideal.span_singleton_pow]
    exact .pow (expChar_ne_zero R p)
  obtain ⟨c, hc⟩ := f.surjective_of_forall_exists_sub_eq_smul (a := π) (b := π ^ p)
    (fun c ↦ by simp [f, mul_pow, Finset.mul_sum, mul_assoc]) (step p) x
  exact ⟨c, hc.symm⟩

variable {A : Type*} [CommRing A] {π : A} {p : ℕ} [Fact p.Prime]

/-- **Successive approximation of `p`-th roots.** If every element is a `p`-th power modulo
`π ^ p`, then every `x` is `s n ^ p + p * b n` modulo `π ^ (p n)`, where consecutive terms of `s`
and of `b` are congruent modulo `π ^ n` and every `b n` is divisible by `π`. -/
private theorem exists_seq_pow_add_mul (h : ∀ x : A, ∃ y, π ^ p ∣ x - y ^ p) (x : A) :
    ∃ s b : ℕ → A, (∀ n, π ^ n ∣ s (n + 1) - s n) ∧ (∀ n, π ^ n ∣ b (n + 1) - b n) ∧
      (∀ n, π ∣ b n) ∧ ∀ n, (π ^ p) ^ n ∣ x - s n ^ p - p * b n := by
  have hp : p.Prime := Fact.out
  -- every `z` is `Y z ^ p + π ^ p * W z`
  have step (z : A) : ∃ y w, z = y ^ p + π ^ p * w :=
    let ⟨y, w, hw⟩ := h z
    ⟨y, w, by rw [← hw, add_sub_cancel]⟩
  choose Y W hYW using step
  -- the cross terms of `(a + c) ^ p`
  choose r hr using fun a c : A ↦ exists_add_pow_prime_eq hp a c
  -- the remainders `z n`, the partial sums `s n` and the cross-term sums `b n`
  set z : ℕ → A := fun n ↦ W^[n] x
  set t : ℕ → A := fun k ↦ π ^ k * Y (z k)
  set s : ℕ → A := fun n ↦ ∑ k ∈ Finset.range n, t k
  set c : ℕ → A := fun k ↦ s k * t k * r (s k) (t k)
  set b : ℕ → A := fun n ↦ -∑ k ∈ Finset.range n, c k
  have hsn (n : ℕ) : s (n + 1) = s n + t n := Finset.sum_range_succ _ n
  have hbn (n : ℕ) : b (n + 1) = b n - c n := by
    simp only [b, Finset.sum_range_succ]
    ring
  have hrem (n : ℕ) : x = s n ^ p + p * b n + (π ^ p) ^ n * z n := by
    induction n with
    | zero => simp [s, b, z, zero_pow hp.ne_zero]
    | succ n ih =>
      have hz : z (n + 1) = W (z n) := Function.iterate_succ_apply' W n x
      rw [hsn, hbn, hz, hr]
      linear_combination ih + (π ^ p) ^ n * hYW (z n)
  refine ⟨s, b, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ⟨z n, ?_⟩⟩
  · simp [hsn, t]
  · simpa [hbn, c, t] using ((dvd_mul_right (π ^ n) (Y (z n))).mul_left (s n)).mul_right _
  · -- every cross term is divisible by `π`, as `s 0 = 0`
    refine (Finset.dvd_sum fun k _ ↦ ?_).neg_right
    rcases k with _ | k
    · simp [c, s]
    · exact ((dvd_pow_self π k.succ_ne_zero).mul_right _ |>.mul_left _).mul_right _
  · linear_combination hrem n

/-- **Roots modulo `π ^ p` give roots modulo `π p`.** In a `π`-adically complete and separated
ring in which every element is a `p`-th power modulo `π ^ p`, every element is a `p`-th power
modulo `π p` (Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, Lemma 3.9). -/
theorem exists_mul_dvd_sub_pow [IsHausdorff (Ideal.span {π}) A]
    [IsPrecomplete (Ideal.span {π}) A] (h : ∀ x : A, ∃ y, π ^ p ∣ x - y ^ p) (x : A) :
    ∃ y, π * p ∣ x - y ^ p := by
  obtain ⟨s, b, hs, hb, hbπ, hx⟩ := exists_seq_pow_add_mul h x
  -- the pairs `(s (m + 1), b (m + 1))` converge `π`-adically, to `(L 0, L 1)`
  obtain ⟨L, hL⟩ := exists_forall_pow_dvd_sub π (fun m ↦ ![s (m + 1), b (m + 1)])
    fun m i ↦ (pow_dvd_pow π m.le_succ).trans <| by
      fin_cases i
      · simpa using hs (m + 1)
      · simpa using hb (m + 1)
  have hLs (m : ℕ) : π ^ m ∣ L 0 - s (m + 1) := by simpa using hL m 0
  have hLb (m : ℕ) : π ^ m ∣ L 1 - b (m + 1) := by simpa using hL m 1
  -- in the limit, `x = L 0 ^ p + p * L 1`
  have hlim : x - L 0 ^ p - p * L 1 = 0 := by
    refine IsHausdorff.eq_zero_of_forall_pow_dvd π fun m ↦ ?_
    have h1 : π ^ m ∣ s (m + 1) ^ p - L 0 ^ p :=
      (dvd_sub_comm.mp (hLs m)).trans (sub_dvd_pow_sub_pow _ _ p)
    have h2 : π ^ m ∣ (π ^ p) ^ (m + 1) := by
      rw [← pow_mul]
      exact pow_dvd_pow π (by nlinarith [(Fact.out : p.Prime).one_lt])
    have h3 : x - L 0 ^ p - p * L 1 = (x - s (m + 1) ^ p - p * b (m + 1)) +
        (s (m + 1) ^ p - L 0 ^ p) - p * (L 1 - b (m + 1)) := by ring
    rw [h3]
    exact dvd_sub (dvd_add (h2.trans (hx (m + 1))) h1) ((hLb m).mul_left _)
  -- and `π ∣ L 1`, since `π ∣ b 2`
  obtain ⟨d, hd⟩ : π ∣ L 1 := by
    have h1 : π ∣ L 1 - b 2 := by simpa using hLb 1
    have h2 := dvd_add h1 (hbπ 2)
    rwa [sub_add_cancel] at h2
  exact ⟨L 0, d, by linear_combination hlim + (p : A) * hd⟩

variable (π) in
/-- **The Frobenius surjectivity criterion** (Bhatt–Morrow–Scholze, *Integral p-adic Hodge
theory*, Lemma 3.9). In a `π`-adically complete and separated ring `A` with `π ^ p ∣ p`, the
following are equivalent: every element of `A` is a `p`-th power modulo `π ^ p`, modulo `p`, and
modulo `π p`. -/
theorem tfae_forall_exists_dvd_sub_pow [IsHausdorff (Ideal.span {π}) A]
    [IsPrecomplete (Ideal.span {π}) A] (h : π ^ p ∣ (p : A)) :
    [∀ x : A, ∃ y, π ^ p ∣ x - y ^ p, ∀ x : A, ∃ y, (p : A) ∣ x - y ^ p,
      ∀ x : A, ∃ y, π * p ∣ x - y ^ p].TFAE := by
  tfae_have 1 → 3 := exists_mul_dvd_sub_pow
  tfae_have 3 → 2 := fun h3 x ↦ (h3 x).imp fun _ ↦ (dvd_mul_left _ _).trans
  tfae_have 2 → 1 := fun h2 x ↦ (h2 x).imp fun _ ↦ h.trans
  tfae_finish

/-- **Surjective relative Frobenius implies surjective `p`-th power map on `ModP A p`.** If `A` is
`π`-adically complete and separated with `π ^ p ∣ p` and `frobeniusModPow p h` is surjective, then
`x ↦ x ^ p` on `ModP A p = A ⧸ p` is surjective, with no nonunit assumption on `p`. -/
theorem surjective_pow_modP_of_frobeniusModPow_surjective [IsHausdorff (Ideal.span {π}) A]
    [IsPrecomplete (Ideal.span {π}) A] {h : π ^ p ∣ (p : A)}
    (hs : Function.Surjective (frobeniusModPow p h)) :
    Function.Surjective fun x : ModP A p ↦ x ^ p := by
  have hs_mul := exists_mul_dvd_sub_pow ((frobeniusModPow_surjective_iff h).mp hs)
  exact (surjective_pow_modP_iff A).mpr fun a ↦
    (hs_mul a).imp fun _ ↦ (dvd_mul_left (p : A) π).trans

/-- **Surjective relative Frobenius implies surjective Frobenius on `ModP A p`.** -/
theorem surjective_frobenius_modP_of_frobeniusModPow_surjective [IsHausdorff (Ideal.span {π}) A]
    [IsPrecomplete (Ideal.span {π}) A] [ExpChar (ModP A p) p] {h : π ^ p ∣ (p : A)}
    (hs : Function.Surjective (frobeniusModPow p h)) :
    Function.Surjective (frobenius (ModP A p) p) := by
  simpa only [← frobenius_def] using surjective_pow_modP_of_frobeniusModPow_surjective hs

open Ideal in
/-- **Relative Frobenius of a principal-adic completion.** Let `Â` be the `π`-adic completion of
`A` and `π'` the image of `π` in `Â`. Reduction identifies `A ⧸ π ^ n` with `Â ⧸ π' ^ n`
(`AdicCompletion.quotientMap_algebraMap_bijective`), compatibly with `[x] ↦ [x ^ p]`
(`frobeniusModPow_comp_quotientMap`), so the relative Frobenius `Â ⧸ π' → Â ⧸ π' ^ p` is bijective
exactly when `A ⧸ π → A ⧸ π ^ p` is. -/
theorem frobeniusModPow_adicCompletion_bijective_iff (h : π ^ p ∣ (p : A))
    (h' : algebraMap A (AdicCompletion (span {π}) A) π ^ p ∣ (p : AdicCompletion (span {π}) A)) :
    Function.Bijective (frobeniusModPow p h') ↔ Function.Bijective (frobeniusModPow p h) := by
  set f := algebraMap A (AdicCompletion (span {π}) A)
  -- `quotientMap_algebraMap_bijective` is stated for the quotients by `span {π} ^ n` and
  -- `(span {π}).map f ^ n`; `hq` restates it up to equality of ideals, so that it applies to the
  -- quotients by `span {π ^ n}` and `span {f π ^ n}` through which `frobeniusModPow` is defined.
  have hq (n : ℕ) {K : Ideal A} {L : Ideal (AdicCompletion (span {π}) A)}
      (hK : K = span {π} ^ n) (hL : L = (span {π}).map f ^ n) {H : K ≤ L.comap f} :
      Function.Bijective (quotientMap L f H) := by
    subst hK hL
    exact AdicCompletion.quotientMap_algebraMap_bijective (Submodule.fg_span_singleton π) n
  have hmap (n : ℕ) : span {f π ^ n} = (span {π}).map f ^ n := by
    rw [map_span, Set.image_singleton, span_singleton_pow]
  rw [← Function.Bijective.of_comp_iff _ (hq 1 (pow_one _).symm (by rw [← hmap, pow_one])),
    ← RingHom.coe_comp, frobeniusModPow_comp_quotientMap h f h', RingHom.coe_comp,
    Function.Bijective.of_comp_iff' (hq p (span_singleton_pow π p).symm (hmap p))]
  -- The remaining goal is the inclusion `(π) ≤ f⁻¹ (π')` defining the first quotient map.
  exact span_singleton_le_comap_span_singleton f π

end TauCeti
