/-
Copyright (c) 2027 TauCeti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.AMax.Basic
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Reduction
import TauCeti.RingTheory.Perfectoid.Pair
import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
import TauCeti.Data.Nat.Digits
public import TauCeti.Topology.Algebra.Valued.NormedValued
import TauCeti.RingTheory.Perfectoid.IsAlgClosed
import TauCeti.RingTheory.Perfectoid.FontaineTheta.RegularPair
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.Primitive.Torsion
import Mathlib.RingTheory.Multiplicity

/-!
# Injectivity of Frobenius on the integral maximal period ring

Over a complete algebraically closed perfectoid field of mixed characteristic `(0, p)`, the
canonical Frobenius on the integral maximal period ring is injective. The same holds for a
`p`-adically complete commutative ring in which `p` is regular and noninvertible, Fontaine's
kernel is
principal, and a tilt element has untilt `p`.
The minimum weight among terms with nonzero coefficients in a finite truncation of the
Teichmüller expansion detects the image of a nonzero element.

## References

* O. Brinon, *On the injectivity of Frobenius on p-adic period rings*,
  Proc. Amer. Math. Soc. **150** (2022), 75–78, Theorem 1.
-/

public noncomputable section

open Finset Polynomial _root_.WittVector
open scoped _root_.NormedField Valued
open TauCeti.periodMaxEnvelopeOfIdeal (Completion)

namespace TauCeti.Perfectoid.AMax

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "A" => AMax p R
local notation "φ" => frobenius p R
private theorem exists_polynomial_truncations {S Q : Type*} [Ring Q]
    (red : A →+* Q[X]) (lift : S → A) (q : S → Q) (c : Q → S)
    (hc : ∀ a, q (c a) = a) (x : A) (hx : red x = X)
    (hlift : ∀ a, red (lift a) = C (q a))
    (hred : ∀ y, red y = 0 → (p : A) ∣ y) {y : A} (hy : y ≠ 0) :
    let L (P : Q[X]) := ∑ n ∈ P.support, lift (c (P.coeff n)) * x ^ n
    ∃ r : ℕ → A,
      (∀ N, y = (∑ k ∈ range N, (p : A) ^ k * L (red (r k))) + p ^ N * r N) ∧
        ∃ k n, n ∈ (red (r k)).support := by
  classical
  intro L
  have hL (P : Q[X]) : red (L P) = P := by
    dsimp only [L]
    calc
      _ = ∑ n ∈ P.support, red (lift (c (P.coeff n)) * x ^ n) := map_sum red.toAddMonoidHom _ _
      _ = ∑ n ∈ P.support, C (P.coeff n) * X ^ n :=
        sum_congr rfl fun n _ => by rw [map_mul, map_pow, hlift, hc, hx]
      _ = P := P.sum_C_mul_X_pow_eq
  have hstep (a : A) : ∃ b : A, a = L (red a) + p * b := by
    have hz : red (a - L (red a)) = 0 := by
      -- Supply the additive homomorphism explicitly to avoid typeclass search on A.
      rw [show red (a - L (red a)) = red a - red (L (red a)) from
        map_sub red.toAddMonoidHom a (L (red a)), hL, sub_self]
    obtain ⟨b, hb⟩ := hred (a - L (red a)) hz
    exact ⟨b, sub_eq_iff_eq_add'.mp hb⟩
  let next : A → A := fun a => (hstep a).choose
  let r : ℕ → A := fun k => (next^[k]) y
  let P : ℕ → Q[X] := fun k => red (r k)
  have hr₀ : r 0 = y := by simp [r]
  have hr (k : ℕ) : r k = L (P k) + p * r (k + 1) := by
    simpa only [r, P, Function.iterate_succ_apply'] using (hstep (r k)).choose_spec
  have htrunc (N : ℕ) :
      y = (∑ k ∈ range N, (p : A) ^ k * L (P k)) + p ^ N * r N := by
    induction N with
    | zero => simp [hr₀]
    | succ N ih =>
      rw [sum_range_succ, ih, hr N, mul_add, pow_succ, mul_assoc, add_assoc]
  -- If every reduction vanishes, each truncation puts y in a higher power of p.
  have hs : ∃ k n, n ∈ (P k).support := by
    by_contra! h
    apply hy
    apply IsHausdorff.eq_zero_of_forall_pow_dvd (p : A)
    intro N
    refine ⟨r N, ?_⟩
    rw [htrunc N]
    suffices (∑ k ∈ range N, (p : A) ^ k * L (P k)) = 0 by rw [this, zero_add]
    refine sum_eq_zero fun k _ => ?_
    have hk : (P k).support = ∅ := eq_empty_iff_forall_notMem.2 (h k)
    rw [support_eq_empty.mp hk, show L 0 = 0 by simp [L], mul_zero]
  exact ⟨r, htrunc, hs⟩

-- The exponent fixes the bounded digit and the second index, and the weight fixes the first.
private theorem coeff_ne_zero_of_min_weight {S Q : Type*} [Semiring Q]
    (red : A →+* Q[X]) (lift : S → A) (q : S → Q)
    (x : A) (hx : red x = X) (hlift : ∀ c, red (lift c) = C (q c))
    (hp0 : red (p : A) = 0) (i : ℕ → ℕ → ℕ) (hi : ∀ k n, i k n < p)
    (d : ℕ → ℕ → S) (J : Finset (Σ _ : ℕ, ℕ)) (m : ℕ)
    (w e : (Σ _ : ℕ, ℕ) → ℕ)
    (hw : ∀ b, w b = b.1 + ((p - 1) * b.2 + i b.1 b.2))
    (he : ∀ b, e b = p * b.2 + i b.1 b.2)
    (hmin : ∀ b ∈ J, m ≤ w b) {a : Σ _ : ℕ, ℕ} (hJ : a ∈ J) (hwa : w a = m)
    (ha : q (d a.1 a.2) ≠ 0) :
    (∑ b ∈ J, red ((p : A) ^ (w b - m) * lift (d b.1 b.2) * x ^ (e b))).coeff
      (e a) ≠ 0 := by
  intro hz
  let F (b : Σ _ : ℕ, ℕ) := (p : A) ^ (w b - m) * lift (d b.1 b.2) * x ^ (e b)
  have hcoeff : (∑ b ∈ J, (red (F b)).coeff (e a)) = 0 := by
    simpa only [F, Polynomial.finsetSum_coeff] using hz
  have hlow (b : Σ _ : ℕ, ℕ) (hb : w b = m) :
      red (F b) = C (q (d b.1 b.2)) * X ^ (e b) := by
    simp [F, hb, hlift, hx]
  have hoff (b : Σ _ : ℕ, ℕ) (hb : b ∈ J) (hba : b ≠ a) :
      (red (F b)).coeff (e a) = 0 := by
    by_cases h : w b = m
    · have hne : e b ≠ e a := by
        intro heq
        have hweights := (hw b).symm.trans (h.trans (hwa.symm.trans (hw a)))
        have hexponents := (he b).symm.trans (heq.trans (he a))
        obtain ⟨hdigit, hn⟩ := Nat.eq_and_eq_of_add_mul_eq (hi b.1 b.2) (hi a.1 a.2)
          (by simpa only [Nat.add_comm, Nat.mul_comm] using hexponents)
        rw [hdigit, hn] at hweights
        have hk := Nat.add_right_cancel hweights
        exact hba (Sigma.ext hk (heq_of_eq hn))
      rw [hlow b h]
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
    · have hh := hmin b hb
      have hpos : w b - m ≠ 0 := by omega
      simp only [F, map_mul, map_pow, hp0, zero_pow hpos, zero_mul, coeff_zero]
  rw [sum_eq_single a hoff (fun h => (h hJ).elim), hlow a hwa] at hcoeff
  exact ha (by simpa [coeff_C_mul, coeff_X_pow] using hcoeff)

private theorem frobenius_polynomial_truncation {S Q : Type*} [Semiring Q]
    (P : ℕ → Q[X]) (lift : S → A) (c : Q → S) (x : A) (m : ℕ)
    (i : ℕ → ℕ → ℕ) (d : ℕ → ℕ → S)
    (hmin : ∀ k ∈ range (m + 1), ∀ n ∈ (P k).support, m ≤ k + ((p - 1) * n + i k n))
    (hterm : ∀ k n, n ∈ (P k).support →
      φ (lift (c ((P k).coeff n)) * x ^ n) =
        (p : A) ^ ((p - 1) * n + i k n) * lift (d k n) * x ^ (p * n + i k n)) :
    φ (∑ k ∈ range (m + 1), (p : A) ^ k *
      ∑ n ∈ (P k).support, lift (c ((P k).coeff n)) * x ^ n) =
      (p : A) ^ m * ∑ b ∈ (range (m + 1)).sigma (fun k => (P k).support),
        (p : A) ^ (b.1 + ((p - 1) * b.2 + i b.1 b.2) - m) * lift (d b.1 b.2) *
          x ^ (p * b.2 + i b.1 b.2) := by
  let w (a : Σ _ : ℕ, ℕ) := a.1 + ((p - 1) * a.2 + i a.1 a.2)
  let e (a : Σ _ : ℕ, ℕ) := p * a.2 + i a.1 a.2
  let F (b : Σ _ : ℕ, ℕ) := (p : A) ^ (w b - m) * lift (d b.1 b.2) * x ^ (e b)
  rw [map_sum, mul_sum]
  -- Expose the support of the double sum so that sum_sigma applies.
  change _ = ∑ b ∈ (range (m + 1)).sigma (fun k => (P k).support), (p : A) ^ m * F b
  rw [sum_sigma]
  refine sum_congr rfl fun k' hk' => ?_
  rw [mul_sum, map_sum]
  refine sum_congr rfl fun n' hn' => ?_
  let b : Σ _ : ℕ, ℕ := ⟨k', n'⟩
  rw [map_mul, map_pow, map_natCast, hterm k' n' hn']
  have hpow : m + (w b - m) = k' + ((p - 1) * n' + i k' n') :=
    Nat.add_sub_of_le (hmin k' hk' n' hn')
  calc
    _ = (p : A) ^ (k' + ((p - 1) * n' + i k' n')) *
        (lift (d k' n') * x ^ (e b)) := by
      rw [pow_add (p : A) k' ((p - 1) * n' + i k' n')]
      -- Normalize the dependent exponent before rearranging factors.
      change _ = _ * (lift (d k' n') * x ^ (p * n' + i k' n'))
      ring
    _ = (p : A) ^ m * F b := by
      rw [← hpow, pow_add (p : A) m (w b - m)]
      dsimp only [F]
      -- Keep the local weight and exponent folded while exposing the normalized term.
      change _ = (p : A) ^ m * ((p : A) ^ (w b - m) * lift (d k' n') * x ^ e b)
      ring

private theorem eq_zero_of_frobenius_eq_zero_of_polynomial_reduction
    {S Q : Type*} [Ring Q]
    (red : A →+* Q[X]) (lift : S → A) (q : S → Q)
    (hq : Function.Surjective q) (x : A) (hx : red x = X)
    (hlift : ∀ c, red (lift c) = C (q c))
    (hred : ∀ y, (p : A) ∣ y ↔ red y = 0)
    (hterm : ∀ c (n : ℕ), q c ≠ 0 → ∃ i < p, ∃ d, q d ≠ 0 ∧
      φ (lift c * x ^ n) =
        (p : A) ^ ((p - 1) * n + i) * lift d * x ^ (p * n + i))
    {y : A} (hy : φ y = 0) : y = 0 := by
  classical
  by_contra hy₀
  -- Lift polynomial coefficients, then iterate division of the difference by p.
  let c : Q → S := Function.surjInv hq
  have hc (a : Q) : q (c a) = a := Function.surjInv_eq hq a
  obtain ⟨r, htrunc, hs⟩ :=
    exists_polynomial_truncations p red lift q c hc x hx hlift (fun a => (hred a).2) hy₀
  let P : ℕ → Q[X] := fun k => red (r k)
  have exist (k n : ℕ) :
      ∃ i < p, ∃ d, n ∈ (P k).support → q d ≠ 0 ∧
        φ (lift (c ((P k).coeff n)) * x ^ n) =
          (p : A) ^ ((p - 1) * n + i) * lift d * x ^ (p * n + i) := by
    by_cases hn : n ∈ (P k).support
    · obtain ⟨i, hi, d, hd, he⟩ := hterm (c ((P k).coeff n)) n
        (by simpa only [hc] using mem_support_iff.mp hn)
      exact ⟨i, hi, d, fun _ => ⟨hd, he⟩⟩
    · exact ⟨0, (Fact.out : p.Prime).pos, c 0, fun h => (hn h).elim⟩
  choose i hi d hd using exist
  let w (a : Σ _ : ℕ, ℕ) := a.1 + ((p - 1) * a.2 + i a.1 a.2)
  let e (a : Σ _ : ℕ, ℕ) := p * a.2 + i a.1 a.2
  obtain ⟨k₀, n₀, h₀⟩ := hs
  have hw : ∃ m, ∃ k n, n ∈ (P k).support ∧ w ⟨k, n⟩ = m := ⟨_, k₀, n₀, h₀, rfl⟩
  -- The weight is at least the residual index, so the truncation at m + 1 contains all minima.
  let m := Nat.find hw
  obtain ⟨k, n, hn, hm⟩ := Nat.find_spec hw
  let J := (range (m + 1)).sigma fun k => (P k).support
  have hkm : k < m + 1 := by dsimp [w] at hm; omega
  have hJ : (⟨k, n⟩ : Σ _ : ℕ, ℕ) ∈ J := mem_sigma.mpr ⟨mem_range.mpr hkm, hn⟩
  -- Every term weighs at least as much as the chosen coefficient.
  have hmin (b : Σ _ : ℕ, ℕ) (hb : b ∈ J) : m ≤ w b :=
    Nat.find_min' hw ⟨b.1, b.2, (mem_sigma.mp hb).2, rfl⟩
  let F (b : Σ _ : ℕ, ℕ) := (p : A) ^ (w b - m) * lift (d b.1 b.2) * x ^ (e b)
  -- Frobenius of the first m + 1 p-adic digits has a common factor p^m.
  have hcollect : φ (∑ k ∈ range (m + 1), (p : A) ^ k *
      ∑ n ∈ (P k).support, lift (c ((P k).coeff n)) * x ^ n) =
      (p : A) ^ m * ∑ b ∈ J, F b :=
    frobenius_polynomial_truncation p P lift c x m i d
      (fun k hk n hn => hmin ⟨k, n⟩ (mem_sigma.mpr ⟨hk, hn⟩))
      (fun k n hn => (hd k n hn).2)
  -- Cancel p^m, then reduce modulo p to detect the selected coefficient.
  have hpRegular : IsLeftRegular (p : A) := by
    simpa only [IsLeftRegular, IsSMulRegular, smul_eq_mul] using
      Completion.isSMulRegular_natCast p (RingHom.ker (fontaineTheta R p))
  have hz : (∑ b ∈ J, F b) + (p : A) * φ (r (m + 1)) = 0 := by
    apply hpRegular.pow m
    rw [htrunc (m + 1), map_add, hcollect, map_mul, map_pow, map_natCast] at hy
    simpa only [mul_add, mul_zero, pow_succ, mul_assoc] using hy
  have hp0 : red (p : A) = 0 := (hred _).1 dvd_rfl
  have hqsum : (∑ b ∈ J, red (F b)) = 0 := by
    simpa only [map_add, map_sum, map_mul, hp0, zero_mul, add_zero, map_zero]
      using congrArg red hz
  exact coeff_ne_zero_of_min_weight p red lift q x hx hlift hp0 i hi d J m w e
    (fun _ => rfl) (fun _ => rfl) hmin hJ hm (hd k n hn).1 (by rw [hqsum, coeff_zero])

end TauCeti.Perfectoid.AMax

namespace TauCeti.Perfectoid

open Ideal
open scoped nonZeroDivisors

section BaseRing

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

local notation "S" => PreTilt R p
local notation "W" => WittVector p S
local notation "I" => RingHom.ker (fontaineTheta R p)
local notation "D" => AMax p R

private theorem AMax.surjective_teichmuller_reduction :
    Function.Surjective
      (fun c : S => Ideal.Quotient.mk (I ⊔ span {(p : W)}) (teichmuller p c)) := by
  intro a
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨z.coeff 0, sub_eq_zero.mp ?_⟩
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  apply (le_sup_right : span {(p : W)} ≤ I ⊔ span {(p : W)})
  rw [mem_span_p_iff_coeff_zero_eq_zero, sub_coeff_zero, teichmuller_coeff_zero, sub_self]

private theorem AMax.teichmuller_reduction_eq_zero_iff {π c : S}
    (hker : I = span {teichmuller p π - (p : W)}) :
    Ideal.Quotient.mk (I ⊔ span {(p : W)}) (teichmuller p c) = 0 ↔ π ∣ c := by
  rw [Ideal.Quotient.eq_zero_iff_mem, hker, ← Ideal.span_insert,
    Ideal.span_pair_sub_right, Ideal.span_pair_comm, WittVector.mem_span_p_teichmuller_iff,
    teichmuller_coeff_zero]

private theorem AMax.exists_frobenius_teichmuller_mul_pow_eq_of_not_dvd
    {π : S} {c : S} (hc : ¬π ∣ c) (x : D) (n : ℕ)
    (hpx : (p : D) * x = algebraMap W D (teichmuller p π))
    (hφx : AMax.frobenius p R x = (p : D) ^ (p - 1) * x ^ p) :
    ∃ i < p, ∃ d : S, ¬π ∣ d ∧
      AMax.frobenius p R (algebraMap W D (teichmuller p c) * x ^ n) =
        (p : D) ^ ((p - 1) * n + i) * algebraMap W D (teichmuller p d) * x ^ (p * n + i) := by
  have hncp : ¬π ^ p ∣ c ^ p := by
    simpa only [← _root_.frobenius_def, ← _root_.frobeniusEquiv_apply, map_dvd_iff] using hc
  have he : FiniteMultiplicity π (c ^ p) :=
    ⟨p - 1, by simpa only [Nat.sub_add_cancel (Fact.out : p.Prime).one_le] using hncp⟩
  have hi := he.multiplicity_lt_iff_not_dvd.mpr hncp
  obtain ⟨d, hd, hnd⟩ := he.exists_eq_pow_mul_and_not_dvd
  let i := multiplicity π (c ^ p)
  refine ⟨i, hi, d, hnd, ?_⟩
  have hφc : AMax.frobenius p R (algebraMap W D (teichmuller p c)) =
      (p : D) ^ i * algebraMap W D (teichmuller p d) * x ^ i := by
    calc
      _ = algebraMap W D (teichmuller p (c ^ p)) := by
        rw [AMax.frobenius_algebraMap, WittVector.frobenius_teichmuller]
        simp only [map_pow]
      _ = ((p : D) * x) ^ i * algebraMap W D (teichmuller p d) := by
        rw [hd]
        simp only [map_mul, map_pow, ← hpx, i]
      _ = _ := by rw [mul_pow]; ac_rfl
  simp only [map_mul, map_pow, hφc, hφx]
  have hp : (((p : D) ^ (p - 1)) ^ n) = (p : D) ^ ((p - 1) * n) := (pow_mul ..).symm
  have hx : (x ^ p) ^ n = x ^ (p * n) := (pow_mul ..).symm
  rw [mul_pow, hp, hx, pow_add, pow_add]
  ac_rfl

/-- Frobenius on the integral maximal period ring of a `p`-adically complete ring is injective
if the prime `p` is a noninvertible nonzerodivisor, Fontaine's kernel is principal, and a tilt
element `π` has untilt equal to `p`. In a domain the regularity condition is that `p ≠ 0`. -/
theorem AMax.frobenius_injective_of_untilt_eq_natCast {π : S} (hπ : π.untilt = (p : R))
    (hp : IsSMulRegular R (p : R)) (hprincipal : (I : Ideal W).IsPrincipal) :
    Function.Injective (AMax.frobenius p R) := by
  let ξ : W := teichmuller p π - (p : W)
  have hmem : ξ ∈ I := RingHom.mem_ker.mpr (by
    simp only [ξ, map_sub, fontaineTheta_teichmuller, map_natCast, hπ, sub_self])
  have hξ : ξ.IsDistinguished := by
    rw [show ξ = teichmuller p π + p * (-1 : W) by simp [ξ, sub_eq_add_neg],
      isDistinguished_teichmuller_add_p_mul_iff, ← WittVector.isUnit_iff_isUnit_coeff_zero]
    exact isUnit_one.neg
  obtain ⟨g, hg⟩ := hprincipal.principal
  have hker : I = span {ξ} := ker_fontaineTheta_eq_span_of_isDistinguished hg hmem hξ
  have hreg := isWeaklyRegular_natCast_of_ker_fontaineTheta_eq_span hker
    hξ.mem_nonZeroDivisors hp
  let ξI : I := ⟨ξ, hmem⟩
  let z : D := Completion.divP p I ξI
  -- Translating by one makes the chart generator [π]/p, whose Frobenius is a monomial.
  let x : D := z + 1
  let J := I ⊔ span {(p : W)}
  let Q := W ⧸ J
  let q : S → Q := fun c => Ideal.Quotient.mk J (teichmuller p c)
  let lift : S → D := fun c => algebraMap W D (teichmuller p c)
  let r : D →+* Q[X] := Completion.reductionModP (ξ := ξI) hker hreg
  let τ : Q[X] ≃ₐ[Q] Q[X] := taylorEquiv (-1 : Q)
  let red : D →+* Q[X] := (τ : Q[X] →+* Q[X]).comp r
  have hcomp (a : D) : red a = τ (r a) := by simp [red, RingHom.comp_apply]
  have hτ (P : Q[X]) : τ P = taylor (-1 : Q) P :=
    DFunLike.congr_fun (coe_taylorEquiv (-1 : Q)) P
  -- Taylor translation sends the shifted generator to X.
  have hx : red x = X := by
    have hr : r z = X := Completion.reductionModP_divP hker hreg
    have hadd : r x = r z + r 1 := map_add r.toAddMonoidHom z 1
    rw [hcomp, hτ, hadd, map_one r, hr, map_add, taylor_X, taylor_one, map_neg, map_one,
      ← sub_eq_add_neg, sub_add_cancel]
  have hlift (c : S) : red (lift c) = C (q c) := by
    rw [hcomp, show r (lift c) = C (q c) from
      Completion.reductionModP_algebraMap hker hreg _, hτ, taylor_C]
  -- The Taylor equivalence preserves the kernel of the original reduction.
  have hred (a : D) : (p : D) ∣ a ↔ red a = 0 := by
    rw [Completion.natCast_dvd_iff_reductionModP_eq_zero (ξ := ξI) hker hreg]
    calc
      r a = 0 ↔ τ (r a) = τ 0 := τ.injective.eq_iff.symm
      _ ↔ red a = 0 := by rw [hcomp, map_zero]
  have hpx : (p : D) * x = lift π := by
    dsimp only [x, lift]
    simp only [mul_add, mul_one, show (p : D) * z = algebraMap W D ξ from
      Completion.natCast_mul_divP p I ξI, ξ, map_sub, map_natCast, sub_add_cancel]
  have hφx : AMax.frobenius p R x = (p : D) ^ (p - 1) * x ^ p := by
    rw [show AMax.frobenius p R x = Completion.frobeniusLift p I WittVector.frobenius
      (WittVector.isFrobeniusLift_frobenius p S) x from
      RingHom.congr_fun (AMax.frobenius_def p) x]
    exact Completion.frobeniusLift_eq_of_natCast_mul_eq p I _ _
      (WittVector.frobenius_teichmuller π) hpx
  have hqd (c : S) : q c = 0 ↔ π ∣ c := AMax.teichmuller_reduction_eq_zero_iff p hker
  refine (injective_iff_map_eq_zero _).2 fun y hy =>
    AMax.eq_zero_of_frobenius_eq_zero_of_polynomial_reduction p red lift q
      (AMax.surjective_teichmuller_reduction p) x hx hlift hred (fun c n hc => ?_) hy
  obtain ⟨i, hi, d, hd, he⟩ :=
    AMax.exists_frobenius_teichmuller_mul_pow_eq_of_not_dvd p ((hqd c).not.mp hc) x n hpx hφx
  exact ⟨i, hi, d, (hqd d).not.mpr hd, he⟩

end BaseRing

variable (p : ℕ) [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [Fact ¬IsUnit (p : 𝒪[K])]

/-- For a complete nontrivially normed ultrametric algebraically closed field of characteristic
zero in which the prime `p` is a nonunit of its valuation ring, Frobenius on the integral
maximal period ring of that valuation ring is injective. -/
theorem AMax.frobenius_injective [IsAlgClosed K] :
    Function.Injective (AMax.frobenius p (𝒪[K])) := by
  let : IsPerfectoidTateRing p K :=
    isPerfectoidTateRing_of_isAlgClosed Valued.integer.norm_natCast_lt_one
  have : IsAbsolutelyIntegrallyClosed 𝒪[K] := .of_isIntegrallyClosed_of_isAlgClosed K
  obtain ⟨π, hπ⟩ := PreTilt.untilt_surjective
    (fun a ↦ IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos)
    (p : 𝒪[K])
  obtain ⟨ξ, _, _, hξ⟩ :=
    Huber.IsRingOfIntegralElements.exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta
      (p := p) (Huber.isRingOfIntegralElements_integer K)
  exact AMax.frobenius_injective_of_untilt_eq_natCast p hπ
    (IsSMulRegular.of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ⟨ξ, hξ⟩

end TauCeti.Perfectoid
