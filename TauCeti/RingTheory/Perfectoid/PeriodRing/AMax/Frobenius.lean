/-
Copyright (c) 2027 TauCeti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.AMax
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Reduction
import TauCeti.RingTheory.Perfectoid.Pair
import TauCeti.RingTheory.Huber.ValuedField
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Perfectoid.Basic
import TauCeti.RingTheory.Regular.PrimePair
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.WittVector.Primitive.Basic
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
import TauCeti.RingTheory.Perfectoid.Untilt

/-!
# Injectivity of Frobenius on the integral maximal period ring

Over a complete algebraically closed perfectoid field, the canonical Frobenius on the integral
maximal period ring is injective. The lowest nonzero weight in a finite truncation of the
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

private theorem eq_zero_of_frobenius_eq_zero_of_polynomial_reduction
    {S Q : Type*} [CommRing Q]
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
  let L : Q[X] → A := fun P => ∑ n ∈ P.support, lift (c (P.coeff n)) * x ^ n
  have hL (P : Q[X]) : red (L P) = P := by
    dsimp only [L]
    calc
      _ = ∑ j ∈ P.support, red (lift (c (P.coeff j)) * x ^ j) :=
        map_sum red.toAddMonoidHom _ _
      _ = ∑ j ∈ P.support, C (P.coeff j) * X ^ j := by
        refine sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow, hlift, hc, hx]
      _ = P := P.sum_C_mul_X_pow_eq
  have hstep (a : A) : ∃ b : A, a = L (red a) + p * b := by
    have hz : red (a - L (red a)) = 0 := by
      have h := map_sub red.toAddMonoidHom a (L (red a))
      -- The additive-hom lemma avoids an ambiguous hom-class search on the completion.
      change red (a - L (red a)) = red a - red (L (red a)) at h
      rw [h, hL, sub_self]
    obtain ⟨b, hb⟩ := (hred (a - L (red a))).2 hz
    exact ⟨b, sub_eq_iff_eq_add'.mp hb⟩
  let next : A → A := fun a => (hstep a).choose
  let r : ℕ → A := fun k => (next^[k]) y
  let P : ℕ → Q[X] := fun k => red (r k)
  have hr₀ : r 0 = y := rfl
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
    apply hy₀
    apply IsHausdorff.eq_zero_of_forall_pow_dvd (p : A)
    intro N
    refine ⟨r N, ?_⟩
    rw [htrunc N]
    suffices (∑ k ∈ range N, (p : A) ^ k * L (P k)) = 0 by rw [this, zero_add]
    refine sum_eq_zero fun k _ => ?_
    have hk : (P k).support = ∅ := eq_empty_iff_forall_notMem.2 (h k)
    simp [L, hk]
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
  have hw : ∃ m, ∃ k n, n ∈ (P k).support ∧ w ⟨k, n⟩ = m := by
    obtain ⟨k, n, h⟩ := hs
    exact ⟨_, k, n, h, rfl⟩
  -- The weight is at least the residual index, so the truncation at m + 1 contains all minima.
  let m := Nat.find hw
  obtain ⟨k, n, hn, hm⟩ := Nat.find_spec hw
  let a : Σ _ : ℕ, ℕ := ⟨k, n⟩
  have hwa : w a = m := hm
  let J := (range (m + 1)).sigma fun k => (P k).support
  have hJ : a ∈ J := by
    refine mem_sigma.mpr ⟨mem_range.mpr ?_, hn⟩
    -- Expose the first projection of the chosen sigma index for the weight bound.
    change k < m + 1
    dsimp [w, a] at hwa
    omega
  have hmin (b : Σ _ : ℕ, ℕ) (hb : b ∈ J) : m ≤ w b :=
    Nat.find_min' hw ⟨b.1, b.2, (mem_sigma.mp hb).2, rfl⟩
  -- Exponents lie in disjoint length-p blocks. Within one weight they recover both indices.
  have heq (b : Σ _ : ℕ, ℕ) (hwab : w b = w a) (heab : e b = e a) : b = a := by
    have hlt (b c : Σ _ : ℕ, ℕ) (h : b.2 < c.2) : e b < e c := by
      have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hh
      have hib := hi b.1 b.2
      dsimp [e]
      omega
    have hn' : b.2 = a.2 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · exact (hlt b a h).ne heab
      · exact (hlt a b h).ne heab.symm
    dsimp [e] at heab
    dsimp [w] at hwab
    have hi' : i b.1 b.2 = i a.1 a.2 := by
      have hh : p * a.2 + i b.1 b.2 = p * a.2 + i a.1 a.2 := by
        calc
          _ = p * b.2 + i b.1 b.2 := by rw [hn']
          _ = _ := heab
      exact Nat.add_left_cancel hh
    have hk' : b.1 = a.1 := by
      have hh : (p - 1) * b.2 = (p - 1) * a.2 := congrArg ((p - 1) * ·) hn'
      omega
    rcases b with ⟨b₁, b₂⟩
    obtain rfl : b₁ = k := hk'
    obtain rfl : b₂ = n := hn'
    rfl
  let F (b : Σ _ : ℕ, ℕ) := (p : A) ^ (w b - m) * lift (d b.1 b.2) * x ^ (e b)
  have hcollect :
      φ (∑ k ∈ range (m + 1), (p : A) ^ k * L (P k)) =
        (p : A) ^ m * ∑ b ∈ J, F b := by
    rw [map_sum, mul_sum]
    -- Expose the support of the double sum so that sum_sigma applies.
    change _ = ∑ b ∈ (range (m + 1)).sigma (fun k => (P k).support), (p : A) ^ m * F b
    rw [sum_sigma]
    refine sum_congr rfl fun k' hk' => ?_
    dsimp only [L]
    rw [mul_sum, map_sum]
    refine sum_congr rfl fun n' hn' => ?_
    let b : Σ _ : ℕ, ℕ := ⟨k', n'⟩
    have hb : b ∈ J := mem_sigma.mpr ⟨hk', hn'⟩
    rw [map_mul, map_pow, map_natCast, (hd k' n' hn').2]
    have hpow : m + (w b - m) = k' + ((p - 1) * n' + i k' n') :=
      Nat.add_sub_of_le (hmin b hb)
    calc
      _ = (p : A) ^ (k' + ((p - 1) * n' + i k' n')) *
          (lift (d k' n') * x ^ (e b)) := by
        rw [pow_add (p : A) k' ((p - 1) * n' + i k' n')]
        -- Normalize the dependent exponent before rearranging factors.
        change _ = _ * (lift (d k' n') * x ^ (p * n' + i k' n'))
        ring
      _ = (p : A) ^ m * F b := by
        rw [← hpow, pow_add (p : A) m (w b - m)]
        -- Keep the local weight and exponent folded while exposing the normalized term.
        change _ = (p : A) ^ m * ((p : A) ^ (w b - m) * lift (d k' n') * x ^ e b)
        ring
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
  -- Only the minimizing term can contribute to the coefficient at its exponent.
  have hcoeff : (∑ b ∈ J, (red (F b)).coeff (e a)) = 0 := by
    simpa only [map_sum, map_zero, lcoeff_apply] using congrArg (lcoeff Q (e a)) hqsum
  have hlow (b : Σ _ : ℕ, ℕ) (hb : w b = m) :
      red (F b) = C (q (d b.1 b.2)) * X ^ (e b) := by
    simp [F, hb, hlift, hx]
  have hoff (b : Σ _ : ℕ, ℕ) (hb : b ∈ J) (hba : b ≠ a) :
      (red (F b)).coeff (e a) = 0 := by
    by_cases h : w b = m
    · have hne : e b ≠ e a := fun hh => hba (heq b (h.trans hwa.symm) hh)
      rw [hlow b h]
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
    · have hh := hmin b hb
      have hpos : w b - m ≠ 0 := by omega
      simp only [F, map_mul, map_pow, hp0, zero_pow hpos, zero_mul, coeff_zero]
  rw [sum_eq_single a hoff (fun h => (h hJ).elim), hlow a hwa] at hcoeff
  exact (hd k n hn).1 (by simpa [coeff_C_mul, coeff_X_pow, a] using hcoeff)

end TauCeti.Perfectoid.AMax

namespace TauCeti.Perfectoid

open Ideal RingTheory.Sequence

variable (p : ℕ) [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidTateRing p K] [CharZero K]
  [Fact ¬IsUnit (p : 𝒪[K])] [IsAdicComplete (span {(p : 𝒪[K])}) (𝒪[K])]

local notation "S" => PreTilt (𝒪[K]) p
local notation "W" => WittVector p S
local notation "I" => RingHom.ker (fontaineTheta (𝒪[K]) p)
local notation "D" => AMax p (𝒪[K])


private theorem AMax.eq_zero_of_frobenius_eq_zero_of_sharp_natCast {π : S}
    (hπ : π.untilt = (p : 𝒪[K])) {y : D} (hy : frobenius p (𝒪[K]) y = 0) : y = 0 := by
  classical
  -- The distinguished element gives a principal, weakly regular chart.
  let ξ : W := teichmuller p π - (p : W)
  have hker : I = span {ξ} := by
    have hmem : teichmuller p π - (p : W) ∈ I := RingHom.mem_ker.mpr (by
      rw [map_sub, fontaineTheta_teichmuller, map_natCast, hπ, sub_self])
    apply (Huber.IsRingOfIntegralElements.ker_fontaineTheta_eq_span_iff_isDistinguished
      (Huber.isRingOfIntegralElements_integer K) hmem).2
    have hh : teichmuller p π - (p : W) = teichmuller p π + p * (-1 : W) := by
      rw [mul_neg_one, sub_eq_add_neg]
    rw [hh, isDistinguished_teichmuller_add_p_mul_iff]
    rw [← WittVector.isUnit_iff_isUnit_coeff_zero]
    exact isUnit_one.neg
  have hξ₀ : ξ.coeff 0 = π := by
    simp [ξ, sub_coeff_zero, teichmuller_coeff_zero]
  have hπ₀ : π ≠ 0 := by
    intro h
    have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    apply hp
    have hh := congrArg Subtype.val hπ
    simpa [h, PreTilt.untilt_zero] using hh.symm
  have hreg : IsWeaklyRegular W [(p : W), ξ] := by
    refine isWeaklyRegular_pair_of_dvd_mul_left
      WittVector.isRegular_natCast.left.isSMulRegular fun z hz => ?_
    have h := (mem_span_p_iff_coeff_zero_eq_zero (ξ * z)).1 (mem_span_singleton.mpr hz)
    rw [WittVector.mul_coeff_zero, hξ₀] at h
    exact mem_span_singleton.mp ((mem_span_p_iff_coeff_zero_eq_zero z).2
      ((mul_eq_zero.mp h).resolve_left hπ₀))
  -- The quotient of the Witt coefficients kills precisely the tilt multiples of π.
  let J := I ⊔ span {(p : W)}
  let Q := W ⧸ J
  let mk : W →+* Q := Ideal.Quotient.mk J
  let q : S → Q := fun c => mk (teichmuller p c)
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨z.coeff 0, sub_eq_zero.mp ?_⟩
    -- Use the local quotient map before reducing its kernel to the Witt-vector criterion.
    change mk (teichmuller p (z.coeff 0)) - mk z = 0
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    apply (show span {(p : W)} ≤ J from le_sup_right)
    rw [mem_span_p_iff_coeff_zero_eq_zero, sub_coeff_zero, teichmuller_coeff_zero, sub_self]
  have hξq : mk ξ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((show I ≤ J from le_sup_left) (hker.symm ▸ mem_span_singleton_self ξ))
  have hpq : mk (p : W) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((show span {(p : W)} ≤ J from le_sup_right) (mem_span_singleton_self (p : W)))
  have hqπ : q π = 0 := by
    -- Unfold the local coefficient lift to apply the two generators of the quotient.
    change mk (teichmuller p π) = 0
    rw [show teichmuller p π = ξ + (p : W) by simp [ξ], map_add, hξq, hpq, add_zero]
  have hqd (c : S) : q c = 0 ↔ π ∣ c := by
    constructor
    · intro hc
      let g : W →+* (S ⧸ span {π}) :=
        (Ideal.Quotient.mk (span {π})).comp (WittVector.constantCoeff : W →+* S)
      have hgξ : g ξ = 0 := by
        -- Expose the composite map's constant coefficient to use hξ₀.
        change Ideal.Quotient.mk (span {π}) (ξ.coeff 0) = 0
        rw [hξ₀]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self π)
      have hgp : g (p : W) = 0 := by
        change Ideal.Quotient.mk (span {π}) ((p : W).coeff 0) = 0
        simp
      have hle : J ≤ RingHom.ker g := by
        change I ⊔ span {(p : W)} ≤ RingHom.ker g
        rw [hker, sup_le_iff, span_singleton_le_iff_mem, span_singleton_le_iff_mem]
        exact ⟨RingHom.mem_ker.mpr hgξ, RingHom.mem_ker.mpr hgp⟩
      have hz := congrArg (Ideal.Quotient.lift J g hle) hc
      change g (teichmuller p c) = (Ideal.Quotient.lift J g hle) 0 at hz
      rw [map_zero] at hz
      change Ideal.Quotient.mk (span {π}) ((teichmuller p c).coeff 0) = 0 at hz
      rwa [teichmuller_coeff_zero, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at hz
    · rintro ⟨b, rfl⟩
      change mk (teichmuller p (π * b)) = 0
      rw [map_mul, map_mul, show mk (teichmuller p π) = 0 from hqπ, zero_mul]
  let ξI : I := ⟨ξ, hker.symm ▸ mem_span_singleton_self ξ⟩
  let z : D := Completion.divP p I ξI
  -- Translating by one makes the chart generator [π]/p, whose Frobenius is a monomial.
  let x : D := z + 1
  let lift : S → D := fun c => algebraMap W D (teichmuller p c)
  let r : D →+* Q[X] := Completion.reductionModP (ξ := ξI) hker hreg
  let τ : Q[X] ≃ₐ[Q] Q[X] := taylorEquiv (-1 : Q)
  let red : D →+* Q[X] := τ.toRingEquiv.toRingHom.comp r
  have hx : red x = X := by
    have hz : r z = X := Completion.reductionModP_divP hker hreg
    -- Expose the chart reduction and the Taylor translation separately.
    change τ (r (z + 1)) = X
    have ht : r (z + 1) = r z + r 1 := map_add r.toAddMonoidHom z 1
    rw [ht, map_one r, hz, map_add τ, map_one τ]
    have hτX : τ (X : Q[X]) = X - 1 := by
      change taylor (-1 : Q) X = _
      simp [sub_eq_add_neg]
    rw [hτX, sub_add_cancel]
  have hlift (c : S) : red (lift c) = C (q c) := by
    change τ (r (algebraMap W D (teichmuller p c))) = C (q c)
    rw [show r (algebraMap W D (teichmuller p c)) = C (q c) from
      Completion.reductionModP_algebraMap hker hreg _]
    change taylor (-1 : Q) (C (q c)) = C (q c)
    simp only [taylor_C]
  have hred (a : D) : (p : D) ∣ a ↔ red a = 0 := by
    rw [Completion.natCast_dvd_iff_reductionModP_eq_zero (ξ := ξI) hker hreg]
    change r a = 0 ↔ τ (r a) = 0
    exact ⟨fun h => h ▸ map_zero τ, fun h => τ.injective (h.trans (map_zero τ).symm)⟩
  have hpx : (p : D) * x = lift π := by
    change (p : D) * (z + 1) = algebraMap W D (teichmuller p π)
    rw [mul_add, mul_one, show (p : D) * z = algebraMap W D ξ from
      Completion.natCast_mul_divP p I ξI]
    simp [ξ]
  have hφx : frobenius p (𝒪[K]) x = (p : D) ^ (p - 1) * x ^ p := by
    rw [show (frobenius p (𝒪[K])) x =
      Completion.frobeniusLift p I WittVector.frobenius
        (WittVector.isFrobeniusLift_frobenius p S) x from
      RingHom.congr_fun (frobenius_def p) x]
    exact Completion.frobeniusLift_eq_of_natCast_mul_eq p I _ _
      (WittVector.frobenius_teichmuller π) hpx
  -- Normalize the Frobenius of a term using the largest dividing power of π.
  refine eq_zero_of_frobenius_eq_zero_of_polynomial_reduction p red lift q hq x hx hlift hred
    (fun c n hc => ?_) hy
  have hnc := (hqd c).not.mp hc
  have hncp : ¬π ^ p ∣ c ^ p := fun h =>
    hnc ((IsIntegrallyClosed.pow_dvd_pow_iff (Fact.out : p.Prime).ne_zero).mp h)
  have he : ∃ i : ℕ, ¬π ^ (i + 1) ∣ c ^ p := by
    refine ⟨p - 1, ?_⟩
    rwa [Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  let i := Nat.find he
  have hi : i < p := by
    have hle := Nat.find_min' he (show ¬π ^ (p - 1 + 1) ∣ c ^ p by
      rwa [Nat.sub_add_cancel (Fact.out : p.Prime).one_le])
    change i ≤ p - 1 at hle
    have := (Fact.out : p.Prime).pos
    omega
  have hdiv : π ^ i ∣ c ^ p := by
    cases hi' : i with
    | zero => simp
    | succ j =>
      by_contra h
      have hjlt : j < Nat.find he := by change j < i; omega
      exact Nat.find_min he hjlt (by simpa only [← hi'] using h)
  obtain ⟨d, hd⟩ := hdiv
  refine ⟨i, hi, d, fun h => Nat.find_spec he ?_, ?_⟩
  · obtain ⟨u, hu⟩ := (hqd d).mp h
    refine ⟨u, hd.trans ?_⟩
    rw [hu, pow_succ, mul_assoc]
  have hφc : frobenius p (𝒪[K]) (lift c) = (p : D) ^ i * lift d * x ^ i := by
    change frobenius p (𝒪[K]) (algebraMap W D (teichmuller p c)) = _
    rw [frobenius_algebraMap, WittVector.frobenius_teichmuller, ← map_pow, hd, map_mul,
      map_pow, map_mul, map_pow]
    change lift π ^ i * lift d = _
    rw [← hpx, mul_pow]
    ac_rfl
  rw [map_mul, map_pow, hφc, hφx, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
  ring

/-- Frobenius on the integral maximal period ring of the integers of a complete algebraically
closed perfectoid field is injective. -/
theorem AMax.frobenius_injective [IsAlgClosed K] :
    Function.Injective (AMax.frobenius p (𝒪[K])) := by
  have hroots : ∃ π : S, π.untilt = (p : 𝒪[K]) := by
    apply PreTilt.untilt_surjective
    intro a
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (Fact.out : p.Prime).pos
    have hb₁ : Valued.v b ≤ 1 := by
      by_contra! h
      have hlt : 1 < Valued.v b ^ p := one_lt_pow₀ h (Fact.out : p.Prime).ne_zero
      rw [← map_pow, hb] at hlt
      exact hlt.not_ge a.property
    exact ⟨⟨b, hb₁⟩, Subtype.ext hb⟩
  obtain ⟨π, hπ⟩ := hroots
  exact (injective_iff_map_eq_zero _).2 fun _ =>
    AMax.eq_zero_of_frobenius_eq_zero_of_sharp_natCast p hπ

end TauCeti.Perfectoid
