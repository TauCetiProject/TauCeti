/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Equivariance of the crystalline logarithm

In the completed Fontaine envelope, the logarithm of a Teichmüller lift with untilt one
is additive on products. Agreement at the level-`k` (`p^k`-th) roots of unity gives
agreement of the logarithms modulo `p^k`: the difference is the logarithm of a `p^k`-th
power of a system whose untilt is one. This proves the cyclotomic transformation law
integrally, including at `p = 2`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§2.3.3–2.3.4.
-/

public noncomputable section

open Ideal _root_.WittVector

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O] [Algebra ℤ_[p] (_root_.WittVector p (PreTilt O p))]

local notation "S" => PreTilt O p
local notation "W" => _root_.WittVector p S
variable {ξ : _root_.WittVector p (PreTilt O p)}

local notation "D" => periodPDEnvelope p W ξ
local notation "Dhat" => periodPDEnvelopeCompletion p W ξ
local notation "F" => RingEquiv.symm (frobeniusEquiv S p)

variable (hξ : RingHom.ker (fontaineTheta O p) = span {ξ})

/-- The image of the Teichmüller lift minus one in the divided-power ideal, for a tilt
element with untilt one. -/
def teichmullerSubOnePD (hξ : RingHom.ker (fontaineTheta O p) = span {ξ})
    (x : S) (hx : x.untilt = 1) : periodPDEnvelope.pdIdeal p W ξ :=
  ⟨algebraMap W D (mu p x), by
    have h : mu p x ∈ span {ξ} := by
      rw [← hξ, RingHom.mem_ker]
      exact x.fontaineTheta_mu_eq_zero hx
    obtain ⟨a, ha⟩ := mem_span_singleton.mp h
    rw [ha, map_mul]
    exact mul_mem_right _ _ (periodPDEnvelope.xiIdeal_le_pdIdeal p W ξ
      (periodPDEnvelope.algebraMap_mem_xiIdeal p W ξ))⟩

@[simp]
theorem coe_teichmullerSubOnePD (x : S) (hx : x.untilt = 1) :
    (teichmullerSubOnePD p hξ x hx : D) = algebraMap W D (mu p x) := by
  simp [teichmullerSubOnePD]

/-- The logarithm of the Teichmüller lift of a tilt element with untilt one, evaluated
in the completed envelope of the chosen generator of Fontaine's kernel. -/
def logTeichmuller (hξ : RingHom.ker (fontaineTheta O p) = span {ξ})
    (x : S) (hx : x.untilt = 1) : Dhat :=
  periodPDEnvelopeCompletion.logOneAdd p W ξ (teichmullerSubOnePD p hξ x hx)

/-- The Teichmüller logarithm is the divided-power logarithm applied to the image of
`[x] - 1` in the divided-power ideal. -/
theorem logTeichmuller_eq_logOneAdd (x : S) (hx : x.untilt = 1) :
    logTeichmuller p hξ x hx =
      periodPDEnvelopeCompletion.logOneAdd p W ξ (teichmullerSubOnePD p hξ x hx) := by
  rw [logTeichmuller]

@[simp]
theorem logTeichmuller_one : logTeichmuller p hξ 1 (map_one PreTilt.untilt) = 0 := by
  have hzero : teichmullerSubOnePD p hξ 1 (map_one PreTilt.untilt) = 0 :=
    Subtype.ext (by simp)
  rw [logTeichmuller, hzero, periodPDEnvelopeCompletion.logOneAdd_zero]

/-- The crystalline logarithm sends products of tilt elements with untilt one to sums. -/
theorem logTeichmuller_mul (x y : S) (hx : x.untilt = 1) (hy : y.untilt = 1) :
    logTeichmuller p hξ (x * y) (by simp [hx, hy]) =
      logTeichmuller p hξ x hx + logTeichmuller p hξ y hy := by
  unfold logTeichmuller
  rw [← periodPDEnvelopeCompletion.logOneAdd_add_add_mul]
  congr 1
  apply Subtype.ext
  simp only [coe_teichmullerSubOnePD, Submodule.coe_add, Submodule.coe_smul, smul_eq_mul,
    mu_eq, map_sub, map_one, map_mul]
  ring

/-- The crystalline logarithm of the `n`-th power of a tilt element with untilt one is
`n` times its crystalline logarithm. -/
theorem logTeichmuller_pow (x : S) (hx : x.untilt = 1) (n : ℕ) :
    logTeichmuller p hξ (x ^ n) (by simp [hx]) = n • logTeichmuller p hξ x hx := by
  apply periodPDEnvelopeCompletion.logOneAdd_eq_nsmul
  simp [mu_eq]

/-- Agreement at the level-`k` (`p^k`-th) roots of unity up to exponent `a` gives agreement
of the crystalline logarithms up to that same multiple modulo `p^k`. -/
theorem logTeichmuller_sub_nsmul_mem (x y : S) (hx : x.untilt = 1) (hy : y.untilt = 1)
    {k a : ℕ} (ha : a ≤ p ^ k) (h : (F^[k] y).untilt = (F^[k] x).untilt ^ a) :
    logTeichmuller p hξ y hy - a • logTeichmuller p hξ x hx ∈
      span {((p : Dhat) ^ k)} := by
  -- At level `k`, the complementary exponent cancels the two roots without using inverses.
  let b := p ^ k - a
  let z := (F^[k] y) * (F^[k] x) ^ b
  have hab : a + b = p ^ k := Nat.add_sub_of_le ha
  have hz : z.untilt = 1 := by
    simp only [z, map_mul, map_pow, h, ← pow_add, hab,
      PreTilt.untilt_iterate_frobeniusEquiv_symm_pow, hx]
  have hzpow : z ^ (p ^ k) = y * x ^ b := by
    dsimp only [z]
    rw [mul_pow, pow_right_comm _ b,
      iterate_frobeniusEquiv_symm_pow_p_pow, iterate_frobeniusEquiv_symm_pow_p_pow]
  have heq : logTeichmuller p hξ y hy + b • logTeichmuller p hξ x hx =
      (p ^ k) • logTeichmuller p hξ z hz := calc
    _ = logTeichmuller p hξ (y * x ^ b) (by simp [hx, hy]) := by
      rw [logTeichmuller_mul p hξ y (x ^ b) hy (by simp [hx]), logTeichmuller_pow]
    _ = logTeichmuller p hξ (z ^ (p ^ k)) (by simp [hz]) := by
      congr 1
      exact hzpow.symm
    _ = _ := logTeichmuller_pow p hξ z hz _
  have hm : (p ^ k) • logTeichmuller p hξ z hz -
      (p ^ k) • logTeichmuller p hξ x hx ∈ span {((p : Dhat) ^ k)} := by
    rw [← smul_sub, nsmul_eq_mul, Nat.cast_pow]
    exact mul_mem_right _ _ (mem_span_singleton_self _)
  convert hm using 1
  rw [← heq, ← hab, add_nsmul]
  abel

/-- If the finite-level roots of `y` are those of `x` raised to the reductions of
`c : ℤ_p`, their crystalline logarithms differ by the scalar factor `c`. -/
theorem logTeichmuller_eq_mul (x y : S) (hx : x.untilt = 1) (hy : y.untilt = 1) (c : ℤ_[p])
    (h : ∀ k, (F^[k] y).untilt = (F^[k] x).untilt ^ (c.toZModPow k).val) :
    logTeichmuller p hξ y hy = algebraMap ℤ_[p] Dhat c * logTeichmuller p hξ x hx := by
  apply (IsHausdorff.eq_iff_smodEq (I := span {(p : Dhat)})).mpr
  intro k
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let a := (c.toZModPow k).val
  have ha : a ≤ p ^ k := (ZMod.val_lt _).le
  have hca : (p : ℤ_[p]) ^ k ∣ c - (a : ℤ_[p]) :=
    (PadicInt.toZModPow_eq_iff_dvd_sub k).mp (by rw [map_natCast, ZMod.natCast_zmod_val])
  have hm : algebraMap ℤ_[p] Dhat c - (a : Dhat) ∈ span {((p : Dhat) ^ k)} := by
    simpa only [map_pow, map_sub, map_natCast, mem_span_singleton] using
      map_dvd (algebraMap ℤ_[p] Dhat) hca
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  have hl := logTeichmuller_sub_nsmul_mem p hξ x y hx hy ha (h k)
  rw [nsmul_eq_mul] at hl
  have hmul : (algebraMap ℤ_[p] Dhat c - (a : Dhat)) * logTeichmuller p hξ x hx ∈
      span {((p : Dhat) ^ k)} := mul_mem_right _ _ hm
  convert sub_mem hl hmul using 1
  ring

/-- The Teichmüller logarithm at the cyclotomic system is the crystalline period `log[ε]`. -/
theorem logTeichmuller_eq_cyclotomicLogarithm {ε : S}
    (hε : ε.untilt = 1) (hker : RingHom.ker (fontaineTheta O p) = span {xi p ε}) :
    logTeichmuller p hker ε hε = cyclotomicLogarithm p ε := by
  rw [logTeichmuller_eq_logOneAdd, cyclotomicLogarithm_eq_logOneAdd]
  congr 1
  exact Subtype.ext (by simp)

/-- A ring map `f : O →+* R` between untilts compatible with the kernel generators induces a map
of completed envelopes that sends the Teichmüller logarithm of `x` to the Teichmüller logarithm
of its image under the induced map of tilts. -/
theorem map_logTeichmuller {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
    [IsAdicComplete (span {(p : R)}) R] [Algebra ℤ_[p] (_root_.WittVector p (PreTilt R p))]
    {η : _root_.WittVector p (PreTilt R p)} (hη : RingHom.ker (fontaineTheta R p) = span {η})
    (f : O →+* R) (hf : η ∣ _root_.WittVector.map (PreTilt.map p f) ξ) (x : S) (hx : x.untilt = 1) :
    RingHom.mapPeriodPDEnvelopeCompletion
        (RingHom.mapPeriodPDEnvelope (p := p) (_root_.WittVector.map (PreTilt.map p f)) hf)
        (logTeichmuller p hξ x hx) =
      logTeichmuller p hη (PreTilt.map p f x) (by rw [PreTilt.untilt_natural, hx, map_one]) := by
  rw [logTeichmuller, periodPDEnvelopeCompletion.map_logOneAdd p W ξ _
    (RingHom.isDPMorphism_mapPeriodPDEnvelope _ hf), logTeichmuller]
  congr 1
  apply Subtype.ext
  simp [mu_eq, _root_.WittVector.map_teichmuller]

/-- If a ring endomorphism of `O` acts by the reductions of `c` on the finite-level roots of
the cyclotomic system, its extension to the completed envelope multiplies `log[ε]` by `c`. -/
theorem map_cyclotomicLogarithm_eq_mul {ε : S} (hε : ε.untilt = 1)
    (hker : RingHom.ker (fontaineTheta O p) = span {xi p ε}) (f : O →+* O)
    (hf : xi p ε ∣ _root_.WittVector.map (PreTilt.map p f) (xi p ε)) (c : ℤ_[p])
    (h : ∀ k, f (F^[k] ε).untilt = (F^[k] ε).untilt ^ (c.toZModPow k).val) :
    RingHom.mapPeriodPDEnvelopeCompletion
        (RingHom.mapPeriodPDEnvelope (p := p) (_root_.WittVector.map (PreTilt.map p f)) hf)
        (cyclotomicLogarithm p ε) =
      algebraMap ℤ_[p] (periodPDEnvelopeCompletion p W (xi p ε)) c * cyclotomicLogarithm p ε := by
  rw [← logTeichmuller_eq_cyclotomicLogarithm p hε hker, map_logTeichmuller p hker hker f hf ε hε]
  apply logTeichmuller_eq_mul
  intro k
  rw [← (PreTilt.map p f).map_iterate_frobeniusEquiv_symm p, PreTilt.untilt_natural]
  exact h k

end TauCeti.Perfectoid
