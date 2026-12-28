/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Logarithm
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.TateModule
public import TauCeti.RingTheory.Perfectoid.PeriodRing.ACris
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
import TauCeti.Algebra.Ring.Action.End
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# The integral Tate logarithm

Let `R` be a `p`-adically complete ring in which `p` is not a unit and `θ : W(R♭) → R` Fontaine's
map. If `x` is an element of the tilt with untilt one, then `[x] - 1` lies in `ker θ`, so the
divided-power series for `log [x]` converges in the period ring `A_cris` of `R`, for every prime
including two. The Tate module `ℤ_p(1) = T_p(Rˣ)` is identified with the group of these `x`, and the
logarithm is a `ℤ_p`-linear map from it to `A_cris`. It is defined on the whole Tate module, without
a choice of a compatible system of roots of unity or of a generator of `ker θ`.

The logarithm is natural in `R`, so a monoid acting on `R` acts on its values through `ℤ_p(1)`. For
a group acting on a domain this is the action by the cyclotomic character. Frobenius multiplies the
values by `p`.

## Main definitions

* `ACris.logTeichmuller p`: the additive map `x ↦ log [x]` on the units of the tilt with untilt one.
* `ACris.tateLogarithm p R`: the `ℤ_p`-linear map `ℤ_p(1) → A_cris(R)`.

## Main results

* `ACris.hasSum_logTeichmuller`, `ACris.evalₐ_logTeichmuller`: the logarithmic series, and the
  finite sums which represent it modulo the powers of `p`.
* `ACris.presentation_logTeichmuller`: for a generator `ξ` of `ker θ`, the logarithm in the
  presentation of `A_cris` as the completed divided-power envelope of `ξ`.
* `ACris.map_tateLogarithm`: naturality.
* `ACris.smul_tateLogarithm_eq_cyclotomicCharacter_smul`: the action of a group on a domain.
* `ACris.frobenius_tateLogarithm`: `φ(log [x]) = p log [x]`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.3.3–2.3.4.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] {I : Ideal (WittVector p S)} {ε : S}

/-- Let `ξ = μ / φ⁻¹(μ)` lie in `I`, where `μ = [ε] - 1`. In the completed divided-power envelope of
`I`, the divided powers of `μ` are `φ⁻¹(μ) ^ n` times those of `ξ`. -/
theorem dividedPowers_dpow_algebraMap_mu (hξ : Perfectoid.xi p ε ∈ I) (n : ℕ) :
    (dividedPowers p I).dpow n (algebraMap _ (Completion p I) (Perfectoid.mu p ε)) =
      algebraMap _ (Completion p I)
          ((_root_.WittVector.frobeniusEquiv p S).symm (Perfectoid.mu p ε)) ^ n *
        (dividedPowers p I).dpow n (algebraMap _ (Completion p I) (Perfectoid.xi p ε)) := by
  conv_lhs => rw [Perfectoid.mu_eq_xi_mul_frobeniusEquiv_symm, mul_comm, map_mul,
    (dividedPowers p I).dpow_mul (algebraMap_mem_pdIdeal p I hξ)]

end TauCeti.periodPDEnvelopeOfIdeal.Completion

namespace TauCeti.Perfectoid.Canonical.ACris

open _root_.WittVector TauCeti.PreTilt
open periodPDEnvelopeOfIdeal (Completion)
open periodPDEnvelopeOfIdeal.Completion
open scoped TauCeti.Perfectoid.ACris

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R]

local notation "W" => _root_.WittVector p (PreTilt R p)
local notation "kerθ" => RingHom.ker (fontaineTheta R p)
local notation "T" => TateModule p (Additive Rˣ)
local notation "γ" => dividedPowers p kerθ

private theorem evalₐ_eq_mk_of_sub_mem {D : Type*} [CommRing D] {n k : ℕ}
    {y : AdicCompletion (Ideal.span {(n : D)}) D} {s : D}
    (h : y - algebraMap D _ s ∈ Ideal.span {(n : AdicCompletion (Ideal.span {(n : D)}) D)} ^ k) :
    AdicCompletion.evalₐ (Ideal.span {(n : D)}) k y = Ideal.Quotient.mk _ s := by
  have hker : RingHom.ker (AdicCompletion.evalₐ (Ideal.span {(n : D)}) k :
      AdicCompletion (Ideal.span {(n : D)}) D →+* D ⧸ Ideal.span {(n : D)} ^ k) =
        Ideal.span {(n : AdicCompletion (Ideal.span {(n : D)}) D)} ^ k := by
    simpa only [Ideal.map_pow, Ideal.map_span_natCast] using
      AdicCompletion.ker_evalₐ_eq_map_pow (I := Ideal.span {(n : D)})
        (Submodule.fg_span_singleton _) k
  rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero] at h
  simpa only [RingHom.coe_coe, AlgHom.commutes, Ideal.Quotient.algebraMap_eq] using h

private theorem mu_mem_ker (x : Additive (tateSubgroup R p)) : mu p x.toMul.val.val ∈ kerθ :=
  RingHom.mem_ker.mpr (x.toMul.val.val.fontaineTheta_mu_eq_zero
    (mem_tateSubgroup.mp x.toMul.property))

private def muPD (x : Additive (tateSubgroup R p)) : pdIdeal p kerθ :=
  ⟨algebraMap W (ACris p R) (mu p x.toMul.val.val), algebraMap_mem_pdIdeal p kerθ (mu_mem_ker p x)⟩

/-- The logarithm `x ↦ log [x]` in `A_cris(R)`, on the group of units of the tilt with untilt one,
defined by the divided-power series of `log (1 + ([x] - 1))`. -/
def logTeichmuller : Additive (tateSubgroup R p) →+ ACris p R :=
  AddMonoidHom.mk' (fun x ↦ (γ).logOneAdd (RingHom.id _) (muPD p x)) fun x y ↦ by
    rw [← (γ).logOneAdd_add_add_mul (RingHom.id _) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
      (Ideal.mem_span_singleton_self _)]
    congr 1
    apply Subtype.ext
    simp only [muPD, toMul_add, Subgroup.coe_mul, Units.val_mul, Submodule.coe_add,
      Submodule.coe_smul, smul_eq_mul, mu_eq, map_sub, map_one, map_mul]
    ring

/-- The logarithm of `[x]` is the divided-power logarithm of `1 + ([x] - 1)`. -/
theorem logTeichmuller_eq_logOneAdd (x : Additive (tateSubgroup R p)) :
    logTeichmuller p x = (γ).logOneAdd (RingHom.id _)
      ⟨algebraMap W (ACris p R) (mu p x.toMul.val.val), algebraMap_mem_pdIdeal p kerθ
        (RingHom.mem_ker.mpr (x.toMul.val.val.fontaineTheta_mu_eq_zero
          (mem_tateSubgroup.mp x.toMul.property)))⟩ := (rfl)

/-- The logarithmic series `log [x] = ∑ (-1) ^ n n! γ_(n + 1)([x] - 1)` converges in `A_cris(R)`,
for every prime including two. -/
theorem hasSum_logTeichmuller (x : Additive (tateSubgroup R p)) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * (n.factorial : ACris p R) *
      (γ).dpow (n + 1) (algebraMap W (ACris p R) (mu p x.toMul.val.val))) (logTeichmuller p x) :=
  (γ).hasSum_logOneAdd (RingHom.id _) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) (muPD p x)

/-- If `ξ = μ / φ⁻¹(μ)` lies in `ker θ`, where `μ = [x] - 1`, the logarithm of `[x]` is
`∑ (-1) ^ n n! φ⁻¹(μ) ^ (n + 1) γ_(n + 1)(ξ)`. -/
theorem hasSum_logTeichmuller_of_xi_mem {x : Additive (tateSubgroup R p)}
    (hξ : xi p x.toMul.val.val ∈ kerθ) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * (n.factorial : ACris p R) *
      (algebraMap W (ACris p R)
            ((_root_.WittVector.frobeniusEquiv p (PreTilt R p)).symm (mu p x.toMul.val.val)) ^
              (n + 1) *
        (γ).dpow (n + 1) (algebraMap W (ACris p R) (xi p x.toMul.val.val))))
      (logTeichmuller p x) := by
  simpa only [dividedPowers_dpow_algebraMap_mu p hξ] using hasSum_logTeichmuller p x

/-- Modulo `p ^ k`, the logarithm of `[x]` is any partial sum of its series with at least `p ^ k`
terms. -/
theorem logTeichmuller_sub_sum_mem (x : Additive (tateSubgroup R p)) {k N : ℕ} (hN : p ^ k ≤ N) :
    logTeichmuller p x - ∑ n ∈ Finset.range N, (-1) ^ n * (n.factorial : ACris p R) *
      (γ).dpow (n + 1) (algebraMap W (ACris p R) (mu p x.toMul.val.val)) ∈
        Ideal.span {(p : ACris p R)} ^ k :=
  (γ).logOneAdd_sub_sum_mem (RingHom.id _) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) (muPD p x) hN

/-- The reduction modulo `p ^ k` of the logarithm of `[x]` is a finite sum in the divided-power
envelope before completion. -/
theorem evalₐ_logTeichmuller (x : Additive (tateSubgroup R p)) {k N : ℕ} (hN : p ^ k ≤ N) :
    AdicCompletion.evalₐ (Ideal.span {(p : periodPDEnvelopeOfIdeal p kerθ)}) k
        (logTeichmuller p x) =
      Ideal.Quotient.mk _ (∑ n ∈ Finset.range N, (-1) ^ n * (n.factorial : _) *
        (periodPDEnvelopeOfIdeal.dividedPowers p kerθ).dpow (n + 1)
          (algebraMap W _ (mu p x.toMul.val.val))) := by
  have hsum : ∑ n ∈ Finset.range N, (-1) ^ n * (n.factorial : ACris p R) *
      (γ).dpow (n + 1) (algebraMap W (ACris p R) (mu p x.toMul.val.val)) =
        algebraMap (periodPDEnvelopeOfIdeal p kerθ) (ACris p R)
          (∑ n ∈ Finset.range N, (-1) ^ n * (n.factorial : _) *
            (periodPDEnvelopeOfIdeal.dividedPowers p kerθ).dpow (n + 1)
              (algebraMap W _ (mu p x.toMul.val.val))) := by
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast,
      IsScalarTower.algebraMap_apply W (periodPDEnvelopeOfIdeal p kerθ) (ACris p R),
      dividedPowers_dpow_algebraMap_of_mem p kerθ
        (periodPDEnvelopeOfIdeal.algebraMap_mem_pdIdeal p kerθ (mu_mem_ker p x))]
  have h := logTeichmuller_sub_sum_mem p x hN
  rw [hsum] at h
  exact evalₐ_eq_mk_of_sub_mem h

/-- For a generator `ξ` of `ker θ`, the presentation of `A_cris(R)` as the completed divided-power
envelope of `ξ` sends the logarithm of `[x]` to the logarithm of `1 + ([x] - 1)` in that
envelope. -/
theorem presentation_logTeichmuller {ξ : _root_.WittVector p (PreTilt R p)}
    (hξ : kerθ = Ideal.span {ξ}) (x : Additive (tateSubgroup R p))
    (hx : algebraMap W (periodPDEnvelope p W ξ) (mu p x.toMul.val.val) ∈
      periodPDEnvelope.pdIdeal p W ξ) :
    presentation p hξ (logTeichmuller p x) =
      periodPDEnvelopeCompletion.logOneAdd p W ξ ⟨_, hx⟩ := by
  rw [periodPDEnvelopeCompletion.logOneAdd_eq_dividedPowers_logOneAdd]
  refine ((γ).map_logOneAdd (RingHom.id _) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _)
    (RingHom.id (periodPDEnvelopeCompletion p W ξ)) (isDPMorphism_presentation p hξ)
    (presentation p hξ : ACris p R →+* periodPDEnvelopeCompletion p W ξ)
    (continuous_presentation p hξ) rfl (muPD p x)).trans ?_
  refine Eq.trans ?_ (DividedPowers.map_logOneAdd _ _
    (periodPDEnvelopeCompletion.isAdic p W ξ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) (RingHom.id (periodPDEnvelopeCompletion p W ξ))
    (periodPDEnvelopeCompletion.isDPMorphism_algebraMap_completion p W ξ)
    (RingHom.id _) continuous_id rfl ⟨_, hx⟩).symm
  congr 1
  apply Subtype.ext
  simp only [muPD, RingHom.coe_coe, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply W
    (periodPDEnvelope p W ξ) (periodPDEnvelopeCompletion p W ξ)]

variable (R) in
/-- **The integral Tate logarithm.** The `ℤ_p`-linear map `ℤ_p(1) → A_cris(R)` which sends a
compatible system of `p`-power roots of unity to `log [x]`, for the corresponding element `x` of the
tilt.

This realises TauCetiRoadmap, `PadicPeriodRings/README.md`, §4.3 at `ece7efb69`: "Construct the
canonical logarithmic map `ℤ_p(1)=lim μ_(p^n)(C)→ACris` on the whole Tate module, without choosing a
basis". -/
def tateLogarithm : T →ₗ[ℤ_[p]] ACris p R :=
  let f := (logTeichmuller p).comp (tateModuleEquiv R p).symm.toAddMonoidHom
  have : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) (ACris p R) :=
    IsHausdorff.of_map (J := Ideal.span {(p : ACris p R)})
      (PadicInt.map_maximalIdeal_eq_span_p (algebraMap ℤ_[p] (ACris p R))).le
  { f with map_smul' := PadicInt.map_smul_of_isHausdorff f }

/-- The Tate logarithm is the series for the corresponding tilt unit. -/
theorem tateLogarithm_apply (x : T) :
    tateLogarithm p R x = logTeichmuller p ((tateModuleEquiv R p).symm x) := (rfl)

/-- Evaluation on the compatible system of roots associated to a tilt unit. -/
@[simp]
theorem tateLogarithm_tateModuleEquiv (x : Additive (tateSubgroup R p)) :
    tateLogarithm p R (tateModuleEquiv R p x) = logTeichmuller p x := by
  rw [tateLogarithm_apply, AddEquiv.symm_apply_apply]

/-- If the `p ^ k`-th roots of unity of the system `y` are those of the system `x` raised to the
residues of `c ∈ ℤ_p` modulo `p ^ k`, then `log [y] = c log [x]`. -/
theorem logTeichmuller_eq_smul {x y : Additive (tateSubgroup R p)} {c : ℤ_[p]}
    (h : ∀ k, (((frobeniusEquiv (PreTilt R p) p).symm)^[k] y.toMul.val.val).untilt =
      (((frobeniusEquiv (PreTilt R p) p).symm)^[k] x.toMul.val.val).untilt ^
        (c.toZModPow k).val) :
    logTeichmuller p y = c • logTeichmuller p x := by
  have hxy : tateModuleEquiv R p y = c • tateModuleEquiv R p x :=
    eq_smul_iff_untilt_iterate.mpr (by simpa only [AddEquiv.symm_apply_apply] using h)
  rw [← tateLogarithm_tateModuleEquiv, hxy, map_smul, tateLogarithm_tateModuleEquiv]

section Map

variable {S : Type*} [CommRing S] [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]
  (f : R →+* S)

/-- The Teichmüller logarithm commutes with maps of untilts. -/
@[simp]
theorem map_logTeichmuller (x : Additive (tateSubgroup R p)) :
    map p f (logTeichmuller p x) =
      logTeichmuller p (.ofMul ((PreTilt.map p f x.toMul.val.val).toTateSubgroup
        (by rw [PreTilt.untilt_natural, mem_tateSubgroup.mp x.toMul.property, map_one]))) := by
  rw [logTeichmuller_eq_logOneAdd, logTeichmuller_eq_logOneAdd]
  refine ((γ).map_logOneAdd (RingHom.id _) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) (RingHom.id _) (isDPMorphism_map p f)
    (map p f : ACris p R →+* _) (continuous_map p f) rfl _).trans ?_
  congr 1
  apply Subtype.ext
  simp only [RingHom.coe_coe, map_algebraMap, toMul_ofMul,
    _root_.PreTilt.coe_toTateSubgroup, mu_eq, map_sub, map_one, map_teichmuller]

/-- The integral Tate logarithm is natural for maps of untilts. -/
@[simp]
theorem map_tateLogarithm (x : T) :
    map p f (tateLogarithm p R x) =
      tateLogarithm p S (TateModule.map (Units.map f.toMonoidHom).toAdditive x) := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv R p).surjective x
  rw [f.map_tateModuleEquiv, tateLogarithm_tateModuleEquiv, tateLogarithm_tateModuleEquiv,
    map_logTeichmuller]

end Map

section Action

/-- The action on the integral Tate logarithm is induced by the action on Tate systems. -/
theorem smul_tateLogarithm {G : Type*} [Monoid G] [MulSemiringAction G R] (g : G) (x : T) :
    g • tateLogarithm p R x =
      tateLogarithm p R (TateModule.map
        (Units.map (_root_.MulSemiringAction.toRingHom G R g).toMonoidHom).toAdditive x) := by
  rw [smul_def, map_tateLogarithm]

/-- A group acting on a domain acts on the values of the integral Tate logarithm by the cyclotomic
character. -/
theorem smul_tateLogarithm_eq_cyclotomicCharacter_smul [IsDomain R] {G : Type*} [Group G]
    [MulSemiringAction G R] (g : G) (x : T) :
    g • tateLogarithm p R x =
      (cyclotomicCharacter R p (_root_.MulSemiringAction.toRingEquiv G R g)).val •
        tateLogarithm p R x := by
  rw [smul_tateLogarithm, MulSemiringAction.toRingHom_eq_toRingEquiv,
    RingHom.toMonoidHom_eq_coe, RingEquiv.tateModuleMap_eq_smul, map_smul]

end Action

/-- The Frobenius of `A_cris` sends the logarithm of `[x]` to that of `[x ^ p]`. -/
@[simp]
theorem frobenius_logTeichmuller (x : Additive (tateSubgroup R p)) :
    frobenius p R (logTeichmuller p x) = logTeichmuller p (p • x) := by
  rw [logTeichmuller_eq_logOneAdd, logTeichmuller_eq_logOneAdd]
  refine ((γ).map_logOneAdd (RingHom.id _) (isAdic p kerθ) (Fact.out : p.Prime).ne_zero
    (Ideal.mem_span_singleton_self _) (RingHom.id _) (isDPMorphism_frobenius p)
    (frobenius p R : ACris p R →+* _) (continuous_frobenius p) rfl _).trans ?_
  congr 1
  apply Subtype.ext
  simp [mu_eq]

/-- The Frobenius of `A_cris` multiplies the values of the integral Tate logarithm by `p`. -/
@[simp]
theorem frobenius_tateLogarithm (x : T) :
    frobenius p R (tateLogarithm p R x) = p * tateLogarithm p R x := by
  obtain ⟨y, rfl⟩ := (tateModuleEquiv R p).surjective x
  rw [tateLogarithm_tateModuleEquiv, frobenius_logTeichmuller, map_nsmul, nsmul_eq_mul]

end TauCeti.Perfectoid.Canonical.ACris
