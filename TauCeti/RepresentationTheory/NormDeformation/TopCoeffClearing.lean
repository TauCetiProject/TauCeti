/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.MapMulMem
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Regular.SMul

/-!
# Clearing denominators off the top coefficient of a norm deformation

This file proves the final, module-theoretic step of the first-order norm-deformation argument at
auxiliary primes (see `TauCeti.RepresentationTheory.NormDeformation.Basic`). An algebra map
`act : T →ₐ[R] E` sends a multivariate polynomial `𝒟 : MvPolynomial J T`, through its squarefree
coefficients `𝒟.coeff (∑ j ∈ S, Finsupp.single j 1)`, into operators acting on a module `V`. We are
given an element `u` of a lattice-like `E`-stable submodule `L` and a vector `y` that need not lie
in `L`, tied together by a norm `Nm` and a projection relation. The result is that multiplying the
top coefficient of `𝒟` by `A ^ (i + 1)` moves `act (A ^ (i + 1) * 𝒟_univ) • y` into `L`.

The data model the auxiliary-prime operators of a Taylor–Wiles patching argument: `Nm` is a norm,
`𝒩` is the family of norm-deformation coefficients, `σ` is the reduction defining a congruence, and
`Y` records the factorisation of `σ (act (c • (A * δ₀)) ^ i * 𝒩 K)` through `Nm`. The ingredient
`TauCeti.map_smul_mul_pow_sub_mul_mem` turns the first-order congruence `C (δ₀ - algebraMap R T n₀)
* 𝒟 ∈ I` into the power congruence that the argument consumes.

* `TauCeti.act_pow_mul_top_coeff_smul_mem`: if `C (δ₀ - algebraMap R T n₀) * 𝒟` lies in an ideal
  `I` every element `f` of which satisfies `σ (∑ K, 𝒩 Kᶜ * act f_K) = 0`; if `σ` identifies the
  factorisation `σ (act (c • (A * δ₀)) ^ i * 𝒩 K) = σ (Y K * Nm)`; if `(n₀ * c) ^ (i + 1)` acts
  regularly on `V`; if the lower squarefree coefficients of `𝒟` annihilate `y`; and if `u` is tied
  to `y` by `Nm • u = l` and `act (A * δ₀) • l = n₀ • act A • y` with `act δ₀ • y = n₀ • y`, then
  `act (A ^ (i + 1) * 𝒟_univ) • y ∈ L` for every `E`-submodule `L ∋ u`.

## Provenance

Adapted from `New.Patching.BaseLevel.sum_mul_residueRep_apply_eq_smul` and
`New.Patching.BaseLevel.smul_top_coeff_mem_ellIntegralForms` in
`grh/src/New/Congruences/FirstOrder/AuxiliaryPrimeTie.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), abstracted from Hecke algebras and modular forms to an
arbitrary algebra map and module.
-/

public section

open MvPolynomial

namespace TauCeti

section Clearing

variable {R T E V J : Type*} [CommSemiring R] [CommSemiring T] [Algebra R T]
  [Semiring E] [Algebra R E] [AddCommMonoid V] [Module R V] [Module E V] [IsScalarTower R E V]
  [Fintype J] [DecidableEq J]

/-- Evaluation of the deformation sum at `u`. If the lower squarefree coefficients of
`𝒟 : MvPolynomial J T` annihilate `y`, if `Y ∅ = act (c • (A * δ₀)) ^ i`, if `Nm` commutes with
every `act s`, and if `Nm • u = l`, `act (A * δ₀) • l = n₀ • act A • y`, `act δ₀ • y = n₀ • y`, then
only the top term `S = Finset.univ` survives and
`(∑ S, Y Sᶜ * (Nm * act (c • (A * δ₀) * 𝒟_S))) • u = (n₀ * c) ^ (i + 1) • (act (A ^ (i + 1) *
𝒟_univ) • y)`. -/
private theorem sum_mul_mul_act_smul_eq (𝒟 : MvPolynomial J T) (act : T →ₐ[R] E) (Nm : E)
    (hNm : ∀ s : T, Nm * act s = act s * Nm) {A δ₀ : T} {n₀ c : R} {u l y : V} {i : ℕ}
    (hu : Nm • u = l) (h_proj : act (A * δ₀) • l = n₀ • (act A • y))
    (h_lift : act δ₀ • y = n₀ • y) {Y : Finset J → E}
    (hY_empty : Y ∅ = act (c • (A * δ₀)) ^ i)
    (h_low : ∀ S : Finset J, S ≠ Finset.univ →
      act (𝒟.coeff (∑ j ∈ S, Finsupp.single j 1)) • y = 0) :
    (∑ S : Finset J,
        Y Sᶜ * (Nm * act (c • (A * δ₀) * 𝒟.coeff (∑ j ∈ S, Finsupp.single j 1)))) • u =
      (n₀ * c) ^ (i + 1) • (act (A ^ (i + 1) * 𝒟.coeff (∑ j : J, Finsupp.single j 1)) • y) := by
  let coef (S : Finset J) : T := 𝒟.coeff (∑ j ∈ S, Finsupp.single j 1)
  -- A single term, after moving `Nm` next to `u` and using the projection relation.
  have hterm (S : Finset J) :
      (Y Sᶜ * (Nm * act (c • (A * δ₀) * coef S))) • u =
        (n₀ * c) • (Y Sᶜ • (act (A * coef S) • y)) := by
    have reorder : Y Sᶜ * (Nm * act (c • (A * δ₀) * coef S)) =
        c • (Y Sᶜ * (act (coef S) * (act (A * δ₀) * Nm))) := by
      rw [show c • (A * δ₀) * coef S = c • (coef S * (A * δ₀)) by
            rw [smul_mul_assoc, mul_comm (A * δ₀)], map_smul, map_mul, mul_smul_comm,
        mul_smul_comm]
      congr 2
      rw [← mul_assoc, hNm (coef S), mul_assoc, hNm (A * δ₀)]
    calc (Y Sᶜ * (Nm * act (c • (A * δ₀) * coef S))) • u
        = c • (Y Sᶜ • (act (coef S) • (act (A * δ₀) • (Nm • u)))) := by
          rw [reorder, smul_assoc, mul_smul, mul_smul, mul_smul]
      _ = c • (Y Sᶜ • (act (coef S) • (n₀ • (act A • y)))) := by rw [hu, h_proj]
      _ = (n₀ * c) • (Y Sᶜ • (act (A * coef S) • y)) := by
          rw [smul_algebra_smul_comm, ← mul_smul, ← map_mul, mul_comm (coef S) A,
            smul_algebra_smul_comm, smul_smul, mul_comm c n₀]
  -- Repeatedly applying the eigenvalue relation turns the `i`-th power into a scalar.
  have hpow (k : ℕ) (z : T) :
      (act (c • (A * δ₀)) ^ k) • (act z • y) = (n₀ * c) ^ k • (act (A ^ k * z) • y) := by
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      have h1 : act (c • (A * δ₀)) • (act z • y) = (n₀ * c) • (act (A * z) • y) := by
        calc act (c • (A * δ₀)) • (act z • y)
            = c • (act A • (act δ₀ • (act z • y))) := by
              rw [map_smul, map_mul, smul_assoc, mul_smul]
          _ = c • (act A • (act z • (n₀ • y))) := by
              rw [← mul_smul (act δ₀), ← map_mul, mul_comm δ₀ z, map_mul, mul_smul, h_lift]
          _ = (n₀ * c) • (act (A * z) • y) := by
              rw [smul_algebra_smul_comm, smul_algebra_smul_comm, ← mul_smul (act A), ← map_mul,
                smul_smul, mul_comm c n₀]
      rw [pow_succ, mul_smul, h1, smul_algebra_smul_comm, ih, smul_smul, ← pow_succ', ← mul_assoc,
        ← pow_succ]
  rw [Finset.sum_smul, Finset.sum_eq_single Finset.univ]
  · rw [hterm, Finset.compl_univ, hY_empty, hpow, smul_smul, ← pow_succ', ← mul_assoc, ← pow_succ]
  · intro S _ hS
    rw [hterm, map_mul, mul_smul (act A), h_low S hS, smul_zero, smul_zero, smul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end Clearing

section Clearing

variable {R T E V J : Type*} [CommSemiring R] [CommRing T] [Algebra R T]
  [Ring E] [Algebra R E] [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
  [Fintype J] [DecidableEq J]

/-- Clearing denominators off the top coefficient. Suppose `C (δ₀ - algebraMap R T n₀) * 𝒟 ∈ I`
for an ideal `I` of `MvPolynomial J T`; every `f ∈ I` satisfies the congruence
`σ (∑ K, 𝒩 Kᶜ * act f_K) = 0`; elements with equal `σ`-image differ by an `(n₀ * c) ^ (i + 1)`
multiple (`hker`); `(n₀ * c) ^ (i + 1)` is regular on `V` (`hreg`); each `act s` commutes with
every `𝒩 K`; and `σ` factors the top power as `σ (act (c • (A * δ₀)) ^ i * 𝒩 K) = σ (Y K * Nm)`
with `Y ∅ = act (c • (A * δ₀)) ^ i`. Suppose further that the lower squarefree coefficients of `𝒟`
annihilate `y`, and that `u` is tied to `y` by `Nm • u = l`, `act (A * δ₀) • l = n₀ • act A • y` and
`act δ₀ • y = n₀ • y`. Then `act (A ^ (i + 1) * 𝒟_univ) • y` lies in every `E`-submodule `L`
containing `u`. -/
theorem act_pow_mul_top_coeff_smul_mem {S : Type*} [Ring S] {I : Ideal (MvPolynomial J T)}
    (𝒟 : MvPolynomial J T) (act : T →ₐ[R] E) (Nm : E) (σ : E →+* S) (L : Submodule E V)
    (hNm : ∀ s : T, Nm * act s = act s * Nm) {A δ₀ : T} {n₀ c : R} {u l y : V} {i : ℕ}
    (huL : u ∈ L) (hu : Nm • u = l) (h_proj : act (A * δ₀) • l = n₀ • (act A • y))
    (h_lift : act δ₀ • y = n₀ • y) (h𝒟 : C (δ₀ - algebraMap R T n₀) * 𝒟 ∈ I)
    (hreg : IsSMulRegular V ((n₀ * c) ^ (i + 1)))
    (hker : ∀ a b : E, σ a = σ b → ∃ W : E, a - b = (n₀ * c) ^ (i + 1) • W)
    {𝒩 Y : Finset J → E} (hcomm : ∀ s : T, ∀ K : Finset J, Commute (act s) (𝒩 K))
    (htied : ∀ f ∈ I,
      σ (∑ K : Finset J, 𝒩 Kᶜ * act (f.coeff (∑ j ∈ K, Finsupp.single j 1))) = 0)
    (hfactor : ∀ K : Finset J, σ (act (c • (A * δ₀)) ^ i * 𝒩 K) = σ (Y K * Nm))
    (hY_empty : Y ∅ = act (c • (A * δ₀)) ^ i)
    (h_low : ∀ K : Finset J, K ≠ Finset.univ →
      act (𝒟.coeff (∑ j ∈ K, Finsupp.single j 1)) • y = 0) :
    act (A ^ (i + 1) * 𝒟.coeff (∑ j : J, Finsupp.single j 1)) • y ∈ L := by
  let δ : T := c • (A * δ₀)
  let n₁ : R := n₀ * c
  let coef (K : Finset J) : T := 𝒟.coeff (∑ j ∈ K, Finsupp.single j 1)
  let G : E := ∑ K : Finset J, 𝒩 Kᶜ * act (coef K)
  let G' : E := ∑ K : Finset J, Y Kᶜ * (Nm * act (δ * coef K))
  have hmul_G (s : T) : act s * G =
      ∑ K : Finset J, 𝒩 Kᶜ * act ((C s * 𝒟).coeff (∑ j ∈ K, Finsupp.single j 1)) := by
    simp only [G, coef, Finset.mul_sum, coeff_C_mul, map_mul, ← mul_assoc, (hcomm s _).eq]
  have h_ideal : σ (n₁ ^ (i + 1) • (act (A ^ (i + 1)) * G)) = σ (act δ ^ (i + 1) * G) := by
    have hkill : σ (act (δ ^ (i + 1) - n₁ ^ (i + 1) • A ^ (i + 1)) * G) = 0 := by
      rw [hmul_G, htied _ (map_smul_mul_pow_sub_mul_mem C 𝒟 (A := A) h𝒟 c (i + 1))]
    rw [map_sub, sub_mul, map_sub, sub_eq_zero, map_smul, smul_mul_assoc, map_pow] at hkill
    exact hkill.symm
  have h_factor : σ (act δ ^ (i + 1) * G) = σ G' := by
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have h1 : act δ ^ (i + 1) * (𝒩 Kᶜ * act (coef K)) = (act δ ^ i * 𝒩 Kᶜ) * act (δ * coef K) := by
      rw [pow_succ, map_mul, mul_assoc, ← mul_assoc (act δ), (hcomm δ Kᶜ).eq]
      simp only [mul_assoc]
    rw [h1, map_mul, hfactor Kᶜ, ← map_mul, mul_assoc]
  obtain ⟨W, hW⟩ := hker _ _ (h_ideal.trans h_factor)
  have htop : G' • u = n₁ ^ (i + 1) • (act (A ^ (i + 1) * coef Finset.univ) • y) :=
    sum_mul_mul_act_smul_eq 𝒟 act Nm hNm hu h_proj h_lift hY_empty h_low
  have heq : act (A ^ (i + 1) * coef Finset.univ) • y = (act (A ^ (i + 1)) * G - W) • u := by
    apply hreg
    dsimp only
    rw [← htop, sub_smul, smul_sub, ← smul_assoc, ← smul_assoc, ← sub_smul, ← hW,
      sub_sub_cancel]
  rw [heq]
  exact L.smul_mem _ huL

end Clearing

end TauCeti
