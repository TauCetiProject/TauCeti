/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Group.Action.Pow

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
`Y` records the factorisation of `σ (act (c • (A * δ₀)) ^ i * 𝒩 K)` through `Nm`.

## Main result

* `TauCeti.map_pow_mul_top_coeff_smul_mem`: the clearing criterion. Informally, a first-order
  congruence `δ₀ ≡ n₀` against `𝒟`, read through `σ`, puts `act (A ^ (i + 1) * 𝒟_univ) • y` in every
  `E`-submodule containing `u`. This is a summary and not the full list of hypotheses, which is
  in the docstring of the theorem.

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
private theorem sum_mul_mul_map_smul_eq (𝒟 : MvPolynomial J T) (act : T →ₐ[R] E) (Nm : E)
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
  have hl (S : Finset J) :
      act (c • (A * δ₀) * coef S) • l = (n₀ * c) • (act (A * coef S) • y) := by
    calc act (c • (A * δ₀) * coef S) • l
        = c • (act (coef S) • (act (A * δ₀) • l)) := by
          rw [smul_mul_assoc, mul_comm (A * δ₀) (coef S), map_smul, smul_assoc, map_mul, mul_smul]
      _ = (n₀ * c) • (act (A * coef S) • y) := by
          rw [h_proj, mul_comm A (coef S), map_mul, mul_smul, smul_algebra_smul_comm, smul_smul,
            mul_comm c n₀, mul_smul, mul_smul]
  -- A single term, after moving `Nm` next to `u` and using the projection relation.
  have hterm (S : Finset J) :
      (Y Sᶜ * (Nm * act (c • (A * δ₀) * coef S))) • u =
        (n₀ * c) • (Y Sᶜ • (act (A * coef S) • y)) := by
    rw [hNm, mul_smul, mul_smul, hu, hl, smul_algebra_smul_comm]
  -- On `y`, the operators `act (c • (A * δ₀))` and `act ((n₀ * c) • A)` agree, hence so do their
  -- powers.
  have hy : act (c • (A * δ₀)) • y = act ((n₀ * c) • A) • y := by
    rw [map_smul, map_mul, smul_assoc, mul_smul, h_lift, smul_algebra_smul_comm, smul_smul,
      map_smul, smul_assoc, mul_comm c]
  have hpow (z : T) :
      act (c • (A * δ₀)) ^ i • (act z • y) = (n₀ * c) ^ i • (act (A ^ i * z) • y) := by
    calc act (c • (A * δ₀)) ^ i • (act z • y)
        = act z • (act (c • (A * δ₀)) ^ i • y) := by
          rw [← mul_smul, ← mul_smul, ← map_pow, ← map_mul, ← map_mul, mul_comm]
      _ = act z • (act ((n₀ * c) • A) ^ i • y) := by
          rw [((Commute.all _ _).map act).pow_smul_eq_pow_smul hy]
      _ = (n₀ * c) ^ i • (act (A ^ i * z) • y) := by
          rw [← map_pow, smul_pow, map_smul, smul_assoc, smul_algebra_smul_comm, ← mul_smul,
            ← map_mul, mul_comm z]
  rw [Finset.sum_smul, Finset.sum_eq_single Finset.univ]
  · rw [hterm, Finset.compl_univ, hY_empty, hpow, smul_smul, ← pow_succ', ← mul_assoc, ← pow_succ]
  · intro S _ hS
    rw [hterm, map_mul, mul_smul (act A), h_low S hS, smul_zero, smul_zero, smul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end Clearing

section Clearing

variable {R T E V J : Type*} [CommSemiring R] [CommRing T] [Algebra R T]
  [Ring E] [Algebra R E] [AddCommMonoid V] [Module R V] [Module E V] [IsScalarTower R E V]
  [Fintype J] [DecidableEq J]

/-- Clearing denominators off the top coefficient. Suppose `C (δ₀ - algebraMap R T n₀) * 𝒟 ∈ I`
for an ideal `I` of `MvPolynomial J T`; every `f ∈ I` satisfies the congruence
`σ (∑ K, 𝒩 Kᶜ * act f_K) = 0`; elements with equal `σ`-image differ by an `(n₀ * c) ^ (i + 1)`
multiple (`hker`); `(n₀ * c) ^ (i + 1)` is regular on `V` (`hreg`); each `act s` commutes with
`Nm` and with every `𝒩 K`; and `σ` factors the top power as
`σ (act (c • (A * δ₀)) ^ i * 𝒩 K) = σ (Y K * Nm)`
with `Y ∅ = act (c • (A * δ₀)) ^ i`. Suppose further that the lower squarefree coefficients of `𝒟`
annihilate `y`, and that `u` is tied to `y` by `Nm • u = l`, `act (A * δ₀) • l = n₀ • act A • y` and
`act δ₀ • y = n₀ • y`. Then `act (A ^ (i + 1) * 𝒟_univ) • y` lies in every `E`-submodule `L`
containing `u`. -/
theorem map_pow_mul_top_coeff_smul_mem {S : Type*} [Semiring S] {I : Ideal (MvPolynomial J T)}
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
  -- The first-order congruence implies the congruence of `(i + 1)`-st powers.
  have hpow_mem : C (δ ^ (i + 1) - (n₁ • A) ^ (i + 1)) * 𝒟 ∈ I := by
    have hbase : δ - n₁ • A = c • A * (δ₀ - algebraMap R T n₀) := by
      simp only [δ, n₁, Algebra.smul_def, map_mul]
      ring
    obtain ⟨v, hv⟩ := (Dvd.intro_left _ hbase.symm).trans (sub_dvd_pow_sub_pow δ (n₁ • A) (i + 1))
    rw [hv, mul_comm _ v, map_mul, mul_assoc]
    exact I.mul_mem_left _ h𝒟
  have hkill : σ (act (δ ^ (i + 1) - (n₁ • A) ^ (i + 1)) * G) = 0 := by
    rw [hmul_G]; exact htied _ hpow_mem
  have h_ideal : σ (n₁ ^ (i + 1) • (act (A ^ (i + 1)) * G)) = σ (act δ ^ (i + 1) * G) := by
    have hsplit : act δ ^ (i + 1) * G = act (δ ^ (i + 1) - (n₁ • A) ^ (i + 1)) * G +
        n₁ ^ (i + 1) • (act (A ^ (i + 1)) * G) := by
      rw [← smul_mul_assoc, ← map_smul, ← smul_pow, ← add_mul, ← map_add, sub_add_cancel, map_pow]
    rw [hsplit, map_add, hkill, zero_add]
  have h_factor : σ (act δ ^ (i + 1) * G) = σ G' := by
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    have h1 : act δ ^ (i + 1) * (𝒩 Kᶜ * act (coef K)) = (act δ ^ i * 𝒩 Kᶜ) * act (δ * coef K) := by
      rw [pow_succ, map_mul, mul_assoc, ← mul_assoc (act δ), (hcomm δ Kᶜ).eq]
      simp only [mul_assoc]
    rw [h1, map_mul, hfactor Kᶜ, ← map_mul, mul_assoc]
  obtain ⟨W, hW⟩ := hker _ _ (h_ideal.trans h_factor)
  have htop : G' • u = n₁ ^ (i + 1) • (act (A ^ (i + 1) * coef Finset.univ) • y) :=
    sum_mul_mul_map_smul_eq 𝒟 act Nm hNm hu h_proj h_lift hY_empty h_low
  have hG' : G' = n₁ ^ (i + 1) • (act (A ^ (i + 1)) * G - W) := by
    rw [smul_sub, ← hW, sub_sub_cancel]
  have heq : act (A ^ (i + 1) * coef Finset.univ) • y = (act (A ^ (i + 1)) * G - W) • u :=
    hreg (by dsimp only; rw [← htop, hG', smul_assoc])
  rw [heq]
  exact L.smul_mem _ huL

end Clearing

end TauCeti
