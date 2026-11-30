/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# One-variable basis of the rational divided power pre-envelope

Let `B` be a `ℤ`-torsion-free commutative ring and `T` a `B`-algebra with a `B`-basis of the form
`u_a * v ^ n` (`a ∈ I`, `n ∈ ℕ`). For `t ∈ B` and `z = algebraMap B T t - v`, this file constructs
a `B`-basis of `TauCeti.rationalPDPreEnvelope T {z}` consisting of the elements
`algebraMap T _ (u a) * dpowGen (Set.mem_singleton z) n`.

More generally, `span_mul_dpowGen_eq_top` shows that spanning of `T` by `u_a * z ^ n` implies
spanning of `rationalPDPreEnvelope T {z}` by `u_a * dpowGen (Set.mem_singleton z) n` (with no
torsion-freeness assumption on `B`), `basisOfMulPow` builds the `B`-basis when `T` already has a
`B`-basis `u_a * z ^ n`, and `basisOfShift` deduces the shifted case `z = algebraMap B T t - v`
via the `B`-linear involution `v ↦ t - v` on `T`.

## Main definitions

* `TauCeti.rationalPDPreEnvelope.basisOfMulPow`: the `B`-basis `u_a * z ^ n / n!` of
  `rationalPDPreEnvelope T {z}` from a `B`-basis `u_a * z ^ n` of `T`.
* `TauCeti.rationalPDPreEnvelope.basisOfShift`: the `B`-basis `u_a * z ^ n / n!` of
  `rationalPDPreEnvelope T {z}` from a `B`-basis `u_a * v ^ n` of `T` and `z = t - v`.

## Main results

* `TauCeti.rationalPDPreEnvelope.span_mul_dpowGen_eq_top`: `B`-spanning of
  `u_a * dpowGen (Set.mem_singleton z) n` from a spanning family `u_a * z ^ n` of `T`.
* `TauCeti.rationalPDPreEnvelope.linearIndependent_mul_dpowGen`: `B`-linear independence of
  `u_a * dpowGen (Set.mem_singleton z) n` when `B` is `ℤ`-torsion-free.
* `TauCeti.rationalPDPreEnvelope.basisOfMulPow_apply`,
  `TauCeti.rationalPDPreEnvelope.basisOfShift_apply`: evaluation of the constructed bases.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean`
(`New.Variety.exists_preEnvelope_basis`).
-/

public section

open scoped Nat TensorProduct

namespace TauCeti.rationalPDPreEnvelope

section Basis

variable {B T I : Type*} [CommRing B] [CommRing T] [Algebra B T]

private lemma mul_dpowGen_mem_span (u : I → T) (z : T) {y : rationalPDPreEnvelope T {z}}
    (hy : y ∈ Submodule.span B (Set.range fun j : I × ℕ =>
      algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) *
        dpowGen (Set.mem_singleton z) j.snd)) (m : ℕ) :
    y * dpowGen (Set.mem_singleton z) m ∈ Submodule.span B (Set.range fun j : I × ℕ =>
      algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) *
        dpowGen (Set.mem_singleton z) j.snd) := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by
    rw [add_mul]; exact add_mem h₁ h₂) (fun r _ _ h => by
    rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]; exact Submodule.smul_mem _ r h) hy
  rintro _ ⟨⟨a, n⟩, rfl⟩
  have heq : algebraMap T (rationalPDPreEnvelope T {z}) (u a) *
      dpowGen (Set.mem_singleton z) n * dpowGen (Set.mem_singleton z) m =
      ((n + m).choose n : ℕ) • (algebraMap T (rationalPDPreEnvelope T {z}) (u a) *
        dpowGen (Set.mem_singleton z) (n + m)) := by
    rw [mul_assoc, mul_dpowGen, ← nsmul_eq_mul, mul_smul_comm]
  rw [heq]
  exact nsmul_mem (Submodule.subset_span (Set.mem_range_self (a, n + m))) _

private lemma algebraMap_mem_span_mul_dpowGen (u : I → T) (z : T)
    (hspan : Submodule.span B (Set.range fun j : I × ℕ => u j.fst * z ^ j.snd) = ⊤) (t : T) :
    algebraMap T (rationalPDPreEnvelope T {z}) t ∈ Submodule.span B (Set.range fun j : I × ℕ =>
      algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) *
        dpowGen (Set.mem_singleton z) j.snd) := by
  have ht : t ∈ Submodule.span B (Set.range fun j : I × ℕ => u j.fst * z ^ j.snd) := by
    rw [hspan]; trivial
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by
    rw [RingHom.map_add]; exact add_mem h₁ h₂) (fun r x _ h => by
    have hsmul : algebraMap T (rationalPDPreEnvelope T {z}) (r • x) =
        r • algebraMap T (rationalPDPreEnvelope T {z}) x :=
      map_smul (IsScalarTower.toAlgHom B T (rationalPDPreEnvelope T {z})) r x
    rw [hsmul]; exact Submodule.smul_mem _ r h) ht
  rintro _ ⟨⟨a, n⟩, rfl⟩
  have hterm : algebraMap T (rationalPDPreEnvelope T {z}) (u a * z ^ n) =
      n ! • (algebraMap T (rationalPDPreEnvelope T {z}) (u a) *
        dpowGen (Set.mem_singleton z) n) := by
    rw [map_mul, map_pow, ← factorial_mul_dpowGen (Set.mem_singleton z) n, ← nsmul_eq_mul,
      mul_smul_comm]
  rw [hterm]
  exact nsmul_mem (Submodule.subset_span (Set.mem_range_self (a, n))) _

/-- If `u_a * z ^ n` spans `T` over `B`, then
`algebraMap T _ (u a) * dpowGen (Set.mem_singleton z) n` spans `rationalPDPreEnvelope T {z}` over
`B`. -/
theorem span_mul_dpowGen_eq_top (u : I → T) (z : T)
    (hspan : Submodule.span B (Set.range fun j : I × ℕ => u j.fst * z ^ j.snd) = ⊤) :
    Submodule.span B (Set.range fun j : I × ℕ =>
      algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) *
        dpowGen (Set.mem_singleton z) j.snd) = ⊤ := by
  let S : Submodule B (rationalPDPreEnvelope T {z}) := Submodule.span B (Set.range fun j : I × ℕ =>
    algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) * dpowGen (Set.mem_singleton z) j.snd)
  have h_mul_T : ∀ (t : T), ∀ y ∈ S,
      algebraMap T (rationalPDPreEnvelope T {z}) t * y ∈ S := by
    intro t y hy
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ => by
      rw [mul_add]; exact add_mem h₁ h₂) (fun r _ _ h => by
      rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]; exact Submodule.smul_mem S r h) hy
    rintro _ ⟨⟨a, n⟩, rfl⟩
    rw [← mul_assoc, ← map_mul]
    exact mul_dpowGen_mem_span u z (algebraMap_mem_span_mul_dpowGen u z hspan (t * u a)) n
  have h1 : (1 : rationalPDPreEnvelope T {z}) ∈ S := by
    simpa only [map_one] using algebraMap_mem_span_mul_dpowGen u z hspan 1
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  have hmem : ∀ s ∈ S, s * x ∈ S := by
    refine rationalPDPreEnvelope.induction (p := fun y => ∀ s ∈ S, s * y ∈ S) ?_ ?_ ?_ ?_ x
    · intro x' hx' m s hs
      rw [Set.mem_singleton_iff] at hx'
      subst hx'
      exact mul_dpowGen_mem_span u x' hs m
    · intro t s hs
      rw [mul_comm]
      exact h_mul_T t s hs
    · intro a b iha ihb s hs
      rw [mul_add]
      exact add_mem (iha s hs) (ihb s hs)
    · intro a b iha ihb s hs
      rw [← mul_assoc]
      exact ihb _ (iha s hs)
  simpa only [one_mul] using hmem 1 h1

/-- If `B` is `ℤ`-torsion-free and `T` has a `B`-basis `b (a, n) = u a * z ^ n`, then the
elements `algebraMap T _ (u a) * dpowGen (Set.mem_singleton z) n` are `B`-linearly independent in
`rationalPDPreEnvelope T {z}`. -/
theorem linearIndependent_mul_dpowGen [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) :
    LinearIndependent B (fun j : I × ℕ =>
      algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) *
        dpowGen (Set.mem_singleton z) j.snd) := by
  classical
  have hcomp : LinearIndependent B (fun j : I × ℕ =>
      (u j.fst * z ^ j.snd) ⊗ₜ[ℤ] (j.snd ! : ℚ)⁻¹) := by
    refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
    apply Algebra.TensorProduct.includeLeft_injective (S := ℤ) (A := B) (B := ℚ) Int.cast_injective
    let f : T ⊗[ℤ] ℚ →ₗ[ℤ] B ⊗[ℤ] ℚ :=
      TensorProduct.map ((b.coord i).restrictScalars ℤ) LinearMap.id
    have hcoord := congrArg (fun e : T ⊗[ℤ] ℚ => f e * (i.snd ! : B ⊗[ℤ] ℚ)) hg
    have hsingle : ∀ j ∈ s, f (g j • ((u j.fst * z ^ j.snd) ⊗ₜ[ℤ] (j.snd ! : ℚ)⁻¹)) =
        if j = i then g j ⊗ₜ[ℤ] (j.snd ! : ℚ)⁻¹ else 0 := by
      intro j _
      rw [TensorProduct.smul_tmul']
      have hmap : f ((g j • (u j.fst * z ^ j.snd)) ⊗ₜ[ℤ] (j.snd ! : ℚ)⁻¹) =
          (b.coord i (g j • (u j.fst * z ^ j.snd))) ⊗ₜ[ℤ] (j.snd ! : ℚ)⁻¹ :=
        TensorProduct.map_tmul ((b.coord i).restrictScalars ℤ) (LinearMap.id (R := ℤ) (M := ℚ))
          (g j • (u j.fst * z ^ j.snd)) (j.snd ! : ℚ)⁻¹
      rw [hmap, map_smul, ← hb, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      split_ifs with hji
      · subst hji
        simp
      · simp
    rw [map_sum, Finset.sum_congr rfl hsingle] at hcoord
    simp only [Finset.sum_ite_eq', hi, ↓reduceIte, map_zero, zero_mul] at hcoord
    have hcancel : (g i ⊗ₜ[ℤ] (i.snd ! : ℚ)⁻¹) * (i.snd ! : B ⊗[ℤ] ℚ) = g i ⊗ₜ[ℤ] (1 : ℚ) := by
      rw [mul_comm]
      exact factorial_mul_tmul_factorial_inv (g i) i.snd
    simpa [Algebra.TensorProduct.includeLeft_apply, hcancel] using hcoord
  refine LinearIndependent.of_comp ((rationalPDPreEnvelope T {z}).val.restrictScalars B).toLinearMap
    ?_
  convert hcomp using 1
  ext j
  simp [val_dpowGen, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]

private lemma span_mul_pow_eq_top (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) :
    Submodule.span B (Set.range fun j : I × ℕ => u j.fst * z ^ j.snd) = ⊤ := by
  have hfun : (fun j : I × ℕ => u j.fst * z ^ j.snd) = ⇑b := funext fun ⟨a, n⟩ => (hb a n).symm
  rw [hfun]
  exact b.span_eq

/-- The `B`-basis `u_a * dpowGen (Set.mem_singleton z) n` of `rationalPDPreEnvelope T {z}`
constructed from a `B`-basis `b (a, n) = u a * z ^ n` of `T`. -/
noncomputable def basisOfMulPow [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) :
    Module.Basis (I × ℕ) B (rationalPDPreEnvelope T {z}) :=
  Module.Basis.mk (linearIndependent_mul_dpowGen b u z hb)
    (span_mul_dpowGen_eq_top u z (span_mul_pow_eq_top b u z hb)).ge

/-- Evaluation of `basisOfMulPow` at `(a, n)`. -/
@[simp]
theorem basisOfMulPow_apply [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) (a : I) (n : ℕ) :
    basisOfMulPow b u z hb (a, n) =
      algebraMap T (rationalPDPreEnvelope T {z}) (u a) * dpowGen (Set.mem_singleton z) n :=
  Module.Basis.mk_apply (linearIndependent_mul_dpowGen b u z hb)
    (span_mul_dpowGen_eq_top u z (span_mul_pow_eq_top b u z hb)).ge (a, n)

private lemma mul_sub_pow_eq_sum_range (x w : T) (t : B) (n : ℕ) :
    x * (algebraMap B T t - w) ^ n =
      ∑ k ∈ Finset.range (((Polynomial.C t - Polynomial.X) ^ n).natDegree + 1),
        ((Polynomial.C t - Polynomial.X) ^ n).coeff k • (x * w ^ k) := by
  have hp := congrArg (LinearMap.mulLeft B x)
    (((Polynomial.C t - Polynomial.X) ^ n : Polynomial B).aeval_eq_sum_range w)
  simpa only [LinearMap.mulLeft_apply, map_pow, map_sub, Polynomial.aeval_C,
    Polynomial.aeval_X, map_sum, map_smul, smul_mul_assoc] using hp

private noncomputable def shiftConstr (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T) :
    T →ₗ[B] T :=
  b.constr B fun j => u j.fst * z ^ j.snd

private lemma involutive_shiftConstr (b : Module.Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B}
    (z : T) (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : algebraMap B T t - v = z) :
    Function.Involutive (shiftConstr b u z) := by
  have hcomp : (shiftConstr b u z).comp (shiftConstr b u z) = LinearMap.id := by
    refine b.ext fun j => ?_
    have h1 : shiftConstr b u z (b j) = u j.fst * (algebraMap B T t - v) ^ j.snd := by
      simp [shiftConstr, ← hz]
    rw [LinearMap.comp_apply, LinearMap.id_apply, h1, mul_sub_pow_eq_sum_range, map_sum]
    simp only [map_smul, ← hb, shiftConstr, Module.Basis.constr_basis, ← hz]
    rw [← mul_sub_pow_eq_sum_range, sub_sub_cancel, ← hb]
  exact fun x => LinearMap.congr_fun hcomp x

private lemma basis_map_shiftConstr_apply (b : Module.Basis (I × ℕ) B T) (u : I → T) {v : T}
    {t : B} (z : T) (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n)
    (hz : algebraMap B T t - v = z) (a : I) (n : ℕ) :
    b.map (LinearEquiv.ofInvolutive (shiftConstr b u z) (involutive_shiftConstr b u z hb hz))
      (a, n) = u a * z ^ n := by
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofInvolutive]
  exact b.constr_basis B (fun j => u j.fst * z ^ j.snd) (a, n)

/-- The `B`-basis `u_a * dpowGen (Set.mem_singleton z) n` of `rationalPDPreEnvelope T {z}`
constructed from a `B`-basis `b (a, n) = u a * v ^ n` of `T` and `z = algebraMap B T t - v`. -/
noncomputable def basisOfShift [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B} (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : algebraMap B T t - v = z) :
    Module.Basis (I × ℕ) B (rationalPDPreEnvelope T {z}) :=
  basisOfMulPow
    (b.map (LinearEquiv.ofInvolutive (shiftConstr b u z) (involutive_shiftConstr b u z hb hz)))
    u z (basis_map_shiftConstr_apply b u z hb hz)

/-- Evaluation of `basisOfShift` at `(a, n)`. -/
@[simp]
theorem basisOfShift_apply [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B} (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : algebraMap B T t - v = z)
    (a : I) (n : ℕ) :
    basisOfShift b u z hb hz (a, n) =
      algebraMap T (rationalPDPreEnvelope T {z}) (u a) * dpowGen (Set.mem_singleton z) n :=
  basisOfMulPow_apply _ u z _ a n

end Basis

end TauCeti.rationalPDPreEnvelope
