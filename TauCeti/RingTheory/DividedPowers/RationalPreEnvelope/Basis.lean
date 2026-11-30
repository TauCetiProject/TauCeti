/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.FieldSimp

/-!
# One-variable basis of the rational divided power pre-envelope

Let `B` be a `ℤ`-torsion-free commutative ring and `T` a `B`-algebra with a `B`-basis of the form
`u_a * v ^ n` (`a ∈ I`, `n ∈ ℕ`). For `t ∈ B` and `z = algebraMap B T t - v`, this file constructs
a `B`-basis of `TauCeti.rationalPDPreEnvelope T {z}` consisting of the elements
`algebraMap T _ (u a) * dpowGen (Set.mem_singleton z) n`, where
`dpowGen hx n = ⟨(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹, tmul_factorial_inv_mem hx n⟩` is the `n`-th divided
power generator.

More generally, `basisOfMulPow` constructs this `B`-basis whenever `T` already has a `B`-basis
`u_a * z ^ n`, and `basisOfShift` deduces the shifted case `z = algebraMap B T t - v` via the
`B`-linear involution `v ↦ t - v` on `T`.

## Main definitions

* `TauCeti.rationalPDPreEnvelope.dpowGen`: the divided-power generator
  `⟨(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹, tmul_factorial_inv_mem hx n⟩` in `rationalPDPreEnvelope T J`.
* `TauCeti.rationalPDPreEnvelope.basisOfMulPow`: the `B`-basis `u_a * z ^ n / n!` of
  `rationalPDPreEnvelope T {z}` from a `B`-basis `u_a * z ^ n` of `T`.
* `TauCeti.rationalPDPreEnvelope.basisOfShift`: the `B`-basis `u_a * z ^ n / n!` of
  `rationalPDPreEnvelope T {z}` from a `B`-basis `u_a * v ^ n` of `T` and `z = t - v`.

## Main results

* `TauCeti.rationalPDPreEnvelope.val_dpowGen`: underlying tensor of `dpowGen hx n`.
* `TauCeti.rationalPDPreEnvelope.factorial_mul_dpowGen`: `n ! * dpowGen hx n = x ^ n`.
* `TauCeti.rationalPDPreEnvelope.dpowGen_mul`:
  `dpowGen hx n * dpowGen hx m = (n + m).choose n * dpowGen hx (n + m)`.
* `TauCeti.rationalPDPreEnvelope.span_mul_dpowGen_eq_top`: `B`-spanning of
  `u_a * dpowGen (Set.mem_singleton z) n` (without needing torsion-freeness of `B`).
* `TauCeti.rationalPDPreEnvelope.linearIndependent_mul_dpowGen`: `B`-linear independence of
  `u_a * dpowGen (Set.mem_singleton z) n`.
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

section Generators

variable {T : Type*} [CommRing T] {J : Set T}

/-- The `n`-th divided-power generator `(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹` in
`rationalPDPreEnvelope T J` for `x ∈ J`. -/
noncomputable def dpowGen {x : T} (hx : x ∈ J) (n : ℕ) : rationalPDPreEnvelope T J :=
  ⟨(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹, tmul_factorial_inv_mem hx n⟩

/-- The underlying element of `dpowGen hx n` in `T ⊗[ℤ] ℚ`. -/
@[simp]
theorem val_dpowGen {x : T} (hx : x ∈ J) (n : ℕ) :
    (dpowGen hx n).val = (x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ := by
  rfl

/-- Multiplying `dpowGen hx n` by `n !` recovers `(algebraMap T _ x) ^ n`. -/
theorem factorial_mul_dpowGen {x : T} (hx : x ∈ J) (n : ℕ) :
    (n ! : rationalPDPreEnvelope T J) * dpowGen hx n =
      algebraMap T (rationalPDPreEnvelope T J) x ^ n := by
  apply Subtype.ext
  have hfac : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcancel : (n ! : T ⊗[ℤ] ℚ) * ((x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹) = (x ^ n) ⊗ₜ[ℤ] (1 : ℚ) := by
    rw [← nsmul_eq_mul, ← TensorProduct.tmul_smul, nsmul_eq_mul, mul_inv_cancel₀ hfac]
  simpa [Algebra.TensorProduct.algebraMap_apply] using hcancel

/-- The divided-power multiplication law:
`dpowGen hx n * dpowGen hx m = (n + m).choose n * dpowGen hx (n + m)`. -/
theorem dpowGen_mul {x : T} (hx : x ∈ J) (n m : ℕ) :
    dpowGen hx n * dpowGen hx m =
      ((n + m).choose n : rationalPDPreEnvelope T J) * dpowGen hx (n + m) := by
  apply Subtype.ext
  have hq : (n ! : ℚ)⁻¹ * (m ! : ℚ)⁻¹ = ((n + m).choose n : ℚ) * ((n + m) ! : ℚ)⁻¹ := by
    rw [Nat.cast_add_choose]
    field_simp [Nat.factorial_ne_zero]
  have hnat : (((n + m).choose n : ℕ) : T ⊗[ℤ] ℚ) * ((x ^ (n + m)) ⊗ₜ[ℤ] ((n + m) ! : ℚ)⁻¹) =
      (x ^ (n + m)) ⊗ₜ[ℤ] (((n + m).choose n : ℚ) * ((n + m) ! : ℚ)⁻¹) := by
    rw [← nsmul_eq_mul, ← TensorProduct.tmul_smul, nsmul_eq_mul]
  simpa [dpowGen, Algebra.TensorProduct.tmul_mul_tmul, pow_add, hq] using hnat.symm

end Generators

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
    simp only [mul_assoc, dpowGen_mul, ← nsmul_eq_mul, mul_smul_comm]
  rw [heq]
  exact nsmul_mem (Submodule.subset_span (Set.mem_range_self (a, n + m))) _

private lemma algebraMap_mem_span_mul_dpowGen (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) (t : T) :
    algebraMap T (rationalPDPreEnvelope T {z}) t ∈ Submodule.span B (Set.range fun j : I × ℕ =>
      algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) *
        dpowGen (Set.mem_singleton z) j.snd) := by
  classical
  have hexp : t = ∑ j ∈ (b.repr t).support, b.repr t j • (u j.fst * z ^ j.snd) := by
    have hlin := b.linearCombination_repr t
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    simpa [hb] using hlin.symm
  let ι : T →ₐ[B] rationalPDPreEnvelope T {z} :=
    IsScalarTower.toAlgHom B T (rationalPDPreEnvelope T {z})
  have hsum : algebraMap T (rationalPDPreEnvelope T {z}) t =
      ∑ j ∈ (b.repr t).support, b.repr t j • (j.snd ! •
        (algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) *
          dpowGen (Set.mem_singleton z) j.snd)) := by
    have hι : algebraMap T (rationalPDPreEnvelope T {z}) t = ι t := rfl
    conv_lhs => rw [hι, hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    have hterm : ι (u j.fst * z ^ j.snd) =
        j.snd ! • (algebraMap T (rationalPDPreEnvelope T {z}) (u j.fst) *
          dpowGen (Set.mem_singleton z) j.snd) := by
      rw [map_mul, map_pow]
      dsimp only [ι]
      rw [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply,
        ← factorial_mul_dpowGen (Set.mem_singleton z) j.snd]
      simp only [← nsmul_eq_mul, mul_smul_comm]
    rw [hterm]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (nsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _)

/-- If `T` has a `B`-basis `b (a, n) = u a * z ^ n`, then the elements
`algebraMap T _ (u a) * dpowGen (Set.mem_singleton z) n` span `rationalPDPreEnvelope T {z}` over
`B`. -/
theorem span_mul_dpowGen_eq_top (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) :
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
    exact mul_dpowGen_mem_span u z (algebraMap_mem_span_mul_dpowGen b u z hb (t * u a)) n
  have h1 : (1 : rationalPDPreEnvelope T {z}) ∈ S := by
    simpa only [map_one] using algebraMap_mem_span_mul_dpowGen b u z hb 1
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  have hmem : ∀ y : T ⊗[ℤ] ℚ,
      (hy : y ∈ Algebra.adjoin T {(a ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ | (a ∈ ({z} : Set T)) (n : ℕ)}) →
      ∀ s ∈ S, s * ⟨y, (rationalPDPreEnvelope_def T {z}).symm ▸ hy⟩ ∈ S := by
    intro y hy
    refine Algebra.adjoin_induction (p := fun y hy =>
      ∀ s ∈ S, s * ⟨y, (rationalPDPreEnvelope_def T {z}).symm ▸ hy⟩ ∈ S) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x', hx', m, rfl⟩ s hs
      rw [Set.mem_singleton_iff] at hx'
      subst hx'
      exact mul_dpowGen_mem_span u x' hs m
    · intro t s hs
      rw [mul_comm]
      exact h_mul_T t s hs
    · intro a b ha hb iha ihb s hs
      have hadd : s * ⟨a + b, (rationalPDPreEnvelope_def T {z}).symm ▸ add_mem ha hb⟩ =
          s * ⟨a, (rationalPDPreEnvelope_def T {z}).symm ▸ ha⟩ +
            s * ⟨b, (rationalPDPreEnvelope_def T {z}).symm ▸ hb⟩ :=
        Subtype.ext (mul_add _ _ _)
      rw [hadd]
      exact add_mem (iha s hs) (ihb s hs)
    · intro a b ha hb iha ihb s hs
      have hmul : s * ⟨a * b, (rationalPDPreEnvelope_def T {z}).symm ▸ mul_mem ha hb⟩ =
          (s * ⟨a, (rationalPDPreEnvelope_def T {z}).symm ▸ ha⟩) *
            ⟨b, (rationalPDPreEnvelope_def T {z}).symm ▸ hb⟩ :=
        Subtype.ext (mul_assoc _ _ _).symm
      rw [hmul]
      exact ihb _ (iha s hs)
  simpa using hmem x.val ((rationalPDPreEnvelope_def T {z}) ▸ x.property) 1 h1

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
    have hfac : (i.snd ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.snd)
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
      rw [mul_comm, ← nsmul_eq_mul, ← TensorProduct.tmul_smul, nsmul_eq_mul, mul_inv_cancel₀ hfac]
    simpa [Algebra.TensorProduct.includeLeft_apply, hcancel] using hcoord
  refine LinearIndependent.of_comp ((rationalPDPreEnvelope T {z}).val.restrictScalars B).toLinearMap
    ?_
  convert hcomp using 1
  ext j
  simp [dpowGen, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- The `B`-basis `u_a * dpowGen (Set.mem_singleton z) n` of `rationalPDPreEnvelope T {z}`
constructed from a `B`-basis `b (a, n) = u a * z ^ n` of `T`. -/
noncomputable def basisOfMulPow [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) :
    Module.Basis (I × ℕ) B (rationalPDPreEnvelope T {z}) :=
  Module.Basis.mk (linearIndependent_mul_dpowGen b u z hb)
    (span_mul_dpowGen_eq_top b u z hb).ge

/-- Evaluation of `basisOfMulPow` at `(a, n)`. -/
@[simp]
theorem basisOfMulPow_apply [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * z ^ n) (a : I) (n : ℕ) :
    basisOfMulPow b u z hb (a, n) =
      algebraMap T (rationalPDPreEnvelope T {z}) (u a) * dpowGen (Set.mem_singleton z) n :=
  Module.Basis.mk_apply (linearIndependent_mul_dpowGen b u z hb)
    (span_mul_dpowGen_eq_top b u z hb).ge (a, n)

/-- The `B`-basis `u_a * dpowGen (Set.mem_singleton z) n` of `rationalPDPreEnvelope T {z}`
constructed from a `B`-basis `b (a, n) = u a * v ^ n` of `T` and `z = algebraMap B T t - v`. -/
noncomputable def basisOfShift [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B} (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : algebraMap B T t - v = z) :
    Module.Basis (I × ℕ) B (rationalPDPreEnvelope T {z}) := by
  classical
  let F : T →ₗ[B] T := b.constr B fun j => u j.fst * z ^ j.snd
  have hF : Function.Involutive F := by
    have hcomp : F.comp F = LinearMap.id := by
      refine b.ext fun j => ?_
      have hexpand (w : T) : u j.fst * (algebraMap B T t - w) ^ j.snd =
          ∑ k ∈ Finset.range (((Polynomial.C t - Polynomial.X) ^ j.snd).natDegree + 1),
            ((Polynomial.C t - Polynomial.X) ^ j.snd).coeff k • (u j.fst * w ^ k) := by
        have hp := congrArg (LinearMap.mulLeft B (u j.fst))
          (((Polynomial.C t - Polynomial.X) ^ j.snd : Polynomial B).aeval_eq_sum_range w)
        simpa only [LinearMap.mulLeft_apply, map_pow, map_sub, Polynomial.aeval_C,
          Polynomial.aeval_X, map_sum, map_smul, smul_mul_assoc] using hp
      have h1 : F (b j) = u j.fst * (algebraMap B T t - v) ^ j.snd := by
        simp [F, ← hz]
      rw [LinearMap.comp_apply, LinearMap.id_apply, h1, hexpand v, map_sum]
      simp only [map_smul, ← hb, F, Module.Basis.constr_basis, ← hz]
      rw [← hexpand (algebraMap B T t - v), sub_sub_cancel, ← hb]
    exact fun x => LinearMap.congr_fun hcomp x
  let b' : Module.Basis (I × ℕ) B T := b.map (LinearEquiv.ofInvolutive F hF)
  have hb' : ∀ (a : I) (n : ℕ), b' (a, n) = u a * z ^ n := fun a n => by
    rw [Module.Basis.map_apply, LinearEquiv.coe_ofInvolutive]
    exact b.constr_basis B (fun j => u j.fst * z ^ j.snd) (a, n)
  exact basisOfMulPow b' u z hb'

/-- Evaluation of `basisOfShift` at `(a, n)`. -/
@[simp]
theorem basisOfShift_apply [Module.IsTorsionFree ℤ B]
    (b : Module.Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B} (z : T)
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : algebraMap B T t - v = z)
    (a : I) (n : ℕ) :
    basisOfShift b u z hb hz (a, n) =
      algebraMap T (rationalPDPreEnvelope T {z}) (u a) * dpowGen (Set.mem_singleton z) n := by
  simp only [basisOfShift, basisOfMulPow_apply]

end Basis

end TauCeti.rationalPDPreEnvelope
