/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.WittVector.Ideal.Basic

import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.WittVector.ArtinSchreier.Basic
import TauCeti.RingTheory.WittVector.ArtinSchreier.WittIdeal

/-!
# Tensor-module Artin–Schreier sequence modulo a Witt ideal

For a commutative ring `K`, a subring `O ⊆ K`, an ideal `𝔪` of `O`, and a commutative ring `R`
with an algebra map `R →+* W(K)`, we study the additive subgroup `S_m = W(𝔪) · (1 ⊗ 1)`
(`tensorIdealModPow p R 𝔪 m`) of `M = W(K) ⊗[R] (R ⧸ p^m R)`.

## Main definitions and results

* `TauCeti.WittVector.tensorIdealModPow`, `tensorIdealModPow_def`, `mem_tensorIdealModPow`,
  `tmul_one_mem_tensorIdealModPow_iff`: the additive subgroup `S_m = W(𝔪) · (1 ⊗ 1)` of `M`, its
  membership characterization, and `x ⊗ 1 ∈ S_m ↔ x ∈ W(𝔪) + p^m W(K)`.
* `exists_tmul_one_eq`, `one_tmul_intCast`, `pow_smul_eq_zero_tensorQuot`: every element of
  `W(K) ⊗[R] (R ⧸ I)` has the form `x ⊗ 1`, `1 ⊗ c = c ⊗ 1` for `c : ℤ`, and `p^m M = 0`.
* `surjective_rTensor_frobenius_sub_id`: `φ - 1` is surjective on `M` when `K` is perfect of
  characteristic `p` and absolutely integrally closed, and Frobenius fixes the image of `R`.
* `exists_sub_one_tmul_intCast_mem_tensorIdealModPow`,
  `intCast_eq_zero_of_one_tmul_mem_tensorIdealModPow`: when `K` is perfect of characteristic `p`,
  `𝔪` is prime, `O` is closed under roots of `z ^ p - z = a` (`a ∈ O`), and Frobenius fixes the
  image of `R`, the kernel of `φ - 1` modulo `S_m` consists of integer constants `1 ⊗ c`; for a
  proper ideal `𝔪` (`𝔪 ≠ ⊤`), `1 ⊗ c ∈ S_m` forces `c = 0` in `R ⧸ p^m R`.
* `eventually_apply_tensorProductMap_sub_mem_tensorIdealModPow`: for a family `(σ g, ρ g)` with
  `W(σ g)` fixing the image of `R`, `(W(σ g)(a) - a) * d ∈ W(𝔪) + p^m W(K)` and
  `ρ g y - y ∈ p^m T` along a filter `F`, and any `W(K)`-linear `L`,
  `L ((W(σ g) ⊗ ρ g) v - v) ∈ S_m` along `F`.

## References

* L. Herr, *Sur la cohomologie galoisienne des corps p-adiques*, Bull. Soc. Math. France **126**
  (1998), 563–600.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/ArtinSchreierSequence.lean` (`New.Lift.smallPart`,
`New.Lift.TateTwist.pow_smul_eq_zero`, `New.Lift.TateTwist.exists_eq_phi_smul_sub`,
`New.Lift.TateTwist.exists_sub_mk_one_mem_smallPart_of_phi_smul_sub_mem`,
`New.Lift.TateTwist.eq_zero_of_mk_one_mem_smallPart`,
`New.Lift.TateTwist.eventually_map_smul_sub_mem_smallPart`).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] {O : Subring K} {𝔪 : Ideal O}

local notation "𝕎" => _root_.WittVector p

/-- The additive subgroup `W(𝔪) · (1 ⊗ 1)` of `W(K) ⊗[R] (R ⧸ p^m R)`, obtained as the image of
`W(𝔪)` under `w ↦ W(O.subtype)(w) ⊗ 1`. -/
def tensorIdealModPow (p : ℕ) [Fact p.Prime] {K : Type*} [CommRing K] {O : Subring K}
    (R : Type*) [CommRing R] [Algebra R (_root_.WittVector p K)] (𝔪 : Ideal O) (m : ℕ) :
    AddSubgroup (_root_.WittVector p K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m})) :=
  (ideal p 𝔪).toAddSubgroup.map
    (((TensorProduct.mk R (_root_.WittVector p K)
        (R ⧸ Ideal.span {(p : R) ^ m})).flip 1).toAddMonoidHom.comp
      (_root_.WittVector.map O.subtype).toAddMonoidHom)

section TensorModPow

variable {R : Type*} [CommRing R] [Algebra R (_root_.WittVector p K)]

/-- Definitional unfolding of `tensorIdealModPow`. -/
theorem tensorIdealModPow_def (m : ℕ) :
    tensorIdealModPow p R 𝔪 m =
      (ideal p 𝔪).toAddSubgroup.map
        (((TensorProduct.mk R (𝕎 K) (R ⧸ Ideal.span {(p : R) ^ m})).flip 1).toAddMonoidHom.comp
          (_root_.WittVector.map O.subtype).toAddMonoidHom) := by
  rfl

/-- Membership in `tensorIdealModPow p R 𝔪 m`: an element lies in `W(𝔪) · (1 ⊗ 1)` iff it is
`W(O.subtype)(w) ⊗ 1` for some `w ∈ W(𝔪)`. -/
theorem mem_tensorIdealModPow {m : ℕ} {y : 𝕎 K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m})} :
    y ∈ tensorIdealModPow p R 𝔪 m ↔
      ∃ w ∈ ideal p 𝔪,
        _root_.WittVector.map O.subtype w ⊗ₜ[R] (1 : R ⧸ Ideal.span {(p : R) ^ m}) = y := by
  rfl

/-- Every element of `W(K) ⊗[R] (R ⧸ I)` has the form `x ⊗ 1`. -/
theorem exists_tmul_one_eq (I : Ideal R) (d : 𝕎 K ⊗[R] (R ⧸ I)) :
    ∃ x : 𝕎 K, x ⊗ₜ[R] (1 : R ⧸ I) = d := by
  simpa using TensorProduct.flip_mk_surjective (𝕎 K) (Ideal.Quotient.mk_surjective (I := I)) d

/-- Moving an integer cast from the right factor `R ⧸ I` to the left factor `W(K)`. -/
theorem one_tmul_intCast (I : Ideal R) (c : ℤ) :
    (1 : 𝕎 K) ⊗ₜ[R] (c : R ⧸ I) = (c : 𝕎 K) ⊗ₜ[R] (1 : R ⧸ I) := by
  rw [← zsmul_one (R := R ⧸ I) c, TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_one]

/-- `x ⊗ 1 ∈ W(𝔪) · (1 ⊗ 1)` in `W(K) ⊗[R] (R ⧸ p^m R)` iff `x ∈ W(𝔪) + p^m W(K)`. -/
@[simp]
theorem tmul_one_mem_tensorIdealModPow_iff {m : ℕ} {x : 𝕎 K} :
    x ⊗ₜ[R] (1 : R ⧸ Ideal.span {(p : R) ^ m}) ∈ tensorIdealModPow p R 𝔪 m ↔
      x ∈ idealModPow p 𝔪 m := by
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (𝕎 K) (Ideal.span {(p : R) ^ m})
  have hmap : Ideal.map (algebraMap R (𝕎 K)) (Ideal.span {(p : R) ^ m}) =
      Ideal.span {(p : 𝕎 K) ^ m} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  have heq (w : 𝕎 O) :
      _root_.WittVector.map O.subtype w ⊗ₜ[R] (1 : R ⧸ Ideal.span {(p : R) ^ m}) =
        x ⊗ₜ[R] (1 : R ⧸ Ideal.span {(p : R) ^ m}) ↔
      x - _root_.WittVector.map O.subtype w ∈ Ideal.span {(p : 𝕎 K) ^ m} := by
    have h1 := Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk (𝕎 K) (Ideal.span {(p : R) ^ m})
    rw [← h1 (_root_.WittVector.map O.subtype w), ← h1 x, e.injective.eq_iff, eq_comm,
      Ideal.Quotient.eq, hmap]
  rw [mem_tensorIdealModPow]
  constructor
  · rintro ⟨w, hw, hwx⟩
    simpa [add_sub_cancel] using add_mem (map_mem_idealModPow hw m)
      (mem_idealModPow_of_mem_span ((heq w).mp hwx))
  · intro hx
    obtain ⟨w, hw, y, hy, hwy⟩ := mem_idealModPow.mp hx
    exact ⟨w, hw, (heq w).mpr (by rwa [← hwy, add_sub_cancel_left])⟩

/-- `p ^ m` annihilates `W(K) ⊗[R] (R ⧸ p^m R)`. -/
theorem pow_smul_eq_zero_tensorQuot {m : ℕ}
    (d : 𝕎 K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m})) : p ^ m • d = 0 := by
  obtain ⟨x, rfl⟩ := exists_tmul_one_eq (Ideal.span {(p : R) ^ m}) d
  rw [← TensorProduct.tmul_smul, nsmul_eq_mul, mul_one,
    ← map_natCast (Ideal.Quotient.mk _), (Ideal.Quotient.eq_zero_iff_mem).mpr (by simp),
    TensorProduct.tmul_zero]

/-- When `K` is perfect, absolutely integrally closed of characteristic `p`, and Frobenius fixes
the image of `R`, `φ - 1` is surjective on `W(K) ⊗[R] (R ⧸ p^m R)`. -/
theorem surjective_rTensor_frobenius_sub_id [CharP K p] [PerfectRing K p]
    [IsAbsolutelyIntegrallyClosed K]
    (hφ : ∀ r : R, frobenius (algebraMap R (𝕎 K) r) = algebraMap R (𝕎 K) r) (m : ℕ) :
    Function.Surjective fun d : 𝕎 K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m}) ↦
      LinearMap.rTensor (R ⧸ Ideal.span {(p : R) ^ m})
        ({ toRingHom := frobenius, commutes' := hφ } : 𝕎 K →ₐ[R] 𝕎 K).toLinearMap d - d := by
  intro d
  obtain ⟨x, rfl⟩ := exists_tmul_one_eq (Ideal.span {(p : R) ^ m}) d
  obtain ⟨y, hy⟩ := _root_.WittVector.surjective_frobenius_sub_mul (p := p) (k := K) 1 x
  simp only [one_mul] at hy
  exact ⟨y ⊗ₜ[R] 1, by simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.coe_mk,
    ← TensorProduct.sub_tmul, hy]⟩

/-- If `φ(d) - d ∈ W(𝔪) · (1 ⊗ 1)`, where `𝔪` is prime and `O` is closed under roots of
`z ^ p - z = a` (`a ∈ O`), then `d - 1 ⊗ c ∈ W(𝔪) · (1 ⊗ 1)` for some `c : ℤ`. -/
theorem exists_sub_one_tmul_intCast_mem_tensorIdealModPow [CharP K p] [PerfectRing K p]
    [𝔪.IsPrime] (hO : ∀ z : K, z ^ p - z ∈ O → z ∈ O)
    (hφ : ∀ r : R, frobenius (algebraMap R (𝕎 K) r) = algebraMap R (𝕎 K) r) {m : ℕ}
    {d : 𝕎 K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m})}
    (hd : LinearMap.rTensor (R ⧸ Ideal.span {(p : R) ^ m})
        ({ toRingHom := frobenius, commutes' := hφ } : 𝕎 K →ₐ[R] 𝕎 K).toLinearMap d - d ∈
      tensorIdealModPow p R 𝔪 m) :
    ∃ c : ℤ, d - (1 : 𝕎 K) ⊗ₜ[R] (c : R ⧸ Ideal.span {(p : R) ^ m}) ∈
      tensorIdealModPow p R 𝔪 m := by
  obtain ⟨x, rfl⟩ := exists_tmul_one_eq (Ideal.span {(p : R) ^ m}) d
  simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.coe_mk,
    ← TensorProduct.sub_tmul, tmul_one_mem_tensorIdealModPow_iff] at hd
  obtain ⟨c, hc⟩ := exists_sub_intCast_mem_idealModPow hO hd
  refine ⟨c, ?_⟩
  rw [one_tmul_intCast, ← TensorProduct.sub_tmul, tmul_one_mem_tensorIdealModPow_iff]
  exact hc

/-- For a proper ideal `𝔪`, `1 ⊗ c ∈ W(𝔪) · (1 ⊗ 1)` in `W(K) ⊗[R] (R ⧸ p^m R)` forces
`c = 0` in `R ⧸ p^m R`. -/
theorem intCast_eq_zero_of_one_tmul_mem_tensorIdealModPow [CharP K p] [PerfectRing K p]
    (h𝔪 : 𝔪 ≠ ⊤) {m : ℕ} {c : ℤ}
    (hc : (1 : 𝕎 K) ⊗ₜ[R] (c : R ⧸ Ideal.span {(p : R) ^ m}) ∈
      tensorIdealModPow p R 𝔪 m) :
    (c : R ⧸ Ideal.span {(p : R) ^ m}) = 0 := by
  rw [one_tmul_intCast, tmul_one_mem_tensorIdealModPow_iff,
    intCast_mem_idealModPow_iff h𝔪] at hc
  obtain ⟨d, hd⟩ := hc
  have hmem : (c : R) ∈ Ideal.span {(p : R) ^ m} := by
    rw [hd, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  simpa using (Ideal.Quotient.eq_zero_iff_mem).mpr hmem

/-- If `σ g : K →+* K` fixes the image of `R` in `W(K)` with `(W(σ g)(a) - a) * d ∈ W(𝔪) + p^m W(K)`
along a filter `F`, and `ρ g : T →ₗ[R] T` satisfies `ρ g y - y ∈ p^m T` along `F`, then for every
`W(K)`-linear `L : W(K) ⊗[R] T → W(K) ⊗[R] (R ⧸ p^m R)` and `v`, `L ((W(σ g) ⊗ ρ g) v - v)` lies
in `W(𝔪) · (1 ⊗ 1)` along `F`. -/
theorem eventually_apply_tensorProductMap_sub_mem_tensorIdealModPow {G T : Type*}
    [AddCommGroup T] [Module R T] (σ : G → K →+* K)
    (hR : ∀ (g : G) (r : R), _root_.WittVector.map (σ g) (algebraMap R (𝕎 K) r) =
      algebraMap R (𝕎 K) r)
    (ρ : G → T →ₗ[R] T) {F : Filter G} {m : ℕ}
    (hW : ∀ a d : 𝕎 K, ∀ᶠ g : G in F, (_root_.WittVector.map (σ g) a - a) * d ∈ idealModPow p 𝔪 m)
    (hT : ∀ y : T, ∀ᶠ g : G in F, ∃ w : T, ρ g y - y = p ^ m • w)
    (L : (𝕎 K ⊗[R] T) →ₗ[𝕎 K] (𝕎 K ⊗[R] (R ⧸ Ideal.span {(p : R) ^ m}))) (v : 𝕎 K ⊗[R] T) :
    ∀ᶠ g : G in F,
      L (TensorProduct.map
          ({ toRingHom := _root_.WittVector.map (σ g), commutes' := hR g } :
            𝕎 K →ₐ[R] 𝕎 K).toLinearMap (ρ g) v - v) ∈ tensorIdealModPow p R 𝔪 m := by
  induction v using TensorProduct.inductionOn with
  | tmul a y =>
    obtain ⟨d, hd⟩ := exists_tmul_one_eq (Ideal.span {(p : R) ^ m}) (L ((1 : 𝕎 K) ⊗ₜ[R] y))
    have hL (b : 𝕎 K) : L (b ⊗ₜ[R] y) = (b * d) ⊗ₜ[R] 1 := by
      have hb : b ⊗ₜ[R] y = b • ((1 : 𝕎 K) ⊗ₜ[R] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hb, map_smul, ← hd, TensorProduct.smul_tmul', smul_eq_mul]
    filter_upwards [hW a d, hT y] with g hg ⟨w, hw⟩
    have hsub :
        L (TensorProduct.map
            ({ toRingHom := _root_.WittVector.map (σ g), commutes' := hR g } :
              𝕎 K →ₐ[R] 𝕎 K).toLinearMap (ρ g) (a ⊗ₜ[R] y) - a ⊗ₜ[R] y) =
          ((_root_.WittVector.map (σ g) a - a) * d) ⊗ₜ[R] 1 := by
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.coe_mk,
        eq_add_of_sub_eq hw, TensorProduct.tmul_add, TensorProduct.tmul_smul, map_sub, map_add,
        map_nsmul, pow_smul_eq_zero_tensorQuot, zero_add, hL, ← TensorProduct.sub_tmul, sub_mul]
    rwa [hsub, tmul_one_mem_tensorIdealModPow_iff]
  | add _ _ hv₁ hv₂ =>
    filter_upwards [hv₁, hv₂] with g h₁ h₂
    simpa only [add_sub_add_comm, map_add] using add_mem h₁ h₂

end TensorModPow

end TauCeti.WittVector
