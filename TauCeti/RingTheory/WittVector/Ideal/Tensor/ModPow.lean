/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ideal.Basic

import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Witt ideals in tensor products modulo powers of `p`

For a commutative ring `K`, a subring `O ⊆ K`, an ideal `𝔪` of `O`, and a commutative ring `R`
with an algebra map `R →+* W(K)`, we define the additive subgroup `S_m = W(𝔪) · (1 ⊗ 1)`
(`TauCeti.WittVector.tensorIdealModPow p R 𝔪 m`) of `W(K) ⊗[R] (R ⧸ p^m R)` and characterize its
membership.

## Main definitions and results

* `TauCeti.WittVector.tensorIdealModPow`, `tensorIdealModPow_def`, `mem_tensorIdealModPow`:
  the additive subgroup `S_m = W(𝔪) · (1 ⊗ 1)` of `W(K) ⊗[R] (R ⧸ p^m R)` and its membership
  characterization.
* `TauCeti.WittVector.tmul_one_mem_tensorIdealModPow_iff`:
  `x ⊗ 1 ∈ S_m ↔ x ∈ W(𝔪) + p^m W(K)`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/ArtinSchreierSequence.lean` (`New.Lift.smallPart`).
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

section TensorIdealModPow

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
  simp [tensorIdealModPow, AddSubgroup.mem_map]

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

end TensorIdealModPow

end TauCeti.WittVector
