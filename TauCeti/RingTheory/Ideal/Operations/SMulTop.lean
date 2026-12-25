/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Comparisons of ideal multiples `I • ⊤` and their powers

This file collects general facts comparing the ideal multiples `I • (⊤ : Submodule R M)` of a
module `M` and their powers `I ^ n • ⊤`:

* `Ideal.pow_smul_top_le_of_smul_top_le`, `Ideal.pow_smul_top_eq_of_smul_top_eq`: over a
  commutative semiring, an inclusion `I • ⊤ ≤ J • ⊤` (or equality) passes to every power
  `I ^ n • ⊤ ≤ J ^ n • ⊤` (or equality).
* `Ideal.exists_fg_le_mem_smul_top`: every element of `I • ⊤` lies in `I₀ • ⊤` for some finitely
  generated subideal `I₀ ≤ I`.
* `Ideal.exists_fg_le_sup_smul_top_eq`: if `Q • ⊤ ≤ I • ⊤` with `Q` finitely generated and
  `M ⧸ Q • ⊤` noetherian, then some finitely generated ideal `I₀ ≤ I ⊔ Q` has `I₀ • ⊤ = I • ⊤`.
-/

public section

namespace Ideal

/-- Over a commutative semiring, an inclusion `I • ⊤ ≤ J • ⊤` of ideal multiples of a module `M`
passes to every power: `I ^ n • ⊤ ≤ J ^ n • ⊤`. -/
theorem pow_smul_top_le_of_smul_top_le {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {I J : Ideal R} (h : I • (⊤ : Submodule R M) ≤ J • (⊤ : Submodule R M)) (n : ℕ) :
    I ^ n • (⊤ : Submodule R M) ≤ J ^ n • (⊤ : Submodule R M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc I ^ (n + 1) • (⊤ : Submodule R M)
        = I • (I ^ n • ⊤) := by rw [pow_succ', Submodule.mul_smul]
      _ ≤ I • (J ^ n • ⊤) := Submodule.smul_mono le_rfl ih
      _ = J ^ n • (I • ⊤) := by rw [← Submodule.mul_smul, mul_comm, Submodule.mul_smul]
      _ ≤ J ^ n • (J • ⊤) := Submodule.smul_mono le_rfl h
      _ = J ^ (n + 1) • ⊤ := by rw [← Submodule.mul_smul, ← pow_succ]

/-- Over a commutative semiring, if two ideals have the same action `I • ⊤ = J • ⊤` on a module
`M`, then every power has the same action: `I ^ n • ⊤ = J ^ n • ⊤`. -/
theorem pow_smul_top_eq_of_smul_top_eq {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {I J : Ideal R} (h : I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M)) (n : ℕ) :
    I ^ n • (⊤ : Submodule R M) = J ^ n • (⊤ : Submodule R M) :=
  le_antisymm (pow_smul_top_le_of_smul_top_le h.le n) (pow_smul_top_le_of_smul_top_le h.ge n)

/-- Every element of `I • ⊤` lies in `I₀ • ⊤` for some finitely generated subideal `I₀ ≤ I`. -/
theorem exists_fg_le_mem_smul_top {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {I : Ideal R} {x : M} (hx : x ∈ I • (⊤ : Submodule R M)) :
    ∃ I₀ : Ideal R, I₀ ≤ I ∧ I₀.FG ∧ x ∈ I₀ • (⊤ : Submodule R M) := by
  refine Submodule.smul_induction_on hx (fun r hr m _ ↦ ?_) (fun x y hx hy ↦ ?_)
  · exact ⟨span {r}, (span_singleton_le_iff_mem I).mpr hr, Submodule.fg_span_singleton r,
      Submodule.smul_mem_smul (subset_span rfl) Submodule.mem_top⟩
  · obtain ⟨I₁, hI₁, hfg₁, hx₁⟩ := hx
    obtain ⟨I₂, hI₂, hfg₂, hy₂⟩ := hy
    exact ⟨I₁ ⊔ I₂, sup_le hI₁ hI₂, Submodule.FG.sup hfg₁ hfg₂,
      Submodule.add_mem _ (Submodule.smul_mono_left le_sup_left hx₁)
        (Submodule.smul_mono_left le_sup_right hy₂)⟩

/-- If `Q • ⊤ ≤ I • ⊤` with `Q` finitely generated and `M ⧸ Q • ⊤` noetherian, then some
finitely generated ideal `I₀ ≤ I ⊔ Q` has the same action on `M` as `I`: `I₀ • ⊤ = I • ⊤`. -/
theorem exists_fg_le_sup_smul_top_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {Q I : Ideal R} (hQI : Q • (⊤ : Submodule R M) ≤ I • (⊤ : Submodule R M)) (hQ : Q.FG)
    [IsNoetherian R (M ⧸ (Q • (⊤ : Submodule R M)))] :
    ∃ I₀ : Ideal R, I₀ ≤ I ⊔ Q ∧ I₀.FG ∧ I₀ • (⊤ : Submodule R M) = I • (⊤ : Submodule R M) := by
  classical
  set P : Submodule R M := Q • ⊤
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian ((I • (⊤ : Submodule R M)).map P.mkQ)
  have hmem (y : s) : ∃ x ∈ I • (⊤ : Submodule R M), P.mkQ x = y.val :=
    Submodule.mem_map.mp (hs ▸ Submodule.subset_span y.property)
  choose x hx hxy using hmem
  choose J hJI hJfg hxJ using fun y : s ↦ exists_fg_le_mem_smul_top (hx y)
  let I₀ : Ideal R := Q ⊔ Finset.univ.sup J
  have hI₀_le : I₀ • (⊤ : Submodule R M) ≤ I • (⊤ : Submodule R M) := by
    rw [Submodule.sup_smul]
    exact sup_le hQI (Submodule.smul_mono_left (Finset.sup_le fun y _ ↦ hJI y))
  refine ⟨I₀, sup_le le_sup_right ((Finset.sup_le fun y _ ↦ hJI y).trans le_sup_left),
    Submodule.FG.sup hQ (Submodule.fg_finset_sup _ _ fun y _ ↦ hJfg y), le_antisymm hI₀_le ?_⟩
  have hmap : (I • (⊤ : Submodule R M)).map P.mkQ ≤ (I₀ • (⊤ : Submodule R M)).map P.mkQ := by
    rw [← hs, Submodule.span_le]
    rintro y hy
    let y' : s := ⟨y, hy⟩
    refine ⟨x y', ?_, hxy y'⟩
    exact Submodule.smul_mono_left (le_sup_of_le_right (Finset.le_sup (Finset.mem_univ y')))
      (hxJ y')
  have hle : P ≤ I₀ • (⊤ : Submodule R M) := Submodule.smul_mono_left le_sup_left
  calc I • (⊤ : Submodule R M) ≤ ((I • (⊤ : Submodule R M)).map P.mkQ).comap P.mkQ :=
        Submodule.le_comap_map P.mkQ _
    _ ≤ ((I₀ • (⊤ : Submodule R M)).map P.mkQ).comap P.mkQ := Submodule.comap_mono hmap
    _ = I₀ • (⊤ : Submodule R M) ⊔ P := by rw [Submodule.comap_map_mkQ, sup_comm]
    _ = I₀ • (⊤ : Submodule R M) := sup_eq_left.mpr hle

end Ideal
