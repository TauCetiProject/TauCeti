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
# Comparisons of ideal multiples `I • N` and finite approximation

This file collects general facts comparing the ideal multiples `I • N` of a submodule `N` and
their powers `I ^ n • N`, together with finite approximation of an ideal's action modulo a
noetherian quotient:

* `Ideal.pow_smul_le_of_smul_le`: over a commutative semiring, an inclusion `I • N ≤ J • N`
  passes to every power `I ^ n • N ≤ J ^ n • N`.
* `Ideal.exists_fg_le_mem_smul`: every element of `I • N` lies in `I₀ • N` for some finitely
  generated subideal `I₀ ≤ I`.
* `Ideal.exists_fg_le_sup_smul_top_eq`: if `Q • ⊤ ≤ I • ⊤` with `Q` finitely generated and
  `M ⧸ Q • ⊤` noetherian, then some finitely generated ideal `I₀ ≤ I ⊔ Q` has `I₀ • ⊤ = I • ⊤`.
-/

public section

namespace Ideal

/-- Over a commutative semiring, an inclusion `I • N ≤ J • N` of ideal multiples of a submodule `N`
passes to every power: `I ^ n • N ≤ J ^ n • N`. -/
theorem pow_smul_le_of_smul_le {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {I J : Ideal R} {N : Submodule R M} (h : I • N ≤ J • N) (n : ℕ) :
    I ^ n • N ≤ J ^ n • N := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc I ^ (n + 1) • N
        = I • (I ^ n • N) := by rw [pow_succ', Submodule.mul_smul]
      _ ≤ I • (J ^ n • N) := Submodule.smul_mono le_rfl ih
      _ = J ^ n • (I • N) := by rw [← Submodule.mul_smul, mul_comm, Submodule.mul_smul]
      _ ≤ J ^ n • (J • N) := Submodule.smul_mono le_rfl h
      _ = J ^ (n + 1) • N := by rw [← Submodule.mul_smul, ← pow_succ]

/-- Every element of `I • N` lies in `I₀ • N` for some finitely generated subideal `I₀ ≤ I`. -/
theorem exists_fg_le_mem_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {I : Ideal R} {N : Submodule R M} {x : M} (hx : x ∈ I • N) :
    ∃ I₀ : Ideal R, I₀ ≤ I ∧ I₀.FG ∧ x ∈ I₀ • N := by
  refine Submodule.smul_induction_on hx (fun r hr m hm ↦ ?_) (fun x y hx hy ↦ ?_)
  · exact ⟨span {r}, (span_singleton_le_iff_mem I).mpr hr, Submodule.fg_span_singleton r,
      Submodule.smul_mem_smul (subset_span rfl) hm⟩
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
  choose J hJI hJfg hxJ using fun y : s ↦ exists_fg_le_mem_smul (hx y)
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
