/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Order.Iterate
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Comparisons of ideal multiples `I • N` and finite approximation

This file collects general facts comparing the ideal multiples `I • N` of a submodule `N` and
their powers `I ^ n • N`, together with finite approximation of an ideal's action modulo a
noetherian quotient:

* `Ideal.pow_smul_le_of_smul_le`: over a commutative semiring, an inclusion `I • N ≤ J • N`
  passes to every power `I ^ n • N ≤ J ^ n • N`.
* `Ideal.exists_fg_le_smul`: every finitely generated submodule `C ≤ I • N` lies in `I₀ • N` for
  some finitely generated subideal `I₀ ≤ I`.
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
  simpa only [smul_iterate_apply] using
    Function.Commute.iterate_le_of_map_le (f := (I • ·)) (g := (J • ·))
      (fun P ↦ by simp only [← Submodule.mul_smul, mul_comm])
      (fun _ _ hP ↦ Submodule.smul_mono le_rfl hP)
      (fun _ _ hP ↦ Submodule.smul_mono le_rfl hP)
      h n

/-- Every finitely generated submodule `C ≤ I • N` lies in `I₀ • N` for some finitely generated
subideal `I₀ ≤ I`. -/
theorem exists_fg_le_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {I : Ideal R} {N C : Submodule R M} (hC : C.FG) (h : C ≤ I • N) :
    ∃ I₀ : Ideal R, I₀ ≤ I ∧ I₀.FG ∧ C ≤ I₀ • N := by
  induction C, hC using Submodule.fg_induction with
  | singleton x =>
    have hx : x ∈ I • N := h (Submodule.mem_span_singleton_self x)
    simp only [Submodule.span_singleton_le_iff_mem]
    refine Submodule.smul_induction_on hx (fun r hr m hm ↦ ?_) (fun x y hx hy ↦ ?_)
    · exact ⟨span {r}, (span_singleton_le_iff_mem I).mpr hr, Submodule.fg_span_singleton r,
        Submodule.smul_mem_smul (subset_span rfl) hm⟩
    · obtain ⟨I₁, hI₁, hfg₁, hx₁⟩ := hx
      obtain ⟨I₂, hI₂, hfg₂, hy₂⟩ := hy
      exact ⟨I₁ ⊔ I₂, sup_le hI₁ hI₂, Submodule.FG.sup hfg₁ hfg₂,
        Submodule.add_mem _ (Submodule.smul_mono_left le_sup_left hx₁)
          (Submodule.smul_mono_left le_sup_right hy₂)⟩
  | sup C₁ C₂ _ _ ih₁ ih₂ =>
    obtain ⟨I₁, hI₁, hfg₁, hC₁⟩ := ih₁ (le_sup_left.trans h)
    obtain ⟨I₂, hI₂, hfg₂, hC₂⟩ := ih₂ (le_sup_right.trans h)
    exact ⟨I₁ ⊔ I₂, sup_le hI₁ hI₂, Submodule.FG.sup hfg₁ hfg₂,
      sup_le (hC₁.trans (Submodule.smul_mono_left le_sup_left))
        (hC₂.trans (Submodule.smul_mono_left le_sup_right))⟩

/-- If `Q • ⊤ ≤ I • ⊤` with `Q` finitely generated and `M ⧸ Q • ⊤` noetherian, then some
finitely generated ideal `I₀ ≤ I ⊔ Q` has the same action on `M` as `I`: `I₀ • ⊤ = I • ⊤`. -/
theorem exists_fg_le_sup_smul_top_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {Q I : Ideal R} (hQI : Q • (⊤ : Submodule R M) ≤ I • (⊤ : Submodule R M)) (hQ : Q.FG)
    [IsNoetherian R (M ⧸ (Q • (⊤ : Submodule R M)))] :
    ∃ I₀ : Ideal R, I₀ ≤ I ⊔ Q ∧ I₀.FG ∧ I₀ • (⊤ : Submodule R M) = I • (⊤ : Submodule R M) := by
  set P : Submodule R M := Q • ⊤
  set f : ↥(I • (⊤ : Submodule R M)) →ₗ[R] M ⧸ P := P.mkQ.comp (I • (⊤ : Submodule R M)).subtype
  have hrange : (I • (⊤ : Submodule R M)).map P.mkQ ≤ LinearMap.range f := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨C', hC'fg, hC'map⟩ :=
    (IsNoetherian.noetherian ((I • (⊤ : Submodule R M)).map P.mkQ)).exists_fg_map_eq_of_le_range
      hrange
  obtain ⟨I₁, hI₁, hI₁fg, hCI₁⟩ :=
    exists_fg_le_smul (hC'fg.map _) (Submodule.map_subtype_le _ C')
  let I₀ : Ideal R := Q ⊔ I₁
  have hI₀_le : I₀ • (⊤ : Submodule R M) ≤ I • (⊤ : Submodule R M) := by
    rw [Submodule.sup_smul]
    exact sup_le hQI (Submodule.smul_mono_left hI₁)
  refine ⟨I₀, sup_le le_sup_right (hI₁.trans le_sup_left), Submodule.FG.sup hQ hI₁fg,
    le_antisymm hI₀_le ?_⟩
  have hmap : (I • (⊤ : Submodule R M)).map P.mkQ ≤ (I₀ • (⊤ : Submodule R M)).map P.mkQ := by
    rw [← hC'map, Submodule.map_comp]
    exact Submodule.map_mono (hCI₁.trans (Submodule.smul_mono_left le_sup_right))
  calc I • (⊤ : Submodule R M) ≤ ((I • (⊤ : Submodule R M)).map P.mkQ).comap P.mkQ :=
        Submodule.le_comap_map P.mkQ _
    _ ≤ ((I₀ • (⊤ : Submodule R M)).map P.mkQ).comap P.mkQ := Submodule.comap_mono hmap
    _ = I₀ • (⊤ : Submodule R M) ⊔ P := by rw [Submodule.comap_map_mkQ, sup_comm]
    _ = I₀ • (⊤ : Submodule R M) := sup_eq_left.mpr (Submodule.smul_mono_left le_sup_left)

end Ideal
