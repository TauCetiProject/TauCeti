/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining
import Mathlib.Tactic.LinearCombination

/-!
# Cancelling a trivial line from an equivalence of representations

Let `ρ` and `σ` be representations of a monoid `G` over a field `k`, and write `1` for the trivial
representation of `G` on `k`. If `1 ⊕ ρ` and `1 ⊕ σ` are equivalent, then so are `ρ` and `σ`
(`Representation.nonempty_equiv_trivial_prod_iff`). No finiteness or semisimplicity is assumed:
the trivial line cancels from every direct sum.

This is the special case of the Krull–Schmidt cancellation of a summand with local endomorphism
ring in which the summand is a line, so its endomorphisms are the scalars and the argument is
explicit. Write an equivalence `e : 1 ⊕ ρ ≃ 1 ⊕ σ` and its inverse in block form, with corners
`a = e₁₁` and `a' = (e⁻¹)₁₁` in `k`, the invariant vector `w₀ = e₂₁ 1` of `σ`, the invariant
functional `λ = e₁₂` on `ρ`, and so on. For scalars `c` and `d`, the intertwining maps
`E_c = e₂₂ - c • w₀ ⊗ λ : V → W` and `F_d = (e⁻¹)₂₂ - d • v₀ ⊗ μ : W → V` are mutually inverse as
soon as `c * d = (1 - c * a) * (1 - d * a')`, and such `c` and `d` always exist: `(a⁻¹, 0)` when
`a ≠ 0`, `(0, a'⁻¹)` when `a' ≠ 0`, and `(1, 1)` when `a = a' = 0`. The first two are the Schur
complement of the invertible corner.

## Main results

* `Representation.nonempty_equiv_trivial_prod_iff`: `1 ⊕ ρ ≅ 1 ⊕ σ` exactly when `ρ ≅ σ`.

## References

* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, second edition, §12, for the
  exchange and cancellation of summands with local endomorphism rings.
-/

public section

namespace Representation

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

section Corner

variable (e : (k × V) ≃ₗ[k] (k × W))

/-- The corner `V → W` of `e`, corrected by `c` times the rank-one map
`v ↦ (e (0, v)).1 • (e (1, 0)).2`. -/
private def cornerMap (c : k) : V →ₗ[k] W :=
  LinearMap.snd k k W ∘ₗ e.toLinearMap ∘ₗ LinearMap.inr k k V -
    c • (LinearMap.fst k k W ∘ₗ e.toLinearMap ∘ₗ LinearMap.inr k k V).smulRight (e (1, 0)).2

private theorem cornerMap_apply (c : k) (v : V) :
    cornerMap e c v = (e (0, v)).2 - (c * (e (0, v)).1) • (e (1, 0)).2 := by
  simp [cornerMap, mul_smul]

/-- The corrected corners of `e` and of `e⁻¹` are inverse to each other when
`c * d = (1 - c * a) * (1 - d * a')` for the scalar corners `a` of `e` and `a'` of `e⁻¹`. -/
private theorem cornerMap_symm_cornerMap {c d : k}
    (hcd : c * d = (1 - c * (e (1, 0)).1) * (1 - d * (e.symm (1, 0)).1)) (v : V) :
    cornerMap e.symm d (cornerMap e c v) = v := by
  -- `(0, E_c v)` is the image under `e` of an explicit combination of `(0, v)`, `(1, 0)` and
  -- `e⁻¹ (1, 0)`.
  have key : e.symm (0, cornerMap e c v) = (0, v) - (c * (e (0, v)).1) • ((1 : k), (0 : V)) +
      (c * (e (0, v)).1 * (e (1, 0)).1 - (e (0, v)).1) • e.symm (1, 0) := by
    rw [LinearEquiv.symm_apply_eq, map_add, map_sub, map_smul, map_smul, e.apply_symm_apply,
      cornerMap_apply]
    ext
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one]
      ring
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_zero, add_zero]
  have hcoef : c * (e (0, v)).1 * (e (1, 0)).1 - (e (0, v)).1 - d * (0 - c * (e (0, v)).1 * 1 +
      (c * (e (0, v)).1 * (e (1, 0)).1 - (e (0, v)).1) * (e.symm (1, 0)).1) = 0 := by
    linear_combination (e (0, v)).1 * hcd
  rw [cornerMap_apply, key]
  simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, smul_zero, sub_zero]
  rw [add_sub_assoc, ← sub_smul, hcoef, zero_smul, add_zero]

/-- Scalars `c` and `d` as in `cornerMap_symm_cornerMap` exist for all `a` and `a'`. -/
private theorem exists_mul_eq_one_sub_mul_mul_one_sub_mul (a a' : k) :
    ∃ c d : k, c * d = (1 - c * a) * (1 - d * a') := by
  by_cases ha : a = 0
  · by_cases ha' : a' = 0
    · exact ⟨1, 1, by simp [ha, ha']⟩
    · exact ⟨0, a'⁻¹, by simp [ha']⟩
  · exact ⟨a⁻¹, 0, by simp [ha]⟩

end Corner

/-- **The trivial line cancels from equivalences of representations.** Over a field, the
representations `1 ⊕ ρ` and `1 ⊕ σ`, where `1` is the trivial representation on the base field,
are equivalent exactly when `ρ` and `σ` are. No finiteness or semisimplicity is needed. -/
theorem nonempty_equiv_trivial_prod_iff {ρ : Representation k G V} {σ : Representation k G W} :
    Nonempty (((trivial k G k).prod ρ).Equiv ((trivial k G k).prod σ)) ↔
      Nonempty (ρ.Equiv σ) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨(Equiv.refl _).prodCongr e⟩⟩
  set L := e.toLinearEquiv
  obtain ⟨c, d, hcd⟩ := exists_mul_eq_one_sub_mul_mul_one_sub_mul (L (1, 0)).1 (L.symm (1, 0)).1
  have hdc : d * c = (1 - d * (L.symm (1, 0)).1) * (1 - c * (L.symm.symm (1, 0)).1) := by
    rw [LinearEquiv.symm_symm]
    linear_combination hcd
  have he (g : G) (x : k × V) :
      L (((trivial k G k).prod ρ) g x) = ((trivial k G k).prod σ) g (L x) :=
    IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x
  -- `(e (1, 0)).2` is an invariant vector, and `v ↦ (e (0, v)).1` an invariant functional.
  have hw (g : G) : σ g (L (1, 0)).2 = (L (1, 0)).2 := by
    simpa using congrArg Prod.snd (he g (1, 0)).symm
  refine ⟨Equiv.mk (LinearEquiv.ofLinearMap (cornerMap L c) (cornerMap L.symm d)
    (LinearMap.ext fun w ↦ cornerMap_symm_cornerMap L.symm hdc w)
    (LinearMap.ext fun v ↦ cornerMap_symm_cornerMap L hcd v)) fun g ↦ LinearMap.ext fun v ↦ ?_⟩
  have hv := he g (0, v)
  simp only [prod_apply_apply, trivial_apply] at hv
  simp only [LinearEquiv.toLinearMap_ofLinearMap, LinearMap.coe_comp, Function.comp_apply,
    cornerMap_apply, hv, map_sub, map_smul, hw]

end Representation
