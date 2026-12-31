/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuativeRel.Trivial
import Mathlib.FieldTheory.Finite.Valuation
import TauCeti.RingTheory.Valuation.ValuativeRel.Comap

/-!
# Valuative relations on finite fields

The nonzero elements of a finite field are roots of unity, so every valuation takes the value one on
them. Hence a finite field has only one valuative relation, the trivial one, and every ring
homomorphism out of a finite field respects the valuative relations.

## Main results

* `ValuativeRel.eq_trivialRel_of_finite`, `ValuativeRel.subsingleton_of_finite` and
  `ValuativeRel.not_isNontrivial_of_finite`: the only valuative relation on a finite field is the
  trivial one.
* `RingHom.map_vle_map_iff_of_finite`: ring homomorphisms out of a finite field preserve and reflect
  the valuative relations.
-/

public section

namespace ValuativeRel

/-- Every valuative relation on a finite field is the trivial one: the nonzero elements are roots of
unity, so they all have valuation one. -/
theorem eq_trivialRel_of_finite {K : Type*} [Field K] [Finite K] [DecidableEq K]
    (v : ValuativeRel K) : v = trivialRel := by
  have h : (1 : Valuation K (ValueGroupWithZero K)).Compatible := ⟨fun x y ↦ by
    have h1 (z : K) : valuation K z = (1 : Valuation K (ValueGroupWithZero K)) z := by
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · simpa only [Algebra.algebraMap_self_apply, Valuation.one_apply_of_ne_zero hz] using
          FiniteField.valuation_algebraMap_eq_one (valuation K) z hz
    rw [(valuation K).vle_iff_le, h1, h1]⟩
  exact eq_trivialRel_of_compatible_one (Γ := ValueGroupWithZero K)

/-- A finite field carries at most one valuative relation. -/
instance subsingleton_of_finite (K : Type*) [Field K] [Finite K] : Subsingleton (ValuativeRel K) :=
  by classical exact ⟨fun v w ↦ v.eq_trivialRel_of_finite.trans w.eq_trivialRel_of_finite.symm⟩

/-- The valuative relation of a finite field is trivial. -/
theorem not_isNontrivial_of_finite (K : Type*) [Field K] [ValuativeRel K] [Finite K] :
    ¬ IsNontrivial K := fun _ ↦ by
  obtain ⟨x, hx, hx1⟩ := (inferInstance : (valuation K).IsNontrivial).exists_val_nontrivial
  exact hx1 (by simpa only [Algebra.algebraMap_self_apply] using
    FiniteField.valuation_algebraMap_eq_one (valuation K) x ((valuation K).ne_zero_iff.1 hx))

end ValuativeRel

/-- A ring homomorphism out of a finite field preserves and reflects the valuative relations,
because the finite field has only one. -/
theorem RingHom.map_vle_map_iff_of_finite {K R : Type*} [Field K] [ValuativeRel K]
    [_root_.Finite K] [Semiring R] [ValuativeRel R] (f : K →+* R) (x y : K) :
    f x ≤ᵥ f y ↔ x ≤ᵥ y := by
  rw [← ValuativeRel.comap_vle f, Subsingleton.elim (ValuativeRel.comap f _)]
