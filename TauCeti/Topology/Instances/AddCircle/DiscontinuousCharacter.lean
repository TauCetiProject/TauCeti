/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Discontinuous characters of the circle group

As an abstract group the circle `AddCircle T = ℝ / Tℤ`, `T > 0`, has characters that are not
continuous. This file constructs one: since `ℝ` is uncountable, some real `a` lies outside the
countable `ℚ`-line `ℚ T`, and a `ℚ`-linear form `f : ℝ → ℚ` vanishes on `ℚ T` but not at `a`.
The character `x ↦ exp (π i f x / f a)` of `ℝ` is trivial on `ℤ T`, so it descends to
`AddCircle T`. It equals `1` on the dense subgroup `ℚ T` but `-1` at `a`, so it is not
continuous.

## Main results

* `AddCircle.exists_monoidHom_circle_not_continuous`: the circle group has a character with values
  in `Circle` that is not continuous.
-/

public section

namespace AddCircle

variable (T : ℝ) [hT : Fact (0 < T)]

/-- **The circle group has discontinuous characters.** There is a group homomorphism from the
circle group `AddCircle T` to the unit circle `Circle` of `ℂ` that is not continuous. -/
theorem exists_monoidHom_circle_not_continuous :
    ∃ χ : Multiplicative (AddCircle T) →* Circle, ¬Continuous χ := by
  -- A real number `a` outside the countable line `ℚ T`.
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ∉ Submodule.span ℚ {T} := by
    by_contra! h
    refine Cardinal.not_countable_real ((Set.countable_range fun q : ℚ ↦ q • T).mono ?_)
    exact fun x _ ↦ Submodule.mem_span_singleton.1 (h x)
  -- A `ℚ`-linear form vanishing on `ℚ T` but not at `a`.
  obtain ⟨f, hfa, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
  have hf0 (q : ℚ) : f ((q : ℝ) * T) = 0 := by
    rw [← Submodule.mem_bot ℚ, ← hf, ← Rat.smul_def]
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ q (Submodule.mem_span_singleton_self T))
  -- The character `x ↦ exp (π i f x / f a)` of `ℝ`, trivial on `ℤ T`.
  let g : ℝ →+ ℝ :=
    { toFun x := Real.pi * ((f x / f a : ℚ) : ℝ)
      map_zero' := by simp
      map_add' x y := by simp [add_div, mul_add] }
  have hg : AddSubgroup.zmultiples T ≤ (Real.probChar.toAddMonoidHom.comp g).ker := by
    rintro _ ⟨n, rfl⟩
    have : f ((n : ℝ) * T) = 0 := by simpa using hf0 n
    simp [g, this]
  let χ : Multiplicative (AddCircle T) →* Circle :=
    AddMonoidHom.toMultiplicativeLeft
      (QuotientAddGroup.lift _ (Real.probChar.toAddMonoidHom.comp g) hg)
  have hχ (x : ℝ) : χ (Multiplicative.ofAdd (x : AddCircle T)) = Circle.exp (g x) := by
    simp [χ, Real.probChar_apply']
  refine ⟨χ, fun hc ↦ Circle.exp_pi_ne_one ?_⟩
  -- The continuous function `x ↦ χ x` on `ℝ` is `1` on the dense set `ℚ T`, so it is `1` at `a`.
  have hd : DenseRange fun q : ℚ ↦ (q : ℝ) * T :=
    (Function.Surjective.denseRange (f := (· * T)) fun y ↦
      ⟨y / T, div_mul_cancel₀ y hT.out.ne'⟩).comp Rat.denseRange_cast
      (continuous_id.mul continuous_const)
  have hcont : Continuous fun x : ℝ ↦ χ (Multiplicative.ofAdd (x : AddCircle T)) :=
    hc.comp (continuous_ofAdd.comp continuous_quotient_mk')
  have h1 := congrFun (hd.equalizer hcont (continuous_const (y := (1 : Circle))) (funext fun q ↦ by
    simp [hχ, g, hf0 q])) a
  simpa [hχ, g, hfa] using h1

end AddCircle
