/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.RepresentationTheory.Langlands.EvalIsobaricTwists

/-!
# Recovering local blocks from one isobaric spectrum

For unitary local eigenvalues the norm determines the doubled twist exponent.
At a single place distinct global constituents can coincide. We recover their
local values together with block lengths and total multiplicities, as in
the string decomposition of Mok, §2.3, (2.3.6).
-/

public section

namespace TauCeti.Langlands

open Multiset

variable {r : ℂ}

/-- Distinct powers of the scale separate the circles of unitary twists. -/
theorem injective_mul_zpow_of_circle (hr : r ≠ 0) (hu : ‖r‖ ≠ 1) :
    Function.Injective (fun p : Circle × ℤ => (p.1 : ℂ) * r ^ p.2) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have hij := congrArg norm h
  simp only [norm_mul, Circle.norm_coe, one_mul, norm_zpow,
    (zpow_right_injective₀ (norm_pos_iff.mpr hr) hu).eq_iff] at hij
  subst j
  exact Prod.ext (Circle.coe_injective (mul_right_cancel₀ (zpow_ne_zero i hr) h)) rfl

/-- A unitary spectrum at one nondegenerate scale determines its local blocks. -/
theorem injective_evalIsobaricTwists_circle (hr : r ≠ 0) (hu : ‖r‖ ≠ 1) :
    Function.Injective (evalIsobaricTwists (fun z : Circle => (z : ℂ)) r) := by
  intro s t h
  rw [evalIsobaricTwists_def, evalIsobaricTwists_def] at h
  exact isobaricTwists_injective (Multiset.map_injective (injective_mul_zpow_of_circle hr hu) h)

/-- Two spectra agree exactly when the local values and lengths agree with
multiplicity, even when several labels give the same local value. -/
theorem evalIsobaricTwists_eq_iff {α β : Type*} (hr : r ≠ 0) (hu : ‖r‖ ≠ 1)
    (e : α → Circle) (f : β → Circle) (s : Multiset (α × ℕ)) (t : Multiset (β × ℕ)) :
    evalIsobaricTwists (fun a => (e a : ℂ)) r s =
      evalIsobaricTwists (fun b => (f b : ℂ)) r t ↔
    s.map (Prod.map e id) = t.map (Prod.map f id) := by
  rw [← (injective_evalIsobaricTwists_circle hr hu).eq_iff,
    evalIsobaricTwists_map, evalIsobaricTwists_map]
  simp only [Function.comp_def]

end TauCeti.Langlands
