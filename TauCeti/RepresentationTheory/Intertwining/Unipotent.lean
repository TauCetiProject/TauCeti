/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Unipotent elements along injective intertwining maps

If an element `g` acts by a unipotent operator on a representation `ρ`, it acts by a unipotent
operator on every representation `σ` with an injective intertwining map `σ → ρ`, in particular on
every subrepresentation of `ρ`: the map intertwines the powers of `σ g - 1` and `ρ g - 1`.

## Main results

* `Representation.IntertwiningMap.isNilpotent_sub_one_of_injective`
-/

public section

namespace Representation.IntertwiningMap

variable {k G V W : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- If an element acts by a unipotent operator on `ρ`, then it does so on every representation with
an injective intertwining map to `ρ`, in particular on every subrepresentation. -/
theorem isNilpotent_sub_one_of_injective (f : σ.IntertwiningMap ρ) (hf : Function.Injective f)
    {g : G} (hg : IsNilpotent (ρ g - 1)) : IsNilpotent (σ g - 1) := by
  obtain ⟨n, hn⟩ := hg
  refine ⟨n, LinearMap.ext fun w ↦ hf ?_⟩
  have hcomm : (ρ g - 1 : V →ₗ[k] V) ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ (σ g - 1) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, ← f.isIntertwining' g, Module.End.one_eq_id,
      Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]
  have h := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm n) w
  rw [hn] at h
  exact h.symm.trans (map_zero f).symm

end Representation.IntertwiningMap
