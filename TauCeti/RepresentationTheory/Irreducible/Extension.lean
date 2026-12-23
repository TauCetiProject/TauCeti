/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible

/-!
# Irreducible quotients of an extension of irreducible representations

A representation `I` which is an extension of an irreducible representation `C` by an irreducible
representation `A` has no irreducible quotients besides `A` and `C`. This is the instance of the
Jordan–Hölder theorem which classifies the irreducible representations receiving a nonzero map from
a representation of length two, such as a reducible principal series; it needs no finiteness of the
carriers.

## Main results

* `Representation.IsIrreducible.nonempty_equiv_or_nonempty_equiv_of_ker_le_range`: if `A → I → C`
  is exact at `I` with `A` and `C` irreducible, an irreducible representation receiving a nonzero
  intertwining map from `I` is equivalent to `A` or to `C`.
-/

public section

namespace Representation

variable {k G A I C V : Type*} [Field k] [Monoid G] [AddCommGroup A] [Module k A]
  [AddCommGroup I] [Module k I] [AddCommGroup C] [Module k C] [AddCommGroup V] [Module k V]
  {ρA : Representation k G A} {ρI : Representation k G I} {ρC : Representation k G C}
  {ρ : Representation k G V}

/-- **The irreducible quotients of an extension of irreducible representations.** Let `i : A → I`
and `q : I → C` be intertwining maps with `A` and `C` irreducible and `ker q ≤ range i`. Then an
irreducible representation receiving a nonzero intertwining map `π` from `I` is equivalent to `A`,
if `π` is nonzero on the image of `A`, or to `C`. -/
theorem IsIrreducible.nonempty_equiv_or_nonempty_equiv_of_ker_le_range [ρA.IsIrreducible]
    [ρC.IsIrreducible] [ρ.IsIrreducible] (i : ρA.IntertwiningMap ρI) (q : ρI.IntertwiningMap ρC)
    (hiq : LinearMap.ker q.toLinearMap ≤ LinearMap.range i.toLinearMap)
    (π : ρI.IntertwiningMap ρ) (hπ : π ≠ 0) :
    Nonempty (ρ.Equiv ρA) ∨ Nonempty (ρ.Equiv ρC) := by
  by_cases h : π.comp i = 0
  · right
    have hker : LinearMap.ker q.toLinearMap ≤ LinearMap.ker π.toLinearMap := fun x hx ↦ by
      obtain ⟨a, rfl⟩ := hiq hx
      exact DFunLike.congr_fun h a
    have hq : Function.Surjective q := (surjective_or_eq_zero q).resolve_right fun hq ↦ hπ <| by
      ext x
      exact hker (by simp [hq])
    -- `π` factors through the surjection `q`.
    let ψ : C →ₗ[k] V := (LinearMap.ker q.toLinearMap).liftQ π.toLinearMap hker ∘ₗ
      (q.toLinearMap.quotKerEquivOfSurjective hq).symm.toLinearMap
    have hψ (x : I) : ψ (q x) = π x := by
      have : (q.toLinearMap.quotKerEquivOfSurjective hq).symm (q x) =
          (LinearMap.ker q.toLinearMap).mkQ x := by
        rw [LinearEquiv.symm_apply_eq, Submodule.mkQ_apply,
          LinearMap.quotKerEquivOfSurjective_apply_mk, IntertwiningMap.toLinearMap_apply]
      simp [ψ, this]
    let Ψ : ρC.IntertwiningMap ρ := ψ.intertwiningMap_of_isIntertwiningMap _ _ fun g c ↦ by
      obtain ⟨x, rfl⟩ := hq c
      rw [← q.isIntertwining, hψ, hψ, π.isIntertwining]
    have hΨ : Ψ ≠ 0 := fun h0 ↦ hπ <| by
      ext x
      simpa [hψ] using (hψ x).symm.trans (DFunLike.congr_fun h0 (q x))
    exact (nonempty_equiv_of_ne_zero Ψ hΨ).map (·.symm)
  · exact .inl ((nonempty_equiv_of_ne_zero _ h).map (·.symm))
end Representation
