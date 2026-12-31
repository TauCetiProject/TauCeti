/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# An irreducibility criterion through a semisimple restriction

Let `π` be a nonzero representation of `G` whose restriction along `φ : H →* G` is semisimple, and
`σ` an irreducible representation of `H`, with `H`-maps `u : σ → π` and `e : π → σ`. Suppose that
the image of `u` generates `π`, that `e` vanishes on no nonzero subrepresentation, and that every
`H`-map `F : σ → π` satisfies `F = u ∘ e ∘ F`. Then `π` is irreducible: for a subrepresentation
`Y ≠ 0`, the map `e` is onto `σ` on `Y`, so it has a section `F : σ → Y`, and `e ∘ F = id` gives
`F = u`.

The example is `π = c-Ind_H^G σ`, with `u` the functions supported on `H` and `e` evaluation at `1`.

## Main results

* `Representation.IsIrreducible.of_isSemisimpleRepresentation_comp`: the criterion.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §11.4, proof of the Theorem.
-/

public section

namespace Representation

variable {k G H V W : Type*} [Field k] [Monoid G] [Monoid H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {φ : H →* G} {σ : Representation k H V} {π : Representation k G W}

/-- **An irreducibility criterion through a semisimple restriction.** Let `π` be a nonzero
representation of `G` whose restriction along `φ : H →* G` is semisimple, and `σ` an irreducible
representation of `H`. Let `u : σ → π` and `e : π → σ` be `H`-maps such that the image of `u`
generates `π`, no nonzero subrepresentation of `π` lies in the kernel of `e`, and every `H`-map
`F : σ → π` is `u` up to an endomorphism of `σ`, namely `e ∘ F`. Then `π` is irreducible. -/
theorem IsIrreducible.of_isSemisimpleRepresentation_comp [σ.IsIrreducible] [Nontrivial W]
    [IsSemisimpleRepresentation (π.comp φ)] (e : IntertwiningMap (π.comp φ) σ)
    (u : IntertwiningMap σ (π.comp φ))
    (he : ∀ Y : Subrepresentation π, (∀ y ∈ Y, e y = 0) → Y = ⊥)
    (hu : ∀ Y : Subrepresentation π, (∀ v, u v ∈ Y) → Y = ⊤)
    (h : ∀ (F : IntertwiningMap σ (π.comp φ)) (v : V), F v = u (e (F v))) :
    π.IsIrreducible := by
  refine ⟨fun Y ↦ or_iff_not_imp_left.2 fun hY ↦ hu Y fun v ↦ ?_⟩
  -- The restriction of `e` to `Y` is onto `σ`, and splits over `H`.
  let i : IntertwiningMap (Y.toRepresentation.comp φ) (π.comp φ) := Y.subtype.res φ
  have hi (y : Y.toSubmodule) : i y = y := by
    rw [IntertwiningMap.coe_res, Subrepresentation.coe_subtype]
  have h0 : e.comp i ≠ 0 := fun h0 ↦ hY <| he Y fun y hy ↦ by
    simpa [hi] using DFunLike.congr_fun h0 ⟨y, hy⟩
  have hsurj := (surjective_or_eq_zero (e.comp i)).resolve_right h0
  have : IsSemisimpleRepresentation (Y.toRepresentation.comp φ) :=
    i.isSemisimpleRepresentation_of_injective fun y y' hy ↦ Subtype.ext (by rwa [hi, hi] at hy)
  obtain ⟨s, hs⟩ := (e.comp i).exists_comp_eq_id_of_surjective hsurj
  -- The section is `u`, so the image of `u` lies in `Y`.
  have h1 := h (i.comp s) v
  have h2 : e (i (s v)) = v := by simpa using DFunLike.congr_fun hs v
  rw [IntertwiningMap.comp_apply, h2, hi] at h1
  exact h1 ▸ (s v).property

end Representation
