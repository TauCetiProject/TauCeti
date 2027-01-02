/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic

/-!
# Representations irreducible together with a commuting family

Let `V` be a representation of a monoid `G`, and let `f i` be operators on `V` commuting with `G`,
such that no proper nonzero submodule of `V` is stable under `G` and under all the `f i`. This is
the situation of one of several groups or algebras which act on an irreducible module by commuting
operators. The restriction of `V` to `G` need not be irreducible, but the translates of every
nonzero submodule stable under the `f i` still span `V`.

For the empty family over a field this is `Representation.IsIrreducible.iSup_map_eq_top` in
`TauCeti.RepresentationTheory.Irreducible`.

## Main results

* `Representation.iSup_map_eq_top_of_commute`: the translates of a nonzero submodule stable under
  the family span the representation.
-/

public section

namespace Representation

/-- **Translates of a stable subspace span a representation irreducible with a commuting family.**
If `V` has no proper nonzero submodule stable under `G` and under operators `f i` commuting with
`G`, then the translates of a nonzero submodule stable under the `f i` span `V`. For the empty
family over a field this is `Representation.IsIrreducible.iSup_map_eq_top`. -/
theorem iSup_map_eq_top_of_commute {k G V ι : Type*} [Semiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] {ρ : Representation k G V} {f : ι → Module.End k V}
    (hf : ∀ i g, Commute (f i) (ρ g))
    (hV : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → (∀ i, ∀ v ∈ W, f i v ∈ W) →
      W ≠ ⊥ → W = ⊤)
    {N : Submodule k V} (hN : ∀ i, ∀ v ∈ N, f i v ∈ N) (hN0 : N ≠ ⊥) :
    ⨆ g, N.map (ρ g) = ⊤ := by
  refine hV _ (fun g ↦ ?_) (fun i ↦ ?_) fun h ↦ hN0 (eq_bot_iff.2 fun v hv ↦ ?_)
  · refine (iSup_le fun h ↦ ?_ : _ ≤ (⨆ g, N.map (ρ g)).comap (ρ g))
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.mem_iSup_of_mem (g * h) ⟨y, hy, by rw [map_mul, mul_apply_eq_comp]⟩
  · refine (iSup_le fun h ↦ ?_ : _ ≤ (⨆ g, N.map (ρ g)).comap (f i))
    rintro _ ⟨y, hy, rfl⟩
    exact Submodule.mem_iSup_of_mem h ⟨f i y, hN i y hy, LinearMap.congr_fun (hf i h).eq.symm y⟩
  · exact h ▸ Submodule.mem_iSup_of_mem 1 ⟨v, hv, by simp⟩

end Representation
