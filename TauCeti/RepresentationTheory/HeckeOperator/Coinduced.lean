/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

/-!
# Hecke operators on coinduced representations

Let `ρ` be a representation of `Γ` on `W`, coinduced to `G` along `e : Γ →* G`: the space of the
functions `ψ : G → W` with `ψ (e γ * g) = ρ γ (ψ g)`, on which `G` acts by right translation. This
file computes the values of the functions in the image of a Hecke operator on this space.

## Main results

* `Representation.heckeOperator_coind_apply`: the value at `x` of the Hecke operator of `f` on `ψ`
  is `∑_{q ∈ G ⧸ L} f q · ψ (x q)`.
-/

public section

open Function

namespace Representation

variable {A G Γ W : Type*} [CommSemiring A] [Group G] [Group Γ] [AddCommMonoid W] [Module A W]
  {e : Γ →* G} {ρ : Representation A Γ W}

/-- The value at `x` of the Hecke operator of `f` on a coinduced function `ψ` is
`∑_{q ∈ G ⧸ L} f q · ψ (x q)`. -/
theorem heckeOperator_coind_apply {L : Subgroup G} {f : G → A}
    (hf_fin : (support fun q : G ⧸ L ↦ f q.out).Finite) (ψ : coindV e ρ) (x : G) :
    ((coind e ρ).heckeOperator L f ψ).val x = ∑ᶠ q : G ⧸ L, f q.out • ψ.val (x * q.out) := by
  rw [heckeOperator_eq_sum hf_fin, finsum_eq_sum_of_support_subset _ fun q hq ↦
    hf_fin.mem_toFinset.2 (left_ne_zero_of_smul hq)]
  simp

end Representation
