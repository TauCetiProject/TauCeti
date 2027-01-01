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
* `Representation.doubleCosetOperator_coind_trivial_apply_one`: on the functions invariant under `K`
  on both sides, the value at `1` of the operator of `K g K` is `[K : K ∩ g K g⁻¹]` times the value
  of the function at `g`.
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

open scoped Pointwise in
/-- Let `ψ` be a function on `G` which is invariant under `K` on both sides, as a `K`-fixed vector
of the coinduction of the trivial representation of `K`. The value at `1` of the double coset
operator of `K g K` on `ψ` is `[K : K ∩ g K g⁻¹] • ψ g`. -/
theorem doubleCosetOperator_coind_trivial_apply_one {K : Subgroup G}
    {ψ : coindV K.subtype (trivial A K W)}
    (hψ : ψ ∈ weightSpace ((coind K.subtype (trivial A K W)).comp K.subtype) 1) (g : G) :
    ((coind K.subtype (trivial A K W)).doubleCosetOperator K g ψ).val 1 =
      (ConjAct.toConjAct g • K).relIndex K • ψ.val g := by
  simpa using (coind K.subtype (trivial A K W)).map_doubleCosetOperator_apply (g := g)
    (coindEvalOne K.subtype (trivial A K W)).toAddMonoidHom
    (fun k hk ↦ by simpa using ψ.property ⟨k, hk⟩ g) hψ

end Representation
