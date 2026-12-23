/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
public import TauCeti.LinearAlgebra.Dual.RelationLength

/-!
# The cocycle rule and the coboundaries against relations

A *relation* on maps `c : G → V` is a finitely supported `R : G →₀ A`, for an `O`-algebra `A`
acting on `V`, and `c` *obeys* `R` when `∑_g R(g) • c(g) = 0`, that is when
`Finsupp.linearCombination A c R = 0`; a relation *holds on* a set of maps when each of them obeys
it. This file records three facts about relations and the Selmer modules of cocycles
`TauCeti.cocycleSelmerModule O V ρ X L`.

* The instances `δ_{gh} - δ_g - ρ(g) δ_h` of the cocycle rule hold on every Selmer module of
  `ρ`-cocycles.
* A relation `f` that holds on a module of maps containing the coboundaries `g ↦ ρ(g) • v - v`
  satisfies the operator identity `∑_g f(g) (ρ(g) - 1) = 0` on `V`. For multiplicative `ρ`, the
  coboundaries lie in the Selmer module without conditions
  (`TauCeti.smul_sub_mem_cocycleSelmerModule`).
* Over a principal ideal domain `O`, a Selmer module of cocycles `G → Bⁿ` whose relations contain
  those of a finitely generated module `Z` of maps `G → Oⁿ` (`TauCeti.relationsOn`) has length at
  most `rk Z · ℓ(B)`. This bounds a local Selmer condition, given by a module `Z` of local cocycles
  with values in `Oⁿ`, by the rank of `Z`.

With `Submodule.mem_sup_smul_top_iff_forall_linearCombination_mem`, which cuts out a finitely
generated saturated module of maps `Γ → X` modulo `a` by the relations that hold on it, the first
fact says that the cocycle rule is among those relations when the module consists of cocycles.

## Main results

* `TauCeti.linearCombination_single_mul_sub_eq_zero_of_apply_mul`: a map `c` with
  `c (g * h) = c g + ρ g • c h` obeys `δ_{gh} - δ_g - ρ(g) δ_h`.
* `TauCeti.linearCombination_single_mul_sub_eq_zero_of_mem_cocycleSelmerModule`: every member of
  `cocycleSelmerModule O V ρ X L` obeys `δ_{gh} - δ_g - ρ(g) δ_h`.
* `TauCeti.sum_mul_sub_one_smul_eq_zero_iff`: the coboundary `g ↦ ρ(g) • v - v` obeys a relation
  `f` if and only if `(∑_g f(g) (ρ(g) - 1)) • v = 0`.
* `Submodule.length_cocycleSelmerModule_le_finrank_mul_length`: the length bound `rk Z · ℓ(B)`.

## Provenance

`Submodule.length_cocycleSelmerModule_le_finrank_mul_length` is adapted from
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC), `New.length_obeying_relationsOn_le` in
`src/Lib/General/Algebra/FittingIdealsAndLengths.lean`, through
`Submodule.length_le_finrank_mul_length_of_forall_mem_relationsOn`.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, The Grothendieck
  Festschrift, Vol. I, Progress in Mathematics 86, Birkhäuser, 1990: the source of the finite
  local condition `H¹_f`.
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: the formal proof whose route these results follow.
-/

public section

namespace TauCeti

variable {G O A V : Type*} [Ring A] [AddCommGroup V] [Module A V]

/-- **The cocycle rule is a relation.** If `c (g * h) = c g + ρ g • c h` for all `g` and `h`,
then `c` obeys the relation `δ_{gh} - δ_g - ρ(g) δ_h`. -/
theorem linearCombination_single_mul_sub_eq_zero_of_apply_mul [Mul G] {ρ : G → A} {c : G → V}
    (hstep : ∀ g h, c (g * h) = c g + ρ g • c h) (g h : G) :
    Finsupp.linearCombination A c
      (Finsupp.single (g * h) 1 - Finsupp.single g 1 - Finsupp.single h (ρ g)) = 0 := by
  simp [Finsupp.linearCombination_single, hstep]

/-- **The cocycle rule is a relation that holds on the Selmer module.** Every member `c` of
`cocycleSelmerModule O V ρ X L` obeys the relation `δ_{gh} - δ_g - ρ(g) δ_h`, that is
`c (g * h) - c g - ρ g • c h = 0`. -/
theorem linearCombination_single_mul_sub_eq_zero_of_mem_cocycleSelmerModule [Mul G]
    [TopologicalSpace G] [CommSemiring O] [Algebra O A] [Module O V] [IsScalarTower O A V]
    {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {c : G → V}
    (hc : c ∈ cocycleSelmerModule O V ρ X L) (g h : G) :
    Finsupp.linearCombination A c
      (Finsupp.single (g * h) 1 - Finsupp.single g 1 - Finsupp.single h (ρ g)) = 0 :=
  linearCombination_single_mul_sub_eq_zero_of_apply_mul (apply_mul_of_mem_cocycleSelmerModule hc)
    g h

/-- **Relations obeyed by a coboundary.** For `ρ : G → A`, a relation `f : G →₀ A` and `v : V`,
the coboundary `g ↦ ρ g • v - v` obeys `f` if and only if the operator `∑_g f(g) (ρ(g) - 1)` kills
`v`. So a relation that holds on a module of maps containing the coboundaries satisfies
`∑_g f(g) (ρ(g) - 1) = 0` on `V`. -/
theorem sum_mul_sub_one_smul_eq_zero_iff (ρ : G → A) (f : G →₀ A) (v : V) :
    (f.sum fun g e ↦ e * (ρ g - 1)) • v = 0 ↔
      Finsupp.linearCombination A (fun g ↦ ρ g • v - v) f = 0 := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, mul_smul, sub_smul,
    smul_sub]

section Length

open Module
open scoped Matrix.Module

variable {n B : Type*} [CommRing O] [Fintype n] [DecidableEq n] [AddCommGroup B] [Module O B]

/-- **The length bound for Selmer modules.** Over a principal ideal domain `O`, a Selmer module
of cocycles `G → Bⁿ` whose relations contain those of a finitely generated `O`-module `Z` of maps
`G → Oⁿ` has length at most `rk Z · ℓ(B)`. -/
theorem _root_.Submodule.length_cocycleSelmerModule_le_finrank_mul_length [IsDomain O]
    [IsPrincipalIdealRing O] [Mul G] [TopologicalSpace G] (Z : Submodule O (G → n → O))
    [Module.Finite O Z]
    (ρ : G → Matrix n n O) (X : Set G) {L : Set (G →₀ Matrix n n O)}
    (hL : (relationsOn (Matrix n n O) (Z : Set (G → n → O)) : Set (G →₀ Matrix n n O)) ⊆ L) :
    length O (cocycleSelmerModule O (n → B) ρ X L) ≤ finrank O Z * length O B :=
  Z.length_le_finrank_mul_length_of_forall_mem_relationsOn fun _ hc R hR ↦
    (mem_cocycleSelmerModule_iff.mp hc).2.2.2 R (hL hR)

end Length

end TauCeti
