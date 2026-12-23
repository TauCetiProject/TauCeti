/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Module
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic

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

* Over a principal ideal domain `O`, let `Z ⊆ (G → Oⁿ)` be finitely generated and
  `TauCeti.cocycleRelationsOn A Z` the relations that hold on `Z`. The maps `G → Bⁿ` obeying them,
  for an `O`-module `B` with `Mₙ(O)` acting through `Matrix.Module.matrixModule`, form a module of
  length at most `rk Z · ℓ(B)`. Fix a coordinate `i`. The relations modulo those whose `i`-th row
  holds on `Z` form a free module of rank at most `rk Z`, since `f ↦ (z ↦ (∑_g f(g) z(g))_i)`
  embeds it into the dual of `Z`; and a map `c` obeying the relations is determined by the linear
  form `f ↦ (∑_g f(g) • c(g))_i` on it. This bounds a local Selmer condition, given by a module
  `Z` of local cocycles with values in `Oⁿ`, by the rank of `Z`.

With `Submodule.mem_sup_smul_top_iff_forall_linearCombination_mem`, which cuts out a finitely
generated saturated module of maps `Γ → X` modulo `a` by the relations that hold on it, the first
fact says that the cocycle rule is among those relations when the module consists of cocycles.

## Main definitions

* `TauCeti.cocycleRelationsOn A Z`: the relations `G →₀ A` that hold on a module `Z` of maps.

## Main results

* `TauCeti.linearCombination_single_mul_sub_eq_zero_of_apply_mul`: a map `c` with
  `c (g * h) = c g + ρ g • c h` obeys `δ_{gh} - δ_g - ρ(g) δ_h`.
* `TauCeti.linearCombination_single_mul_sub_eq_zero_of_mem_cocycleSelmerModule`: every member of
  `cocycleSelmerModule O V ρ X L` obeys `δ_{gh} - δ_g - ρ(g) δ_h`.
* `TauCeti.sum_mul_sub_one_smul_eq_zero_iff`: the coboundary `g ↦ ρ(g) • v - v` obeys a relation
  `f` if and only if `(∑_g f(g) (ρ(g) - 1)) • v = 0`.
* `TauCeti.linearCombination_comp_eq_zero_of_mem_cocycleRelationsOn`: composing the members of
  `Z` with an `A`-linear map of coefficients, such as reduction modulo an ideal, preserves the
  relations that hold on `Z`.
* `TauCeti.length_le_finrank_mul_length_of_forall_mem_cocycleRelationsOn`: the length bound
  `rk Z · ℓ(B)`.
* `TauCeti.length_cocycleSelmerModule_le_finrank_mul_length`: the same bound for a Selmer module
  whose relations contain those that hold on `Z`.

## Provenance

The length bound is adapted from leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(Apache 2.0; descends from lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/General/Algebra/FittingIdealsAndLengths.lean`: `New.relationsOn`,
`New.mkQ_mem_obeying_relationsOn` and `New.length_obeying_relationsOn_le`. There the module of maps
obeying the relations is a separate definition and `O` is a discrete valuation ring; here the bound
is stated for any submodule all of whose members obey them, and `O` is a principal ideal domain.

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

section Relations

variable {W : Type*} [Semiring O] [Module O V] [AddCommGroup W] [Module A W]

variable (A) in
/-- **The relations of a module of maps** `Z ⊆ (G → V)`: the relations `R : G →₀ A` obeyed by
every member of `Z`, that is `∑_g R(g) • z(g) = 0` for all `z ∈ Z`. -/
def cocycleRelationsOn (Z : Submodule O (G → V)) : Set (G →₀ A) :=
  {R | ∀ z ∈ Z, Finsupp.linearCombination A z R = 0}

/-- Membership in the relations of `Z`. -/
theorem mem_cocycleRelationsOn_iff {Z : Submodule O (G → V)} {R : G →₀ A} :
    R ∈ cocycleRelationsOn A Z ↔ ∀ z ∈ Z, Finsupp.linearCombination A z R = 0 :=
  Iff.rfl

/-- A larger module of maps obeys fewer relations. -/
theorem cocycleRelationsOn_anti {Z Z' : Submodule O (G → V)} (h : Z ≤ Z') :
    cocycleRelationsOn A Z' ⊆ cocycleRelationsOn A Z :=
  fun _ hR z hz ↦ hR z (h hz)

/-- Composing a member of `Z` with an `A`-linear map `f` of coefficients gives a map obeying the
relations of `Z`; for instance the reduction modulo an ideal of a member of `Z`. -/
theorem linearCombination_comp_eq_zero_of_mem_cocycleRelationsOn {Z : Submodule O (G → V)}
    {R : G →₀ A} (hR : R ∈ cocycleRelationsOn A Z) (f : V →ₗ[A] W) {z : G → V} (hz : z ∈ Z) :
    Finsupp.linearCombination A (f ∘ z) R = 0 := by
  rw [← Finsupp.apply_linearCombination, hR z hz, map_zero]

end Relations

section Length

open Module
open scoped Matrix.Module

variable {n B : Type*} [CommRing O] [Fintype n] [DecidableEq n] [AddCommGroup B] [Module O B]

/-- `R ↦ (∑_g R(g) • c(g))_i`, the `i`-th coordinate of the value of a relation at `c : G → Vⁿ`,
as a bilinear map of `c` and `R`. -/
private noncomputable def relationCoord (i : n) (V : Type*) [AddCommGroup V] [Module O V] :
    (G → n → V) →ₗ[O] (G →₀ Matrix n n O) →ₗ[O] V :=
  LinearMap.mk₂ O (fun c R ↦ Finsupp.linearCombination (Matrix n n O) c R i)
    (fun c c' R ↦ by simp [Finsupp.linearCombination_apply, smul_add, Finsupp.sum_add])
    (fun r c R ↦ by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r])
    (fun c R R' ↦ by simp)
    (fun r c R ↦ by simp)

private theorem relationCoord_apply (i : n) (V : Type*) [AddCommGroup V] [Module O V]
    (c : G → n → V) (R : G →₀ Matrix n n O) :
    relationCoord i V c R = Finsupp.linearCombination (Matrix n n O) c R i :=
  rfl

/-- **The length bound for maps obeying the relations of a module of cocycles.** Let `O` be a
principal ideal domain and `Z` a finitely generated `O`-module of maps `G → Oⁿ`. A submodule `M`
of maps `G → Bⁿ` all of whose members obey the relations of `Z` has length at most
`rk Z · ℓ(B)`. -/
theorem length_le_finrank_mul_length_of_forall_mem_cocycleRelationsOn [IsDomain O]
    [IsPrincipalIdealRing O] (Z : Submodule O (G → n → O)) [Module.Finite O Z]
    {M : Submodule O (G → n → B)}
    (hM : ∀ c ∈ M, ∀ R ∈ cocycleRelationsOn (Matrix n n O) Z,
      Finsupp.linearCombination (Matrix n n O) c R = 0) :
    length O M ≤ finrank O Z * length O B := by
  cases isEmpty_or_nonempty n with
  | inl _ => simp [Module.length_eq_zero]
  | inr h =>
  obtain ⟨i⟩ := h
  -- `φ R` is the linear form `z ↦ (∑_g R(g) z(g))_i` on `Z`; the quotient by its kernel is free of
  -- rank at most that of `Z`, and `c ∈ M` gives a linear form on it.
  let φ : (G →₀ Matrix n n O) →ₗ[O] Z →ₗ[O] O :=
    (relationCoord (G := G) (O := O) i O).flip.compl₂ Z.subtype
  have hker (c : G → n → B) (hc : c ∈ M) :
      LinearMap.ker φ ≤ LinearMap.ker (relationCoord (O := O) i B c) :=
    fun R hR ↦ by
      -- Row `i` of `R`, with the other rows set to zero, is a relation of `Z`.
      have hrel : Matrix.single i i (1 : O) • R ∈ cocycleRelationsOn (Matrix n n O) Z :=
        fun z hz ↦ by
          have h0 : Finsupp.linearCombination (Matrix n n O) z R i = 0 := by
            simpa [φ, relationCoord_apply] using
              LinearMap.congr_fun (LinearMap.mem_ker.mp hR) ⟨z, hz⟩
          rw [map_smul, Matrix.Module.single_smul, one_smul, h0, Pi.single_zero]
      have h := hM c hc _ hrel
      rw [map_smul, Matrix.Module.single_smul, one_smul] at h
      exact LinearMap.mem_ker.mpr (by simpa [relationCoord_apply] using congrFun h i)
  -- `c` is recovered from its linear form: `c g j` is its value at `single g (single i j 1)`.
  let ev : ((G →₀ Matrix n n O) ⧸ LinearMap.ker φ →ₗ[O] B) →ₗ[O] G → n → B :=
    LinearMap.pi fun g ↦ LinearMap.pi fun j ↦
      LinearMap.applyₗ ((LinearMap.ker φ).mkQ (Finsupp.single g (Matrix.single i j 1)))
  have hM_le : M ≤ LinearMap.range ev := fun c hc ↦
    ⟨(LinearMap.ker φ).liftQ (relationCoord (O := O) i B c) (hker c hc), by
      ext g j
      simp [ev, relationCoord_apply, Finsupp.linearCombination_single, Matrix.single_apply]⟩
  have : Module.Free O Z := Module.free_of_finite_type_torsion_free'
  have : Module.Free O (LinearMap.range φ) :=
    Module.free_of_finite_type_torsion_free' (R := O) (M := LinearMap.range φ)
  let b := (Module.finBasis O (LinearMap.range φ)).map φ.quotKerEquivRange.symm
  calc length O M
    _ ≤ length O (LinearMap.range ev) := length_le_of_injective (Submodule.inclusion hM_le)
        (Submodule.inclusion_injective hM_le)
    _ ≤ length O ((G →₀ Matrix n n O) ⧸ LinearMap.ker φ →ₗ[O] B) :=
        length_le_of_surjective ev.rangeRestrict ev.surjective_rangeRestrict
    _ = length O (Fin (finrank O (LinearMap.range φ)) → B) := (b.constr O).length_eq.symm
    _ = finrank O (LinearMap.range φ) * length O B := by simp
    _ ≤ finrank O Z * length O B := by
        grw [(LinearMap.range φ).finrank_le, Module.finrank_linearMap_self O O Z]

/-- **The length bound for Selmer modules.** Over a principal ideal domain `O`, a Selmer module
of cocycles `G → Bⁿ` whose relations contain those of a finitely generated `O`-module `Z` of maps
`G → Oⁿ` has length at most `rk Z · ℓ(B)`. -/
theorem length_cocycleSelmerModule_le_finrank_mul_length [IsDomain O] [IsPrincipalIdealRing O]
    [Mul G] [TopologicalSpace G] (Z : Submodule O (G → n → O)) [Module.Finite O Z]
    (ρ : G → Matrix n n O) (X : Set G)
    {L : Set (G →₀ Matrix n n O)} (hL : cocycleRelationsOn (Matrix n n O) Z ⊆ L) :
    length O (cocycleSelmerModule O (n → B) ρ X L) ≤ finrank O Z * length O B :=
  length_le_finrank_mul_length_of_forall_mem_cocycleRelationsOn Z fun _ hc R hR ↦
    (mem_cocycleSelmerModule_iff.mp hc).2.2.2 R (hL hR)

end Length

end TauCeti
