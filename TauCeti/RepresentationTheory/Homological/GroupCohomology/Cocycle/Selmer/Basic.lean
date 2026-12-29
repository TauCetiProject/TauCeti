/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Length
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination.RelationSolutions
public import TauCeti.LinearAlgebra.Matrix.Module
public import TauCeti.RingTheory.MatlisDuality.PrincipalIdealRing

/-!
# Selmer modules of cocycles

Let `G` be a topological group (a topological space with a multiplication suffices), `O` a
commutative ring, `A` an `O`-algebra and `ρ : G → A` a map, typically a matrix representation
`G → Mₙ(O)`. For an `A`-module `V`, a `ρ`-cocycle is a map
`c : G → V` with `c (g * h) = c g + ρ g • c h`. A *relation* is a finitely supported function
`R : G →₀ A`, and `c` *obeys* `R` when `∑_g R(g) • c(g) = 0`, that is when Mathlib's
`Finsupp.linearCombination A c R` vanishes; the maps obeying every relation of a set `L` form the
`O`-module `TauCeti.relationSolutions O V L`. For a set `X ⊆ G` and a set `L` of relations, the
**Selmer module** `Sel(ρ, X, L; V)` (`TauCeti.cocycleSelmerModule O V ρ X L`) is the `O`-module of
the locally constant `ρ`-cocycles `c : G → V` that vanish on `X` and obey every relation of `L`.
The cocycle identity is Mathlib's `groupCohomology.IsCocycle₁` for `G` acting on `V` through `ρ`;
that action is not an instance here, since `ρ` is an arbitrary map and the coefficients `V` vary
while `ρ` and the relations stay fixed.

In the arithmetic application `G = Gal(Ω/E)` for a number field `E` inside a field `Ω`,
`ρ : G → Mₙ(O)`, `V = Bⁿ` for an `O`-module `B`, with `Mₙ(O)` acting on `Bⁿ` by Mathlib's
`Matrix.Module.matrixModule`, and `X` is the union of the inertia groups at the places of `Ω` above
the finite places of `E` outside a set `S` (`TauCeti.GaloisRep.inertiaAbove`): the members are the
locally constant cocycles unramified outside `S`. The relations carry the remaining local
conditions, for instance `c(γ) = 0` at a single element, or linear conditions on the restriction
of `c` to a decomposition group. The ring `O` and the relations are fixed while the coefficients
`B` vary, typically between `O/a` and `K/O` for the fraction field `K` of `O`.

This is a module of cocycles, not of cohomology classes. A relation such as `c(γ) = 0` is not
invariant under adding coboundaries, so the module is not the Selmer group of a Selmer structure
on `H¹` (`TauCeti.ContCohomology.SelmerStructure`), whose local conditions are subgroups of local
cohomology groups. In the module-theoretic language of `TauCeti.SelmerData` it is the Selmer
module on the module of locally constant `ρ`-cocycles, with the evaluations at the elements of
`X` and the maps `c ↦ ∑_g R(g) • c(g)` for `R ∈ L` as localisation maps to `V`, and zero local
conditions. Classes and cocycles meet in the vanishing conditions: where `ρ` is trivial on a
subgroup `I`, a cocycle vanishing on `I` is the cocycle form of the unramified local condition at
`I` (`TauCeti/RepresentationTheory/Homological/ContCohomology/Unramified.lean`).

Conditions of parity are relations too. For a map `σ : G → G` and a scalar `a ∈ A`, the
*eigen-relations* `single (σ g) 1 - single g a` (`TauCeti.cocycleEigenRelations σ a`) are obeyed
exactly by the maps with `c (σ g) = a • c g`. If `σ` is a continuous multiplicative involution
preserving `ρ` and `X`, as conjugation by a complex conjugation is on a Galois group, then for every
member `c` of the Selmer module without relations the even part `c + c ∘ σ` obeys the
eigen-relations for `1` and the odd part `c - c ∘ σ` obeys those for `-1`. The two parts add up to
`2 • c`, not to `c`: only when `2` is invertible on `V` do their halves split `c` into an even and
an odd member.

Every defining condition is a condition on the values of `c`, so an injective `A`-linear map
`f : V → W` of coefficients preserves and reflects membership
(`TauCeti.comp_mem_cocycleSelmerModule_iff`). If moreover `f` maps onto the `a`-torsion of `W`,
composition with `f` identifies `Sel(ρ, X, L; V)` with the `a`-torsion of `Sel(ρ, X, L; W)`. For a
domain `O` with fraction field `K` and `a ≠ 0`, division by `a` embeds `O/a` onto the `a`-torsion of
`K/O`, so the Selmer module with coefficients `(O/a)ⁿ` has the length of the `a`-torsion of the
one with coefficients `(K/O)ⁿ`, and at most the length of the latter, the *divisible Selmer
length*.

## Main definitions

* `TauCeti.cocycleSelmerModule O V ρ X L`: the Selmer module of cocycles.
* `TauCeti.cocycleSelmerModuleMap O ρ X L f`: composition with an `A`-linear map `f : V → W` of
  coefficients.
* `TauCeti.cocycleEigenRelations σ a`: the relations `single (σ g) 1 - single g a` expressing
  `c (σ g) = a • c g`.

## Main results

* `TauCeti.mem_cocycleSelmerModule_iff`: the defining conditions.
* `TauCeti.cocycleSelmerModule_anti`: fewer vanishing conditions and fewer relations give a larger
  module.
* `TauCeti.sub_mem_cocycleSelmerModule`: the Selmer module is closed under subtraction, also over
  a semiring `O`.
* `TauCeti.apply_inv_eq_neg_of_mem_cocycleSelmerModule`: a member takes opposite values at `g`
  and `g⁻¹` when `ρ g` fixes its values; it then vanishes at `1`
  (`TauCeti.apply_one_eq_zero_of_mem_cocycleSelmerModule`) and takes the value `ρ h • c g` at
  `h g h⁻¹` (`TauCeti.apply_conj_of_mem_cocycleSelmerModule`) and `ρ h • c g - c g` at `⁅h, g⁆`
  (`TauCeti.apply_commutatorElement_of_mem_cocycleSelmerModule`), both from the formula
  `c (h g x) = ρ h • c g + c (h x)` (`TauCeti.apply_mul_mul_of_mem_cocycleSelmerModule`).
* `TauCeti.apply_eq_zero_of_mem_cocycleSelmerModule_of_mem_closure_zpowers`: when `ρ 1` acts
  trivially, a member vanishing at `g` vanishes on the closure of the powers of `g`.
* `TauCeti.mem_cocycleSelmerModule_insert_iff`: adding a relation adds the condition that the
  cocycle obeys it.
* `TauCeti.mem_cocycleSelmerModule_union_iff`: enlarging the vanishing set `X` by `Y` adds the
  condition that the cocycle vanishes on `Y`.
* `TauCeti.smul_sub_mem_cocycleSelmerModule`: for multiplicative `ρ`, the coboundaries
  `g ↦ ρ g • v - v` are cocycles.
* `TauCeti.isTorsion_cocycleSelmerModule`: on a compact space `G`, the Selmer module with values
  in a torsion `O`-module is a torsion `O`-module.
* `TauCeti.comp_mem_cocycleSelmerModule_iff`, `TauCeti.cocycleSelmerModule_eq_comap`: an injective
  map of coefficients preserves and reflects membership.
* `TauCeti.mem_cocycleSelmerModule_cocycleEigenRelations_iff`: membership with the
  eigen-relations of `σ` for `a` means membership without relations and `c (σ g) = a • c g`.
* `TauCeti.comp_mem_cocycleSelmerModule_of_map_mul`: precomposition with a continuous
  multiplicative map preserving `ρ` and `X`.
* `TauCeti.add_comp_mem_cocycleSelmerModule_cocycleEigenRelations_one`,
  `TauCeti.sub_comp_mem_cocycleSelmerModule_cocycleEigenRelations_neg_one`: for a continuous
  multiplicative involution `σ` preserving `ρ` and `X`, the even part `c + c ∘ σ` and the odd part
  `c - c ∘ σ` of a member `c`.
* `TauCeti.range_cocycleSelmerModuleMap`: for `f` injective onto the `a`-torsion of `W`,
  composition with `f` maps `Sel(ρ, X, L; V)` onto the `a`-torsion of `Sel(ρ, X, L; W)`.
* `TauCeti.length_cocycleSelmerModule_eq_length_torsionBy` and
  `TauCeti.length_cocycleSelmerModule_le_of_injective`: the corresponding statements on lengths.
* `TauCeti.range_restrictScalars_mapMatrixModule`: if `f : M → N` has image the `a`-torsion of
  `N`, then `f` applied in each coordinate has image the `a`-torsion of `Nⁿ`.
* `TauCeti.range_cocycleSelmerModuleMap_mapMatrixModule`: for `ρ : G → Mₙ(O)` and `f : M → N`
  injective onto the `a`-torsion of `N`, such as `O/a → B`, composition with `f` in each
  coordinate maps `Sel(ρ, X, L; Mⁿ)` onto the `a`-torsion of `Sel(ρ, X, L; Nⁿ)`.
* `TauCeti.length_cocycleSelmerModule_quotient_eq_length_torsionBy` and
  `TauCeti.length_cocycleSelmerModule_quotient_le`: for `ρ : G → Mₙ(O)` over a domain `O` with
  fraction field `K` and `a ≠ 0`, the length with coefficients `(O/a)ⁿ` is that of the `a`-torsion
  with coefficients `(K/O)ⁿ`, and at most the length with coefficients `(K/O)ⁿ`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press,
  2000, Chapter 1: the comparison of `H¹` with coefficients `W[a]` and the `a`-torsion of
  `H¹` with coefficients `W`, of which the comparison here is the cocycle form.

## Provenance

The definition and the comparison of torsion and divisible coefficients follow the statements of
`New.selmerModule` (`src/Lib/GaloisRep/Main/SelmerModules.lean`) and
`New.Selmer.range_selmerModuleMapOfInjective`, `New.Selmer.length_selmerModule_le_divisibleQuot`
(`src/Lib/GaloisRep/Main/DivisibleSelmerModules.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), which concern
`Gal(Ω/E)`, matrix representations and a discrete valuation ring `O`. **Adapted, not copied**:
here `ρ` takes values in any `O`-algebra acting on the coefficients, `G` is any topological space
with a multiplication and the vanishing conditions are on an arbitrary subset of it, and the
comparison is stated for any injective map onto the `a`-torsion, and for `O/a → K/O` over any
domain `O`.
-/

public section

open Function Submodule

namespace TauCeti

section Definition

variable {G : Type*} [Mul G] [TopologicalSpace G] (O : Type*) {A : Type*} [CommSemiring O]
  [Semiring A] [Algebra O A] (V : Type*) [AddCommMonoid V] [Module A V] [Module O V]
  [IsScalarTower O A V]

/-- **The Selmer module of cocycles** `Sel(ρ, X, L; V)`: the `O`-module of locally constant maps
`c : G → V` with `c (g * h) = c g + ρ g • c h` (`ρ`-cocycles) that vanish on `X` and obey every
relation `R ∈ L`, that is `∑_g R(g) • c(g) = 0`. For `G = Gal(Ω/E)`, `V = Bⁿ` and `X` the union
of the inertia groups above the places outside a set `S` (`TauCeti.GaloisRep.inertiaAbove`), it is
the Selmer module of the cocycles unramified outside `S` obeying `L`. -/
def cocycleSelmerModule (ρ : G → A) (X : Set G) (L : Set (G →₀ A)) : Submodule O (G → V) where
  carrier := {c | IsLocallyConstant c ∧ (∀ g h, c (g * h) = c g + ρ g • c h) ∧
    (∀ g ∈ X, c g = 0) ∧ ∀ R ∈ L, Finsupp.linearCombination A c R = 0}
  add_mem' := by
    rintro c c' ⟨hc, hcoc, hX, hL⟩ ⟨hc', hcoc', hX', hL'⟩
    refine ⟨hc.add hc', fun g h ↦ ?_, fun g hg ↦ ?_, fun R hR ↦ ?_⟩
    · simp only [Pi.add_apply, hcoc, hcoc', smul_add]
      abel
    · simp [hX g hg, hX' g hg]
    · exact mem_relationSolutions_iff.1 ((relationSolutions O V L).add_mem
        (mem_relationSolutions_iff.2 hL) (mem_relationSolutions_iff.2 hL')) R hR
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp, by simp, by simp⟩
  smul_mem' := by
    rintro r c ⟨hc, hcoc, hX, hL⟩
    refine ⟨hc.comp (r • ·), fun g h ↦ ?_, fun g hg ↦ ?_, fun R hR ↦ ?_⟩
    · simp only [Pi.smul_apply, hcoc, smul_add, smul_comm r (ρ g)]
    · simp [hX g hg]
    · exact mem_relationSolutions_iff.1
        ((relationSolutions O V L).smul_mem r (mem_relationSolutions_iff.2 hL)) R hR

variable {O V} {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {c : G → V}

/-- Membership in the Selmer module: `c` is a locally constant `ρ`-cocycle vanishing on `X` and
obeying every relation of `L`. -/
@[simp]
theorem mem_cocycleSelmerModule_iff :
    c ∈ cocycleSelmerModule O V ρ X L ↔ IsLocallyConstant c ∧
      (∀ g h, c (g * h) = c g + ρ g • c h) ∧ (∀ g ∈ X, c g = 0) ∧
        ∀ R ∈ L, Finsupp.linearCombination A c R = 0 :=
  Iff.rfl

/-- A member of the Selmer module is locally constant. -/
theorem isLocallyConstant_of_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L) :
    IsLocallyConstant c :=
  hc.1

/-- A member of the Selmer module is a `ρ`-cocycle. -/
theorem apply_mul_of_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L) (g h : G) :
    c (g * h) = c g + ρ g • c h :=
  hc.2.1 g h

/-- A member of the Selmer module vanishes on `X`. -/
theorem apply_eq_zero_of_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L) {g : G}
    (hg : g ∈ X) : c g = 0 :=
  hc.2.2.1 g hg

/-- A member of the Selmer module obeys every relation of `L`. -/
theorem linearCombination_eq_zero_of_mem_cocycleSelmerModule
    (hc : c ∈ cocycleSelmerModule O V ρ X L) {R : G →₀ A} (hR : R ∈ L) :
    Finsupp.linearCombination A c R = 0 :=
  hc.2.2.2 R hR

/-- **The Selmer module is antitone in the conditions**: dropping vanishing conditions and
relations gives a larger module. -/
theorem cocycleSelmerModule_anti {X' : Set G} {L' : Set (G →₀ A)} (hX : X' ⊆ X) (hL : L' ⊆ L) :
    cocycleSelmerModule O V ρ X L ≤ cocycleSelmerModule O V ρ X' L' :=
  fun _ ⟨hc, hcoc, hX₀, hL₀⟩ ↦ ⟨hc, hcoc, fun g hg ↦ hX₀ g (hX hg), fun R hR ↦ hL₀ R (hL hR)⟩

/-- **Precomposition with a multiplicative map.** If `σ : G → G` is continuous and multiplicative,
preserves `ρ` and maps `X` into itself, then precomposition with `σ` maps the Selmer module without
relations to itself. -/
theorem comp_mem_cocycleSelmerModule_of_map_mul {σ : G → G} (hmul : ∀ g h, σ (g * h) = σ g * σ h)
    (hσ : Continuous σ) (hρ : ∀ g, ρ (σ g) = ρ g) (hX : Set.MapsTo σ X X)
    (hc : c ∈ cocycleSelmerModule O V ρ X ∅) : c ∘ σ ∈ cocycleSelmerModule O V ρ X ∅ := by
  obtain ⟨hlc, hcoc, hX₀, -⟩ := hc
  refine ⟨hlc.comp_continuous hσ, fun g h ↦ ?_, fun g hg ↦ hX₀ _ (hX hg), by simp⟩
  simp [hmul, hcoc, hρ]

/-- Adding a relation `R` to `L` adds the condition that `c` obeys `R`. -/
theorem mem_cocycleSelmerModule_insert_iff {R : G →₀ A} :
    c ∈ cocycleSelmerModule O V ρ X (insert R L) ↔
      c ∈ cocycleSelmerModule O V ρ X L ∧ Finsupp.linearCombination A c R = 0 := by
  simp only [mem_cocycleSelmerModule_iff, Set.forall_mem_insert]
  tauto

/-- Adding a set `Y` to the vanishing set `X` adds the condition that `c` vanishes on `Y`. -/
theorem mem_cocycleSelmerModule_union_iff {Y : Set G} :
    c ∈ cocycleSelmerModule O V ρ (X ∪ Y) L ↔
      c ∈ cocycleSelmerModule O V ρ X L ∧ ∀ g ∈ Y, c g = 0 := by
  simp only [mem_cocycleSelmerModule_iff, Set.mem_union, or_imp, forall_and]
  tauto

end Definition

section Coboundary

variable {G : Type*} [Mul G] [TopologicalSpace G] {O : Type*} {A : Type*} [CommSemiring O]
  [Semiring A] [Algebra O A] {V : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] {ρ : G → A}

/-- **Coboundaries are cocycles.** If `ρ` is multiplicative, then for `v : V` with
`g ↦ ρ g • v` locally constant, the coboundary `g ↦ ρ g • v - v` lies in the Selmer module with
no vanishing conditions and no relations. -/
theorem smul_sub_mem_cocycleSelmerModule (hmul : ∀ g h, ρ (g * h) = ρ g * ρ h) {v : V}
    (hv : IsLocallyConstant fun g ↦ ρ g • v) :
    (fun g ↦ ρ g • v - v) ∈ cocycleSelmerModule O V ρ ∅ ∅ := by
  refine ⟨hv.sub (IsLocallyConstant.const v), fun g h ↦ ?_, by simp, by simp⟩
  simp only [hmul, mul_smul, smul_sub]
  abel

/-- **The Selmer module is closed under subtraction**, over any commutative semiring `O`: the
difference of two members is a member. -/
theorem sub_mem_cocycleSelmerModule {X : Set G} {L : Set (G →₀ A)} {c c' : G → V}
    (hc : c ∈ cocycleSelmerModule O V ρ X L) (hc' : c' ∈ cocycleSelmerModule O V ρ X L) :
    c - c' ∈ cocycleSelmerModule O V ρ X L := by
  obtain ⟨hlc, hcoc, hX, hL⟩ := hc
  obtain ⟨hlc', hcoc', hX', hL'⟩ := hc'
  refine ⟨hlc.sub hlc', fun g h ↦ ?_, fun g hg ↦ by simp [hX g hg, hX' g hg], fun R hR ↦ ?_⟩
  · simp only [Pi.sub_apply, hcoc, hcoc', smul_sub]
    abel
  · have h₁ := hL R hR
    have h₂ := hL' R hR
    rw [Finsupp.linearCombination_apply] at h₁ h₂ ⊢
    simp only [Pi.sub_apply, smul_sub, Finsupp.sum_sub, h₁, h₂, sub_zero]

end Coboundary

section Inverse

open scoped commutatorElement

variable {G : Type*} [Group G] [TopologicalSpace G] {O : Type*} {A : Type*} [CommSemiring O]
  [Semiring A] [Algebra O A] {V : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {c : G → V}

/-- **The value at `1`.** A member `c` of the Selmer module vanishes at `1` once some `ρ g` fixes
`c 1`: `c g = c (g * 1) = c g + c 1`. -/
theorem apply_one_eq_zero_of_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L)
    {g : G} (hg : ρ g • c 1 = c 1) : c 1 = 0 := by
  have := apply_mul_of_mem_cocycleSelmerModule hc g 1
  rw [mul_one, hg] at this
  simpa using this

/-- **Values at inverses.** A member `c` of the Selmer module has `c g⁻¹ = -c g` at every `g` with
`ρ g` fixing the values of `c`. -/
theorem apply_inv_eq_neg_of_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L)
    {g : G} (hg : ∀ h : G, ρ g • c h = c h) : c g⁻¹ = -c g := by
  -- `0 = c (g * g⁻¹) = c g + c g⁻¹`
  have := apply_mul_of_mem_cocycleSelmerModule hc g g⁻¹
  rw [mul_inv_cancel, apply_one_eq_zero_of_mem_cocycleSelmerModule hc (hg 1), hg] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

/-- **Values at products `h g x`.** A member `c` of the Selmer module has
`c (h g x) = ρ h • c g + c (h x)` whenever `ρ g` fixes `c x`. -/
theorem apply_mul_mul_of_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L)
    {g x : G} (hg : ρ g • c x = c x) (h : G) : c (h * g * x) = ρ h • c g + c (h * x) := by
  rw [mul_assoc, apply_mul_of_mem_cocycleSelmerModule hc h (g * x),
    apply_mul_of_mem_cocycleSelmerModule hc g x, hg, apply_mul_of_mem_cocycleSelmerModule hc h x,
    smul_add, add_left_comm]

/-- **Values at conjugates.** A member `c` of the Selmer module has `c (h g h⁻¹) = ρ h • c g` at
every `g` with `ρ g` fixing the values of `c`. -/
theorem apply_conj_of_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L)
    {g : G} (hg : ∀ h : G, ρ g • c h = c h) (h : G) : c (h * g * h⁻¹) = ρ h • c g := by
  rw [apply_mul_mul_of_mem_cocycleSelmerModule hc (hg _), mul_inv_cancel,
    apply_one_eq_zero_of_mem_cocycleSelmerModule hc (hg 1), add_zero]

/-- **Values at commutators.** A member `c` of the Selmer module has `c ⁅h, g⁆ = ρ h • c g - c g`
at every `g` with `ρ g` fixing the values of `c`. -/
theorem apply_commutatorElement_of_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L)
    {g : G} (hg : ∀ x : G, ρ g • c x = c x) (h : G) : c ⁅h, g⁆ = ρ h • c g - c g := by
  rw [commutatorElement_def, mul_assoc (h * g),
    apply_mul_mul_of_mem_cocycleSelmerModule hc (hg _), mul_inv_cancel_left,
    apply_inv_eq_neg_of_mem_cocycleSelmerModule hc hg, sub_eq_add_neg]

/-- **Vanishing on a procyclic subgroup.** If `ρ 1` acts trivially on `V`, a member `c` of the
Selmer module that vanishes at `g` vanishes on the closure of the powers of `g`: the cocycle
identity gives `c (g ^ k) = 0` for every `k : ℤ`, and the zero set of the locally constant `c` is
closed. -/
theorem apply_eq_zero_of_mem_cocycleSelmerModule_of_mem_closure_zpowers
    (hc : c ∈ cocycleSelmerModule O V ρ X L) (h1 : ∀ x : V, ρ 1 • x = x) {g : G} (hg : c g = 0)
    {h : G} (hh : h ∈ closure (Subgroup.zpowers g : Set G)) : c h = 0 := by
  have hc1 : c 1 = 0 := apply_one_eq_zero_of_mem_cocycleSelmerModule hc (h1 _)
  have hpow (n : ℕ) : c (g ^ n) = 0 := by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih =>
      rw [pow_succ, apply_mul_of_mem_cocycleSelmerModule hc, ih, hg, smul_zero, add_zero]
  -- `0 = c ((g ^ n)⁻¹ * g ^ n) = c (g ^ n)⁻¹ + ρ (g ^ n)⁻¹ • c (g ^ n) = c (g ^ n)⁻¹`
  have hzpow : (Subgroup.zpowers g : Set G) ⊆ {x | c x = 0} := by
    rintro _ ⟨k, rfl⟩
    rcases k with n | n
    · simpa using hpow n
    · have := apply_mul_of_mem_cocycleSelmerModule hc (g ^ (n + 1))⁻¹ (g ^ (n + 1))
      rw [inv_mul_cancel, hc1, hpow, smul_zero, add_zero] at this
      simpa [zpow_negSucc] using this.symm
  exact closure_minimal hzpow
    ((isLocallyConstant_of_mem_cocycleSelmerModule hc).isClosed_fiber 0) hh

end Inverse

section Eigen

variable {G : Type*} {A : Type*} [Ring A] {V : Type*} [AddCommGroup V] [Module A V]
  {σ : G → G} {a : A} {c : G → V}

/-- **The eigen-relations of a map `σ : G → G` for a scalar `a`**: the relations
`single (σ g) 1 - single g a`, for `g ∈ G`. A map `c` obeys all of them exactly when
`c (σ g) = a • c g` for every `g`, that is when `c` is an eigenvector of precomposition with `σ`
for the eigenvalue `a` (`TauCeti.forall_linearCombination_cocycleEigenRelations_eq_zero_iff`).
For `σ` the conjugation by a complex conjugation, the eigenvalues `1` and `-1` cut out the even and
the odd cocycles. -/
noncomputable def cocycleEigenRelations (σ : G → G) (a : A) : Set (G →₀ A) :=
  Set.range fun g ↦ Finsupp.single (σ g) 1 - Finsupp.single g a

/-- A map obeys the eigen-relations of `σ` for `a` exactly when `c (σ g) = a • c g` for all `g`. -/
theorem forall_linearCombination_cocycleEigenRelations_eq_zero_iff :
    (∀ R ∈ cocycleEigenRelations σ a, Finsupp.linearCombination A c R = 0) ↔
      ∀ g, c (σ g) = a • c g := by
  simp [cocycleEigenRelations, sub_eq_zero]

variable [Mul G] [TopologicalSpace G] {O : Type*} [CommSemiring O] [Algebra O A] [Module O V]
  [IsScalarTower O A V] {ρ : G → A} {X : Set G}

/-- **Membership with eigen-relations**: `c` lies in the Selmer module with the eigen-relations of
`σ` for `a` exactly when it lies in the Selmer module without relations and
`c (σ g) = a • c g` for all `g`. -/
theorem mem_cocycleSelmerModule_cocycleEigenRelations_iff :
    c ∈ cocycleSelmerModule O V ρ X (cocycleEigenRelations σ a) ↔
      c ∈ cocycleSelmerModule O V ρ X ∅ ∧ ∀ g, c (σ g) = a • c g := by
  rw [← forall_linearCombination_cocycleEigenRelations_eq_zero_iff]
  simp only [mem_cocycleSelmerModule_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff,
    implies_true, and_true, and_assoc]

/-- **The even part of a cocycle.** If `σ : G → G` is a continuous multiplicative involution
preserving `ρ` and mapping `X` into itself, then for `c` in the Selmer module without relations,
`c + c ∘ σ` obeys the eigen-relations of `σ` for `1`: it is invariant under `σ`. -/
theorem add_comp_mem_cocycleSelmerModule_cocycleEigenRelations_one
    (hmul : ∀ g h, σ (g * h) = σ g * σ h) (hσ : Continuous σ) (hinv : ∀ g, σ (σ g) = g)
    (hρ : ∀ g, ρ (σ g) = ρ g) (hX : Set.MapsTo σ X X) (hc : c ∈ cocycleSelmerModule O V ρ X ∅) :
    c + c ∘ σ ∈ cocycleSelmerModule O V ρ X (cocycleEigenRelations σ 1) := by
  refine mem_cocycleSelmerModule_cocycleEigenRelations_iff.mpr
    ⟨add_mem hc (comp_mem_cocycleSelmerModule_of_map_mul hmul hσ hρ hX hc), fun g ↦ ?_⟩
  simp [hinv, add_comm]

/-- **The odd part of a cocycle.** If `σ : G → G` is a continuous multiplicative involution
preserving `ρ` and mapping `X` into itself, then for `c` in the Selmer module without relations,
`c - c ∘ σ` obeys the eigen-relations of `σ` for `-1`: it is negated by `σ`. -/
theorem sub_comp_mem_cocycleSelmerModule_cocycleEigenRelations_neg_one
    (hmul : ∀ g h, σ (g * h) = σ g * σ h) (hσ : Continuous σ) (hinv : ∀ g, σ (σ g) = g)
    (hρ : ∀ g, ρ (σ g) = ρ g) (hX : Set.MapsTo σ X X) (hc : c ∈ cocycleSelmerModule O V ρ X ∅) :
    c - c ∘ σ ∈ cocycleSelmerModule O V ρ X (cocycleEigenRelations σ (-1)) := by
  refine mem_cocycleSelmerModule_cocycleEigenRelations_iff.mpr
    ⟨sub_mem_cocycleSelmerModule hc (comp_mem_cocycleSelmerModule_of_map_mul hmul hσ hρ hX hc),
      fun g ↦ ?_⟩
  simp [hinv]

end Eigen

section Torsion

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [Mul G]
  {O : Type*} [CommSemiring O] {A : Type*} [Semiring A] [Algebra O A]
  {V : Type*} [AddCommMonoid V] [Module O V] [Module A V] [IsScalarTower O A V]

/-- On a compact space `G`, every cocycle in `TauCeti.cocycleSelmerModule O V ρ X L` takes finitely
many values, so the Selmer module is a torsion `O`-module whenever `V` is.

Adapted from `New.Selmer.exists_smul_eq_zero_of_mem_selmerModule` in
`src/New/Congruences/Selmer/Line.lean` of grh-lean (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`). -/
theorem isTorsion_cocycleSelmerModule (ρ : G → A) (X : Set G) (L : Set (G →₀ A))
    (hV : Module.IsTorsion O V) :
    Module.IsTorsion O (cocycleSelmerModule O V ρ X L) := by
  rintro ⟨c, hc⟩
  have := ((mem_cocycleSelmerModule_iff.1 hc).1.range_finite).to_subtype
  obtain ⟨a, ha⟩ := Module.IsTorsion.pi (fun _ : Set.range c ↦ hV) (x := Subtype.val)
  exact ⟨a, Subtype.ext <| funext fun g ↦ congr_fun ha ⟨c g, g, rfl⟩⟩

end Torsion

section Map

variable {G : Type*} [Mul G] [TopologicalSpace G] (O : Type*) {A : Type*} [CommSemiring O]
  [Semiring A] [Algebra O A] {V W U : Type*} [AddCommMonoid V] [Module A V] [Module O V]
  [IsScalarTower O A V] [AddCommMonoid W] [Module A W] [Module O W] [IsScalarTower O A W]
  [AddCommMonoid U] [Module A U] [Module O U] [IsScalarTower O A U]
  {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {c : G → V} {f : V →ₗ[A] W}

variable {O} in
/-- **Composition with an `A`-linear map of coefficients preserves the Selmer module.** -/
theorem comp_mem_cocycleSelmerModule (hc : c ∈ cocycleSelmerModule O V ρ X L) :
    f ∘ c ∈ cocycleSelmerModule O W ρ X L := by
  obtain ⟨hc, hcoc, hX, hL⟩ := hc
  refine ⟨hc.comp f, fun g h ↦ ?_, fun g hg ↦ ?_, fun R hR ↦ ?_⟩
  · simp [hcoc]
  · simp [hX g hg]
  · exact mem_relationSolutions_iff.1
      (comp_mem_relationSolutions (O := O) f (mem_relationSolutions_iff.2 hL)) R hR

variable {O} in
/-- **An injective map of coefficients preserves and reflects the Selmer module**: for `f`
injective, `f ∘ c` is a member exactly when `c` is. -/
theorem comp_mem_cocycleSelmerModule_iff (hf : Injective f) :
    f ∘ c ∈ cocycleSelmerModule O W ρ X L ↔ c ∈ cocycleSelmerModule O V ρ X L := by
  refine ⟨fun ⟨hc, hcoc, hX, hL⟩ ↦ ⟨hc.desc _ _ hf, fun g h ↦ hf ?_, fun g hg ↦ hf ?_,
    mem_relationSolutions_iff.1 ((comp_mem_relationSolutions_iff (O := O) f hf).1
      (mem_relationSolutions_iff.2 hL))⟩, comp_mem_cocycleSelmerModule⟩
  · simpa using hcoc g h
  · simpa using hX g hg

/-- For an injective map of coefficients `f : V → W`, the Selmer module with coefficients `V` is
the preimage of the one with coefficients `W` under composition with `f`. -/
theorem cocycleSelmerModule_eq_comap (hf : Injective f) :
    cocycleSelmerModule O V ρ X L =
      (cocycleSelmerModule O W ρ X L).comap ((f.restrictScalars O).compLeft G) :=
  Submodule.ext fun _ ↦ (comp_mem_cocycleSelmerModule_iff hf).symm

variable (ρ X L) in
/-- **Functoriality in the coefficients**: composition with an `A`-linear map `f : V → W`, as an
`O`-linear map `Sel(ρ, X, L; V) → Sel(ρ, X, L; W)`. -/
def cocycleSelmerModuleMap (f : V →ₗ[A] W) :
    cocycleSelmerModule O V ρ X L →ₗ[O] cocycleSelmerModule O W ρ X L :=
  ((f.restrictScalars O).compLeft G).restrict fun _ ↦ comp_mem_cocycleSelmerModule

/-- The image of a cocycle under `cocycleSelmerModuleMap` is its composition with `f`. -/
@[simp]
theorem coe_cocycleSelmerModuleMap_apply (c : cocycleSelmerModule O V ρ X L) :
    (cocycleSelmerModuleMap O ρ X L f c : G → W) = f ∘ c :=
  (rfl)

variable (ρ X L V) in
/-- Composition with the identity is the identity. -/
@[simp]
theorem cocycleSelmerModuleMap_id :
    cocycleSelmerModuleMap O ρ X L (LinearMap.id : V →ₗ[A] V) = LinearMap.id :=
  (rfl)

/-- Composition with `g ∘ f` is composition with `f` followed by composition with `g`. -/
theorem cocycleSelmerModuleMap_comp (g : W →ₗ[A] U) :
    cocycleSelmerModuleMap O ρ X L (g ∘ₗ f) =
      cocycleSelmerModuleMap O ρ X L g ∘ₗ cocycleSelmerModuleMap O ρ X L f :=
  (rfl)

/-- Composition with an injective map of coefficients is injective. -/
theorem cocycleSelmerModuleMap_injective (hf : Injective f) :
    Injective (cocycleSelmerModuleMap O ρ X L f) :=
  fun _ _ h ↦ Subtype.ext <| hf.comp_left <| by simpa using congrArg Subtype.val h

/-- **Torsion coefficients.** If `f : V → W` is injective with image the `a`-torsion of `W`,
composition with `f` maps the Selmer module with coefficients `V` onto the `a`-torsion of the
Selmer module with coefficients `W`. -/
theorem range_cocycleSelmerModuleMap (hf : Injective f) {a : O}
    (hrange : LinearMap.range (f.restrictScalars O) = torsionBy O W a) :
    LinearMap.range (cocycleSelmerModuleMap O ρ X L f) =
      torsionBy O (cocycleSelmerModule O W ρ X L) a := by
  have hmem (w : W) : w ∈ torsionBy O W a ↔ ∃ v, f v = w := by
    rw [← hrange, LinearMap.mem_range, LinearMap.coe_restrictScalars]
  ext ⟨c, hc⟩
  simp only [LinearMap.mem_range, Subtype.ext_iff, coe_cocycleSelmerModuleMap_apply,
    mem_torsionBy_iff, Submodule.coe_smul, ZeroMemClass.coe_zero, funext_iff, Pi.smul_apply,
    Pi.zero_apply, Function.comp_apply]
  refine ⟨fun ⟨c', hc'⟩ g ↦ ?_, fun h ↦ ?_⟩
  · rw [← hc', ← mem_torsionBy_iff, hmem]
    exact ⟨_, rfl⟩
  · choose c' hc' using fun g ↦ (hmem (c g)).mp ((mem_torsionBy_iff _ _).mpr (h g))
    have hfc : f ∘ c' = c := funext hc'
    exact ⟨⟨c', (comp_mem_cocycleSelmerModule_iff hf).mp (hfc ▸ hc)⟩, hc'⟩

end Map

section Length

variable {G : Type*} [Mul G] [TopologicalSpace G] {O : Type*} {A : Type*} [CommRing O]
  [Semiring A] [Algebra O A] {V W : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] [AddCommGroup W] [Module A W] [Module O W] [IsScalarTower O A W]
  {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {f : V →ₗ[A] W}

/-- An injective map of coefficients does not decrease the length of the Selmer module. -/
theorem length_cocycleSelmerModule_le_of_injective (hf : Injective f) :
    Module.length O (cocycleSelmerModule O V ρ X L) ≤
      Module.length O (cocycleSelmerModule O W ρ X L) :=
  Module.length_le_of_injective _ (cocycleSelmerModuleMap_injective O hf)

/-- If `f : V → W` is injective with image the `a`-torsion of `W`, the Selmer module with
coefficients `V` has the length of the `a`-torsion of the Selmer module with coefficients `W`. -/
theorem length_cocycleSelmerModule_eq_length_torsionBy (hf : Injective f) {a : O}
    (hrange : LinearMap.range (f.restrictScalars O) = torsionBy O W a) :
    Module.length O (cocycleSelmerModule O V ρ X L) =
      Module.length O (torsionBy O (cocycleSelmerModule O W ρ X L) a) :=
  ((LinearEquiv.ofInjective _ (cocycleSelmerModuleMap_injective O hf)).trans
    (LinearEquiv.ofEq _ _ (range_cocycleSelmerModuleMap O hf hrange))).length_eq

end Length

section Matrix

open Matrix.Module

variable {G : Type*} [Mul G] [TopologicalSpace G] {O : Type*} [CommRing O] {n : Type*}
  [Fintype n] [DecidableEq n] (ρ : G → Matrix n n O) (X : Set G) (L : Set (G →₀ Matrix n n O))
  {M N : Type*} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] {a : O}

/-- If `f : M → N` has image the `a`-torsion of `N`, then `f` applied in each coordinate has
image the `a`-torsion of `Nⁿ`. -/
theorem range_restrictScalars_mapMatrixModule {f : M →ₗ[O] N}
    (hrange : LinearMap.range f = torsionBy O N a) :
    LinearMap.range ((f.mapMatrixModule n).restrictScalars O) = torsionBy O (n → N) a := by
  ext w
  simp [LinearMap.restrictScalars_mapMatrixModule, LinearMap.range_compLeft, hrange,
    Submodule.mem_pi]

/-- **Torsion coefficients, for matrix representations.** If `f : M → N` is injective with image
the `a`-torsion of `N`, for instance `f : O/a → B`, then composition with `f` applied in each
coordinate maps the Selmer module with coefficients `Mⁿ` onto the `a`-torsion of the Selmer
module with coefficients `Nⁿ`. -/
theorem range_cocycleSelmerModuleMap_mapMatrixModule {f : M →ₗ[O] N} (hf : Injective f)
    (hrange : LinearMap.range f = torsionBy O N a) :
    LinearMap.range (cocycleSelmerModuleMap O ρ X L (f.mapMatrixModule n)) =
      torsionBy O (cocycleSelmerModule O (n → N) ρ X L) a :=
  range_cocycleSelmerModuleMap O (LinearMap.mapMatrixModule_injective hf)
    (range_restrictScalars_mapMatrixModule hrange)

variable (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]

/-- **Torsion and divisible coefficients.** For `ρ : G → Mₙ(O)` over a domain `O` with fraction
field `K` and `a ≠ 0`, the Selmer module with coefficients `(O/a)ⁿ` has the length of the
`a`-torsion of the Selmer module with coefficients `(K/O)ⁿ`. -/
theorem length_cocycleSelmerModule_quotient_eq_length_torsionBy (ha : a ≠ 0) :
    Module.length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L) =
      Module.length O (torsionBy O
        (cocycleSelmerModule O (n → K ⧸ LinearMap.range (Algebra.linearMap O K)) ρ X L) a) :=
  length_cocycleSelmerModule_eq_length_torsionBy
    (LinearMap.mapMatrixModule_injective (divQuotient_injective ha))
    (range_restrictScalars_mapMatrixModule (range_divQuotient ha))

/-- **The divisible Selmer length bounds the torsion ones.** For `ρ : G → Mₙ(O)` over a domain `O`
with fraction field `K` and `a ≠ 0`, the length of the Selmer module with coefficients `(O/a)ⁿ` is
at most the length of the Selmer module with coefficients `(K/O)ⁿ`. -/
theorem length_cocycleSelmerModule_quotient_le (ha : a ≠ 0) :
    Module.length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L) ≤
      Module.length O
        (cocycleSelmerModule O (n → K ⧸ LinearMap.range (Algebra.linearMap O K)) ρ X L) :=
  length_cocycleSelmerModule_le_of_injective
    (LinearMap.mapMatrixModule_injective (divQuotient_injective (K := K) ha))

end Matrix

end TauCeti
