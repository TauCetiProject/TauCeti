/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.Module.FunctionModule
public import TauCeti.Algebra.MonoidAlgebra.RelationModule.TiedRows
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination.RelationSolutions
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.BlockSolutions

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RingTheory.Ideal.ArtinRees

/-!
# Ribet cocycles

Let `G` be a group (a type with a multiplication suffices), `O` a commutative ring, `A` an
`O`-algebra acting on an `O`-module `V`, and `ρ : G → A` a map; typically `ρ : G → M_d(O)` acts on
`V = B^d` for an `O`-module `B`. Let `z : G → M` be a map to an `O`-module. A *scalar relation* of
`z` is a finitely supported `θ : G →₀ O` with `∑_g θ_g • z(g) = 0`. For a set `T ⊆ G`, the
**Ribet cocycles** `TauCeti.ribetCocycles O V z ρ T` are the `ρ`-cocycles `c : G → V`,
`c (g * h) = c g + ρ g • c h`, that vanish on `T` and obey every scalar relation of `z`: whenever
`∑_g θ_g • z(g) = 0`, also `∑_g θ_g • c(g) = 0`.

The case of interest is a finite family of representations `u_x : G → M_n(O)` and
`z(g) = (u_x(g) - 1)_x` in `∏_x M_n(O)`: the Ribet cocycles are then the cocycles that obey every
linear relation `∑_g θ_g (u_x(g) - 1) = 0` (for all `x`) among the `u_x(g) - 1`. A cocycle of the
form `g ↦ f((u_x(g) - 1)_x)` for a linear map `f`, such as one read off from the entries of the
`u_x(g)` in Ribet's method, obeys all of them. The cocycles vanishing on `T` and at `γ ∈ G` form
`TauCeti.ribetCocycles O V z ρ (insert γ T)`.

No topology is involved, so the definition makes sense for any group. For a topological `G`, the
locally constant Ribet cocycles form the Selmer module `TauCeti.cocycleSelmerModule` whose relations
are the scalar relations of `z`, read in `A` through `algebraMap O A`.

The main result is a converse up to a power of an ideal. Let `O` be noetherian, `z` a cocycle for
`σ : G → End_O(M)` with values in a finite module `M`, and `I` an ideal killing `V`. Then a Ribet
cocycle `c` is, up to `I ^ k M`, the graph of an equivariant map on a subrepresentation: there is a
submodule `Y ⊆ M × V`, stable under `(σ(g), ρ(g))` for every `g`, on which the first projection is
injective, with `(z(g) + w, c(g)) ∈ Y` for every `g` and every `w ∈ I ^ k M`. The submodule is
spanned by the pairs `(z(g), c(g))` and by `I ^ k M × 0`; it is stable because both coordinates are
cocycles. The first projection is injective on it by the Artin–Rees lemma for `I` and the span `N`
of the `z(g)`: for `k` large, an element of `N ∩ I ^ k M` is a combination `∑_g θ_g • z(g)` with all
`θ_g ∈ I`, so the corresponding combination of the `c(g)` lies in `I • V = 0`. In particular `c(g)`
depends only on `z(g)` modulo `I ^ k M`.

Ribet cocycles also arise from the rows of Ribet's method. Let `G` be a monoid, `R` an
`O`-algebra, `𝔞` a left ideal of `R[G]`, and let the rows `z g ∈ R[G]^ι` be coordinates of the
`g - 1` in the `gen i - 1` modulo `𝔞`. For an `O`-algebra map `f : R[G] → M_r(O)` and a solution
`v ∈ (E^r)^ι` of the rows tied modulo `𝔞` through `f` (`TauCeti.blockSolutions` of
`TauCeti.MonoidAlgebra.tiedRows`), the map `g ↦ ∑ i, f (z g i) • v i` is a Ribet cocycle for
`g ↦ f(g)`: the cocycle rows and the rows of the relations in `𝔞` are tied. It takes the value
`v i` at `gen i`, so the solution module is no longer than the module of Ribet cocycles.

## Main definitions

* `TauCeti.ribetCocycles O V z ρ T`: the `ρ`-cocycles `G → V` vanishing on `T` that obey every
  scalar relation of `z`.

## Main results

* `TauCeti.mem_ribetCocycles_iff`: the defining conditions.
* `TauCeti.apply_eq_zero_of_mem_ribetCocycles_of_eq_zero`: a Ribet cocycle vanishes wherever
  `z` does.
* `TauCeti.ribetCocycles_anti`: fewer vanishing conditions give a larger module.
* `TauCeti.comp_mem_ribetCocycles`, `TauCeti.comp_mem_ribetCocycles_iff`: a linear map of
  coefficients preserves Ribet cocycles, and an injective one reflects them.
* `TauCeti.ribetCocycles_comp_of_injective`: the Ribet cocycles relative to `z` depend only on the
  scalar relations of `z`, which an injective linear map does not change.
* `TauCeti.mem_cocycleSelmerModule_iff_isLocallyConstant_and_mem_ribetCocycles`: on a topological
  group, the locally constant Ribet cocycles form a Selmer module of cocycles.
* `TauCeti.functionModule_le_ribetCocycles`: a module of relations containing the cocycle rows,
  the rows at the points of `T` and the rows `∑_g θ_g • z g` of the scalar relations of `w` has a
  module of functions (`Submodule.functionModule`) made of Ribet cocycles.
* `TauCeti.linearCombination_eq_zero_of_mem_smul_span`: a map obeying the scalar relations of `z`,
  with values killed by `I`, kills every combination `θ` with `∑_g θ_g • z(g)` in `I` times the
  span of the values of `z`.
* `TauCeti.exists_mem_forall_smul_eq_zero_of_isTorsion'`: for `M` noetherian and `V` an
  `S`-torsion module, a map obeying the scalar relations of `z` has all its values killed by one
  `s ∈ S`.
* `TauCeti.exists_forall_linearCombination_eq_zero_of_mem_pow_smul_top`: over a noetherian ring and
  for `z` in a finite module, there is `k` such that every map `c` obeying the scalar relations of
  `z`, with values killed by `I`, kills every combination `θ` with `∑_g θ_g • z(g) ∈ I ^ k M`.
* `TauCeti.exists_forall_apply_eq_apply_of_sub_mem_pow_smul_top`: in particular `c(g) = c(h)`
  whenever `z(g) - z(h) ∈ I ^ k M`.
* `TauCeti.exists_forall_apply_eq_apply_of_isTorsion'`: the same for `V` killed elementwise by
  powers of `p`, with `I ^ k M` replaced by `p ^ k M` for some `k`.
* `TauCeti.exists_submodule_injOn_fst_of_mem_ribetCocycles`: for a cocycle `z` in a finite module
  over a noetherian ring, a Ribet cocycle with values killed by `I` lies, up to `I ^ k M`, on a
  stable submodule of `M × V` on which the first projection is injective.
* `TauCeti.exists_submodule_injOn_fst_of_mem_ribetCocycles_matrix`: the same for a finite family of
  matrix representations `u_x`, with `z(g) = (u_x(g) - 1)_x`, and a Ribet cocycle with values in
  `(O / a)^d`.
* `TauCeti.mem_ribetCocycles_of_mem_blockSolutions_tiedRows`: a solution of the tied rows
  through `f` defines a Ribet cocycle for `g ↦ f(g)`.
* `TauCeti.sum_smul_eq_of_mem_blockSolutions_tiedRows`: a solution `v` of the tied rows pairs with
  every coordinate row of `gen i - 1` to `v i`; so that cocycle takes the value `v i` at `gen i`.
* `TauCeti.length_blockSolutions_tiedRows_le_length_ribetCocycles`: the solution module of the
  tied rows is no longer than the module of Ribet cocycles.

## References

* K. A. Ribet, *A modular construction of unramified p-extensions of Q(μ_p)*, Invent. Math. 34
  (1976), 151–162: cocycles read off from a residually reducible representation.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), Chapter 1: Ribet's method for pseudocharacters and generalized matrix
  algebras.
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  Chapter 10 (the Artin–Rees lemma).

## Provenance

The definition follows `New.Selmer.ribetCocycles`, and the statement of
`TauCeti.exists_submodule_injOn_fst_of_mem_ribetCocycles_matrix` and the route of its proof (the
submodule spanned by the pairs `(z(g), c(g))` and the Artin–Rees lemma) follow
`New.Selmer.ribetCocycles.exists_graph_subrepresentation` (file
`src/New/Congruences/LocalLoss/Basic.lean`) in grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC). Here the family of matrix representations is
generalised to any cocycle with values in a finite module, the element `a` to an ideal killing the
coefficients, and the group to a type with a multiplication.

The cocycle of a solution of the tied rows, its values at the generators and the resulting length
bound follow the proof of `New.Selmer.exists_block_rows` (file
`src/New/Congruences/FirstOrder/FittingBlock.lean`) in grh-lean, at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, where the cocycle is `Ψ ∘ z` for the linear form `Ψ`
defined by a solution. Here the rows are tied modulo any left ideal of `R[G]`, the vanishing set is
any set of points whose rows agree through `f` with tied rows, and the bound is between the two
lengths.
-/

public section

namespace TauCeti

section Definition

variable {G : Type*} [Mul G] (O : Type*) {A M : Type*} [CommSemiring O] [Semiring A]
  [Algebra O A] (V : Type*) [AddCommMonoid V] [Module A V] [Module O V] [IsScalarTower O A V]
  [AddCommMonoid M] [Module O M]

/-- **Ribet cocycles** relative to a map `z : G → M`: the `O`-module of the maps `c : G → V` with
`c (g * h) = c g + ρ g • c h` (`ρ`-cocycles) that vanish on `T` and obey every scalar relation of
`z`, that is `∑_g θ_g • c(g) = 0` whenever `θ : G →₀ O` has `∑_g θ_g • z(g) = 0`. For a family of
representations `u_x` and `z(g) = (u_x(g) - 1)_x`, these are the cocycles that obey every linear
relation among the `u_x(g) - 1`. -/
def ribetCocycles (z : G → M) (ρ : G → A) (T : Set G) : Submodule O (G → V) where
  carrier := {c | (∀ g h, c (g * h) = c g + ρ g • c h) ∧ (∀ g ∈ T, c g = 0) ∧
    ∀ θ : G →₀ O, Finsupp.linearCombination O z θ = 0 → Finsupp.linearCombination O c θ = 0}
  add_mem' := by
    rintro c c' ⟨hcoc, hT, hrel⟩ ⟨hcoc', hT', hrel'⟩
    refine ⟨fun g h ↦ ?_, fun g hg ↦ ?_, fun θ hθ ↦ ?_⟩
    · simp only [Pi.add_apply, hcoc, hcoc', smul_add]
      abel
    · simp [hT g hg, hT' g hg]
    · exact mem_relationSolutions_iff.1 ((relationSolutions O V
        {θ : G →₀ O | Finsupp.linearCombination O z θ = 0}).add_mem
        (mem_relationSolutions_iff.2 hrel) (mem_relationSolutions_iff.2 hrel')) θ hθ
  zero_mem' := ⟨by simp, by simp, fun θ _ ↦ by simp⟩
  smul_mem' := by
    rintro r c ⟨hcoc, hT, hrel⟩
    refine ⟨fun g h ↦ ?_, fun g hg ↦ ?_, fun θ hθ ↦ ?_⟩
    · simp only [Pi.smul_apply, hcoc, smul_add, smul_comm r (ρ g)]
    · simp [hT g hg]
    · exact mem_relationSolutions_iff.1 ((relationSolutions O V
        {θ : G →₀ O | Finsupp.linearCombination O z θ = 0}).smul_mem r
        (mem_relationSolutions_iff.2 hrel)) θ hθ

variable {O V} {z : G → M} {ρ : G → A} {T : Set G} {c : G → V}

/-- Membership in the Ribet cocycles: `c` is a `ρ`-cocycle vanishing on `T` and obeying every
scalar relation of `z`. -/
@[simp]
theorem mem_ribetCocycles_iff :
    c ∈ ribetCocycles O V z ρ T ↔ (∀ g h, c (g * h) = c g + ρ g • c h) ∧ (∀ g ∈ T, c g = 0) ∧
      ∀ θ : G →₀ O, Finsupp.linearCombination O z θ = 0 → Finsupp.linearCombination O c θ = 0 :=
  Iff.rfl

/-- A Ribet cocycle is a `ρ`-cocycle. -/
theorem apply_mul_of_mem_ribetCocycles (hc : c ∈ ribetCocycles O V z ρ T) (g h : G) :
    c (g * h) = c g + ρ g • c h :=
  hc.1 g h

/-- A Ribet cocycle vanishes on `T`. -/
theorem apply_eq_zero_of_mem_ribetCocycles (hc : c ∈ ribetCocycles O V z ρ T) {g : G}
    (hg : g ∈ T) : c g = 0 :=
  hc.2.1 g hg

/-- A Ribet cocycle obeys every scalar relation of `z`. -/
theorem linearCombination_eq_zero_of_mem_ribetCocycles (hc : c ∈ ribetCocycles O V z ρ T)
    {θ : G →₀ O} (hθ : Finsupp.linearCombination O z θ = 0) :
    Finsupp.linearCombination O c θ = 0 :=
  hc.2.2 θ hθ

/-- A Ribet cocycle relative to `z` vanishes at every `g` with `z g = 0`. -/
theorem apply_eq_zero_of_mem_ribetCocycles_of_eq_zero (hc : c ∈ ribetCocycles O V z ρ T)
    {g : G} (hg : z g = 0) : c g = 0 := by
  simpa using linearCombination_eq_zero_of_mem_ribetCocycles hc (θ := Finsupp.single g 1)
    (by simpa using hg)

/-- **The Ribet cocycles are antitone in the vanishing set**: dropping vanishing conditions gives a
larger module. -/
theorem ribetCocycles_anti {T' : Set G} (hT : T' ⊆ T) :
    ribetCocycles O V z ρ T ≤ ribetCocycles O V z ρ T' :=
  fun _ ⟨hcoc, hT₀, hrel⟩ ↦ ⟨hcoc, fun g hg ↦ hT₀ g (hT hg), hrel⟩

/-- **Congruence for the Ribet cocycles**: equal maps `z` and actions `ρ`, `ρ'` (possibly through
different algebras) that agree on every vector give the same module of Ribet cocycles. -/
theorem ribetCocycles_congr {A' : Type*} [Semiring A'] [Algebra O A'] [Module A' V]
    [IsScalarTower O A' V] {z' : G → M} {ρ' : G → A'} (hz : z = z')
    (hρ : ∀ g (v : V), ρ g • v = ρ' g • v) :
    ribetCocycles O V z ρ T = ribetCocycles O V z' ρ' T := by
  subst hz
  ext c
  simp only [mem_ribetCocycles_iff, hρ]

section Map

variable {W : Type*} [AddCommMonoid W] [Module A W] [Module O W] [IsScalarTower O A W]
  {f : V →ₗ[A] W}

/-- **Composition with an `A`-linear map of coefficients preserves Ribet cocycles.** -/
theorem comp_mem_ribetCocycles (hc : c ∈ ribetCocycles O V z ρ T) :
    f ∘ c ∈ ribetCocycles O W z ρ T := by
  obtain ⟨hcoc, hT, hrel⟩ := hc
  exact ⟨fun g h ↦ by simp [hcoc], fun g hg ↦ by simp [hT g hg], fun θ hθ ↦
    mem_relationSolutions_iff.1 (comp_mem_relationSolutions (O := O)
      (L := {θ | Finsupp.linearCombination O z θ = 0}) (f.restrictScalars O)
      (mem_relationSolutions_iff.2 hrel)) θ hθ⟩

/-- **An injective map of coefficients preserves and reflects Ribet cocycles**: for `f`
injective, `f ∘ c` is a Ribet cocycle exactly when `c` is. -/
theorem comp_mem_ribetCocycles_iff (hf : Function.Injective f) :
    f ∘ c ∈ ribetCocycles O W z ρ T ↔ c ∈ ribetCocycles O V z ρ T := by
  refine ⟨fun ⟨hcoc, hT, hrel⟩ ↦ ⟨fun g h ↦ hf ?_, fun g hg ↦ hf ?_,
    fun θ hθ ↦ mem_relationSolutions_iff.1 ((comp_mem_relationSolutions_iff (O := O)
      (L := {θ | Finsupp.linearCombination O z θ = 0}) (f.restrictScalars O) hf).1
      (mem_relationSolutions_iff.2 hrel)) θ hθ⟩, comp_mem_ribetCocycles⟩
  · simpa using hcoc g h
  · simpa using hT g hg

end Map

/-- **Ribet cocycles depend only on the scalar relations of `z`**: composing `z` with an injective
linear map does not change them. -/
theorem ribetCocycles_comp_of_injective {M' : Type*} [AddCommMonoid M'] [Module O M']
    {f : M →ₗ[O] M'} (hf : Function.Injective f) :
    ribetCocycles O V (f ∘ z) ρ T = ribetCocycles O V z ρ T := by
  ext c
  simp only [mem_ribetCocycles_iff, ← Finsupp.apply_linearCombination, map_eq_zero_iff f hf]

/-- **Locally constant Ribet cocycles are a Selmer module.** On a topological `G`, the Selmer module
of cocycles vanishing on `T` whose relations are the scalar relations of `z`, read in `A` through
`algebraMap O A`, consists of the locally constant Ribet cocycles. -/
theorem mem_cocycleSelmerModule_iff_isLocallyConstant_and_mem_ribetCocycles [TopologicalSpace G] :
    c ∈ cocycleSelmerModule O V ρ T (Finsupp.mapRange.linearMap (Algebra.linearMap O A) ''
        LinearMap.ker (Finsupp.linearCombination O z)) ↔
      IsLocallyConstant c ∧ c ∈ ribetCocycles O V z ρ T := by
  simp only [mem_cocycleSelmerModule_iff, mem_ribetCocycles_iff, Set.forall_mem_image,
    SetLike.mem_coe, LinearMap.mem_ker, Finsupp.mapRange.linearMap_apply, Algebra.coe_linearMap,
    Finsupp.linearCombination_mapRange_algebraMap]

end Definition

section FunctionModule

variable {G : Type*} [Mul G] {O R F E M : Type*} [CommRing O] [Semiring R] [AddCommMonoid F]
  [Module O F] [Module R F] [SMul O R] [IsScalarTower O R F] [AddCommGroup E] [Module O E]
  [AddCommMonoid M] [Module O M]

/-- **Modules of functions of cocycle relations consist of Ribet cocycles.** Let `N ⊆ F` be a
module of relations along `Φ : E → F` and `z : G → E`, and let `χ : G → O` and `w : G → M`. If
`N` contains the images under `Φ` of the cocycle rows `z (g h) - z g - χ g • z h`, of the `z t`
for `t ∈ T`, and of every combination `∑_g θ_g • z g` with `∑_g θ_g • w g = 0`, then every member
of the module of functions of `N` with values in `O ⧸ (p)` is a Ribet cocycle for `χ` relative to
`w` that vanishes on `T`. -/
theorem functionModule_le_ribetCocycles {N : Submodule R F} {Φ : E →ₗ[O] F} {z : G → E}
    {χ : G → O} {w : G → M} {T : Set G}
    (h_cocycle : ∀ g h, Φ (z (g * h) - z g - χ g • z h) ∈ N) (h_T : ∀ t ∈ T, Φ (z t) ∈ N)
    (h_rel : ∀ θ : G →₀ O, Finsupp.linearCombination O w θ = 0 →
      Φ (Finsupp.linearCombination O z θ) ∈ N) (p : O) :
    N.functionModule Φ z p ≤ ribetCocycles O (O ⧸ Ideal.span {p}) w χ T := by
  intro c hc
  obtain ⟨Ψ, hΨ, hc⟩ := Submodule.mem_functionModule.mp hc
  obtain rfl : Ψ ∘ z = c := funext hc
  refine ⟨fun g h ↦ ?_, fun t ht ↦ hΨ _ (h_T t ht), fun θ hθ ↦ ?_⟩
  · have h := hΨ _ (h_cocycle g h)
    rwa [map_sub, map_sub, map_smul, sub_sub, sub_eq_zero] at h
  · rw [← Finsupp.apply_linearCombination]
    exact hΨ _ (h_rel θ hθ)

end FunctionModule

section SmulSpan

variable {G O M V : Type*} [CommRing O] [AddCommGroup M] [Module O M] [AddCommGroup V]
  [Module O V]

/-- **Combinations in `I • 𝔐` vanish for maps obeying the scalar relations.** If `c : G → V`
obeys every scalar relation of `z : G → M` and `I` kills `V`, then `∑_g θ_g • c(g) = 0` whenever
`∑_g θ_g • z(g)` lies in `I` times the span of the values of `z`. -/
theorem linearCombination_eq_zero_of_mem_smul_span {z : G → M} {c : G → V} {I : Ideal O}
    (hV : Module.IsTorsionBySet O V I)
    (hrel : ∀ θ : G →₀ O, Finsupp.linearCombination O z θ = 0 →
      Finsupp.linearCombination O c θ = 0)
    {θ : G →₀ O} (hθ : Finsupp.linearCombination O z θ ∈ I • Submodule.span O (Set.range z)) :
    Finsupp.linearCombination O c θ = 0 := by
  rw [← Finsupp.range_linearCombination, ← Submodule.map_top, ← Submodule.map_smul''] at hθ
  obtain ⟨θ', hθ', hθθ'⟩ := hθ
  -- `θ - θ'` is a scalar relation of `z`, and `∑_g θ'_g • c(g)` lies in `I • V = 0`.
  have h := hrel (θ' - θ) (by rw [map_sub, hθθ', sub_self])
  rw [map_sub, sub_eq_zero] at h
  have hbot : I • (⊤ : Submodule O V) = ⊥ := Submodule.le_annihilator_iff.mp <| by
    rw [Submodule.annihilator_top]
    exact (Module.isTorsionBySet_iff_subset_annihilator O V).mp hV
  have hI := Submodule.smul_top_le_comap_smul_top I (Finsupp.linearCombination O c) hθ'
  rwa [Submodule.mem_comap, h, hbot, Submodule.mem_bot] at hI

end SmulSpan

section Bound

variable {G O M V : Type*} [CommRing O] [AddCommGroup M] [Module O M] [AddCommGroup V]
  [Module O V] {z : G → M} {c : G → V}

/-- **The values of a map obeying the scalar relations are killed by one scalar.** If `M` is a
noetherian `O`-module, `V` is an `S`-torsion module for a submonoid `S` of `O`, and `c : G → V`
obeys every scalar relation of `z : G → M`, then a single `s ∈ S` kills every value of `c`. -/
theorem exists_mem_forall_smul_eq_zero_of_isTorsion' [IsNoetherian O M] {S : Submonoid O}
    (hV : Module.IsTorsion' V S)
    (hrel : ∀ θ : G →₀ O, Finsupp.linearCombination O z θ = 0 →
      Finsupp.linearCombination O c θ = 0) :
    ∃ s ∈ S, ∀ g, s • c g = 0 := by
  -- `θ ↦ ∑_g θ_g • c(g)` factors through the quotient by the scalar relations of `z`, which is
  -- isomorphic to the span of the values of `z`, a finite module.
  let L := (LinearMap.ker (Finsupp.linearCombination O z)).liftQ
    (Finsupp.linearCombination O c) fun θ hθ ↦ hrel θ hθ
  have : Module.Finite O ((G →₀ O) ⧸ LinearMap.ker (Finsupp.linearCombination O z)) :=
    Module.Finite.equiv (Finsupp.linearCombination O z).quotKerEquivRange.symm
  have hT : Module.IsTorsion' (LinearMap.range L) S := fun v ↦ by
    obtain ⟨s, hs⟩ := @hV v
    exact ⟨s, Subtype.ext hs⟩
  obtain ⟨s, hs, hsT⟩ := hT.exists_isTorsionBy_of_finite
  refine ⟨s, hs, fun g ↦ ?_⟩
  have hg : c g ∈ LinearMap.range L :=
    ⟨Submodule.Quotient.mk (Finsupp.single g 1),
      (Finsupp.linearCombination_single O (v := c) 1 g).trans (one_smul O (c g))⟩
  exact congrArg Subtype.val (@hsT ⟨c g, hg⟩)

end Bound

section ArtinRees

variable {G : Type*} {O : Type*} [CommRing O] [IsNoetherianRing O] {M V : Type*}
  [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M] [Module.Finite O M]

/-- **Combinations deep in the `I`-adic filtration vanish for maps obeying the scalar relations.**
Over a noetherian ring, for `z` with values in a finite module `M` and an ideal `I` killing `V`,
there is `k` such that every `c : G → V` obeying the scalar relations of `z` has
`∑_g θ_g • c(g) = 0` whenever `∑_g θ_g • z(g) ∈ I ^ k M`. The same `k` serves every such `c`. -/
theorem exists_forall_linearCombination_eq_zero_of_mem_pow_smul_top {z : G → M} {I : Ideal O}
    (hV : Module.IsTorsionBySet O V I) :
    ∃ k : ℕ, ∀ c : G → V,
      (∀ θ : G →₀ O, Finsupp.linearCombination O z θ = 0 → Finsupp.linearCombination O c θ = 0) →
        ∀ θ : G →₀ O, Finsupp.linearCombination O z θ ∈ I ^ k • (⊤ : Submodule O M) →
          Finsupp.linearCombination O c θ = 0 := by
  -- Artin–Rees for the span of the `z(g)`, which is the range of `θ ↦ ∑_g θ_g • z(g)`.
  obtain ⟨k, hk⟩ := ArtinRees.exists_controlled_lift I
    (LinearMap.range (Finsupp.linearCombination O z))
  refine ⟨1 + k, fun c hrel θ hθ ↦ ?_⟩
  -- The combination `∑_g θ_g • z(g)` is also `∑_g θ'_g • z(g)` with `θ' ∈ I • ⊤`.
  obtain ⟨θ', hθ', hθ'θ⟩ := hk (Finsupp.linearCombination O z).rangeRestrict
    (LinearMap.surjective_rangeRestrict _) 1 ⟨_, LinearMap.mem_range_self _ θ⟩ hθ
  -- So `∑_g θ_g • z(g)` lies in `I` times the span of the `z(g)`, where `c` gives `0`.
  refine linearCombination_eq_zero_of_mem_smul_span hV hrel ?_
  rw [← Finsupp.range_linearCombination, ← Submodule.map_top, ← Submodule.map_smul'']
  exact ⟨θ', by rwa [pow_one] at hθ', congrArg Subtype.val hθ'θ⟩

/-- **A map obeying the scalar relations of `z` depends only on `z` modulo a power of the ideal.**
Over a noetherian ring, for `z` with values in a finite module `M` and an ideal `I` killing `V`,
there is `k` such that every `c : G → V` obeying the scalar relations of `z` has `c(g) = c(h)`
whenever `z(g) - z(h) ∈ I ^ k M`. -/
theorem exists_forall_apply_eq_apply_of_sub_mem_pow_smul_top {z : G → M} {I : Ideal O}
    (hV : Module.IsTorsionBySet O V I) :
    ∃ k : ℕ, ∀ c : G → V,
      (∀ θ : G →₀ O, Finsupp.linearCombination O z θ = 0 → Finsupp.linearCombination O c θ = 0) →
        ∀ g h, z g - z h ∈ I ^ k • (⊤ : Submodule O M) → c g = c h := by
  obtain ⟨k, hk⟩ := exists_forall_linearCombination_eq_zero_of_mem_pow_smul_top (z := z) hV
  refine ⟨k, fun c hrel g h hgh ↦ ?_⟩
  have := hk c hrel (Finsupp.single g 1 - Finsupp.single h 1) (by simpa using hgh)
  simpa [sub_eq_zero] using this

/-- **A map obeying the scalar relations depends only on `z` modulo a power of `p`.** Over a
noetherian ring, for `z` with values in a finite module `M`, `V` an `O`-module whose elements are
each killed by some power of `p`, and `c : G → V` obeying every scalar relation of `z`, there is
`k` with `c(g) = c(h)` whenever `z(g) - z(h) ∈ p ^ k M`. -/
theorem exists_forall_apply_eq_apply_of_isTorsion' {z : G → M} {c : G → V} {p : O}
    (hV : Module.IsTorsion' V (Submonoid.powers p))
    (hrel : ∀ θ : G →₀ O, Finsupp.linearCombination O z θ = 0 →
      Finsupp.linearCombination O c θ = 0) :
    ∃ k : ℕ, ∀ g h, z g - z h ∈ Ideal.span {p} ^ k • (⊤ : Submodule O M) → c g = c h := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_mem_forall_smul_eq_zero_of_isTorsion' hV hrel
  -- `c` takes its values in the submodule killed by `p ^ n`, where the Artin–Rees form applies.
  let c' : G → Submodule.torsionBy O V (p ^ n) := fun g ↦ ⟨c g, hn g⟩
  have hrel' (θ : G →₀ O) (hθ : Finsupp.linearCombination O z θ = 0) :
      Finsupp.linearCombination O c' θ = 0 := Subtype.ext <| by
    rw [Submodule.coe_zero, ← Submodule.subtype_apply, Finsupp.apply_linearCombination]
    exact hrel θ hθ
  have hn' : Module.IsTorsionBySet O (Submodule.torsionBy O V (p ^ n)) (Ideal.span {p ^ n}) :=
    (Module.isTorsionBySet_span_singleton_iff (p ^ n)).mpr (Submodule.torsionBy_isTorsionBy _)
  obtain ⟨k, hk⟩ := exists_forall_apply_eq_apply_of_sub_mem_pow_smul_top (z := z) hn'
  refine ⟨n * k, fun g h hgh ↦ congrArg Subtype.val (hk c' hrel' g h ?_)⟩
  rwa [Ideal.span_singleton_pow, ← pow_mul, ← Ideal.span_singleton_pow]

end ArtinRees

section Graph

variable {G : Type*} [Mul G] {O : Type*} [CommRing O] [IsNoetherianRing O] {A M V : Type*}
  [Semiring A] [Algebra O A] [AddCommGroup V] [Module A V] [Module O V] [IsScalarTower O A V]
  [AddCommGroup M] [Module O M] [Module.Finite O M]

/-- **Ribet cocycles are graphs up to a power of the ideal.** Let `O` be noetherian, `z : G → M` a
cocycle for `σ : G → End_O(M)` with values in a finite `O`-module, and `c` a Ribet cocycle relative
to `z` (for `ρ : G → A`) whose values are killed by an ideal `I`. Then there are `k` and a submodule
`Y ⊆ M × V`, stable under `(m, v) ↦ (σ(g) m, ρ(g) • v)` for every `g`, on which the first
projection is injective, with `(z(g) + w, c(g)) ∈ Y` for every `g` and every `w ∈ I ^ k M`. So, on
the first projection of `Y`, which contains every `z(g) + w`, there is an `O`-linear map whose graph
is `Y`; it intertwines `σ` and `ρ` and sends `z(g) + w` to `c(g)`. -/
theorem exists_submodule_injOn_fst_of_mem_ribetCocycles {σ : G → Module.End O M} {z : G → M}
    (hz : ∀ g h, z (g * h) = z g + σ g (z h)) {ρ : G → A} {T : Set G} {c : G → V}
    (hc : c ∈ ribetCocycles O V z ρ T) {I : Ideal O} (hV : Module.IsTorsionBySet O V I) :
    ∃ k : ℕ, ∃ Y : Submodule O (M × V), (∀ g, ∀ y ∈ Y, (σ g y.1, ρ g • y.2) ∈ Y) ∧
      Set.InjOn Prod.fst (Y : Set (M × V)) ∧
        ∀ g, ∀ w ∈ I ^ k • (⊤ : Submodule O M), (z g + w, c g) ∈ Y := by
  obtain ⟨k, hk⟩ := exists_forall_linearCombination_eq_zero_of_mem_pow_smul_top (z := z) hV
  have hpair (θ : G →₀ O) : Finsupp.linearCombination O (fun g ↦ (z g, c g)) θ =
      (Finsupp.linearCombination O z θ, Finsupp.linearCombination O c θ) := by
    induction θ using Finsupp.induction_linear with
    | zero => simp only [map_zero, Prod.mk_zero_zero]
    | add θ₁ θ₂ h₁ h₂ => simp only [map_add, h₁, h₂, Prod.mk_add_mk]
    | single g r => simp
  -- `Y` is spanned by the pairs `(z(g), c(g))` and by `I ^ k M × 0`.
  let W : Submodule O M := I ^ k • ⊤
  refine ⟨k, Submodule.span O (Set.range fun g ↦ (z g, c g)) ⊔ W.prod ⊥, fun g y hy ↦ ?_, ?_,
    fun g w hw ↦ ?_⟩
  · -- Stability: the pairs form a cocycle for `(σ(g), ρ(g))`, so their span is stable, and
    -- `W × 0` is stable.
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨hq₁, hq₂⟩ := Submodule.mem_prod.mp hq
    rw [Submodule.mem_bot] at hq₂
    let τ (g : G) : Module.End O (M × V) := (σ g).prodMap (DistribSMul.toLinearMap O V (ρ g))
    have hτ (g h : G) : (z (g * h), c (g * h)) = (z g, c g) + τ g (z h, c h) := by
      simp [τ, hz, apply_mul_of_mem_ribetCocycles hc]
    have hsplit : (σ g (p + q).1, ρ g • (p + q).2) = τ g p + (σ g q.1, 0) := by
      simp [τ, hq₂]
    rw [hsplit]
    exact Submodule.add_mem_sup (apply_mem_span_range_of_cocycle (z := fun g ↦ (z g, c g)) hτ g hp)
      (Submodule.mem_prod.mpr ⟨Submodule.smul_top_le_comap_smul_top _ (σ g) hq₁, zero_mem _⟩)
  · -- Injectivity: if `∑_g θ_g • z(g) + w = 0` with `w ∈ I ^ k M`, then `∑_g θ_g • c(g) = 0`.
    suffices h : ∀ y ∈ Submodule.span O (Set.range fun g ↦ (z g, c g)) ⊔ W.prod ⊥,
        y.1 = 0 → y.2 = 0 by
      intro y₁ h₁ y₂ h₂ heq
      exact Prod.ext heq (sub_eq_zero.mp (h _ (Submodule.sub_mem _ h₁ h₂) (by simp [heq])))
    intro y hy hy₁
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨hq₁, hq₂⟩ := Submodule.mem_prod.mp hq
    rw [Submodule.mem_bot] at hq₂
    rw [← Finsupp.range_linearCombination] at hp
    obtain ⟨θ, rfl⟩ := hp
    rw [hpair] at hy₁ ⊢
    have hθ : Finsupp.linearCombination O z θ = -q.1 := eq_neg_of_add_eq_zero_left hy₁
    simp [hq₂, hk c hc.2.2 θ (hθ ▸ Submodule.neg_mem _ hq₁)]
  · -- Membership: `(z(g) + w, c(g)) = (z(g), c(g)) + (w, 0)`.
    have h : (z g + w, c g) = (z g, c g) + (w, 0) := by simp
    rw [h]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨g, rfl⟩)
      (Submodule.mem_prod.mpr ⟨hw, zero_mem _⟩)

end Graph

section Matrix

open scoped Matrix.Module

variable {G X O : Type*} [Mul G] [Finite X] [CommRing O] [IsNoetherianRing O] {n d : Type*}
  [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]

/-- **Ribet cocycles of a family of matrix representations are graphs up to `a ^ k`.** Let `O` be
noetherian, `a ∈ O`, `X` finite, `u_x : G → M_n(O)` (`x ∈ X`) multiplicative maps, `ρ : G → M_d(O)`
any map, and `c : G → (O / a)^d` a Ribet cocycle of `ρ` relative to the family `(u_x(g) - 1)_x`.
Then there are `k` and a submodule `Y` of `(∏_x M_n(O)) × (O / a)^d`, stable under left
multiplication by `(u_x(g))_x` on the first factor and by `ρ(g)` on the second, on which the first
projection is injective, such that `((u_x(g) - 1)_x + a ^ k v, c(g)) ∈ Y` for every `g ∈ G` and
every `v ∈ ∏_x M_n(O)`. -/
theorem exists_submodule_injOn_fst_of_mem_ribetCocycles_matrix {u : X → G → Matrix n n O}
    (hu : ∀ x g h, u x (g * h) = u x g * u x h) {ρ : G → Matrix d d O} {T : Set G} {a : O}
    {c : G → d → O ⧸ Ideal.span {a}}
    (hc : c ∈ ribetCocycles O (d → O ⧸ Ideal.span {a}) (fun g x ↦ u x g - 1) ρ T) :
    ∃ k : ℕ, ∃ Y : Submodule O ((X → Matrix n n O) × (d → O ⧸ Ideal.span {a})),
      (∀ g, ∀ y ∈ Y, (fun x ↦ u x g * y.1 x, ρ g • y.2) ∈ Y) ∧
      Set.InjOn Prod.fst (Y : Set ((X → Matrix n n O) × (d → O ⧸ Ideal.span {a}))) ∧
        ∀ g (v : X → Matrix n n O), ((fun x ↦ u x g - 1) + a ^ k • v, c g) ∈ Y := by
  -- The family `g ↦ (u_x(g) - 1)_x` is a cocycle for left multiplication by `(u_x(g))_x`.
  have hz : ∀ g h, (fun x ↦ u x (g * h) - 1) =
      (fun x ↦ u x g - 1) + LinearMap.mulLeft O (fun x ↦ u x g) (fun x ↦ u x h - 1) := by
    intro g h
    funext x
    simp [hu, mul_sub]
  have hq : Module.IsTorsionBySet O (O ⧸ Ideal.span {a}) (Ideal.span {a}) :=
    (Module.isTorsionBySet_quotient_iff _ _).mpr fun x _ hr ↦ Ideal.mul_mem_right x _ hr
  have hV : Module.IsTorsionBySet O (d → O ⧸ Ideal.span {a}) (Ideal.span {a}) :=
    fun v r ↦ funext fun i ↦ @hq (v i) r
  obtain ⟨k, Y, hstable, hinj, hmem⟩ := exists_submodule_injOn_fst_of_mem_ribetCocycles hz hc hV
  refine ⟨k, Y, fun g y hy ↦ ?_, hinj, fun g v ↦ hmem g _ ?_⟩
  · simpa [Pi.mul_def] using hstable g y hy
  · exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self a) k)
      Submodule.mem_top

end Matrix

section TiedRows

open _root_.MonoidAlgebra
open scoped Matrix.Module

variable {O R G ι r E M : Type*} [CommRing O] [Ring R] [Algebra O R] [Monoid G] [Fintype ι]
  [Fintype r] [DecidableEq r] [AddCommGroup E] [Module O E] [AddCommMonoid M]
  [Module O M] {gen : ι → G} {𝔞 : Ideal R[G]} {z : G → ι → R[G]} (f : R[G] →ₐ[O] Matrix r r O)
  {v : ι → r → E}

/-- Pairing rows with `v` through `f`, `s ↦ ∑ i, f (s i) • v i`, as an `O`-linear map. -/
private def pairing (v : ι → r → E) : (ι → R[G]) →ₗ[O] r → E where
  toFun s := ∑ i, f (s i) • v i
  map_add' s s' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c s := by simp [Finset.smul_sum, smul_assoc]

private theorem pairing_apply (s : ι → R[G]) : pairing f v s = ∑ i, f (s i) • v i :=
  (rfl)

/-- A solution of the tied rows pairs every tied row to `0`. -/
private theorem pairing_eq_zero (hv : v ∈ blockSolutions f (MonoidAlgebra.tiedRows gen 𝔞) E)
    {s : ι → R[G]} (hs : s ∈ MonoidAlgebra.tiedRows gen 𝔞) : pairing f v s = 0 := by
  rw [pairing_apply]
  exact (mem_blockSolutions_iff_sum_smul_eq_zero f _).mp hv s hs

/-- **A solution of the tied rows takes its own values at the generators.** If the row `s` consists
of coordinates of `gen i - 1` in the `gen j - 1` modulo `𝔞`, and `v` is a solution of the rows
tied modulo `𝔞` through `f`, then `∑ j, f (s j) • v j = v i`. -/
theorem sum_smul_eq_of_mem_blockSolutions_tiedRows {s : ι → R[G]} {i : ι}
    (hs : ∑ j, s j * (single (gen j) 1 - 1) - (single (gen i) 1 - 1) ∈ 𝔞)
    (hv : v ∈ blockSolutions f (MonoidAlgebra.tiedRows gen 𝔞) E) :
    ∑ j, f (s j) • v j = v i := by
  classical
  -- The row `s - e_i` is tied, and `e_i` pairs to `v i`.
  have h := pairing_eq_zero f hv (MonoidAlgebra.sub_single_mem_tiedRows_iff.mpr hs)
  rw [map_sub, sub_eq_zero, pairing_apply, pairing_apply] at h
  rw [h, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

/-- **Solutions of tied rows are Ribet cocycles.** Let the rows `z g` be coordinates of the `g - 1`
in the `gen i - 1` modulo a left ideal `𝔞` of `R[G]` which contains `∑_g θ_g • (g - 1)` for every
scalar relation `∑_g θ_g • w g = 0` of `w`. Let `T` consist of points `t` such that some tied row
has, through the `O`-algebra map `f : R[G] → M_r(O)`, the image of `z t`. Then for every solution
`v` of the tied rows through `f`, the map `g ↦ ∑ i, f (z g i) • v i` is a Ribet cocycle for
`g ↦ f(g)` relative to `w` that vanishes on `T`. -/
theorem mem_ribetCocycles_of_mem_blockSolutions_tiedRows
    (hz : ∀ g, ∑ i, z g i * (single (gen i) 1 - 1) - (single g 1 - 1) ∈ 𝔞)
    {w : G → M} (h_rel : ∀ θ : G →₀ O, Finsupp.linearCombination O w θ = 0 →
      Finsupp.linearCombination O (fun g ↦ single g (1 : R) - 1) θ ∈ 𝔞)
    {T : Set G} (hT : ∀ t ∈ T, ∃ s ∈ MonoidAlgebra.tiedRows gen 𝔞, ∀ i, f (s i) = f (z t i))
    (hv : v ∈ blockSolutions f (MonoidAlgebra.tiedRows gen 𝔞) E) :
    (fun g ↦ ∑ i, f (z g i) • v i) ∈ ribetCocycles O (r → E) w (fun g ↦ f (single g 1)) T := by
  -- The map is `g ↦ pairing f v (z g)`.
  have hc : (fun g ↦ ∑ i, f (z g i) • v i) = pairing f v ∘ z := funext fun g ↦ (pairing_apply f _)
  rw [hc, mem_ribetCocycles_iff]
  refine ⟨fun g h ↦ ?_, fun t ht ↦ ?_, fun θ hθ ↦ ?_⟩
  · -- The cocycle row `z (g h) - z g - g z h` is tied.
    have hrow := pairing_eq_zero f hv
      (MonoidAlgebra.sub_sub_smul_mem_tiedRows (hz (g * h)) (hz g) (hz h))
    have hgh : pairing f v (single g (1 : R) • z h) = f (single g 1) • pairing f v (z h) := by
      simp [pairing_apply, mul_smul, Finset.smul_sum]
    rwa [map_sub, map_sub, hgh, sub_sub, sub_eq_zero] at hrow
  · obtain ⟨s, hs, hfs⟩ := hT t ht
    rw [Function.comp_apply, pairing_apply, ← pairing_eq_zero f hv hs, pairing_apply]
    simp [hfs]
  · -- The row `∑_g θ_g z g` of the scalar relation `θ`, with coefficients moved to `R[G]`, is tied.
    rw [← Finsupp.apply_linearCombination,
      ← Finsupp.linearCombination_mapRange_algebraMap (A := R[G])]
    exact pairing_eq_zero f hv (MonoidAlgebra.linearCombination_mem_tiedRows _
      Finsupp.support_mapRange (fun g _ ↦ hz g)
      (by rw [Finsupp.linearCombination_mapRange_algebraMap]; exact h_rel θ hθ))

/-- **The solutions of the tied rows are no longer than the Ribet cocycles.** Under the hypotheses
of `TauCeti.mem_ribetCocycles_of_mem_blockSolutions_tiedRows`, the solution module of the tied
rows through `f` is no longer than the module of Ribet cocycles for `g ↦ f(g)` relative to `w`
that vanish on `T`. -/
theorem length_blockSolutions_tiedRows_le_length_ribetCocycles
    (hz : ∀ g, ∑ i, z g i * (single (gen i) 1 - 1) - (single g 1 - 1) ∈ 𝔞)
    {w : G → M} (h_rel : ∀ θ : G →₀ O, Finsupp.linearCombination O w θ = 0 →
      Finsupp.linearCombination O (fun g ↦ single g (1 : R) - 1) θ ∈ 𝔞)
    {T : Set G} (hT : ∀ t ∈ T, ∃ s ∈ MonoidAlgebra.tiedRows gen 𝔞, ∀ i, f (s i) = f (z t i)) :
    Module.length O (blockSolutions f (MonoidAlgebra.tiedRows gen 𝔞) E) ≤
      Module.length O (ribetCocycles O (r → E) w (fun g ↦ f (single g 1)) T) := by
  let L : blockSolutions f (MonoidAlgebra.tiedRows gen 𝔞) E →ₗ[O]
      ribetCocycles O (r → E) w (fun g ↦ f (single g 1)) T :=
    { toFun v := ⟨_, mem_ribetCocycles_of_mem_blockSolutions_tiedRows f hz h_rel hT v.property⟩
      map_add' v v' := by ext; simp [smul_add, Finset.sum_add_distrib]
      map_smul' c v := by ext; simp [Finset.smul_sum, smul_comm c] }
  -- The cocycle of `v` takes the value `v i` at `gen i`.
  refine Module.length_le_of_injective L fun v v' h ↦ Subtype.ext (funext fun i ↦ ?_)
  have h := congrFun (congrArg Subtype.val h) (gen i)
  rwa [← sum_smul_eq_of_mem_blockSolutions_tiedRows f (hz (gen i)) v.property,
    ← sum_smul_eq_of_mem_blockSolutions_tiedRows f (hz (gen i)) v'.property]

end TiedRows

end TauCeti
