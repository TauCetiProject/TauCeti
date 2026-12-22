/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified

/-!
# Comparison of cocycle Selmer modules with continuous `H¹`

Let `G` be a topological monoid (or group), `O` a commutative ring, `A` an `O`-algebra, `V` an
`A`-module with a continuous `G`-action commuting with `O`, and `ρ : G → A` a map realising the
`G`-action on `V` (`∀ g v, ρ g • v = g • v`). Every element of `TauCeti.cocycleSelmerModule` is a
locally constant, hence continuous, `1`-cocycle, giving an `O`-linear class map to `H¹(G, V)`
whose kernel consists of the `1`-coboundaries in the Selmer module. When `V` is discrete, `X` acts
trivially on `V`, and every relation in `L` vanishes on coboundaries, `d0` maps `V` onto this
kernel with kernel `V^G`, yielding exact additivity of `O`-module lengths and a characterization of
the cohomology image in terms of unramifiedness and `L`.

## Main definitions

* `TauCeti.cocycleSelmerModuleToH1`: class map `cocycleSelmerModule O V ρ X L →ₗ[O] H1 G V`.
* `TauCeti.coboundaryToCocycleSelmerModule`: coboundary map `V →ₗ[O] cocycleSelmerModule O V ρ X L`.

## Main results

* `TauCeti.mem_Z1_of_mem_cocycleSelmerModule`: Selmer cocycles are continuous `1`-cocycles.
* `TauCeti.mem_cocycleSelmerModule_of_mem_Z1`: converse characterization for discrete `V`.
* `TauCeti.mem_ker_cocycleSelmerModuleToH1_iff`: kernel of `cocycleSelmerModuleToH1` is `B¹`.
* `TauCeti.d0_mem_cocycleSelmerModule`: coboundaries lie in the Selmer module under trivial
  `X`-action and coboundary-vanishing `L`.
* `TauCeti.mem_ker_coboundaryToCocycleSelmerModule_iff`: kernel of `coboundaryToCocycleSelmerModule`
  is the submodule of `G`-invariants.
* `TauCeti.range_coboundaryToCocycleSelmerModule`: image of `coboundaryToCocycleSelmerModule` equals
  the kernel of `cocycleSelmerModuleToH1`.
* `TauCeti.mem_cocycleSelmerModule_of_mem_range_cocycleSelmerModuleToH1`: when coboundaries lie
  in the Selmer module, every `1`-cocycle representing a class in the image of
  `cocycleSelmerModuleToH1` lies in the Selmer module.
* `TauCeti.length_cocycleSelmerModule_eq_length_range_add` and
  `TauCeti.length_add_le_length_cocycleSelmerModule`: exact length identity and submodule bound.
* `TauCeti.H1pi_mem_range_cocycleSelmerModuleToH1_iff`: characterization of the image in `H¹(G, V)`
  for `X = ⋃ i, I i`.

## Provenance

Compares `TauCeti.cocycleSelmerModule` (adapted from `New.selmerModule` in
`src/Lib/GaloisRep/Main/SelmerModules.lean` of `grh-lean`,
https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC) with `TauCeti.ContCohomology.H1`.
-/

public section

open TauCeti.ContCohomology

namespace TauCeti

section Z1Inclusion

variable {G : Type*} [Mul G] [TopologicalSpace G] {O : Type*} [CommSemiring O]
  {A : Type*} [Semiring A] [Algebra O A] {V : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DistribSMul G V]

/-- Every member of a cocycle Selmer module is a continuous `1`-cocycle when `ρ` realises the
`G`-action on `V`. -/
theorem mem_Z1_of_mem_cocycleSelmerModule {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) {c : G → V}
    (hc : c ∈ cocycleSelmerModule O V ρ X L) : c ∈ Z1 G V := by
  rw [mem_Z1_iff]
  refine ⟨(isLocallyConstant_of_mem_cocycleSelmerModule hc).continuous, fun g h ↦ ?_⟩
  rw [apply_mul_of_mem_cocycleSelmerModule hc g h, hρ g (c h), add_comm]

/-- Conversely, when `V` is discrete, a continuous `1`-cocycle vanishing on `X` and satisfying
every relation in `L` lies in `cocycleSelmerModule O V ρ X L`. -/
theorem mem_cocycleSelmerModule_of_mem_Z1 (O : Type*) [CommSemiring O] [Algebra O A] [Module O V]
    [IsScalarTower O A V] [DiscreteTopology V]
    {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) {c : G → V} (hc : c ∈ Z1 G V)
    (hX : ∀ g ∈ X, c g = 0) (hL : ∀ R ∈ L, Finsupp.linearCombination A c R = 0) :
    c ∈ cocycleSelmerModule O V ρ X L := by
  obtain ⟨hcont, hcoc⟩ := mem_Z1_iff.mp hc
  rw [mem_cocycleSelmerModule_iff]
  refine ⟨(IsLocallyConstant.iff_continuous _).mpr hcont, fun g h ↦ ?_, hX, hL⟩
  rw [hρ g (c h), add_comm, hcoc g h]

end Z1Inclusion

section ClassMap

variable {G : Type*} [Monoid G] [TopologicalSpace G] (O : Type*) [CommSemiring O]
  {A : Type*} [Semiring A] [Algebra O A] (V : Type*) [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DistribMulAction G V]
  [ContinuousSMul G V] [SMulCommClass G O V] [ContinuousConstSMul O V]

/-- The `O`-linear map sending a Selmer cocycle to its cohomology class in `H¹(G, V)`. -/
noncomputable def cocycleSelmerModuleToH1 (ρ : G → A) (X : Set G) (L : Set (G →₀ A))
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) : cocycleSelmerModule O V ρ X L →ₗ[O] H1 G V where
  toFun c := (⟨c.val, mem_Z1_of_mem_cocycleSelmerModule hρ c.property⟩ : Z1 G V)
  map_add' c₁ c₂ := QuotientAddGroup.mk_add _
    (⟨c₁.val, mem_Z1_of_mem_cocycleSelmerModule hρ c₁.property⟩ : Z1 G V)
    (⟨c₂.val, mem_Z1_of_mem_cocycleSelmerModule hρ c₂.property⟩ : Z1 G V)
  map_smul' r c := (H1.smul_mk r ⟨c.val, mem_Z1_of_mem_cocycleSelmerModule hρ c.property⟩).symm

variable {O V}

/-- Evaluation of `cocycleSelmerModuleToH1` on a Selmer cocycle. -/
@[simp]
theorem cocycleSelmerModuleToH1_apply {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (c : cocycleSelmerModule O V ρ X L) :
    cocycleSelmerModuleToH1 O V ρ X L hρ c =
      (⟨c.val, mem_Z1_of_mem_cocycleSelmerModule hρ c.property⟩ : Z1 G V) := by
  rfl

/-- A Selmer cocycle lies in the kernel of `cocycleSelmerModuleToH1` iff it is a coboundary. -/
theorem mem_ker_cocycleSelmerModuleToH1_iff {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (c : cocycleSelmerModule O V ρ X L) :
    c ∈ LinearMap.ker (cocycleSelmerModuleToH1 O V ρ X L hρ) ↔ (c : G → V) ∈ B1 G V := by
  rw [LinearMap.mem_ker, cocycleSelmerModuleToH1_apply, H1pi_eq_zero_iff]

end ClassMap

section Coboundary

variable {G : Type*} [Monoid G] [TopologicalSpace G] (O : Type*) [CommSemiring O]
  {A : Type*} [Semiring A] [Algebra O A] {V : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] [TopologicalSpace V] [DiscreteTopology V] [DistribMulAction G V]
  [ContinuousSMul G V]

/-- When `V` is discrete, `d0 G V v` lies in `cocycleSelmerModule O V ρ X L` if `X` fixes `v` and
every relation in `L` vanishes on `d0 G V v`. -/
theorem d0_mem_cocycleSelmerModule {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) {v : V} (hX : ∀ g ∈ X, g • v = v)
    (hL : ∀ R ∈ L, Finsupp.linearCombination A (d0 G V v) R = 0) :
    d0 G V v ∈ cocycleSelmerModule O V ρ X L :=
  mem_cocycleSelmerModule_of_mem_Z1 O hρ (B1_le_Z1 G V (d0_mem_B1 v))
    (fun g hg ↦ by simp [d0_apply, hX g hg]) hL

variable [SMulCommClass G O V]

/-- The `O`-linear coboundary map `v ↦ d0 G V v` into `cocycleSelmerModule O V ρ X L`. -/
def coboundaryToCocycleSelmerModule (V : Type*) [AddCommGroup V] [Module A V] [Module O V]
    [IsScalarTower O A V] [TopologicalSpace V] [DiscreteTopology V] [DistribMulAction G V]
    [ContinuousSMul G V] [SMulCommClass G O V]
    (ρ : G → A) (X : Set G) (L : Set (G →₀ A))
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0) :
    V →ₗ[O] cocycleSelmerModule O V ρ X L where
  toFun v := ⟨d0 G V v, d0_mem_cocycleSelmerModule O hρ (fun g hg ↦ hX g hg v)
    (fun R hR ↦ hL R hR v)⟩
  map_add' v w := Subtype.ext (map_add (d0 G V) v w)
  map_smul' r v := Subtype.ext <| funext fun g ↦ by
    simp only [d0_apply, RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_sub,
      smul_comm g r v]

/-- Evaluation of `coboundaryToCocycleSelmerModule` as a function `G → V`. -/
@[simp]
theorem coe_coboundaryToCocycleSelmerModule {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0) (v : V) :
    ((coboundaryToCocycleSelmerModule O V ρ X L hρ hX hL v :
      cocycleSelmerModule O V ρ X L) : G → V) = d0 G V v := by
  rfl

/-- An element of `V` lies in `ker coboundaryToCocycleSelmerModule` iff it is `G`-invariant. -/
theorem mem_ker_coboundaryToCocycleSelmerModule_iff {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0) (v : V) :
    v ∈ LinearMap.ker (coboundaryToCocycleSelmerModule O V ρ X L hρ hX hL) ↔
      ∀ g : G, g • v = v := by
  simp [LinearMap.mem_ker, Subtype.ext_iff, funext_iff, sub_eq_zero]

variable [ContinuousConstSMul O V]

/-- The image of `coboundaryToCocycleSelmerModule` is the kernel of `cocycleSelmerModuleToH1`. -/
theorem range_coboundaryToCocycleSelmerModule {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0) :
    LinearMap.range (coboundaryToCocycleSelmerModule O V ρ X L hρ hX hL) =
      LinearMap.ker (cocycleSelmerModuleToH1 O V ρ X L hρ) := by
  ext c
  rw [LinearMap.mem_range, mem_ker_cocycleSelmerModuleToH1_iff, mem_B1_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, fun g ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v, Subtype.ext <| funext fun g ↦ ?_⟩⟩
  · rw [← d0_apply, ← coe_coboundaryToCocycleSelmerModule O hρ hX hL v, hv]
  · rw [coe_coboundaryToCocycleSelmerModule, d0_apply, hv g]

/-- When `X` acts trivially on `V` and every relation in `L` vanishes on coboundaries, any
`1`-cocycle whose cohomology class lies in the image of `cocycleSelmerModuleToH1` belongs to
`cocycleSelmerModule O V ρ X L`. -/
theorem mem_cocycleSelmerModule_of_mem_range_cocycleSelmerModuleToH1 {O : Type*} [CommSemiring O]
    [Algebra O A] [Module O V] [IsScalarTower O A V] [SMulCommClass G O V]
    [ContinuousConstSMul O V] {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0) {z : Z1 G V}
    (hz : (z : H1 G V) ∈ LinearMap.range (cocycleSelmerModuleToH1 O V ρ X L hρ)) :
    (z : G → V) ∈ cocycleSelmerModule O V ρ X L := by
  obtain ⟨c, hc⟩ := hz
  obtain ⟨v, hv⟩ := mem_B1_iff.mp (H1pi_eq_iff.mp hc)
  have hz_eq : (z : G → V) = (c : G → V) + d0 G V (-v) := by
    ext g
    simp [d0_apply, hv g]
  have hd : d0 G V (-v) ∈ cocycleSelmerModule O V ρ X L :=
    d0_mem_cocycleSelmerModule O hρ (fun g hg ↦ hX g hg (-v)) (fun R hR ↦ hL R hR (-v))
  exact hz_eq ▸ add_mem c.property hd

end Coboundary

section Length

variable {G : Type*} [Monoid G] [TopologicalSpace G] (O : Type*) [CommRing O]
  {A : Type*} [Semiring A] [Algebra O A] {V : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] [TopologicalSpace V] [DiscreteTopology V] [DistribMulAction G V]
  [ContinuousSMul G V] [SMulCommClass G O V] [ContinuousConstSMul O V]

/-- **Exact length identity for cocycle Selmer modules.** The `O`-module length of
`cocycleSelmerModule O V ρ X L` equals the length of its image in `H¹(G, V)` plus the length of
`V ⧸ V^G`. -/
theorem length_cocycleSelmerModule_eq_length_range_add {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0) :
    Module.length O (cocycleSelmerModule O V ρ X L) =
      Module.length O (LinearMap.range (cocycleSelmerModuleToH1 O V ρ X L hρ)) +
        Module.length O
          (V ⧸ LinearMap.ker (coboundaryToCocycleSelmerModule O V ρ X L hρ hX hL)) := by
  set f := cocycleSelmerModuleToH1 O V ρ X L hρ
  set δ := coboundaryToCocycleSelmerModule O V ρ X L hρ hX hL
  have h1 : Module.length O (cocycleSelmerModule O V ρ X L) =
      Module.length O (LinearMap.ker f) +
        Module.length O (cocycleSelmerModule O V ρ X L ⧸ LinearMap.ker f) :=
    Module.length_eq_add_of_exact (LinearMap.ker f).subtype (LinearMap.ker f).mkQ
      (Submodule.injective_subtype _) (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have hker : Module.length O (LinearMap.ker f) = Module.length O (V ⧸ LinearMap.ker δ) := by
    rw [← range_coboundaryToCocycleSelmerModule O hρ hX hL]
    exact δ.quotKerEquivRange.symm.length_eq
  rw [h1, hker, f.quotKerEquivRange.length_eq, add_comm]

/-- **Length bound for cohomology submodules inside the Selmer image.** Any `O`-submodule
`H ≤ H¹(G, V)` contained in the image of `cocycleSelmerModuleToH1` satisfies
`len H + len (V ⧸ V^G) ≤ len Sel(ρ, X, L; V)`. -/
theorem length_add_le_length_cocycleSelmerModule {ρ : G → A} {X : Set G} {L : Set (G →₀ A)}
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0)
    {H : Submodule O (H1 G V)}
    (hH : H ≤ LinearMap.range (cocycleSelmerModuleToH1 O V ρ X L hρ)) :
    Module.length O H +
        Module.length O (V ⧸ LinearMap.ker (coboundaryToCocycleSelmerModule O V ρ X L hρ hX hL)) ≤
      Module.length O (cocycleSelmerModule O V ρ X L) := by
  rw [length_cocycleSelmerModule_eq_length_range_add O hρ hX hL]
  exact add_le_add
    (Module.length_le_of_injective (Submodule.inclusion hH) (Submodule.inclusion_injective hH))
    le_rfl

end Length

section UnramifiedImage

variable {G : Type*} [Group G] [TopologicalSpace G] (O : Type*) [CommSemiring O]
  {A : Type*} [Semiring A] [Algebra O A] {V : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] [TopologicalSpace V] [DiscreteTopology V] [DistribMulAction G V]
  [ContinuousSMul G V] [SMulCommClass G O V] [ContinuousConstSMul O V]

/-- **Characterization of the cohomology image of a cocycle Selmer module.** A class `[z]` lies in
the image of `cocycleSelmerModuleToH1` for `X = ⋃ i, I i` (with each `I i` acting trivially on `V`
and `L` vanishing on coboundaries) iff `[z]` is unramified on every `I i` and `z` obeys `L`. -/
theorem H1pi_mem_range_cocycleSelmerModuleToH1_iff {ι : Type*} (I : ι → Subgroup G)
    {ρ : G → A} {L : Set (G →₀ A)} (hρ : ∀ (g : G) (v : V), ρ g • v = g • v)
    (hI : ∀ (i : ι) (g : I i) (v : V), (g : G) • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0) (z : Z1 G V) :
    (z : H1 G V) ∈ LinearMap.range (cocycleSelmerModuleToH1 O V ρ (⋃ i, (I i : Set G)) L hρ) ↔
      (∀ i, explicitRes1 G V (I i) (z : H1 G V) = 0) ∧
        ∀ R ∈ L, Finsupp.linearCombination A (z : G → V) R = 0 := by
  constructor
  · intro hz
    have hmem : (z : G → V) ∈ cocycleSelmerModule O V ρ (⋃ i, (I i : Set G)) L :=
      mem_cocycleSelmerModule_of_mem_range_cocycleSelmerModuleToH1 hρ
        (fun g hg v ↦ by obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg; exact hI i ⟨g, hi⟩ v) hL hz
    exact ⟨fun i ↦ ((I i).explicitRes1_mk_eq_zero_iff_of_smul_eq_self (hI i) z).mpr fun g ↦
        apply_eq_zero_of_mem_cocycleSelmerModule hmem (Set.mem_iUnion.mpr ⟨i, g.property⟩),
      fun R hR ↦ linearCombination_eq_zero_of_mem_cocycleSelmerModule hmem hR⟩
  · rintro ⟨hunram, hrel⟩
    refine ⟨⟨z.val, mem_cocycleSelmerModule_of_mem_Z1 O hρ z.property (fun g hg ↦ ?_) hrel⟩,
      cocycleSelmerModuleToH1_apply hρ _⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    exact ((I i).explicitRes1_mk_eq_zero_iff_of_smul_eq_self (hI i) z).mp (hunram i) ⟨g, hi⟩

end UnramifiedImage

end TauCeti
