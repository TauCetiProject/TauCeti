/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Cohomology

/-!
# Selmer cocycles normalised at an element without fixed vectors

Let `G` be a topological monoid acting continuously on a discrete `O`-module `V` through
`ρ : G → A`, and `Sel(L) = TauCeti.cocycleSelmerModule O V ρ X L` the module of locally constant
`ρ`-cocycles vanishing on `X` and obeying the relations of `L`. Let `γ ∈ G` be an element for
which `v ↦ γ • v - v` is bijective, for instance an element acting on `V` by a scalar `ζ` with
`ζ - 1` a unit. Write `Sel(L, γ)` for the Selmer module with the relation `Finsupp.single γ 1`,
that is `c(γ) = 0`, added to `L`.

A coboundary `g ↦ g • v - v` vanishing at `γ` has `γ • v - v = 0`, so `v = 0`: the class map
`Sel(L, γ) → H¹(G, V)` is injective. If `X` acts trivially on `V` and the relations of `L`
vanish on coboundaries, a cocycle `c ∈ Sel(L)` minus the coboundary of the solution `v` of
`γ • v - v = c(γ)` lies in `Sel(L, γ)` and has the class of `c`. So both Selmer modules have the
same image in `H¹(G, V)`, every class of that image has exactly one representing cocycle vanishing
at `γ`, and `c ↦ (c - d⁰v, v)` is an `O`-linear equivalence `Sel(L) ≃ Sel(L, γ) × V`.

## Main definitions

* `TauCeti.cocycleSelmerModuleEquivInsertSingleProd`: the equivalence
  `Sel(L) ≃ₗ[O] Sel(L, γ) × V`, whose inverse is `(c', v) ↦ c' + d⁰v`.

## Main results

* `TauCeti.mem_cocycleSelmerModule_insert_single_iff`: membership in `Sel(L, γ)` is membership in
  `Sel(L)` together with `c γ = 0`, the case `R = Finsupp.single γ 1` of
  `TauCeti.mem_cocycleSelmerModule_insert_iff`.
* `TauCeti.cocycleSelmerModuleToH1_insert_single_injective`: if `v ↦ γ • v - v` is injective, the
  class map is injective on `Sel(L, γ)`.
* `TauCeti.sub_d0_mem_cocycleSelmerModule_insert_single`: if `X` acts trivially on `V`, `L`
  vanishes on coboundaries and `γ • v - v = c γ`, then `c - d⁰v ∈ Sel(L, γ)` for `c ∈ Sel(L)`.
* `TauCeti.range_cocycleSelmerModuleToH1_insert_single`: if `v ↦ γ • v - v` is surjective, `X`
  acts trivially on `V` and `L` vanishes on coboundaries, `Sel(L, γ)` and `Sel(L)` have the same
  image in `H¹(G, V)`.
* `TauCeti.length_cocycleSelmerModule_eq_length_insert_single_add`: under the same hypotheses,
  with `v ↦ γ • v - v` bijective, `len Sel(L) = len Sel(L, γ) + len V`.

For `γ` acting by a scalar `ζ` with `ζ - 1` a unit, the bijectivity of `v ↦ γ • v - v` is
`TauCeti.bijective_smul_sub_of_smul_eq`. The relation `Finsupp.single γ 1` is the tie relation
`TauCeti.cocycleTieRelation A γ φ 0` of slope zero.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. 86, Birkhäuser, 1990, 333–400: the Selmer groups of
  cohomology classes to which the Selmer modules of cocycles are compared.
* Selmer modules of cocycles with the relation `c(γ) = 0`, at an element acting by a scalar `ζ`
  with `ζ - 1` a unit, are used in the folder `grh` of https://github.com/lsernau/grh-lean at
  commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

open Function TauCeti.ContCohomology

namespace TauCeti

section Relation

variable {G : Type*} [Mul G] [TopologicalSpace G] {O : Type*} [CommSemiring O] {A : Type*}
  [Semiring A] [Algebra O A] {V : Type*} [AddCommMonoid V] [Module A V] [Module O V]
  [IsScalarTower O A V] {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {c : G → V} {γ : G}

/-- Adding the relation `Finsupp.single γ 1` to `L` adds the condition `c γ = 0`. -/
theorem mem_cocycleSelmerModule_insert_single_iff :
    c ∈ cocycleSelmerModule O V ρ X (insert (Finsupp.single γ 1) L) ↔
      c ∈ cocycleSelmerModule O V ρ X L ∧ c γ = 0 := by
  rw [mem_cocycleSelmerModule_insert_iff, Finsupp.linearCombination_single, one_smul]

end Relation

section ClassMap

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O : Type*} [CommSemiring O]
  {A : Type*} [Semiring A] [Algebra O A] {V : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DistribMulAction G V]
  [ContinuousSMul G V] [SMulCommClass G O V] [ContinuousConstSMul O V]
  {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {γ : G}

/-- **Injectivity of the class map on cocycles vanishing at `γ`.** If `v ↦ γ • v - v` is
injective, a coboundary vanishing at `γ` is zero, so the class map is injective on the Selmer
module with the relation `c γ = 0` added. -/
theorem cocycleSelmerModuleToH1_insert_single_injective (hρ : ∀ (g : G) (v : V), ρ g • v = g • v)
    (hγ : Injective fun v : V ↦ γ • v - v) :
    Injective (cocycleSelmerModuleToH1 O V ρ X (insert (Finsupp.single γ 1) L) hρ) := by
  intro c₁ c₂ h
  rw [cocycleSelmerModuleToH1_apply, cocycleSelmerModuleToH1_apply, H1pi_eq_iff] at h
  obtain ⟨v, hv⟩ := mem_B1_iff.1 h
  have h₁ := (mem_cocycleSelmerModule_insert_single_iff.1 c₁.property).2
  have h₂ := (mem_cocycleSelmerModule_insert_single_iff.1 c₂.property).2
  have hv₀ : v = 0 := hγ <| by simpa [h₁, h₂] using hv γ
  ext g
  exact sub_eq_zero.1 (by simpa [hv₀] using (hv g).symm)

end ClassMap

section Normalization

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O : Type*} [CommSemiring O]
  {A : Type*} [Semiring A] [Algebra O A] {V : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] [TopologicalSpace V] [DiscreteTopology V] [DistribMulAction G V]
  [ContinuousSMul G V] {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {γ : G}

/-- **Normalising a cocycle at `γ`.** If `X` acts trivially on `V`, the relations of `L` vanish
on coboundaries and `γ • v - v = c γ`, then subtracting the coboundary of `v` from `c ∈ Sel(L)`
gives a cocycle of `Sel(L)` vanishing at `γ`. -/
theorem sub_d0_mem_cocycleSelmerModule_insert_single (hρ : ∀ (g : G) (v : V), ρ g • v = g • v)
    (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0) {v : V} {c : G → V}
    (hc : c ∈ cocycleSelmerModule O V ρ X L) (hv : γ • v - v = c γ) :
    c - d0 G V v ∈ cocycleSelmerModule O V ρ X (insert (Finsupp.single γ 1) L) := by
  refine mem_cocycleSelmerModule_insert_single_iff.2 ⟨?_, ?_⟩
  · -- `O` is only a semiring, so subtract by adding the coboundary of `-v`
    rw [sub_eq_add_neg, ← map_neg]
    exact add_mem hc (d0_mem_cocycleSelmerModule O hρ (fun g hg ↦ hX g hg (-v))
      fun R hR ↦ hL R hR (-v))
  · rw [Pi.sub_apply, d0_apply, hv, sub_self]

variable [SMulCommClass G O V]

/-- **The same classes.** If `v ↦ γ • v - v` is surjective, `X` acts trivially on `V` and the
relations of `L` vanish on coboundaries, then the Selmer module with the relation `c γ = 0` added
has the same image in `H¹(G, V)` as the Selmer module of `L`. -/
theorem range_cocycleSelmerModuleToH1_insert_single [ContinuousConstSMul O V]
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0)
    (hγ : Surjective fun v : V ↦ γ • v - v) :
    LinearMap.range (cocycleSelmerModuleToH1 O V ρ X (insert (Finsupp.single γ 1) L) hρ) =
      LinearMap.range (cocycleSelmerModuleToH1 O V ρ X L hρ) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    -- the class of a cocycle does not depend on the Selmer module it is taken in
    exact ⟨⟨c, cocycleSelmerModule_anti subset_rfl (Set.subset_insert _ _) c.property⟩,
      (cocycleSelmerModuleToH1_apply hρ _).trans (cocycleSelmerModuleToH1_apply hρ c).symm⟩
  · rintro _ ⟨c, rfl⟩
    obtain ⟨v, hv⟩ := hγ ((c : G → V) γ)
    refine ⟨⟨_, sub_d0_mem_cocycleSelmerModule_insert_single hρ hX hL c.property hv⟩, ?_⟩
    rw [cocycleSelmerModuleToH1_apply, cocycleSelmerModuleToH1_apply, H1pi_eq_iff]
    simpa using neg_mem (d0_mem_B1 (G := G) v)

/-- The map `(c', v) ↦ c' + d⁰v` from `Sel(L, γ) × V` to `Sel(L)` is bijective when
`v ↦ γ • v - v` is. -/
private theorem bijective_inclusion_coprod_coboundary (hρ : ∀ (g : G) (v : V), ρ g • v = g • v)
    (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0)
    (hγ : Bijective fun v : V ↦ γ • v - v) :
    Bijective ((Submodule.inclusion (cocycleSelmerModule_anti (O := O) (V := V) (ρ := ρ)
      subset_rfl (Set.subset_insert (Finsupp.single γ 1) L))).coprod
        (coboundaryToCocycleSelmerModule O V ρ X L hρ hX hL)) := by
  refine ⟨fun ⟨c, v⟩ ⟨c', v'⟩ h ↦ ?_, fun c ↦ ?_⟩
  · have h' := congrArg (fun x : cocycleSelmerModule O V ρ X L ↦ (x : G → V)) h
    simp only [LinearMap.coprod_apply, Submodule.coe_add, Submodule.coe_inclusion,
      coe_coboundaryToCocycleSelmerModule] at h'
    have hc := (mem_cocycleSelmerModule_insert_single_iff.1 c.property).2
    have hc' := (mem_cocycleSelmerModule_insert_single_iff.1 c'.property).2
    have hv : v = v' := hγ.1 <| by simpa [hc, hc'] using congrFun h' γ
    subst hv
    exact Prod.ext (Subtype.ext (add_right_cancel h')) rfl
  · obtain ⟨v, hv⟩ := hγ.2 ((c : G → V) γ)
    refine ⟨(⟨_, sub_d0_mem_cocycleSelmerModule_insert_single hρ hX hL c.property hv⟩, v),
      Subtype.ext ?_⟩
    simp only [LinearMap.coprod_apply, Submodule.coe_add, Submodule.coe_inclusion,
      coe_coboundaryToCocycleSelmerModule, sub_add_cancel]

/-- **Cocycles normalised at `γ`.** If `v ↦ γ • v - v` is bijective, `X` acts trivially on `V`
and the relations of `L` vanish on coboundaries, then every `c ∈ Sel(L)` is uniquely `c' + d⁰v`
with `c'` vanishing at `γ`, namely for the solution `v` of `γ • v - v = c γ`: the map
`c ↦ (c - d⁰v, v)` is an `O`-linear equivalence from `Sel(L)` to `Sel(L, γ) × V`, where `Sel(L, γ)`
is the Selmer module with the relation `Finsupp.single γ 1` added. -/
noncomputable def cocycleSelmerModuleEquivInsertSingleProd
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0)
    (hγ : Bijective fun v : V ↦ γ • v - v) :
    cocycleSelmerModule O V ρ X L ≃ₗ[O]
      cocycleSelmerModule O V ρ X (insert (Finsupp.single γ 1) L) × V :=
  (LinearEquiv.ofBijective _ (bijective_inclusion_coprod_coboundary hρ hX hL hγ)).symm

variable (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
  (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0)
  (hγ : Bijective fun v : V ↦ γ • v - v)

/-- The inverse of `TauCeti.cocycleSelmerModuleEquivInsertSingleProd` sends `(c', v)` to
`c' + d⁰v`. -/
@[simp]
theorem coe_cocycleSelmerModuleEquivInsertSingleProd_symm_apply
    (p : cocycleSelmerModule O V ρ X (insert (Finsupp.single γ 1) L) × V) :
    ((cocycleSelmerModuleEquivInsertSingleProd hρ hX hL hγ).symm p : G → V) =
      p.1 + d0 G V p.2 := by
  simp [cocycleSelmerModuleEquivInsertSingleProd]

/-- The first component of `TauCeti.cocycleSelmerModuleEquivInsertSingleProd` is `c` minus the
coboundary of the second. -/
theorem coe_fst_cocycleSelmerModuleEquivInsertSingleProd_apply
    (c : cocycleSelmerModule O V ρ X L) :
    ((cocycleSelmerModuleEquivInsertSingleProd hρ hX hL hγ c).1 : G → V) =
      c - d0 G V (cocycleSelmerModuleEquivInsertSingleProd hρ hX hL hγ c).2 := by
  rw [eq_sub_iff_add_eq, ← coe_cocycleSelmerModuleEquivInsertSingleProd_symm_apply hρ hX hL hγ,
    LinearEquiv.symm_apply_apply]

/-- The second component `v` of `TauCeti.cocycleSelmerModuleEquivInsertSingleProd` at `c` solves
`γ • v - v = c γ`. -/
theorem smul_sub_snd_cocycleSelmerModuleEquivInsertSingleProd_apply
    (c : cocycleSelmerModule O V ρ X L) :
    γ • (cocycleSelmerModuleEquivInsertSingleProd hρ hX hL hγ c).2 -
        (cocycleSelmerModuleEquivInsertSingleProd hρ hX hL hγ c).2 = (c : G → V) γ := by
  have h₀ := (mem_cocycleSelmerModule_insert_single_iff.1
    (cocycleSelmerModuleEquivInsertSingleProd hρ hX hL hγ c).1.property).2
  have h := congrFun (coe_fst_cocycleSelmerModuleEquivInsertSingleProd_apply hρ hX hL hγ c) γ
  rw [h₀, Pi.sub_apply, d0_apply] at h
  exact (sub_eq_zero.1 h.symm).symm

end Normalization

section Length

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O : Type*} [CommRing O]
  {A : Type*} [Semiring A] [Algebra O A] {V : Type*} [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] [TopologicalSpace V] [DiscreteTopology V] [DistribMulAction G V]
  [ContinuousSMul G V] [SMulCommClass G O V] {ρ : G → A} {X : Set G} {L : Set (G →₀ A)} {γ : G}

/-- **Length of the Selmer module normalised at `γ`.** If `v ↦ γ • v - v` is bijective, `X` acts
trivially on `V` and the relations of `L` vanish on coboundaries, then adding the relation
`c γ = 0` lowers the length of the Selmer module by the length of `V`. -/
theorem length_cocycleSelmerModule_eq_length_insert_single_add
    (hρ : ∀ (g : G) (v : V), ρ g • v = g • v) (hX : ∀ g ∈ X, ∀ v : V, g • v = v)
    (hL : ∀ R ∈ L, ∀ v : V, Finsupp.linearCombination A (d0 G V v) R = 0)
    (hγ : Bijective fun v : V ↦ γ • v - v) :
    Module.length O (cocycleSelmerModule O V ρ X L) =
      Module.length O (cocycleSelmerModule O V ρ X (insert (Finsupp.single γ 1) L)) +
        Module.length O V := by
  rw [(cocycleSelmerModuleEquivInsertSingleProd hρ hX hL hγ).length_eq, Module.length_prod]

end Length

end TauCeti
