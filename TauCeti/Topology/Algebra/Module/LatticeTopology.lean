/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.LinearTopology

import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The lattice topology on a localized module

Let `M` be an `R`-module with a topology and `f : M → V` a localization of `M` at a submonoid
`S` of `R` (`IsLocalizedModule S f`), such as `M → K ⊗[R] M` for a localization `K` of `R` at `S`.
The motivating case is `R = ℤ_ℓ`, `S` the powers of `ℓ` and `K = ℚ_ℓ`: an `ℓ`-adic cohomology
group `A` with its inverse-limit topology, which need be neither Hausdorff nor finitely
generated, and its rationalization `V = A[1/ℓ]`.

Call an `R`-submodule `Ω` of `V` an *open lattice* (`TauCeti.IsOpenLattice S f Ω`) if every vector
has a multiple by an element of `S` in `Ω`, and if for every `s ∈ S` the `m ∈ M` with
`f m / s ∈ Ω` form an open subset of `M`. The open lattices are the basic neighbourhoods of zero
of a group topology on `V`, the *lattice topology* `TauCeti.latticeTopology S f`. In it:

* the open lattices are exactly the open `R`-submodules containing a multiple by `S` of every
  vector (`TauCeti.isOpenLattice_iff`), so the topology is `R`-linear and `f` is continuous;
* for a localization `K` of `R` at `S` in which `R` is a neighbourhood of zero (for instance
  `ℤ_ℓ ⊆ ℚ_ℓ`), `V` is a topological `K`-module (`TauCeti.continuousSMul_latticeTopology`);
* every continuous `R`-linear map from `M` to a topological `K`-module with an `R`-linear topology
  extends uniquely to a continuous `K`-linear map from `V`, provided `0` is a limit of elements of
  `S` in `K` (`TauCeti.existsUnique_continuous_comp_eq_latticeTopology`). Hence the lattice
  topology is the finest `R`-linear topological `K`-module topology on `V` making `f` continuous
  (`TauCeti.latticeTopology_le`).

The image of `M` need not be open in `V`, and `V` need not be Hausdorff. For `M = ∏ ℤ_ℓ` with the
product topology, for instance, `f M` is not open: an open lattice must contain an `ℓ`-power
multiple of each vector, and every open subgroup of `M` contains a coordinate vector `e_m ∉ ℓM`.

## Main definitions

* `TauCeti.IsOpenLattice S f Ω`: the basic neighbourhoods of zero.
* `TauCeti.latticeTopology S f`: the lattice topology on `V`.

## Main results

* `TauCeti.hasBasis_nhds_zero_latticeTopology`, `TauCeti.isTopologicalAddGroup_latticeTopology`,
  `TauCeti.isLinearTopology_latticeTopology`: the contract of `latticeTopology`, to be used in
  place of unfolding the definition.
* `TauCeti.continuous_mk'_latticeTopology`, `TauCeti.continuous_latticeTopology`: the maps
  `m ↦ f m / s` and `f` are continuous.
* `TauCeti.isOpenLattice_iff`: the open lattices are the open `R`-submodules absorbing `V`.
* `TauCeti.continuousSMul_latticeTopology`: `V` is a topological `K`-module.
* `TauCeti.continuous_of_continuous_comp_latticeTopology`: a `K`-linear map out of `V` is
  continuous when its composite with `f` is.
* `TauCeti.existsUnique_continuous_comp_eq_latticeTopology`: the universal property.
* `TauCeti.latticeTopology_le`: the lattice topology is the finest such topology.

## References

* P. Schneider, *Nonarchimedean Functional Analysis*, Springer (2002), §4 (lattices) and §5.E
  (the finest locally convex topology).
-/

public section

open Filter Topology Pointwise

namespace TauCeti

variable {R M V : Type*} [CommRing R] (S : Submonoid R)
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup V] [Module R V] (f : M →ₗ[R] V) [IsLocalizedModule S f]

/-- An `R`-submodule `Ω` of a localization `f : M → V` at `S` is an **open lattice** if every
vector of `V` has a multiple by an element of `S` in `Ω`, and if for every `s ∈ S` the elements `m`
of `M` with `f m / s ∈ Ω` form an open subset of `M`. These are the basic neighbourhoods of zero of
the lattice topology `TauCeti.latticeTopology S f`. -/
structure IsOpenLattice (Ω : Submodule R V) : Prop where
  /-- Every vector has a multiple by an element of `S` in `Ω`. -/
  exists_smul_mem (v : V) : ∃ s : S, s • v ∈ Ω
  /-- For every `s ∈ S`, the `m` with `f m / s ∈ Ω` form an open set. -/
  isOpen_setOf_mk'_mem (s : S) : IsOpen {m : M | IsLocalizedModule.mk' f m s ∈ Ω}

variable {S f}

omit [TopologicalSpace M] in
/-- The `R`-submodule of the `m ∈ M` with `f m / s ∈ Ω`. -/
private def mk'Preimage (Ω : Submodule R V) (s : S) : Submodule R M where
  carrier := {m | IsLocalizedModule.mk' f m s ∈ Ω}
  add_mem' {a b} ha hb := by
    simpa only [Set.mem_ofPred_eq, IsLocalizedModule.mk'_add] using Ω.add_mem ha hb
  zero_mem' := by simp [IsLocalizedModule.mk'_zero]
  smul_mem' r m hm := by
    simpa only [Set.mem_ofPred_eq, IsLocalizedModule.mk'_smul] using Ω.smul_mem r hm

omit [TopologicalSpace M] in
/-- Membership in `t • Ω`, for `t ∈ S`, is membership in `Ω` after division by `t`. -/
private theorem mk'_mem_smul_iff (Ω : Submodule R V) (m : M) (s t : S) :
    IsLocalizedModule.mk' f m s ∈ (t : R) • Ω ↔ IsLocalizedModule.mk' f m (s * t) ∈ Ω := by
  have key : (t : R) • IsLocalizedModule.mk' f m (s * t) = IsLocalizedModule.mk' f m s := by
    rw [← IsLocalizedModule.mk'_smul, ← Submonoid.smul_def, IsLocalizedModule.mk'_cancel_right]
  rw [← key, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
  exact (IsLocalizedModule.smul_inj f t w _).1 h ▸ hw

/-- The whole module is an open lattice. -/
theorem isOpenLattice_top : IsOpenLattice S f ⊤ where
  exists_smul_mem _ := ⟨1, Submodule.mem_top⟩
  isOpen_setOf_mk'_mem _ := by simp

namespace IsOpenLattice

variable {Ω Ω' : Submodule R V}

/-- The intersection of two open lattices is an open lattice. -/
theorem inf (h : IsOpenLattice S f Ω) (h' : IsOpenLattice S f Ω') :
    IsOpenLattice S f (Ω ⊓ Ω') where
  exists_smul_mem v := by
    obtain ⟨s, hs⟩ := h.exists_smul_mem v
    obtain ⟨t, ht⟩ := h'.exists_smul_mem v
    refine ⟨t * s, ?_, ?_⟩
    · rw [mul_smul]
      exact Ω.smul_of_tower_mem t hs
    · rw [mul_comm, mul_smul]
      exact Ω'.smul_of_tower_mem s ht
  isOpen_setOf_mk'_mem s := (h.isOpen_setOf_mk'_mem s).inter (h'.isOpen_setOf_mk'_mem s)

/-- The preimage of an open lattice under `f` is open. -/
theorem isOpen_preimage (h : IsOpenLattice S f Ω) : IsOpen (f ⁻¹' Ω) := by
  have := h.isOpen_setOf_mk'_mem 1
  simp only [IsLocalizedModule.mk'_one] at this
  exact this

/-- A multiple `t • Ω` of an open lattice by an element `t ∈ S` is an open lattice. -/
theorem smul (h : IsOpenLattice S f Ω) (t : S) : IsOpenLattice S f ((t : R) • Ω) where
  exists_smul_mem v := by
    obtain ⟨s, hs⟩ := h.exists_smul_mem v
    refine ⟨t * s, ?_⟩
    rw [mul_smul, Submonoid.smul_def t]
    exact Submodule.smul_mem_pointwise_smul _ _ _ hs
  isOpen_setOf_mk'_mem s := by
    simpa only [mk'_mem_smul_iff] using h.isOpen_setOf_mk'_mem (s * t)

/-- An `R`-submodule containing an open lattice is an open lattice. -/
theorem mono [IsTopologicalAddGroup M] (h : IsOpenLattice S f Ω) (hle : Ω ≤ Ω') :
    IsOpenLattice S f Ω' where
  exists_smul_mem v := (h.exists_smul_mem v).imp fun _ hs ↦ hle hs
  isOpen_setOf_mk'_mem s :=
    Submodule.isOpen_mono (U := mk'Preimage Ω s) (P := mk'Preimage Ω' s) (fun _ hm ↦ hle hm)
      (h.isOpen_setOf_mk'_mem s)

end IsOpenLattice

variable (S f)

/-- **The lattice topology** on a localization `f : M → V` at `S`: the group topology whose basic
neighbourhoods of zero are the open lattices `TauCeti.IsOpenLattice S f`. -/
@[instance_reducible] noncomputable def latticeTopology : TopologicalSpace V :=
  (addGroupFilterBasisOfComm {U | ∃ Ω : Submodule R V, IsOpenLattice S f Ω ∧ (Ω : Set V) = U}
    ⟨_, ⊤, isOpenLattice_top, rfl⟩
    (by
      rintro _ _ ⟨Ω, hΩ, rfl⟩ ⟨Ω', hΩ', rfl⟩
      exact ⟨_, ⟨_, hΩ.inf hΩ', rfl⟩, subset_rfl⟩)
    (by
      rintro _ ⟨Ω, -, rfl⟩
      exact Ω.zero_mem)
    (by
      rintro _ ⟨Ω, hΩ, rfl⟩
      exact ⟨_, ⟨Ω, hΩ, rfl⟩, Set.add_subset_iff.2 fun _ ha _ hb ↦ Ω.add_mem ha hb⟩)
    (by
      rintro _ ⟨Ω, hΩ, rfl⟩
      exact ⟨_, ⟨Ω, hΩ, rfl⟩, fun _ h ↦ Ω.neg_mem h⟩)).topology

/-- The contract of `latticeTopology`: the open lattices are a basis of neighbourhoods of zero.
Consumers should use this rather than unfolding the definition. -/
theorem hasBasis_nhds_zero_latticeTopology :
    (@nhds V (latticeTopology S f) 0).HasBasis (IsOpenLattice S f) fun Ω ↦ (Ω : Set V) :=
  (AddGroupFilterBasis.nhds_zero_hasBasis _).to_hasBasis
    (fun _ ⟨Ω, hΩ, hU⟩ ↦ ⟨Ω, hΩ, hU.subset⟩) fun Ω hΩ ↦ ⟨Ω, ⟨Ω, hΩ, rfl⟩, subset_rfl⟩

/-- `latticeTopology` is a group topology. -/
theorem isTopologicalAddGroup_latticeTopology :
    @IsTopologicalAddGroup V (latticeTopology S f) _ :=
  AddGroupFilterBasis.isTopologicalAddGroup _

/-- `latticeTopology` is `R`-linear: it has a basis of neighbourhoods of zero consisting of
`R`-submodules. -/
theorem isLinearTopology_latticeTopology : @IsLinearTopology R V _ _ _ (latticeTopology S f) :=
  @IsLinearTopology.mk_of_hasBasis R V _ _ _ (latticeTopology S f) _ _ _ _ _ _ _
    (hasBasis_nhds_zero_latticeTopology S f)

/-- For every `s ∈ S`, the map `m ↦ f m / s` from `M` to `V` with the lattice topology is
continuous. -/
theorem continuous_mk'_latticeTopology [IsTopologicalAddGroup M] (s : S) :
    Continuous[_, latticeTopology S f] fun m ↦ IsLocalizedModule.mk' f m s := by
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  let φ : M →+ V :=
    { toFun m := IsLocalizedModule.mk' f m s
      map_zero' := IsLocalizedModule.mk'_zero f s
      map_add' a b := IsLocalizedModule.mk'_add f a b s }
  refine continuous_of_continuousAt_zero φ ?_
  rw [ContinuousAt, map_zero, (hasBasis_nhds_zero_latticeTopology S f).tendsto_right_iff]
  exact fun Ω hΩ ↦ (hΩ.isOpen_setOf_mk'_mem s).mem_nhds (by simp [IsLocalizedModule.mk'_zero])

/-- The localization map `f` is continuous for the lattice topology. -/
theorem continuous_latticeTopology [IsTopologicalAddGroup M] :
    Continuous[_, latticeTopology S f] f := by
  simpa only [IsLocalizedModule.mk'_one] using continuous_mk'_latticeTopology S f 1

/-- **The open lattices are the open submodules absorbing `V`.** An `R`-submodule `Ω` is an
open lattice if and only if every vector has a multiple by an element of `S` in `Ω` and `Ω` is open
for the lattice topology. -/
theorem isOpenLattice_iff [IsTopologicalAddGroup M] {Ω : Submodule R V} :
    IsOpenLattice S f Ω ↔
      (∀ v, ∃ s : S, s • v ∈ Ω) ∧ IsOpen[latticeTopology S f] (Ω : Set V) := by
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  refine ⟨fun h ↦ ⟨h.exists_smul_mem, Ω.toAddSubgroup.isOpen_of_mem_nhds
    ((hasBasis_nhds_zero_latticeTopology S f).mem_of_mem h)⟩, fun ⟨h, hΩ⟩ ↦ ⟨h, fun s ↦ ?_⟩⟩
  exact hΩ.preimage (continuous_mk'_latticeTopology S f s)

section ScalarExtension

variable (K : Type*) [CommRing K] [Algebra R K] [IsLocalization S K] [Module K V]
  [IsScalarTower R K V]

/-- **The lattice topology is a `K`-module topology** for a localization `K` of `R` at `S` in which
the image of `R` is a neighbourhood of zero, such as `ℤ_ℓ ⊆ ℚ_ℓ`. -/
theorem continuousSMul_latticeTopology [TopologicalSpace K] [IsTopologicalRing K]
    (hK : Set.range (algebraMap R K) ∈ 𝓝 (0 : K)) :
    @ContinuousSMul K V _ _ (latticeTopology S f) := by
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  refine ContinuousSMul.of_basis_zero (hasBasis_nhds_zero_latticeTopology S f)
    (fun {Ω} hΩ ↦ ⟨_, hK, Ω, hΩ, ?_⟩) (fun c {Ω} hΩ ↦ ?_) fun v {Ω} hΩ ↦ ?_
  · rintro _ ⟨_, ⟨r, rfl⟩, w, hw, rfl⟩
    simpa only [algebraMap_smul, SetLike.mem_coe] using Ω.smul_mem r hw
  · -- write `c = r / t`; then `c` maps `t • Ω` into `r • Ω ⊆ Ω`
    obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective S c
    refine ⟨_, hΩ.smul t, fun x hx ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    dsimp only
    rw [← algebraMap_smul K (t : R) w, smul_smul, IsLocalization.mk'_spec, algebraMap_smul]
    exact Ω.smul_mem r hw
  · -- if `s • v ∈ Ω`, then every `c ∈ s • R` has `c • v ∈ Ω`
    obtain ⟨s, hs⟩ := hΩ.exists_smul_mem v
    have hu := IsLocalization.map_units K s
    have hφ : Tendsto (fun c : K ↦ ↑hu.unit⁻¹ * c) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)
    filter_upwards [hφ hK] with c ⟨r, hr⟩
    have hc : c = algebraMap R K s * algebraMap R K r := by
      rw [hr, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    rw [hc, mul_comm, mul_smul, algebraMap_smul, algebraMap_smul]
    exact Ω.smul_mem r (by simpa only [Submonoid.smul_def] using hs)

variable {W : Type*} [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

variable [TopologicalSpace K] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul K W]
  [IsLinearTopology R W]

/-- **Continuity criterion for the lattice topology.** A `K`-linear map from `V`, with the lattice
topology, to a topological `K`-module with an `R`-linear topology is continuous as soon as its
composite with `f` is continuous, provided `0` is a limit of elements of `S` in `K`. In particular
the construction is functorial for continuous `R`-linear maps. -/
theorem continuous_of_continuous_comp_latticeTopology (hS : (0 : K) ∈ closure (algebraMap R K '' S))
    (g : V →ₗ[K] W) (hg : Continuous (g ∘ f)) : Continuous[latticeTopology S f, _] g := by
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  refine continuous_of_continuousAt_zero g.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, (hasBasis_nhds_zero_latticeTopology S f).tendsto_iff
    (IsLinearTopology.hasBasis_open_submodule R)]
  intro U hU
  refine ⟨U.comap (g.restrictScalars R), ⟨fun v ↦ ?_, fun s ↦ ?_⟩, fun _ hv ↦ hv⟩
  · -- some `s ∈ S` is so close to `0` in `K` that `s • g v ∈ U`
    have hv : {c : K | c • g v ∈ U} ∈ 𝓝 0 :=
      (continuous_id.smul continuous_const).tendsto' (0 : K) _ (zero_smul K (g v)) |>.eventually
        (hU.mem_nhds U.zero_mem)
    obtain ⟨_, hc, s, hs, rfl⟩ := mem_closure_iff_nhds.1 hS _ hv
    refine ⟨⟨s, hs⟩, ?_⟩
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, Submonoid.mk_smul,
      ← algebraMap_smul K s v, map_smul]
    exact hc
  · -- `f m / s = (1 / s) • f m`
    have key (m : M) : IsLocalizedModule.mk' f m s = IsLocalization.mk' K (1 : R) s • f m := by
      simpa using (IsLocalizedModule.mk'_smul_mk' K (f := f) (1 : R) m s 1).symm
    simp only [Submodule.mem_comap, LinearMap.restrictScalars_apply, key, map_smul]
    exact hU.preimage (continuous_const_smul _ |>.comp hg)

/-- **The universal property of the lattice topology.** Suppose `0` is a limit of elements of `S`
in `K`. Every continuous `R`-linear map `g` from `M` to a topological `K`-module `W` with an
`R`-linear topology extends in exactly one way to a continuous `K`-linear map from `V`, with the
lattice topology. -/
theorem existsUnique_continuous_comp_eq_latticeTopology
    (hS : (0 : K) ∈ closure (algebraMap R K '' S)) (g : M →ₗ[R] W) (hg : Continuous g) :
    letI := latticeTopology S f
    ∃! g' : V →ₗ[K] W, Continuous g' ∧ g'.restrictScalars R ∘ₗ f = g := by
  have hW := (isLocalizedModule_id S W K).map_units
  refine ⟨(IsLocalizedModule.lift S f g hW).extendScalarsOfIsLocalization S K, ⟨?_, ?_⟩, ?_⟩
  · refine continuous_of_continuous_comp_latticeTopology S f K hS _ ?_
    convert hg using 1
    exact congrArg DFunLike.coe (IsLocalizedModule.lift_comp S f g hW)
  · exact IsLocalizedModule.lift_comp S f g hW
  · rintro g' ⟨-, hg'⟩
    exact LinearMap.restrictScalars_injective R
      (IsLocalizedModule.ext S f hW (hg'.trans (IsLocalizedModule.lift_comp S f g hW).symm))

/-- **The lattice topology is the finest** `R`-linear topology on `V` that makes `V` a topological
`K`-module and `f` continuous, when `0` is a limit of elements of `S` in `K`. The lattice topology
has these properties itself (`TauCeti.isLinearTopology_latticeTopology`,
`TauCeti.continuousSMul_latticeTopology`, `TauCeti.continuous_latticeTopology`). -/
theorem latticeTopology_le (hS : (0 : K) ∈ closure (algebraMap R K '' S)) (t : TopologicalSpace V)
    [@IsTopologicalAddGroup V t _] [@ContinuousSMul K V _ _ t] [@IsLinearTopology R V _ _ _ t]
    (hf : Continuous[_, t] f) : latticeTopology S f ≤ t := by
  rw [← continuous_id_iff_le]
  exact continuous_of_continuous_comp_latticeTopology S f K hS (LinearMap.id : V →ₗ[K] V) hf

end ScalarExtension

end TauCeti
