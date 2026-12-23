/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.LinearTopology
public import TauCeti.Algebra.Module.LocalizedModule.Mk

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
  `S` in `K` (`TauCeti.existsUnique_continuous_comp_eq_latticeTopology`). Hence, under the same
  hypothesis, the lattice topology is finer than every `R`-linear topological `K`-module topology
  on `V` making `f` continuous (`TauCeti.latticeTopology_le`). When moreover `K` is a topological
  ring in which `R` is a neighbourhood of zero (as for `ℤ_ℓ ⊆ ℚ_ℓ`), the lattice topology is itself
  such a topology, hence the finest one.

The image of `M` need not be open in `V`, and `V` need not be Hausdorff. For `M = ∏_{i ∈ I} ℤ_ℓ`
with `I` infinite and the product topology, for instance, `f M` contains no open lattice, so it is
not open. Indeed, if `Ω ⊆ f M` were an open lattice, the open set `{m | f m / ℓ ∈ Ω}`
(`TauCeti.IsOpenLattice.isOpen_setOf_mk'_mem`) would be a neighbourhood of zero, hence contain a
coordinate vector `e_i`. Then `f e_i / ℓ ∈ f M`, so `e_i ∈ ℓM` because `M` is torsion-free, which
is false. If instead the multiples `s • M` for `s ∈ S` are open in `M`, as for the `S`-adic
topology, then `f M` is an open lattice (`TauCeti.isOpenLattice_range`), hence open
(`TauCeti.isOpen_range_latticeTopology`), and the `s • f M` form a basis of neighbourhoods of zero
when the `s • M` do (`Filter.HasBasis.nhds_zero_latticeTopology_smul_range`).

## Main definitions

* `TauCeti.IsOpenLattice S f Ω`: the basic neighbourhoods of zero.
* `TauCeti.latticeTopology S f`: the lattice topology on `V`.

## Main results

* `TauCeti.isOpenLattice_range`, `TauCeti.isOpen_range_latticeTopology`: the image of `M` is an
  open lattice, hence open, when the multiples `s • M` are open.
* `Filter.HasBasis.nhds_zero_latticeTopology_smul_range`: if the `s • M` are a basis of
  neighbourhoods of zero in `M`, then the `s • f(M)` are one in `V`.
* `TauCeti.hasBasis_nhds_zero_latticeTopology`, `TauCeti.isTopologicalAddGroup_latticeTopology`,
  `TauCeti.isLinearTopology_latticeTopology`: the contract of `latticeTopology`, to be used in
  place of unfolding the definition.
* `TauCeti.continuous_mk'_latticeTopology`, `TauCeti.continuous_latticeTopology`: the maps
  `m ↦ f m / s` and `f` are continuous.
* `TauCeti.IsOpenLattice.isOpen`: an open lattice is open for the lattice topology.
* `TauCeti.isOpenLattice_iff`: the open lattices are the open `R`-submodules absorbing `V`.
* `TauCeti.continuousSMul_latticeTopology`: `V` is a topological `K`-module.
* `TauCeti.continuous_of_continuous_comp_latticeTopology`: a `K`-linear map out of `V` is
  continuous when its composite with `f` is.
* `TauCeti.existsUnique_continuous_comp_eq_latticeTopology`: the universal property.
* `TauCeti.latticeTopology_le`: the lattice topology is finer than every such topology.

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
    simpa only [IsLocalizedModule.mk'_mem_smul_submodule_iff] using h.isOpen_setOf_mk'_mem (s * t)

/-- For an open lattice `Ω` and `s ∈ S`, the preimage of `Ω` under `m ↦ f m / s` is open. -/
theorem isOpen_comap_mk'LinearMap (h : IsOpenLattice S f Ω) (s : S) :
    IsOpen (Ω.comap (IsLocalizedModule.mk'LinearMap f s) : Set M) := by
  rw [IsLocalizedModule.coe_comap_mk'LinearMap]
  exact h.isOpen_setOf_mk'_mem s

/-- An `R`-submodule containing an open lattice is an open lattice. -/
theorem mono [SeparatelyContinuousAdd M] (h : IsOpenLattice S f Ω) (hle : Ω ≤ Ω') :
    IsOpenLattice S f Ω' where
  exists_smul_mem v := (h.exists_smul_mem v).imp fun _ hs ↦ hle hs
  isOpen_setOf_mk'_mem s := by
    rw [← IsLocalizedModule.coe_comap_mk'LinearMap]
    exact AddSubgroup.isOpen_mono (Submodule.toAddSubgroup_mono (Submodule.comap_mono hle))
      (h.isOpen_comap_mk'LinearMap s)

end IsOpenLattice

/-- **The image of `M` is an open lattice** in its localization `f : M → V` at `S`, provided the
multiples `s • M` for `s ∈ S` are open in `M` (for instance for the `S`-adic topology). -/
theorem isOpenLattice_range [SeparatelyContinuousAdd M]
    (hM : ∀ s : S, IsOpen ((Ideal.span {(s : R)} • ⊤ : Submodule R M) : Set M)) :
    IsOpenLattice S f (LinearMap.range f) where
  exists_smul_mem v := by
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S f v
    exact ⟨s, IsLocalizedModule.mk'_cancel' f m s ▸ LinearMap.mem_range_self f m⟩
  isOpen_setOf_mk'_mem s := by
    -- the submodule `{m | f m / s ∈ f M}` contains `s • M`, since `f (s • m) / s = f m`
    rw [← IsLocalizedModule.coe_comap_mk'LinearMap]
    refine AddSubgroup.isOpen_mono (H₁ := (Ideal.span {(s : R)} • ⊤ : Submodule R M).toAddSubgroup)
      (H₂ := ((LinearMap.range f).comap (IsLocalizedModule.mk'LinearMap f s)).toAddSubgroup)
      (Submodule.toAddSubgroup_mono (Submodule.smul_le.2 fun r hr m _ ↦ ?_)) (hM s)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [Submodule.mem_comap, IsLocalizedModule.mk'LinearMap_apply, mul_smul, ← Submonoid.smul_def,
      IsLocalizedModule.mk'_smul, IsLocalizedModule.mk'_cancel]
    exact (LinearMap.range f).smul_mem a (LinearMap.mem_range_self f m)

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

variable {S f} in
/-- An open lattice is open for the lattice topology. No continuity assumption on `M` is needed. -/
theorem IsOpenLattice.isOpen {Ω : Submodule R V} (h : IsOpenLattice S f Ω) :
    IsOpen[latticeTopology S f] (Ω : Set V) :=
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  Ω.toAddSubgroup.isOpen_of_mem_nhds ((hasBasis_nhds_zero_latticeTopology S f).mem_of_mem h)

/-- For every `s ∈ S`, the map `m ↦ f m / s` from `M` to `V` with the lattice topology is
continuous. -/
theorem continuous_mk'_latticeTopology [IsTopologicalAddGroup M] (s : S) :
    Continuous[_, latticeTopology S f] fun m ↦ IsLocalizedModule.mk' f m s := by
  let _ := latticeTopology S f
  have := isTopologicalAddGroup_latticeTopology S f
  rw [show (fun m ↦ IsLocalizedModule.mk' f m s) = IsLocalizedModule.mk'LinearMap f s from
    funext fun m ↦ (IsLocalizedModule.mk'LinearMap_apply f s m).symm]
  refine continuous_of_continuousAt_zero (IsLocalizedModule.mk'LinearMap f s) ?_
  rw [ContinuousAt, map_zero, (hasBasis_nhds_zero_latticeTopology S f).tendsto_right_iff]
  exact fun Ω hΩ ↦ (hΩ.isOpen_comap_mk'LinearMap s).mem_nhds (by simp)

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
  refine ⟨fun h ↦ ⟨h.exists_smul_mem, h.isOpen⟩, fun ⟨h, hΩ⟩ ↦ ⟨h, fun s ↦ ?_⟩⟩
  exact hΩ.preimage (continuous_mk'_latticeTopology S f s)

section Adic

variable {S f} [SeparatelyContinuousAdd M]

/-- **The image of `M` is open** in its localization `f : M → V` at `S` with the lattice topology,
provided the multiples `s • M` for `s ∈ S` are open in `M` (for instance for the `S`-adic
topology). -/
theorem isOpen_range_latticeTopology
    (hM : ∀ s : S, IsOpen ((Ideal.span {(s : R)} • ⊤ : Submodule R M) : Set M)) :
    IsOpen[latticeTopology S f] (Set.range f) := by
  rw [← LinearMap.coe_range]
  exact (isOpenLattice_range hM).isOpen

/-- **The lattice topology of an adic module.** If the submodules `s • M` with `s ∈ S` form a
basis of neighbourhoods of zero in `M`, as for the `S`-adic topology, then the submodules
`s • f(M)` form a basis of neighbourhoods of zero in the localization `V` with the lattice
topology. -/
theorem _root_.Filter.HasBasis.nhds_zero_latticeTopology_smul_range
    (hM : (𝓝 (0 : M)).HasBasis (fun _ : S ↦ True) fun s ↦ ((s : R) • ⊤ : Submodule R M)) :
    (@nhds V (latticeTopology S f) 0).HasBasis (fun _ : S ↦ True)
      fun s ↦ ((s : R) • LinearMap.range f : Submodule R V) := by
  have hOpen (s : S) : IsOpen ((Ideal.span {(s : R)} • ⊤ : Submodule R M) : Set M) := by
    rw [Submodule.ideal_span_singleton_smul]
    exact AddSubgroup.isOpen_of_mem_nhds (((s : R) • ⊤ : Submodule R M).toAddSubgroup)
      (hM.mem_of_mem trivial)
  refine (hasBasis_nhds_zero_latticeTopology S f).to_hasBasis (fun Ω hΩ ↦ ?_)
    fun s _ ↦ ⟨_, (isOpenLattice_range hOpen).smul s, subset_rfl⟩
  -- the open preimage `f⁻¹(Ω)` contains some `s • M`, so `Ω` contains `s • f(M)`
  obtain ⟨s, -, hs⟩ := hM.mem_iff.1 (hΩ.isOpen_preimage.mem_nhds (by simp))
  refine ⟨s, trivial, ?_⟩
  rw [LinearMap.range_eq_map, ← Submodule.map_pointwise_smul]
  exact Submodule.map_le_iff_le_comap.2 hs

end Adic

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
composite with `f` is continuous, provided `0` is a limit of elements of `S` in `K`. -/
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

/-- **The lattice topology is finer** than every `R`-linear topology `t` on `V` that makes `V` a
topological `K`-module and `f` continuous, when `0` is a limit of elements of `S` in `K`. If
moreover `K` is a topological ring in which the image of `R` is a neighbourhood of zero, then the
lattice topology has these properties itself (`TauCeti.isLinearTopology_latticeTopology`,
`TauCeti.continuousSMul_latticeTopology`, `TauCeti.continuous_latticeTopology`), so it is the finest
such topology. -/
theorem latticeTopology_le (hS : (0 : K) ∈ closure (algebraMap R K '' S)) (t : TopologicalSpace V)
    [@IsTopologicalAddGroup V t _] [@ContinuousSMul K V _ _ t] [@IsLinearTopology R V _ _ _ t]
    (hf : Continuous[_, t] f) : latticeTopology S f ≤ t := by
  rw [← continuous_id_iff_le]
  exact continuous_of_continuous_comp_latticeTopology S f K hS (LinearMap.id : V →ₗ[K] V) hf

end ScalarExtension

end TauCeti
