/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Algebra.Group.Submonoid.Units

/-!
# Separation, neighbourhoods, σ-compactness, countability and connectedness in a group of units

The units `Mˣ` of a topological monoid `M` carry the topology induced by `u ↦ (u, u⁻¹)`.  This
file records consequences of that definition.

* The units of a `T₁` monoid form a `T₁` space, without a continuity assumption on multiplication.
* Inversion on `Mˣ` is continuous for any topology on `M`: its coordinates in `M × Mᵐᵒᵖ` are
  `u ↦ u⁻¹` and `u ↦ u`. Mathlib obtains this only through `Units.instIsTopologicalGroup`, which
  needs continuous multiplication on `M`.
* `Units.continuous_conj_apply` gives continuity of conjugation of a fixed element by a
  variable unit when multiplication is continuous.
* The neighbourhood filter of a unit `u` is the meet of the pullbacks of the neighbourhood filters
  of `u` and of `u⁻¹` along the coercion and the inverse coercion.  Concretely, a set is a
  neighbourhood of `u` in `Mˣ` exactly when it contains every unit `v` with `v` in a prescribed
  neighbourhood of `u` and `v⁻¹` in a prescribed neighbourhood of `u⁻¹`.
* In a `T₁` monoid with continuous multiplication, `u ↦ (u, u⁻¹)` is a closed embedding, so the
  units of a σ-compact monoid are σ-compact and the units of a Polish monoid are Polish.
* Since `u ↦ (u, u⁻¹)` is an embedding, the units of a second-countable monoid are second
  countable.
* In a group with zero with continuous inversion away from zero, the coercion `G₀ˣ → G₀` is a
  topological embedding, so a preconnected set of nonzero elements pulls back to a preconnected
  set of units. Mathlib's homeomorphism `unitsHomeomorphNeZero` onto the nonzero elements and its
  inverse leave values unchanged.
* Whenever `Units.val : Mˣ → M` is a topological embedding onto `{m : M | IsUnit m}`, the set of
  units is path-connected if and only if the topological group `Mˣ` is.
* A homomorphism from a group with continuous inversion into `Mˣ` is continuous exactly when its
  values in `M` are, since its inverses are its values at inverses. With `Units.instContinuousInv`
  this applies to homomorphisms out of `Mˣ` for any topological monoid `M`, for instance out of
  `GL n R` for a commutative semiring `R` with an arbitrary topology.
* The isomorphism `ContinuousMulEquiv.piUnits : (Π i, M i)ˣ ≃ₜ* Π i, (M i)ˣ` acts on values.

## Main results

* `Units.instT1Space`: the `T₁` separation property for units.
* `Units.instContinuousInv`: inversion on `Mˣ` is continuous.
* `Units.nhds_eq_comap_inf`: the neighbourhood filter of a unit.
* `Units.mem_nhds_iff`: the resulting membership criterion for neighbourhoods of a unit.
* `Units.instSigmaCompactSpace`: the units of a σ-compact monoid are σ-compact.
* `Units.instSecondCountableTopology`: the units of a second-countable monoid are second
  countable.
* `Units.instPolishSpace`: the units of a Polish monoid with continuous multiplication are Polish.
* `Submonoid.isHomeomorph_unitsEquivUnitsType`: the group of the units of `M` that lie in a
  submonoid `S` with their inverse is homeomorphic to `Sˣ`.
* `Submonoid.isClosed_units`: the units of a closed submonoid are closed in the group of units.
* `Submonoid.isClosed_units_centralizer`: the units of the centralizer of a set in a Hausdorff
  monoid form a closed subgroup.
* `IsPreconnected.preimage_units_val`: preconnected sets of nonzero elements pull back to
  preconnected sets of units.
* `val_unitsHomeomorphNeZero_apply`, `val_unitsHomeomorphNeZero_symm_apply`: the evaluation
  lemmas of Mathlib's homeomorphism `unitsHomeomorphNeZero` between the units and the nonzero
  elements, and of its inverse.
* `Topology.IsEmbedding.isPathConnected_isUnit_iff`: when `Units.val : Mˣ → M` is an embedding,
  `{m : M | IsUnit m}` is path-connected if and only if `Mˣ` is.
* `MonoidHom.continuous_iff_continuous_val`, `MonoidHom.continuous_iff_continuous_val_subgroup`:
  continuity of a homomorphism into the units, or into a subgroup of them.
* `ContinuousMulEquiv.val_piUnits_apply`, `ContinuousMulEquiv.val_piUnits_symm_apply`: the
  evaluation lemmas of `ContinuousMulEquiv.piUnits` and its inverse.
-/

public section

open Filter Topology

namespace Units

variable {M : Type*} [Monoid M] [TopologicalSpace M]

/-- The units of a `T₁` monoid form a `T₁` space. -/
@[to_additive /-- The additive units of a `T₁` additive monoid form a `T₁` space. -/]
instance instT1Space [T1Space M] : T1Space Mˣ :=
  t1Space_of_injective_of_continuous val_injective continuous_val

/-- **Inversion on the units is continuous**, for any topology on the monoid: the coordinates of
`u ↦ u⁻¹` in `M × Mᵐᵒᵖ` are `u ↦ u⁻¹` and `u ↦ u`. -/
@[to_additive /-- **Negation on the additive units is continuous**, for any topology on the
additive monoid: the coordinates of `u ↦ -u` are `u ↦ -u` and `u ↦ u`. -/]
instance instContinuousInv : ContinuousInv Mˣ where
  continuous_inv := Units.continuous_iff.2 ⟨continuous_coe_inv, continuous_val⟩

/-- **The neighbourhood filter of a unit** is the meet of the pullbacks of the neighbourhood
filters of the unit and of its inverse along the two coercions to `M`. -/
@[to_additive /-- **The neighbourhood filter of an additive unit** is the meet of the pullbacks of
the neighbourhood filters of the additive unit and of its negation along the two coercions to
`M`. -/]
theorem nhds_eq_comap_inf (u : Mˣ) :
    𝓝 u = (𝓝 (u : M)).comap val ⊓ (𝓝 (↑u⁻¹ : M)).comap (fun v : Mˣ ↦ (↑v⁻¹ : M)) := by
  have h := @nhds_inf Mˣ (.induced (val : Mˣ → M) ‹_›) (.induced (fun v : Mˣ ↦ (↑v⁻¹ : M)) ‹_›) u
  rwa [nhds_induced, nhds_induced, ← topology_eq_inf] at h

/-- **Neighbourhoods of a unit.**  A set is a neighbourhood of `u` in `Mˣ` exactly when it contains
every unit `v` with `v` in a prescribed neighbourhood of `u` and `v⁻¹` in a prescribed
neighbourhood of `u⁻¹`. -/
@[to_additive /-- **Neighbourhoods of an additive unit.**  A set is a neighbourhood of `u` in
`AddUnits M` exactly when it contains every additive unit `v` with `v` in a prescribed
neighbourhood of `u` and `-v` in a prescribed neighbourhood of `-u`. -/]
theorem mem_nhds_iff {u : Mˣ} {s : Set Mˣ} :
    s ∈ 𝓝 u ↔ ∃ t ∈ 𝓝 (u : M), ∃ t' ∈ 𝓝 (↑u⁻¹ : M),
      ∀ v : Mˣ, (v : M) ∈ t → (↑v⁻¹ : M) ∈ t' → v ∈ s := by
  simp only [nhds_eq_comap_inf, mem_inf_iff_superset, mem_comap]
  constructor
  · rintro ⟨_, ⟨t, ht, hts⟩, _, ⟨t', ht', hts'⟩, h⟩
    exact ⟨t, ht, t', ht', fun v hv hv' ↦ h ⟨hts hv, hts' hv'⟩⟩
  · rintro ⟨t, ht, t', ht', h⟩
    exact ⟨_, ⟨t, ht, subset_rfl⟩, _, ⟨t', ht', subset_rfl⟩, fun v hv ↦ h v hv.1 hv.2⟩

/-- **The units of a σ-compact monoid are σ-compact.** In a `T₁` monoid with continuous
multiplication, `u ↦ (u, u⁻¹)` is a closed embedding of `Mˣ` into the σ-compact space `M × M`. -/
@[to_additive /-- The additive units of a σ-compact additive monoid are σ-compact. -/]
instance instSigmaCompactSpace [T1Space M] [ContinuousMul M] [SigmaCompactSpace M] :
    SigmaCompactSpace Mˣ :=
  ((Homeomorph.refl M).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
    isClosedEmbedding_embedProduct |>.sigmaCompactSpace

/-- **The units of a second-countable monoid are second countable.** The map `u ↦ (u, u⁻¹)` is an
embedding of `Mˣ` into `M × Mᵐᵒᵖ`, which is homeomorphic to the second-countable space `M × M`. -/
@[to_additive /-- The additive units of a second-countable additive monoid are second
countable. -/]
instance instSecondCountableTopology [SecondCountableTopology M] : SecondCountableTopology Mˣ :=
  ((Homeomorph.refl M).prodCongr MulOpposite.opHomeomorph.symm).isEmbedding.comp
    isEmbedding_embedProduct |>.secondCountableTopology

/-- **The units of a Polish monoid form a Polish space.** In a Polish monoid with continuous
multiplication, `u ↦ (u, u⁻¹)` is a closed embedding of `Mˣ` into the Polish space `M × M`. -/
@[to_additive /-- The additive units of a Polish additive monoid with continuous addition form a
Polish space. -/]
instance instPolishSpace [ContinuousMul M] [PolishSpace M] : PolishSpace Mˣ :=
  ((Homeomorph.refl M).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
    isClosedEmbedding_embedProduct |>.polishSpace

/-- Conjugation of a fixed element depends continuously on the unit. -/
theorem continuous_conj_apply [ContinuousMul M] (y : M) :
    Continuous fun a : Mˣ ↦ a.val * y * ↑(a⁻¹) :=
  (continuous_val.mul continuous_const).mul continuous_coe_inv

end Units

/-- **Continuity into the units of a topological monoid**: a homomorphism from a group with
continuous inversion into `Mˣ` is continuous for the units topology exactly when its values in `M`
are continuous, since `ρ(g)⁻¹ = ρ(g⁻¹)`. -/
@[to_additive /-- **Continuity into the additive units of a topological additive monoid**: a
homomorphism from an additive group with continuous negation into `AddUnits M` is continuous
exactly when its values in `M` are continuous, since `-ρ(g) = ρ(-g)`. -/]
theorem MonoidHom.continuous_iff_continuous_val {G M : Type*} [Group G] [TopologicalSpace G]
    [ContinuousInv G] [Monoid M] [TopologicalSpace M] (ρ : G →* Mˣ) :
    Continuous ρ ↔ Continuous fun g => (ρ g : M) := by
  refine ⟨fun h => Units.continuous_val.comp h, fun h => Units.continuous_iff.2 ⟨h, ?_⟩⟩
  exact (h.comp continuous_inv).congr fun g => by rw [Function.comp_apply, map_inv]

/-- A homomorphism into a subgroup `H ≤ Mˣ` is continuous exactly when its values in `M` are. -/
theorem MonoidHom.continuous_iff_continuous_val_subgroup {G M : Type*} [Group G]
    [TopologicalSpace G] [ContinuousInv G] [Monoid M] [TopologicalSpace M] {H : Subgroup Mˣ}
    (ρ : G →* H) : Continuous ρ ↔ Continuous fun g => ((ρ g : Mˣ) : M) :=
  continuous_induced_rng.trans (H.subtype.comp ρ).continuous_iff_continuous_val

/-- **Preconnected sets of nonzero elements pull back to preconnected sets of units.**  In a group
with zero whose inversion is continuous away from zero, the coercion from the units is a
topological embedding, so the units lying over a preconnected set of nonzero elements form a
preconnected set. -/
theorem IsPreconnected.preimage_units_val {G₀ : Type*} [GroupWithZero G₀] [TopologicalSpace G₀]
    [ContinuousInv₀ G₀] {s : Set G₀} (hs : IsPreconnected s) (h0 : 0 ∉ s) :
    IsPreconnected ((Units.val : G₀ˣ → G₀) ⁻¹' s) := by
  rwa [← Units.isEmbedding_val₀.isInducing.isPreconnected_image, Set.image_preimage_eq_of_subset
    fun x hx ↦ ⟨Units.mk0 x (ne_of_mem_of_not_mem hx h0), rfl⟩]

section unitsHomeomorphNeZero

variable {G₀ : Type*} [GroupWithZero G₀] [TopologicalSpace G₀] [ContinuousInv₀ G₀]

/-- The homeomorphism `unitsHomeomorphNeZero` sends a unit to itself. -/
@[simp]
theorem val_unitsHomeomorphNeZero_apply (u : G₀ˣ) : (unitsHomeomorphNeZero u : G₀) = u :=
  -- `unitsHomeomorphNeZero` is the corestriction of `Units.val`, so this holds by definition.
  (rfl)

/-- The inverse of the homeomorphism `unitsHomeomorphNeZero` sends a nonzero element to itself. -/
@[simp]
theorem val_unitsHomeomorphNeZero_symm_apply (x : {g : G₀ // g ≠ 0}) :
    ((unitsHomeomorphNeZero.symm x : G₀ˣ) : G₀) = x := by
  rw [← val_unitsHomeomorphNeZero_apply, Homeomorph.apply_symm_apply]

end unitsHomeomorphNeZero

namespace Topology

/-- In a topological monoid `M` whose unit inclusion `Units.val : Mˣ → M` is an embedding (for
example, a normed ring with summable geometric series or a topological monoid with open units), the
set `{m : M | IsUnit m}` of invertible elements is path-connected if and only if the topological
group `Mˣ` is path-connected. -/
theorem IsEmbedding.isPathConnected_isUnit_iff {M : Type*} [Monoid M] [TopologicalSpace M]
    (h : IsEmbedding (Units.val : Mˣ → M)) :
    IsPathConnected {m : M | IsUnit m} ↔ PathConnectedSpace Mˣ := by
  have hrange : (Units.val : Mˣ → M) '' Set.univ = {m : M | IsUnit m} := by
    ext m
    exact ⟨fun ⟨u, _, hu⟩ ↦ hu ▸ u.isUnit, fun hm ↦ ⟨hm.unit, Set.mem_univ _, hm.unit_spec⟩⟩
  rw [← hrange, ← h.isInducing.isPathConnected_iff, pathConnectedSpace_iff_univ]

end Topology

namespace Submonoid

/-- The units of a monoid that lie in a submonoid `S` together with their inverse, as a subspace of
the group of units, are homeomorphic to the group of units of `S`. -/
@[to_additive /-- The additive units of an additive monoid that lie in an additive submonoid `S`
together with their negative, as a subspace of the group of additive units, are homeomorphic to the
group of additive units of `S`. -/]
theorem isHomeomorph_unitsEquivUnitsType {M : Type*} [Monoid M] [TopologicalSpace M]
    (S : Submonoid M) : IsHomeomorph S.unitsEquivUnitsType := by
  refine isHomeomorph_iff_exists_inverse.2 ⟨Units.continuous_iff.2 ⟨?_, ?_⟩,
    S.unitsEquivUnitsType.symm, S.unitsEquivUnitsType.left_inv, S.unitsEquivUnitsType.right_inv,
    continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)⟩
  · refine continuous_induced_rng.2 ((Units.continuous_val.comp continuous_subtypeVal).congr
      fun x ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
      val_unitsEquivUnitsType_apply_coe, Units.coeHom_apply]
  · refine continuous_induced_rng.2 ((Units.continuous_coe_inv.comp continuous_subtypeVal).congr
      fun x ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, val_inv_unitsEquivUnitsType_apply_coe,
      Units.coeHom_apply]
  · refine (continuous_subtypeVal.comp Units.continuous_val).congr fun x ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
      val_unitsEquivUnitsType_symm_apply_coe]
  · refine (continuous_subtypeVal.comp Units.continuous_coe_inv).congr fun x ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, val_inv_unitsEquivUnitsType_symm_apply_coe]

/-- The units that lie in a closed submonoid together with their inverse form a closed subgroup of
the group of units. -/
@[to_additive /-- The additive units that lie in a closed additive submonoid together with their
negative form a closed subgroup of the group of additive units. -/]
theorem isClosed_units {M : Type*} [Monoid M] [TopologicalSpace M] {S : Submonoid M}
    (hS : IsClosed (S : Set M)) : IsClosed (S.units : Set Mˣ) := by
  have h : (S.units : Set Mˣ) =
      Units.val ⁻¹' (S : Set M) ∩ (fun x : Mˣ ↦ (x⁻¹ : Mˣ).val) ⁻¹' (S : Set M) :=
    Set.ext S.mem_units_iff
  rw [h]
  exact (hS.preimage Units.continuous_val).inter (hS.preimage Units.continuous_coe_inv)

/-- In a Hausdorff monoid with separately continuous multiplication, the units of the centralizer
of a set `S`, that is the units commuting with every element of `S`, form a closed subgroup of the
group of units. -/
theorem isClosed_units_centralizer {M : Type*} [Monoid M] [TopologicalSpace M]
    [SeparatelyContinuousMul M] [T2Space M] (S : Set M) :
    IsClosed ((centralizer S).units : Set Mˣ) :=
  isClosed_units (by simpa only [coe_centralizer] using Set.isClosed_centralizer S)

end Submonoid

namespace ContinuousMulEquiv

variable {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] [∀ i, TopologicalSpace (M i)]

/-- The coordinates of `ContinuousMulEquiv.piUnits x` are the coordinates of the unit `x` of the
product. -/
@[to_additive (attr := simp) /-- The coordinates of `ContinuousAddEquiv.piAddUnits x` are the
coordinates of the additive unit `x` of the product. -/]
theorem val_piUnits_apply (x : (Π i, M i)ˣ) (i : ι) :
    ((piUnits x i : (M i)ˣ) : M i) = (x : Π i, M i) i :=
  (rfl)

/-- The inverse of `ContinuousMulEquiv.piUnits` assembles the values of a family of units. -/
@[to_additive (attr := simp) /-- The inverse of `ContinuousAddEquiv.piAddUnits` assembles the
values of a family of additive units. -/]
theorem val_piUnits_symm_apply (y : Π i, (M i)ˣ) :
    ((piUnits.symm y : (Π i, M i)ˣ) : Π i, M i) = fun i ↦ (y i : M i) :=
  (rfl)

end ContinuousMulEquiv
