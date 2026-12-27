/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Rings with open units: the inverse and embeddings

A topological monoid `M` has open units (`IsOpenUnits M`) when `Units.val : Mˣ → M` is an open
embedding: the units are open and inversion is continuous on them for the subspace topology.
In a monoid with zero with open units, `Ring.inverse` is therefore continuous at every unit, but
it jumps to `0` at the boundary of the open set of units. When the nonunits also form an open set,
as in a complete discretely valued ring such as `ℤ_p`, there is no such boundary and
`Ring.inverse` is continuous everywhere.
The property passes along embeddings: a monoid embedded in one with open units has open units as
soon as its own units form an open subset.

In a topological ring with open units, a topologically nilpotent element `x`, one whose powers
tend to zero, has `1 - x` invertible, and the partial geometric sums `1 + x + ⋯ + x ^ (n - 1)`
tend to the inverse of `1 - x`. No norm is assumed. For square
matrices over `ℝ` or `ℂ` this is the Neumann series of a matrix whose powers tend to zero, which
governs the limit of a stationary iteration `x ↦ G x + c`.

## Main declarations

* `IsOpenUnits.continuousAt_ringInverse`: `Ring.inverse` is continuous at every unit of a ring
  with open units.
* `IsOpenUnits.continuous_ringInverse_of_isOpen_nonunits`: `Ring.inverse` is continuous when
  moreover the nonunits form an open set.
* `IsOpenUnits.of_nhds_one`: a monoid with separately continuous multiplication has open units if,
  for each neighbourhood `U` of `1`, all elements close to `1` are units with inverse in `U`.
* `IsOpenUnits.of_isEmbedding`: a monoid embedding into a monoid with open units whose units
  form an open subset has open units.
* `DenseRange.units_map`: a dense homomorphism from a group with zero to a monoid with zero
  and open units has dense image on units.
* `Units.instLocallyPathConnectedSpace`: the units of a locally path-connected monoid with open
  units are locally path connected; for instance the units of a real Banach algebra.
* `IsTopologicallyNilpotent.isUnit_one_sub_of_isOpenUnits`: if `x ^ n → 0`, then `1 - x` is a
  unit.
* `IsTopologicallyNilpotent.tendsto_geom_sum_of_isOpenUnits`: if `x ^ n → 0`, then the partial
  geometric sums of `x` tend to `Ring.inverse (1 - x)`.
-/

public section

open Filter Finset Topology

/-- A monoid with separately continuous multiplication has open units if, for each neighbourhood `U`
of `1`, all elements of some neighbourhood of `1` are units with inverse in `U`. This is the
neighbourhood argument in the proof of Mathlib's `IsOpenUnits.of_isAdic`. -/
theorem IsOpenUnits.of_nhds_one {M : Type*} [Monoid M] [TopologicalSpace M]
    [SeparatelyContinuousMul M]
    (h : ∀ U ∈ 𝓝 (1 : M), ∀ᶠ x in 𝓝 (1 : M), ∃ u : Mˣ, ↑u = x ∧ ↑u⁻¹ ∈ U) : IsOpenUnits M where
  isOpenEmbedding_unitsVal := by
    refine .of_continuous_injective_isOpenMap Units.continuous_val Units.val_injective ?_
    refine IsOpenMap.of_nhds_le fun u s hs ↦ ?_
    rw [Filter.mem_map, Units.isInducing_embedProduct.nhds_eq_comap, mem_comap] at hs
    obtain ⟨T, hT, hTs⟩ := hs
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hT
    -- translate by `u⁻¹` on the left near `u`, and on the right for the inverses
    have hl : Tendsto (fun x : M ↦ ↑u⁻¹ * x) (𝓝 ↑u) (𝓝 1) := by
      simpa using (continuous_const_mul (↑u⁻¹ : M)).tendsto ↑u
    have hr : Tendsto (fun x : M ↦ MulOpposite.op (x * ↑u⁻¹)) (𝓝 1) (𝓝 (MulOpposite.op ↑u⁻¹)) := by
      simpa only [Function.comp_def, one_mul] using
        (MulOpposite.continuous_op.comp (continuous_mul_const (↑u⁻¹ : M))).tendsto (1 : M)
    filter_upwards [hV, hl.eventually (h _ (hr hW))] with x hx ⟨v, hv, hv'⟩
    obtain rfl : ↑(u * v) = x := by simp [hv]
    exact hTs (hVW ⟨hx, by simpa using hv'⟩)

/-- A topological monoid `M` has open units if it embeds, by a monoid homomorphism that is a
topological embedding, into a monoid with open units, and its units form an open subset of `M`.
For instance, the valuation ring of a field whose topology is defined by its valuation. -/
theorem IsOpenUnits.of_isEmbedding {M N : Type*} [Monoid M] [TopologicalSpace M] [Monoid N]
    [TopologicalSpace N] [IsOpenUnits N] {f : M →* N} (hf : IsEmbedding f)
    (h : IsOpen {x : M | IsUnit x}) : IsOpenUnits M where
  isOpenEmbedding_unitsVal := by
    refine ⟨?_, h⟩
    have e : (f : M → N) ∘ Units.val = Units.val ∘ Units.map f :=
      funext fun u ↦ (Units.coe_map f u).symm
    have : IsEmbedding ((f : M → N) ∘ Units.val) := by
      rw [e]
      exact IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.comp hf.units_map
    exact this.of_comp Units.continuous_val hf.continuous

/-- A homomorphism from a group with zero to a monoid with zero and open units has dense image
on units if it has dense image on the underlying monoids. -/
theorem DenseRange.units_map {G M : Type*} [GroupWithZero G] [MonoidWithZero M]
    [TopologicalSpace M] [IsOpenUnits M] {f : G →*₀ M} (hf : DenseRange f) :
    DenseRange (Units.map f.toMonoidHom) := by
  cases subsingleton_or_nontrivial M with
  | inl hM =>
    let _ := hM
    have hs : Function.Surjective (Units.map f.toMonoidHom) := fun u ↦ ⟨1, Subsingleton.elim _ u⟩
    exact hs.denseRange
  | inr hM =>
    let _ := hM
    apply dense_iff_inter_open.mpr
    intro U hU hne
    have he : IsOpenEmbedding (Units.val : Mˣ → M) := IsOpenUnits.isOpenEmbedding_unitsVal
    obtain ⟨a, u, hu, heq⟩ := hf.exists_mem_open (he.isOpenMap U hU) (hne.image Units.val)
    have ha : a ≠ 0 := by
      rintro rfl
      exact u.ne_zero (heq.trans (map_zero f))
    refine ⟨u, hu, ⟨Units.mk0 a ha, Units.ext ?_⟩⟩
    rw [Units.coe_map, Units.val_mk0]
    exact heq.symm

/-- The units of a locally path-connected topological monoid with open units are locally path
connected, being an open subspace. For instance, the units of a real Banach algebra. -/
instance Units.instLocallyPathConnectedSpace {M : Type*} [Monoid M] [TopologicalSpace M]
    [IsOpenUnits M] [LocallyPathConnectedSpace M] : LocallyPathConnectedSpace Mˣ :=
  IsOpenUnits.isOpenEmbedding_unitsVal.locallyPathConnectedSpace

variable {R : Type*} [MonoidWithZero R] [TopologicalSpace R] [IsOpenUnits R]

/-- In a monoid with zero whose units are open with continuous inversion, `Ring.inverse` is
continuous at every unit. -/
theorem IsOpenUnits.continuousAt_ringInverse (u : Rˣ) : ContinuousAt Ring.inverse (u : R) := by
  rw [← IsOpenUnits.isOpenEmbedding_unitsVal.continuousAt_iff]
  have : (Ring.inverse ∘ Units.val : Rˣ → R) = fun v ↦ ↑v⁻¹ := by
    funext v
    exact Ring.inverse_unit v
  rw [this]
  exact Units.continuous_coe_inv.continuousAt

/-- If the nonunits of a monoid with zero with open units form an open set, then `Ring.inverse` is
continuous: it is continuous at every unit, and locally zero at every nonunit. -/
theorem IsOpenUnits.continuous_ringInverse_of_isOpen_nonunits (h : IsOpen {x : R | ¬IsUnit x}) :
    Continuous (Ring.inverse : R → R) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    exact continuousAt_ringInverse u
  · have hx' : Ring.inverse =ᶠ[𝓝 x] fun _ ↦ (0 : R) :=
      mem_of_superset (h.mem_nhds hx) fun y hy ↦ Ring.inverse_non_unit y hy
    exact continuousAt_const.congr hx'.symm

section Ring

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [IsOpenUnits R] {x : R}

/-- In a topological ring with open units, if `x` is topologically nilpotent, then `1 - x` is a
unit. -/
theorem IsTopologicallyNilpotent.isUnit_one_sub_of_isOpenUnits
    (hx : IsTopologicallyNilpotent x) : IsUnit (1 - x) := by
  have h1 : Tendsto (fun n ↦ 1 - x ^ n) atTop (𝓝 (1 : R)) := by
    simpa using tendsto_const_nhds.sub hx
  obtain ⟨m, hm⟩ := (h1.eventually
    (IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.mem_nhds ⟨1, rfl⟩)).exists
  have hcomm : Commute (1 - x) (∑ i ∈ range m, x ^ i) :=
    (mul_neg_geom_sum x m).trans (geom_sum_mul_neg x m).symm
  rw [← mul_neg_geom_sum x m] at hm
  obtain ⟨u, hu⟩ := hm
  exact (hcomm.isUnit_mul_iff.1 ⟨u, hu⟩).1

/-- In a topological ring with open units, if `x` is topologically nilpotent, then the partial
geometric sums `∑ i ∈ range n, x ^ i` tend to the inverse of `1 - x`. -/
theorem IsTopologicallyNilpotent.tendsto_geom_sum_of_isOpenUnits
    (hx : IsTopologicallyNilpotent x) :
    Tendsto (fun n ↦ ∑ i ∈ range n, x ^ i) atTop (𝓝 (Ring.inverse (1 - x))) := by
  obtain ⟨u, hu⟩ := hx.isUnit_one_sub_of_isOpenUnits
  have hsum (n : ℕ) : ∑ i ∈ range n, x ^ i = Ring.inverse (1 - x) * (1 - x ^ n) := by
    rw [← mul_neg_geom_sum x n, ← mul_assoc, ← hu, Ring.inverse_mul_cancel _ u.isUnit, one_mul]
  simp_rw [hsum]
  simpa using ((tendsto_const_nhds (x := (1 : R))).sub hx).const_mul (Ring.inverse (1 - x))

end Ring
