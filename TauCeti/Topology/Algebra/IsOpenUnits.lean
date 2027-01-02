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
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Topology.Algebra.Group.Units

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

In a completely metrizable monoid the continuity of inversion is automatic: it is enough that the
units form a neighbourhood of `1`. Otherwise there are units `u 0, u 1, …` that tend to `1` while
their inverses stay away from `1`, and they can be chosen so that the infinite products
`z j = u j * u (j + 1) * ⋯` converge, `z 0` is a unit and `z j → 1`. Since
`z 0 = u 0 * ⋯ * u j * z (j + 1)`, the inverses
`(u j)⁻¹ = z (j + 1) * (z 0)⁻¹ * (u 0 * ⋯ * u (j - 1))` tend to `1`, a contradiction.

In a topological ring with open units, a topologically nilpotent element `x`, one whose powers
tend to zero, has `1 - x` invertible, and the partial geometric sums `1 + x + ⋯ + x ^ (n - 1)`
tend to the inverse of `1 - x`. No norm is assumed. For square
matrices over `ℝ` or `ℂ` this is the Neumann series of a matrix whose powers tend to zero, which
governs the limit of a stationary iteration `x ↦ G x + c`.

## Main declarations

* `IsOpenUnits.continuousAt_ringInverse`: `Ring.inverse` is continuous at every unit of a ring
  with open units.
* `ContinuousAt.ringInverse`: the ring inverse of a family continuous at a point where it takes a
  unit value is continuous there.
* `IsOpenUnits.continuous_ringInverse_of_isOpen_nonunits`: `Ring.inverse` is continuous when
  moreover the nonunits form an open set.
* `IsOpenUnits.of_nhds_one`: a monoid with separately continuous multiplication has open units if,
  for each neighbourhood `U` of `1`, all elements close to `1` are units with inverse in `U`.
* `IsOpenUnits.of_isEmbedding`: a monoid embedding into a monoid with open units whose units
  form an open subset has open units.
* `IsOpenUnits.of_isUnit_mem_nhds_one`: a completely metrizable monoid whose units form a
  neighbourhood of `1` has open units.
* `DenseRange.units_map_of_isLocalHom`: a dense local homomorphism to a monoid with open units has
  dense image on units.
* `DenseRange.units_map`: a dense homomorphism from a group with zero to a monoid with zero
  and open units has dense image on units.
* `Units.instLocallyPathConnectedSpace`: the units of a locally path-connected monoid with open
  units are locally path connected; for instance the units of a real Banach algebra.
* `IsTopologicallyNilpotent.isUnit_one_sub_of_isOpenUnits`: if `x ^ n → 0`, then `1 - x` is a
  unit.
* `IsTopologicallyNilpotent.tendsto_geom_sum_of_isOpenUnits`: if `x ^ n → 0`, then the partial
  geometric sums of `x` tend to `Ring.inverse (1 - x)`.

## References

The automatic continuity of inversion is classical for complete metrizable topological algebras,
going back to Arens for Fréchet algebras and to Zelazko for complete metrizable algebras. The
infinite product argument here is written for monoids and uses neither addition nor convexity.

* R. Arens, *Linear topological division algebras*, Bull. Amer. Math. Soc. 53 (1947), 623–630.
* W. Zelazko, *Metric generalizations of Banach algebras*, Rozprawy Mat. 47 (1965).
* W. Zelazko, *Selected Topics in Topological Algebras*, Lecture Notes Series 31, Aarhus
  Universitet (1971).
-/

public section

open Filter Finset Topology TopologicalSpace

/-- A monoid with separately continuous multiplication has open units if, for each neighbourhood `U`
of `1`, all elements of some neighbourhood of `1` are units with inverse in `U`. This is the
neighbourhood argument in the proof of Mathlib's `IsOpenUnits.of_isAdic`. -/
theorem IsOpenUnits.of_nhds_one {M : Type*} [Monoid M] [TopologicalSpace M]
    [SeparatelyContinuousMul M]
    (h : ∀ U ∈ 𝓝 (1 : M), ∀ᶠ x in 𝓝 (1 : M), ∃ u : Mˣ, ↑u = x ∧ ↑u⁻¹ ∈ U) : IsOpenUnits M where
  isOpenEmbedding_unitsVal := by
    refine .of_continuous_injective_isOpenMap Units.continuous_val Units.val_injective ?_
    refine IsOpenMap.of_nhds_le fun u s hs ↦ ?_
    rw [Filter.mem_map, Units.mem_nhds_iff] at hs
    obtain ⟨V, hV, W, hW, hVW⟩ := hs
    -- translate by `u⁻¹` on the left near `u`, and on the right for the inverses
    have hl : Tendsto (fun x : M ↦ ↑u⁻¹ * x) (𝓝 ↑u) (𝓝 1) := by
      simpa using (continuous_const_mul (↑u⁻¹ : M)).tendsto ↑u
    have hr : Tendsto (fun x : M ↦ x * ↑u⁻¹) (𝓝 1) (𝓝 ↑u⁻¹) := by
      simpa using (continuous_mul_const (↑u⁻¹ : M)).tendsto (1 : M)
    filter_upwards [hV, hl.eventually (h _ (hr hW))] with x hx ⟨v, hv, hv'⟩
    obtain rfl : ↑(u * v) = x := by simp [hv]
    exact hVW (u * v) hx (by simpa using hv')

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

/-- Let `N` be a neighbourhood of `1` in a completely metrizable monoid, and let `S` be a set with
elements arbitrarily close to `1`. Then there are `x 0, x 1, …` in `S` such that all the infinite
products `z j = x j * x (j + 1) * ⋯` converge, `z 0` lies in `N` and `z j → 1`. -/
private theorem exists_seq_tendsto_prod {M : Type*} [Monoid M] [TopologicalSpace M]
    [IsCompletelyMetrizableSpace M] [ContinuousMul M] {S N : Set M} (hN : N ∈ 𝓝 (1 : M))
    (hS : ∃ᶠ x in 𝓝 (1 : M), x ∈ S) :
    ∃ x z : ℕ → M, (∀ k, x k ∈ S) ∧ z 0 ∈ N ∧ Tendsto z atTop (𝓝 1) ∧
      ∀ j, Tendsto (fun k ↦ ((List.range k).map fun i ↦ x (j + i)).prod) atTop (𝓝 (z j)) := by
  classical
  let _ := upgradeIsCompletelyMetrizable M
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  -- Close to `1` there are elements of `S` that move finitely many given points very little.
  have hX (F : Finset M) (k : ℕ) : ∃ x ∈ S, ∀ p ∈ F, dist p (p * x) < ε / 2 / 2 / 2 ^ k := by
    refine (hS.and_eventually ((Finset.eventually_all F).2 fun p _ ↦ ?_)).exists
    have hp : Tendsto (fun x ↦ dist p (p * x)) (𝓝 1) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := p)).dist
        ((tendsto_id (x := 𝓝 (1 : M))).const_mul p)
    exact hp.eventually_lt_const (by positivity)
  choose X hXS hX using hX
  -- Choose `x k` for the finite set `F k` of the products `x j * ⋯ * x (k - 1)`, `j ≤ k`.
  let F (k : ℕ) : Finset M := Nat.rec {1} (fun n F ↦ insert 1 (F.image (· * X F n))) k
  let x (k : ℕ) : M := X (F k) k
  let p (j k : ℕ) : M := ((List.range k).map fun i ↦ x (j + i)).prod
  -- The defining equations of the recursion `F`.
  have hF0 : F 0 = {1} := rfl
  have hF (k : ℕ) : F (k + 1) = insert 1 ((F k).image (· * x k)) := rfl
  have hp (j k : ℕ) : p j (k + 1) = p j k * x (j + k) := by simp [p, List.range_succ]
  have hpF (j k : ℕ) : p j k ∈ F (j + k) := by
    induction k with
    | zero => cases j <;> simp [p, hF0, hF]
    | succ k ih =>
      rw [hp, ← add_assoc, hF]
      exact mem_insert_of_mem (mem_image_of_mem _ ih)
  have hd (j k : ℕ) : dist (p j k) (p j (k + 1)) ≤ ε / 2 / 2 ^ j / 2 / 2 ^ k := by
    rw [hp, div_right_comm (ε / 2), div_div _ (2 ^ j), ← pow_add]
    exact (hX _ _ _ (hpF j k)).le
  choose z hz using fun j ↦ cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hd j))
  have hz1 (j : ℕ) : dist 1 (z j) ≤ ε / 2 / 2 ^ j :=
    dist_le_of_le_geometric_two_of_tendsto₀ (hd j) (hz j)
  refine ⟨x, z, fun k ↦ hXS _ _, hεN ?_, ?_, hz⟩
  · rw [Metric.mem_ball, dist_comm]
    exact (hz1 0).trans_lt (by simpa using half_lt_self hε)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun j ↦ (dist_comm _ _).trans_le (hz1 j)) ?_)
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- If the units of a completely metrizable monoid form a neighbourhood of `1`, then inversion is
continuous at `1`. -/
private theorem eventually_forall_units_val_eq_inv_mem {M : Type*} [Monoid M] [TopologicalSpace M]
    [IsCompletelyMetrizableSpace M] [ContinuousMul M] (h : {x : M | IsUnit x} ∈ 𝓝 1) {U : Set M}
    (hU : U ∈ 𝓝 1) : ∀ᶠ x in 𝓝 (1 : M), ∀ u : Mˣ, ↑u = x → ↑u⁻¹ ∈ U := by
  by_contra! hS
  -- Otherwise some units `u k → 1` have inverses outside `U` and convergent products
  -- `z j = u j * u (j + 1) * ⋯`, with `z 0 = w` a unit.
  obtain ⟨x, z, hxS, ⟨w, hw⟩, hz1, hz⟩ := exists_seq_tendsto_prod
    (S := {x | ∃ u : Mˣ, ↑u = x ∧ ↑u⁻¹ ∉ U}) h hS
  choose u hux huU using hxS
  let v (j : ℕ) : Mˣ := ((List.range j).map u).prod
  have hv (j : ℕ) : ((List.range j).map x).prod = v j := by
    simpa only [hux] using (Units.val_list_prod_map (List.range j) u).symm
  have hz0 : Tendsto (fun j ↦ ((List.range j).map x).prod) atTop (𝓝 w) := by
    simpa only [zero_add, hw] using hz 0
  have hvw : Tendsto (fun j ↦ (v j : M)) atTop (𝓝 w) := hz0.congr hv
  -- As `w = u 0 * ⋯ * u (j - 1) * u j * z (j + 1)`, the inverses `(u j)⁻¹` tend to `1`.
  have hvz (j : ℕ) : (v j * u j : M) * z (j + 1) = w := by
    refine tendsto_nhds_unique (((hz (j + 1)).const_mul _).congr fun k ↦ ?_)
      ((tendsto_add_atTop_iff_nat (j + 1)).2 hz0)
    rw [add_comm k, List.prod_range_add, List.prod_range_succ, hv, hux]
  have hu (j : ℕ) : z (j + 1) * ↑w⁻¹ * v j = ↑(u j)⁻¹ := by
    rw [← Units.mul_right_inj (v j * u j), Units.val_mul, ← mul_assoc, ← mul_assoc, hvz]
    simp
  have hw1 : (1 : M) * ↑w⁻¹ * w = 1 := by rw [one_mul, Units.inv_mul]
  have : Tendsto (fun j ↦ (↑(u j)⁻¹ : M)) atTop (𝓝 1) := by
    rw [← hw1]
    exact (((hz1.comp (tendsto_add_atTop_nat 1)).mul_const ↑w⁻¹).mul hvw).congr hu
  obtain ⟨j, hj⟩ := (this.eventually_mem hU).exists
  exact huU j hj

/-- **Automatic continuity of inversion.** A completely metrizable topological monoid whose units
form a neighbourhood of `1` has open units: the units are open, and inversion is continuous on
them. No norm or submultiplicative seminorms are needed, so this applies for instance to every
Fréchet algebra whose units form a neighbourhood of `1`. For complete metrizable algebras this is
the classical theorem of Arens and Zelazko; see the references in the module docstring. -/
theorem IsOpenUnits.of_isUnit_mem_nhds_one {M : Type*} [Monoid M] [TopologicalSpace M]
    [IsCompletelyMetrizableSpace M] [ContinuousMul M] (h : {x : M | IsUnit x} ∈ 𝓝 1) :
    IsOpenUnits M where
  isOpenEmbedding_unitsVal := by
    -- Translation by a unit carries the continuity of inversion at `1` to every unit.
    have hu (u : Mˣ) : Tendsto (fun x : M ↦ ↑u⁻¹ * x) (𝓝 u) (𝓝 1) := by
      simpa using (tendsto_id (x := 𝓝 (u : M))).const_mul (↑u⁻¹ : M)
    classical
    let f (x : M) : M := if hx : IsUnit x then ↑hx.unit⁻¹ else 1
    have hf (u : Mˣ) : f u = ↑u⁻¹ := by simp [f]
    refine ⟨Units.isEmbedding_val_mk' (f := f) ?_ hf, isOpen_iff_mem_nhds.2 ?_⟩
    · rintro _ ⟨u, rfl⟩ W hW
      rw [hf] at hW
      have hWu : {y : M | y * (↑u⁻¹ : M) ∈ W} ∈ 𝓝 (1 : M) :=
        (tendsto_id (x := 𝓝 (1 : M))).mul_const (↑u⁻¹ : M) (by simpa using hW)
      refine mem_inf_principal.2 ?_
      filter_upwards [(hu u).eventually (eventually_forall_units_val_eq_inv_mem h hWu)] with x hx
      rintro ⟨w, rfl⟩
      have hxw : (↑(u⁻¹ * w)⁻¹ : M) * ↑u⁻¹ ∈ W := hx (u⁻¹ * w) (Units.val_mul _ _)
      rwa [← Units.val_mul, mul_inv_rev, inv_inv, mul_inv_cancel_right, ← hf] at hxw
    · rintro _ ⟨u, rfl⟩
      filter_upwards [hu u h] with x hx
      exact (Units.isUnit_units_mul u⁻¹ x).1 hx

/-- A local homomorphism to a monoid with open units has dense image on units if it has dense image
on the underlying monoids. -/
theorem DenseRange.units_map_of_isLocalHom {M N : Type*} [Monoid M] [Monoid N] [TopologicalSpace N]
    [IsOpenUnits N] {f : M →* N} [IsLocalHom f] (hf : DenseRange f) :
    DenseRange (Units.map f) := by
  -- `Nˣ` is open in `N`, so the images of elements of `M` that lie in it are dense.
  refine (hf.preimage IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap).mono ?_
  rintro u ⟨a, ha⟩
  have hu : IsUnit a := (isUnit_map_iff f a).1 ⟨u, ha.symm⟩
  exact ⟨hu.unit, Units.ext ha⟩

/-- A homomorphism from a group with zero to a monoid with zero and open units has dense image
on units if it has dense image on the underlying monoids. -/
theorem DenseRange.units_map {G M : Type*} [GroupWithZero G] [MonoidWithZero M]
    [TopologicalSpace M] [IsOpenUnits M] {f : G →*₀ M} (hf : DenseRange f) :
    DenseRange (Units.map f.toMonoidHom) := by
  cases subsingleton_or_nontrivial M with
  | inl hM =>
    let _ := hM
    exact (Function.surjective_to_subsingleton _).denseRange
  | inr hM =>
    let _ := hM
    have : IsLocalHom f.toMonoidHom := isLocalHom_toMonoidHom f
    exact DenseRange.units_map_of_isLocalHom (f := f.toMonoidHom) hf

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

/-- In a monoid with zero with open units, the ring inverse of a family continuous at a point where
it takes a unit value is continuous there. -/
theorem ContinuousAt.ringInverse {Y : Type*} [TopologicalSpace Y] {f : Y → R} {y : Y}
    (hf : ContinuousAt f y) (hfy : IsUnit (f y)) :
    ContinuousAt (fun y' ↦ Ring.inverse (f y')) y :=
  (IsOpenUnits.continuousAt_ringInverse hfy.unit).comp_of_eq hf hfy.unit_spec.symm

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
