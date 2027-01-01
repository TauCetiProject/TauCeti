/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.IsLocalHomeomorph
import TauCeti.Topology.Frontier
import TauCeti.Topology.Maps.IsOpenEmbedding

/-!
# The order of a point in the sense of Menger

A point `x` of a topological space has *order at most `n`*, for a natural number `n`, if it has
arbitrarily small open neighbourhoods whose frontier has at most `n` points. This is the relation
`TauCeti.HasMengerOrderLE x n`. In the theory of curves, a point of order at most `1` is an *end
point*, and a point that does not have order at most `2` is a *branch point*.

In a regular space the order of a point is the same in every open subspace that contains it. It is
not the number of components of the complement of the point: a point of the circle has order at most
`2` and not at most `1`, and its complement is connected. In a T₁ space, a lower bound for the order
is the number of preconnected sets, each with the point in its closure and containing another point,
that meet pairwise at most in the point.

## Main definitions

* `TauCeti.HasMengerOrderLE x n`: every neighbourhood of `x` contains an open set `v ∋ x` whose
  frontier has at most `n` points.

## Main results

* `TauCeti.hasMengerOrderLE_iff`, `TauCeti.hasMengerOrderLE_iff_hasBasis`,
  `Filter.HasBasis.hasMengerOrderLE_iff`: characterisations by neighbourhoods, by a neighbourhood
  basis, and by the members of a given neighbourhood basis.
* `TauCeti.HasMengerOrderLE.exists_isOpen_closure_subset`: in a regular space the closures of the
  neighbourhoods can be taken small.
* `TauCeti.HasMengerOrderLE.mono`: order at most `m` implies order at most `n` for `m ≤ n`.
* `TauCeti.HasMengerOrderLE.subtype`: the order does not increase in a subspace.
* `IsOpen.hasMengerOrderLE_subtype_iff`: in a regular space, the order is the same in an open
  subspace.
* `Homeomorph.hasMengerOrderLE_iff`, `IsLocalHomeomorphOn.hasMengerOrderLE_iff`,
  `IsLocalHomeomorph.hasMengerOrderLE_iff`: the order is invariant under homeomorphisms and, between
  regular spaces, under local homeomorphisms, also those on a set that contains the point.
* `TauCeti.HasMengerOrderLE.enatCard_le`: in a T₁ space, a point of order at most `n` is in the
  closure of at most `n` preconnected sets that contain other points and meet pairwise at most in
  that point.
* `TauCeti.hasMengerOrderLE_zero_iff_subsingleton`, `TauCeti.not_hasMengerOrderLE_zero`: in a
  preconnected T₁ space with more than one point, no point has order at most `0`.

## References

* K. Menger, *Kurventheorie*, Teubner, 1932; reprinted by Chelsea, 1967. Pp. 96–99.
* K. Kuratowski, *Topology*, Volume II, Academic Press and PWN, 1968. §51, I and II.
-/

public section

open Filter Function Set Topology

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {m n : ℕ}

/-- The point `x` has **order at most `n`** in the sense of Menger: every neighbourhood of `x`
contains an open set `v ∋ x` whose frontier has at most `n` points.

The points of the frontier are counted by `Set.encard`, so the bound includes that the frontier is
finite; `Set.ncard` would count an infinite frontier as `0`. The bound is a natural number and not
an extended one, because the bound `⊤` would hold for every point. A point can have arbitrarily
small open neighbourhoods with finite frontier and have order at most `n` for no `n`. -/
def HasMengerOrderLE (x : X) (n : ℕ) : Prop :=
  ∀ w ∈ 𝓝 x, ∃ v ⊆ w, IsOpen v ∧ x ∈ v ∧ (frontier v).encard ≤ n

/-! ### Characterisations -/

/-- The definition of `TauCeti.HasMengerOrderLE`. -/
theorem hasMengerOrderLE_iff : HasMengerOrderLE x n ↔
    ∀ w ∈ 𝓝 x, ∃ v ⊆ w, IsOpen v ∧ x ∈ v ∧ (frontier v).encard ≤ n :=
  Iff.rfl

/-- To bound the order of `x` it is enough to consider the members of a neighbourhood basis
of `x`. -/
theorem _root_.Filter.HasBasis.hasMengerOrderLE_iff {ι : Sort*} {p : ι → Prop} {s : ι → Set X}
    (h : (𝓝 x).HasBasis p s) : HasMengerOrderLE x n ↔
      ∀ i, p i → ∃ v ⊆ s i, IsOpen v ∧ x ∈ v ∧ (frontier v).encard ≤ n :=
  h.forall_iff fun _ _ hst ⟨v, hv, hv'⟩ ↦ ⟨v, hv.trans hst, hv'⟩

/-- A point has order at most `n` if and only if its open neighbourhoods whose frontier has at most
`n` points form a neighbourhood basis. -/
theorem hasMengerOrderLE_iff_hasBasis : HasMengerOrderLE x n ↔
    (𝓝 x).HasBasis (fun v ↦ (IsOpen v ∧ x ∈ v) ∧ (frontier v).encard ≤ n) id := by
  refine ⟨fun h ↦ hasBasis_iff.2 fun w ↦ ⟨fun hw ↦ ?_, ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨v, hvw, hvo, hxv, hv⟩ := h w hw
    exact ⟨v, ⟨⟨hvo, hxv⟩, hv⟩, hvw⟩
  · rintro ⟨v, ⟨⟨hvo, hxv⟩, -⟩, hvw⟩
    exact mem_of_superset (hvo.mem_nhds hxv) hvw
  · rw [h.hasMengerOrderLE_iff]
    rintro v ⟨⟨hvo, hxv⟩, hv⟩
    exact ⟨v, Subset.rfl, hvo, hxv, hv⟩

/-- The neighbourhoods in the definition of the order need not be open. -/
theorem hasMengerOrderLE_iff_exists_mem_nhds : HasMengerOrderLE x n ↔
    ∀ w ∈ 𝓝 x, ∃ v ∈ 𝓝 x, v ⊆ w ∧ (frontier v).encard ≤ n := by
  refine forall₂_congr fun w _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, hvw, hvo, hxv, hv⟩
    exact ⟨v, hvo.mem_nhds hxv, hvw, hv⟩
  · rintro ⟨v, hxv, hvw, hv⟩
    exact ⟨interior v, interior_subset.trans hvw, isOpen_interior, mem_interior_iff_mem_nhds.2 hxv,
      (encard_le_encard frontier_interior_subset).trans hv⟩

/-- A point has order at most `0` if and only if its clopen neighbourhoods form a neighbourhood
basis. -/
theorem hasMengerOrderLE_zero_iff_hasBasis_isClopen :
    HasMengerOrderLE x 0 ↔ (𝓝 x).HasBasis (fun v ↦ IsClopen v ∧ x ∈ v) id := by
  have h (v : Set X) :
      (IsOpen v ∧ x ∈ v) ∧ (frontier v).encard ≤ (0 : ℕ) ↔ IsClopen v ∧ x ∈ v := by
    rw [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero, ← isClopen_iff_frontier_eq_empty]
    exact ⟨fun ⟨⟨_, hx⟩, hv⟩ ↦ ⟨hv, hx⟩, fun ⟨hv, hx⟩ ↦ ⟨⟨hv.isOpen, hx⟩, hv⟩⟩
  simp only [hasMengerOrderLE_iff_hasBasis, h]

/-- A point has order at most `1` if and only if it has arbitrarily small open neighbourhoods whose
frontier is empty or a single point. -/
theorem hasMengerOrderLE_one_iff : HasMengerOrderLE x 1 ↔
    ∀ w ∈ 𝓝 x, ∃ v ⊆ w, IsOpen v ∧ x ∈ v ∧ (frontier v).Subsingleton := by
  simp only [hasMengerOrderLE_iff, Nat.cast_one, encard_le_one_iff_subsingleton]

namespace HasMengerOrderLE

/-- Order at most `m` implies order at most `n` for every `n ≥ m`. -/
protected theorem mono (h : HasMengerOrderLE x m) (hmn : m ≤ n) : HasMengerOrderLE x n := by
  intro w hw
  obtain ⟨v, hvw, hvo, hxv, hv⟩ := h w hw
  exact ⟨v, hvw, hvo, hxv, hv.trans (Nat.cast_le.2 hmn)⟩

/-- In a regular space, a point of order at most `n` has open neighbourhoods with arbitrarily small
closure whose frontier has at most `n` points. -/
theorem exists_isOpen_closure_subset [RegularSpace X] (h : HasMengerOrderLE x n) {w : Set X}
    (hw : w ∈ 𝓝 x) : ∃ v, IsOpen v ∧ x ∈ v ∧ closure v ⊆ w ∧ (frontier v).encard ≤ n := by
  obtain ⟨v, ⟨⟨hvo, hxv⟩, hv⟩, hvw⟩ :=
    (hasMengerOrderLE_iff_hasBasis.1 h).nhds_closure.mem_iff.1 hw
  exact ⟨v, hvo, hxv, hvw, hv⟩

end HasMengerOrderLE

/-! ### Subspaces and homeomorphisms -/

/-- The order of a point does not decrease under an embedding: `x` has order at most `n` if its
image has. -/
theorem _root_.Topology.IsEmbedding.hasMengerOrderLE {f : X → Y} (hf : IsEmbedding f)
    (h : HasMengerOrderLE (f x) n) : HasMengerOrderLE x n := by
  rw [(hf.isInducing.basis_nhds (𝓝 (f x)).basis_sets).hasMengerOrderLE_iff]
  intro w hw
  obtain ⟨v, hvw, hvo, hxv, hv⟩ := h w hw
  exact ⟨f ⁻¹' v, preimage_mono hvw, hvo.preimage hf.continuous, hxv, (encard_le_encard_of_injOn
    (mapsTo_iff_subset_preimage.2 (hf.continuous.frontier_preimage_subset v))
    hf.injective.injOn).trans hv⟩

/-- The order of a point does not increase in a subspace. -/
theorem HasMengerOrderLE.subtype {s : Set X} {x : s} (h : HasMengerOrderLE (x : X) n) :
    HasMengerOrderLE x n :=
  IsEmbedding.subtypeVal.hasMengerOrderLE h

/-- An open embedding into a regular space preserves the order of a point.

Regularity cannot be weakened to the Hausdorff property. Let `K` be the set of the numbers `1 / k`,
`k ≥ 1`, and refine the topology of `ℝ` by the open set `Kᶜ`. The point `0` has order at most `2` in
the open subspace `Kᶜ`, and order at most `n` for no `n` in the space, since the frontier of a
neighbourhood of `0` contained in `Kᶜ` contains all but finitely many points of `K`. -/
theorem _root_.Topology.IsOpenEmbedding.hasMengerOrderLE_iff [RegularSpace Y] {f : X → Y}
    (hf : IsOpenEmbedding f) : HasMengerOrderLE (f x) n ↔ HasMengerOrderLE x n := by
  refine ⟨hf.isEmbedding.hasMengerOrderLE, fun h w hw ↦ ?_⟩
  have hb := (hasMengerOrderLE_iff_hasBasis.1 h).map f
  rw [hf.map_nhds_eq x] at hb
  -- A neighbourhood of `x` whose image has its closure in `w` and in the range of `f`.
  obtain ⟨v, ⟨⟨hvo, hxv⟩, hv⟩, hvw⟩ := hb.nhds_closure.mem_iff.1
    (inter_mem hw (hf.isOpen_range.mem_nhds (mem_range_self x)))
  refine ⟨f '' v, subset_closure.trans (hvw.trans inter_subset_left), hf.isOpenMap v hvo,
    mem_image_of_mem f hxv, ?_⟩
  rwa [hf.frontier_image (s := v) (hvw.trans inter_subset_right), hf.injective.encard_image]

/-- In a regular space, a point of an open subspace has the same order in the subspace as in the
space. -/
theorem _root_.IsOpen.hasMengerOrderLE_subtype_iff [RegularSpace X] {u : Set X} (hu : IsOpen u)
    {x : u} : HasMengerOrderLE x n ↔ HasMengerOrderLE (x : X) n :=
  hu.isOpenEmbedding_subtypeVal.hasMengerOrderLE_iff.symm

/-- The order of a point is invariant under homeomorphisms. -/
@[simp]
theorem _root_.Homeomorph.hasMengerOrderLE_iff (e : X ≃ₜ Y) :
    HasMengerOrderLE (e x) n ↔ HasMengerOrderLE x n :=
  ⟨e.isEmbedding.hasMengerOrderLE,
    fun h ↦ e.symm.isEmbedding.hasMengerOrderLE (by rwa [e.symm_apply_apply])⟩

/-- A map between regular spaces that is a local homeomorphism on `s` preserves the order of every
point of `s`. -/
theorem _root_.IsLocalHomeomorphOn.hasMengerOrderLE_iff [RegularSpace X] [RegularSpace Y]
    {f : X → Y} {s : Set X} (hf : IsLocalHomeomorphOn f s) (hx : x ∈ s) :
    HasMengerOrderLE (f x) n ↔ HasMengerOrderLE x n := by
  obtain ⟨e, hxe, rfl⟩ := hf x hx
  exact (e.isOpenEmbedding_restrict.hasMengerOrderLE_iff (x := ⟨x, hxe⟩)).trans
    e.open_source.hasMengerOrderLE_subtype_iff

/-- A local homeomorphism between regular spaces preserves the order of a point. -/
theorem _root_.IsLocalHomeomorph.hasMengerOrderLE_iff [RegularSpace X] [RegularSpace Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) :
    HasMengerOrderLE (f x) n ↔ HasMengerOrderLE x n :=
  hf.isLocalHomeomorphOn.hasMengerOrderLE_iff (mem_univ x)

/-! ### Lower bounds -/

/-- **A lower bound for the order of a point.** In a T₁ space let `x` have order at most `n`. Then
there are at most `n` preconnected sets that have `x` in their closure, contain a point other than
`x`, and meet pairwise at most in `x`. In particular, if there are infinitely many such sets, then
`x` has order at most `n` for no `n`. -/
theorem HasMengerOrderLE.enatCard_le [T1Space X] {ι : Type*} {c : ι → Set X}
    (h : HasMengerOrderLE x n) (hc : ∀ i, IsPreconnected (c i)) (hx : ∀ i, x ∈ closure (c i))
    (hne : ∀ i, (c i \ {x}).Nonempty) (hd : Pairwise fun i j ↦ c i ∩ c j ⊆ {x}) :
    ENat.card ι ≤ n := by
  by_contra! hlt
  -- Take `n + 1` of the sets, and in each of them a point `p i` other than `x`.
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (univ : Set ι).encard := by
    rw [encard_univ]
    exact_mod_cast Order.add_one_le_of_lt hlt
  obtain ⟨g, -, hg⟩ := (le_encard_iff_exists_fin_injective _ _).1 hle
  choose p hpc hpx using hne
  have hw : (range (p ∘ g))ᶜ ∈ 𝓝 x :=
    (finite_range _).isClosed.isOpen_compl.mem_nhds fun ⟨i, hi⟩ ↦ hpx (g i) hi
  -- A neighbourhood of `x` without these points has a frontier point in each of the sets.
  obtain ⟨v, hvw, hvo, hxv, hv⟩ := h _ hw
  have hz (i) : (c (g i) ∩ frontier v).Nonempty :=
    (hc _).inter_frontier_nonempty
      (inter_comm v _ ▸ mem_closure_iff.1 (hx (g i)) v hvo hxv)
      ⟨p (g i), hpc _, fun hp ↦ hvw hp (mem_range_self i)⟩
  choose z hzc hzf using hz
  have hzi : Injective z := by
    intro i j hij
    by_contra hne
    have hzx : z i = x := hd (hg.ne hne) ⟨hzc i, hij ▸ hzc j⟩
    exact (hvo.inter_frontier_eq.subset ⟨hzx ▸ hxv, hzf i⟩ : z i ∈ (∅ : Set X))
  have hcard := ((le_encard_iff_exists_fin_injective _ _).2 ⟨z, hzf, hzi⟩).trans hv
  exact absurd (Nat.cast_le.1 hcard) (Nat.not_succ_le_self n)

/-- In a preconnected T₁ space, a point has order at most `0` if and only if it is the only point.
In particular, the point of a one-point space has order at most `0`. -/
theorem hasMengerOrderLE_zero_iff_subsingleton [PreconnectedSpace X] [T1Space X] :
    HasMengerOrderLE x 0 ↔ Subsingleton X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · refine subsingleton_of_forall_eq x fun y ↦ by_contra fun hyx ↦ ?_
    obtain ⟨v, ⟨hv, hxv⟩, hvy⟩ := (hasMengerOrderLE_zero_iff_hasBasis_isClopen.1 h).mem_iff.1
      (isOpen_compl_singleton.mem_nhds (Ne.symm hyx))
    exact hvy (hv.eq_univ ⟨x, hxv⟩ ▸ mem_univ y) rfl
  · exact hasMengerOrderLE_zero_iff_hasBasis_isClopen.2 (nhds_basis_isClopen x)

/-- In a preconnected T₁ space with more than one point, no point has order at most `0`.

A T₀ space is not enough: in the Sierpiński space, the only neighbourhood of the closed point is the
whole space, so that this point has order at most `0`. -/
@[simp]
theorem not_hasMengerOrderLE_zero [PreconnectedSpace X] [T1Space X] [Nontrivial X] (x : X) :
    ¬ HasMengerOrderLE x 0 := by
  rw [hasMengerOrderLE_zero_iff_subsingleton, not_subsingleton_iff_nontrivial]
  infer_instance

end TauCeti
