/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Slices for an invariant subset

Let a group `G` act on a space `X` by homeomorphisms, let `T` be a `G`-invariant subset of `X` and
`S ⊆ T` a subset invariant under a subgroup `H` of `G`. This file gives a criterion for the map
`S / H → T / G` of orbit spaces to be an open embedding: only elements of `H` carry points of `S`
into `S`, and every point of `T` near a point `s` of `S` has a translate in `S` near `s`.

Neither `S` nor `T` has to be open in `X`, and `S` does not have to be open in `T`. This is the
situation of a level set `T` of an equivariant map on a space with a slice for the action of `G`:
the part of the slice in the level is a local model of the quotient of the level.

## Main definitions

* `SubMulAction.IsSliceIn`: the `H`-invariant subset `S` of `T` is a slice, that is, only elements
  of `H` carry points of `S` into `S`, and `S / H → T / G` is an open embedding.

## Main results

* `SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfSubset`: the criterion for
  `S / H → T / G` to be an open embedding.
* `SubMulAction.isSliceIn_closure_inf`: the criterion for the part of `S` in the `H`-translates of
  an open subset of `X`. The local condition only involves the points of `S` in this open subset.
* `SubMulAction.exists_isOpen_inter_eq_and_isSliceIn`: the part of `S` in some open neighbourhood of
  a point is a slice, if the conditions hold near this point.
* `SubMulAction.IsSliceIn.stabilizer_eq_map`: the stabilizer in `G` of a point of a slice for `H` is
  its stabilizer in `H`.
* `SubMulAction.IsSliceIn.exists_isOpenEmbedding`: the orbit space of a slice in `T` as an open
  subset of any space homeomorphic to `T / G`, with the formula on representatives.
* `SubMulAction.IsSliceIn.exists_isOpenEmbedding_of_continuous_lift`: the orbit space of a slice in
  `T` as an open subset of the orbit space `Y / K` of another action, for a continuous map `Y → T`
  along which the slice lifts.
-/

public section

open MulAction Set Topology

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]

/-- **Orbit spaces of slices for an invariant subset.** Let `T` be a `G`-invariant subset of `X` and
`S ⊆ T` an `H`-invariant subset such that every element of `G` carrying a point of `S` into `S` lies
in `H`. Suppose that for every `s ∈ S` and every neighbourhood `O` of `s`, every point of `T` near
`s` has a translate in `S ∩ O`. Then the map `S / H → T / G` sending an `H`-orbit to its `G`-orbit
is an open embedding of orbit spaces.

In contrast to `SubMulAction.isEmbedding_orbitRelQuotientMap`, all points of `T` near `S` are
required to have translates in `S`, not only those whose orbit is known to meet `S`; this makes the
image open. -/
theorem SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfSubset {H : Subgroup G}
    (S : SubMulAction H X) {T : SubMulAction G X} (hST : (S : Set X) ⊆ T)
    (hS : ∀ (g : G) (y : X), y ∈ S → g • y ∈ S → g ∈ H)
    (hloc : ∀ s ∈ S, ∀ O ∈ 𝓝 s, ∀ᶠ y in 𝓝[(T : Set X)] s, ∃ g : G, g • y ∈ S ∧ g • y ∈ O) :
    IsOpenEmbedding (S.inclusionOfSubset hST).orbitRelQuotientMap := by
  refine .of_continuous_injective_isOpenMap
    (MulActionHom.continuous_orbitRelQuotientMap _ <| IsInducing.subtypeVal.continuous_iff.2 <|
      continuous_subtypeVal.congr fun s ↦ (S.coe_inclusionOfSubset_apply hST s).symm)
    (.of_comp (f := T.subtype.orbitRelQuotientMap) ?_) fun U hU ↦ ?_
  · rw [S.orbitRelQuotientMap_subtype_comp_orbitRelQuotientMap_inclusionOfSubset hST]
    exact S.orbitRelQuotientMap_injective hS
  -- The points of `S` over `U` are the points of `S` in an open set `O` of `X`.
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (hU.preimage continuous_quot_mk)
  replace hOU (s : S) : (s : X) ∈ O ↔ Quotient.mk (orbitRel H S) s ∈ U := Set.ext_iff.1 hOU s
  -- The image of `U` is the image of the interior of the set `E` of points with translates in
  -- `S ∩ O`.
  set E : Set T := Subtype.val ⁻¹' {y : X | ∃ g : G, g • y ∈ S ∧ g • y ∈ O}
  convert isOpenMap_quotient_mk'_mul (Γ := G) (T := T) _ (isOpen_interior (s := E)) using 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    induction q using Quotient.inductionOn with | h s =>
    refine ⟨S.inclusionOfSubset hST s, mem_interior_iff_mem_nhds.2 ?_,
      (MulActionHom.orbitRelQuotientMap_mk _ s).symm⟩
    rw [S.inclusionOfSubset_apply]
    exact preimage_coe_mem_nhds_subtype.2 (hloc s s.property O (hO.mem_nhds ((hOU s).2 hq)))
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, hgS, hgO⟩ := interior_subset hy
    refine ⟨Quotient.mk _ ⟨g • (y : X), hgS⟩, (hOU ⟨_, hgS⟩).1 hgO, ?_⟩
    rw [MulActionHom.orbitRelQuotientMap_mk, S.inclusionOfSubset_apply]
    exact Quotient.sound (orbitRel_apply.2 ⟨g, rfl⟩)

/-- **Slices of an invariant subset.** An `H`-invariant subset `S` of a `G`-invariant subset `T` of
`X` is a slice if every element of `G` carrying a point of `S` into `S` lies in `H`, and the map
`S / H → T / G` sending an `H`-orbit to its `G`-orbit is an open embedding of orbit spaces. Then
`S / H` is a local model of `T / G` near the orbits of the points of `S`. -/
structure SubMulAction.IsSliceIn {H : Subgroup G} (S : SubMulAction H X) (T : SubMulAction G X) :
    Prop where
  /-- A slice in `T` is a subset of `T`. -/
  subset : (S : Set X) ⊆ T
  /-- Only elements of `H` carry a point of the slice into the slice. -/
  mem_of_smul_mem : ∀ (g : G), ∀ y ∈ S, g • y ∈ S → g ∈ H
  /-- The orbit space of the slice is open in the orbit space of `T`. -/
  isOpenEmbedding_orbitRelQuotientMap :
    IsOpenEmbedding (S.inclusionOfSubset subset).orbitRelQuotientMap

omit [ContinuousConstSMul G X] in
/-- The stabilizer in `G` of a point of a slice for `H` consists of elements of `H`, so it is the
stabilizer in `H`. -/
theorem SubMulAction.IsSliceIn.stabilizer_eq_map {H : Subgroup G} {S : SubMulAction H X}
    {T : SubMulAction G X} (h : S.IsSliceIn T) {y : X} (hy : y ∈ S) :
    stabilizer G y = (stabilizer H y).map H.subtype := by
  have hle : stabilizer G y ≤ H := fun g hg ↦
    h.mem_of_smul_mem g y hy (by rwa [mem_stabilizer_iff.1 hg])
  rw [← stabilizer_subgroupOf, Subgroup.map_subgroupOf_eq_of_le hle]

omit [ContinuousConstSMul G X] in
/-- **A slice is a local model of any space homeomorphic to the orbit space.** Let `S` be a slice in
`T` for `H`, and `e : T / G ≃ₜ Y` a homeomorphism. Then there is an open embedding of `S / H` into
`Y` which sends the `H`-orbit of `a ∈ S` to the image under `e` of the `G`-orbit of `a`. -/
theorem SubMulAction.IsSliceIn.exists_isOpenEmbedding {H : Subgroup G} {S : SubMulAction H X}
    {T : SubMulAction G X} (h : S.IsSliceIn T) {Y : Type*} [TopologicalSpace Y]
    (e : orbitRel.Quotient G T ≃ₜ Y) :
    ∃ φ : orbitRel.Quotient H S → Y, IsOpenEmbedding φ ∧
      ∀ (a : S) (b : T), (b : X) = a → φ (Quotient.mk'' a) = e (Quotient.mk'' b) := by
  refine ⟨e ∘ (S.inclusionOfSubset h.subset).orbitRelQuotientMap,
    e.isOpenEmbedding.comp h.isOpenEmbedding_orbitRelQuotientMap, fun a b hab ↦ congrArg e ?_⟩
  refine ((S.inclusionOfSubset h.subset).orbitRelQuotientMap_mk a).trans (congrArg _ ?_)
  exact Subtype.ext ((S.coe_inclusionOfSubset_apply h.subset a).trans hab.symm)

omit [ContinuousConstSMul G X] in
/-- **A slice is a local model of an orbit space for another action.** Let `S` be a slice in `T` for
`H ≤ G`, and let `K` be a group acting on a space `Y`. Let `j : Y → T` be a continuous map such that
two points of `Y` are in the same `K`-orbit if and only if their images are in the same `G`-orbit,
and suppose that the inclusion of `S` lifts along `j` to a continuous map `σ : S → Y`. Then there is
an open embedding of `S / H` into `Y / K` which sends the `H`-orbit of `a ∈ S` to the `K`-orbit of
any `y` over `a`.

Here `j` can be the inclusion of a dense subset with a finer topology, such as the smooth points of
a space of Sobolev sections. Neither surjectivity of `Y / K → T / G` nor continuity of an inverse is
required. -/
theorem SubMulAction.IsSliceIn.exists_isOpenEmbedding_of_continuous_lift {H : Subgroup G}
    {S : SubMulAction H X} {T : SubMulAction G X} (h : S.IsSliceIn T) {K Y : Type*} [Group K]
    [TopologicalSpace Y] [MulAction K Y] {j : Y → T} (hj : Continuous j)
    (horb : ∀ y y', j y ∈ orbit G (j y') ↔ y ∈ orbit K y') {σ : S → Y} (hσ : Continuous σ)
    (hjσ : ∀ a, (j (σ a) : X) = a) :
    ∃ φ : orbitRel.Quotient H S → orbitRel.Quotient K Y, IsOpenEmbedding φ ∧
      ∀ (a : S) (y : Y), (j y : X) = a → φ (Quotient.mk'' a) = Quotient.mk'' y := by
  -- The maps of orbit spaces `f : S / H → Y / K` and `g : Y / K → T / G` induced by `σ` and `j`.
  let f : orbitRel.Quotient H S → orbitRel.Quotient K Y := Quotient.map' σ fun a b ⟨k, hk⟩ ↦
    (horb _ _).1 ⟨k, Subtype.ext <| by
      rw [SubMulAction.val_smul, hjσ, hjσ, ← hk, SubMulAction.val_smul, Subgroup.smul_def]⟩
  let g : orbitRel.Quotient K Y → orbitRel.Quotient G T := Quotient.map' j fun y y' ↦ (horb y y').2
  have hf : Continuous f := hσ.quotient_map' _
  have hg : Continuous g := hj.quotient_map' _
  have hginj : Function.Injective g := fun p q ↦ Quotient.inductionOn₂ p q fun y y' hyy' ↦
    Quotient.sound' ((horb y y').1 (Quotient.exact' hyy'))
  have hgf : g ∘ f = (S.inclusionOfSubset h.subset).orbitRelQuotientMap :=
    funext fun p ↦ Quotient.inductionOn p fun a ↦
      ((S.inclusionOfSubset h.subset).orbitRelQuotientMap_mk a).symm ▸ congrArg Quotient.mk''
        (Subtype.ext ((hjσ a).trans (S.coe_inclusionOfSubset_apply h.subset a).symm))
  have hemb := h.isOpenEmbedding_orbitRelQuotientMap
  rw [← hgf] at hemb
  refine ⟨f, ⟨.of_comp hf hg hemb.isEmbedding, ?_⟩, fun a y hy ↦
    Quotient.sound' ((horb _ _).1 (Subtype.ext ((hjσ a).trans hy.symm) ▸ mem_orbit_self _))⟩
  rw [← hginj.preimage_image (s := range f), ← range_comp]
  exact hemb.isOpen_range.preimage hg

/-- **Slices from the translates of an open set.** Let `T` be a `G`-invariant subset of `X`,
`S ⊆ T` an `H`-invariant subset, `U` an open subset of `X`, `H • U` the union of the `H`-translates
of `U` and `W ⊇ U`. Suppose that

* the points of `S` with an `H`-translate in `W` lie in `W`;
* every element of `G` carrying a point of `S ∩ W` into `S ∩ W` lies in `H`;
* for every `s ∈ S ∩ U` and every neighbourhood `O` of `s`, every point of `T` near `s` has a
  translate in `S ∩ O`.

Then `(H • U) ∩ S` is a slice in `T`. -/
theorem SubMulAction.isSliceIn_closure_inf {H : Subgroup G} (S : SubMulAction H X)
    {T : SubMulAction G X} (hST : (S : Set X) ⊆ T) {U W : Set X} (hU : IsOpen U) (hUW : U ⊆ W)
    (hW : ∀ h ∈ H, ∀ y ∈ S, h • y ∈ W → y ∈ W)
    (hS : ∀ (g : G), ∀ y ∈ S, y ∈ W → g • y ∈ S → g • y ∈ W → g ∈ H)
    (hloc : ∀ s ∈ S, s ∈ U → ∀ O ∈ 𝓝 s,
      ∀ᶠ y in 𝓝[(T : Set X)] s, ∃ g : G, g • y ∈ S ∧ g • y ∈ O) :
    (closure H U ⊓ S).IsSliceIn T := by
  have hSW {y : X} (hy : y ∈ closure H U ⊓ S) : y ∈ W := by
    obtain ⟨h, hh⟩ := mem_closure_iff_exists_smul_mem.1 hy.1
    exact hW h h.property y hy.2 (hUW hh)
  have hS' (g : G) (y : X) (hy : y ∈ closure H U ⊓ S) (hgy : g • y ∈ closure H U ⊓ S) : g ∈ H :=
    hS g y hy.2 (hSW hy) hgy.2 (hSW hgy)
  refine ⟨fun _ hx ↦ hST hx.2, hS', ?_⟩
  refine isOpenEmbedding_orbitRelQuotientMap_inclusionOfSubset _ _ hS' fun s hs O hO ↦ ?_
  -- Some `h • s`, `h ∈ H`, lies in `U`; the translates near `h • s` are carried back by `h⁻¹`.
  obtain ⟨h, hh⟩ := mem_closure_iff_exists_smul_mem.1 hs.1
  have hO' : (fun y : X ↦ (h : G)⁻¹ • y) ⁻¹' O ∩ U ∈ 𝓝 ((h : G) • s) :=
    Filter.inter_mem ((continuous_const_smul _).continuousAt.preimage_mem_nhds
      (by rwa [inv_smul_smul])) (hU.mem_nhds hh)
  have htend : Filter.Tendsto (fun y : X ↦ (h : G) • y) (𝓝[(T : Set X)] s)
      (𝓝[(T : Set X)] ((h : G) • s)) :=
    ((continuous_const_smul (h : G)).continuousWithinAt).tendsto_nhdsWithin
      fun y hy ↦ T.smul_mem _ hy
  filter_upwards [htend.eventually (hloc _ (S.smul_mem h hs.2) hh _ hO')] with y ⟨g, hgS, hgO⟩
  refine ⟨(h : G)⁻¹ * (g * h), ?_⟩
  rw [mul_smul, mul_smul]
  refine ⟨⟨mem_closure_iff_exists_smul_mem.2 ⟨h, ?_⟩, S.smul_mem h⁻¹ hgS⟩, hgO.1⟩
  rw [Subgroup.smul_def, smul_inv_smul]
  exact hgO.2

/-- **Existence of slices near a point.** Let `T` be a `G`-invariant subset of `X`, `S ⊆ T` an
`H`-invariant subset and `W` a neighbourhood of a point `x₀`. Suppose that

* the points of `S` with an `H`-translate in `W` lie in `W`;
* every element of `G` carrying a point of `S ∩ W` into `S ∩ W` lies in `H`;
* for every `s ∈ S` near `x₀` and every neighbourhood `O` of `s`, every point of `T` near `s` has a
  translate in `S ∩ O`.

Then the part of `S` in some open neighbourhood of `x₀` is a slice in `T`. -/
theorem SubMulAction.exists_isOpen_inter_eq_and_isSliceIn {H : Subgroup G} (S : SubMulAction H X)
    {T : SubMulAction G X} (hST : (S : Set X) ⊆ T) {x₀ : X} {W : Set X} (hx₀ : W ∈ 𝓝 x₀)
    (hW : ∀ h ∈ H, ∀ y ∈ S, h • y ∈ W → y ∈ W)
    (hS : ∀ (g : G), ∀ y ∈ S, y ∈ W → g • y ∈ S → g • y ∈ W → g ∈ H)
    (hloc : ∀ᶠ s in 𝓝 x₀, s ∈ S → ∀ O ∈ 𝓝 s,
      ∀ᶠ y in 𝓝[(T : Set X)] s, ∃ g : G, g • y ∈ S ∧ g • y ∈ O) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∃ Z : SubMulAction H X, (Z : Set X) = U ∩ S ∧ Z.IsSliceIn T := by
  obtain ⟨U, hU, hUo, h₀⟩ := mem_nhds_iff.1 (hloc.and hx₀)
  exact ⟨closure H U, isOpen_closure hUo, subset_closure h₀, closure H U ⊓ S, rfl,
    S.isSliceIn_closure_inf hST hUo (fun y hy ↦ (hU hy).2) hW hS fun s hs hsU ↦ (hU hsU).1 hs⟩
