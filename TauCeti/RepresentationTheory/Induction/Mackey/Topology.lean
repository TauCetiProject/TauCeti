/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Quotient.RightRel
import TauCeti.Topology.Algebra.GroupAction.LocallyClosedOrbit
import TauCeti.Topology.Constructions.Basic

/-!
# Topology of Mackey subgroups

For subgroups `U` and `V` of a topological group `G` and `s : G`, the Mackey subgroup
`TauCeti.mackeySubgroup s U V = V ⊓ sUs⁻¹`, read inside `V`, inherits openness, closedness and
compactness from `U`. The conjugation `TauCeti.mackeyToH : V ⊓ sUs⁻¹ → U` is continuous, and so is
the orbit map `TauCeti.mackeyCoset : V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` of the coset `sU`. For `V` open the
orbit maps are open and closed embeddings, so the orbits of `V` on `G ⧸ U` are open and closed. For
`V` σ-compact and `U` closed with `G ⧸ U` locally compact, the orbit map of a locally closed orbit
is an embedding. All orbits are locally closed in this case if there are at most countably many.

## Main definitions

* `Subgroup.continuousMackeyToH`: the conjugation `V ⊓ sUs⁻¹ → U` as a continuous homomorphism;
  `Subgroup.continuous_mackeyToH` states the continuity of `TauCeti.mackeyToH` itself.

## Main results

* `Subgroup.isOpen_mackeySubgroup_subgroupOf`: if `U` is open, `V ⊓ sUs⁻¹` is open in `V`.
* `Subgroup.isClosed_mackeySubgroup_subgroupOf`: if `U` is closed, `V ⊓ sUs⁻¹` is closed in `V`.
* `Subgroup.isCompact_mackeySubgroup_subgroupOf`: if `U` is compact and `V` is closed,
  `V ⊓ sUs⁻¹` is compact in `V`.
* `Subgroup.compactSpace_quotient_mackeySubgroup_subgroupOf`: if `V` is compact modulo the centre of
  `G` and `U` contains the central elements in `V`, then `V` is compact modulo `V ⊓ sUs⁻¹`.
* `TauCeti.isOpenEmbedding_mackeyCoset`, `TauCeti.isClosedEmbedding_mackeyCoset`: for `V` open, the
  orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is an open and a closed embedding.
* `TauCeti.finite_setOf_inter_range_mackeyCoset_nonempty`: for `V` open, a compact subset of
  `G ⧸ U` meets only finitely many orbits of `V`.
* `TauCeti.isLocallyClosed_range_mackeyCoset`: for `V` σ-compact, all orbits of `V` are locally
  closed if there are at most countably many.
* `TauCeti.isEmbedding_mackeyCoset_of_isLocallyClosed_range`: for `V` σ-compact, the orbit map of a
  locally closed orbit is an embedding.
* `TauCeti.isOpenMap_mul_inv_mul_invCosetPreimage`: if the orbit map is an embedding,
  `(u, v) ↦ u s⁻¹ v` is an open map from `U × V` onto the double coset `U s⁻¹ V`.
* `TauCeti.range_mackeyCoset_subset_closure`: the closure of an orbit is a union of orbits.
-/

public section

open Set Function Topology

namespace Subgroup

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] (U V : Subgroup G)

omit [TopologicalSpace G] in
private theorem coe_mackeySubgroup_subgroupOf (s : G) :
    (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) =
      (fun x : V ↦ s⁻¹ * (x : G) * s) ⁻¹' U := by
  ext x
  simp [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]

/-- For an open subgroup `U` of a topological group, every Mackey subgroup `V ⊓ sUs⁻¹` is open in
`V`. -/
theorem isOpen_mackeySubgroup_subgroupOf [SeparatelyContinuousMul G] (hU : IsOpen (U : Set G))
    (s : G) : IsOpen (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) := by
  rw [coe_mackeySubgroup_subgroupOf]
  exact hU.preimage (by fun_prop)

variable {U} in
/-- For a closed subgroup `U` of a topological group, every Mackey subgroup `V ⊓ sUs⁻¹` is closed in
`V`. -/
theorem isClosed_mackeySubgroup_subgroupOf [SeparatelyContinuousMul G] (hU : IsClosed (U : Set G))
    (s : G) : IsClosed (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) := by
  rw [coe_mackeySubgroup_subgroupOf]
  exact hU.preimage (by fun_prop)

/-- For a compact subgroup `U` and a closed subgroup `V` of a topological group, every Mackey
subgroup `V ⊓ sUs⁻¹` is compact. -/
theorem isCompact_mackeySubgroup_subgroupOf [SeparatelyContinuousMul G]
    (hV : IsClosed (V : Set G)) (hU : IsCompact (U : Set G)) (s : G) :
    IsCompact (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) := by
  have e : (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) =
      Subtype.val ⁻¹' ((fun k ↦ s * k * s⁻¹) '' (U : Set G)) := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff,
      Set.mem_preimage, Set.mem_image]
    refine ⟨fun hx ↦ ⟨_, hx.2, by group⟩, ?_⟩
    rintro ⟨k, hk, e⟩
    refine ⟨x.property, ?_⟩
    rw [← e]
    simpa [mul_assoc] using hk
  rw [e]
  exact hV.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hU.image ((continuous_mul_const _).comp (continuous_const_mul s)))

/-- If `V` is compact modulo the centre of `G`, and `U` contains the central elements of `G` lying
in `V`, then `V` is compact modulo every Mackey subgroup `V ⊓ sUs⁻¹`. -/
theorem compactSpace_quotient_mackeySubgroup_subgroupOf {U V : Subgroup G}
    [CompactSpace (V ⧸ (center G).subgroupOf V)] (h : center G ⊓ V ≤ U) (s : G) :
    CompactSpace (V ⧸ (mackeySubgroup s U V).subgroupOf V) := by
  refine compactSpace_quotient_of_le (H := (center G).subgroupOf V) fun z hz ↦ ?_
  have hz' : s * (z : G) = z * s := mem_center_iff.1 hz s
  refine mem_subgroupOf.2 (mem_mackeySubgroup_iff.2 ⟨z.property, ?_⟩)
  rw [mul_assoc, ← hz', inv_mul_cancel_left]
  exact h ⟨hz, z.property⟩

/-- The conjugation `TauCeti.mackeyToH s U V : V ⊓ sUs⁻¹ → U`, `y ↦ s⁻¹ y s`, as a continuous
homomorphism. This is exposed, so that restriction along it is by definition the representation
`Representation.mackeyRep`, which is restriction along `TauCeti.mackeyToH`. -/
@[expose] def continuousMackeyToH [SeparatelyContinuousMul G] (s : G) :
    ((mackeySubgroup s U V).subgroupOf V) →ₜ* U where
  toMonoidHom := mackeyToH s U V
  continuous_toFun := continuous_induced_rng.2 <| by
    simp only [OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, Function.comp_def,
      coe_mackeyToH_apply]
    exact ((continuous_mul_const s).comp (continuous_const_mul s⁻¹)).comp
      (continuous_subtypeVal.comp continuous_subtypeVal)

/-- `Subgroup.continuousMackeyToH` evaluates as `TauCeti.mackeyToH`. -/
@[simp]
theorem continuousMackeyToH_apply [SeparatelyContinuousMul G] (s : G)
    (y : (mackeySubgroup s U V).subgroupOf V) :
    continuousMackeyToH U V s y = mackeyToH s U V y :=
  (rfl)

/-- The homomorphism underlying `Subgroup.continuousMackeyToH` is `TauCeti.mackeyToH`. -/
@[simp]
theorem coe_continuousMackeyToH [SeparatelyContinuousMul G] (s : G) :
    (continuousMackeyToH U V s : (mackeySubgroup s U V).subgroupOf V →* U) = mackeyToH s U V :=
  (rfl)

/-- The conjugation `TauCeti.mackeyToH s U V : V ⊓ sUs⁻¹ → U`, `y ↦ s⁻¹ y s`, is continuous. -/
@[fun_prop]
theorem continuous_mackeyToH [SeparatelyContinuousMul G] (s : G) : Continuous (mackeyToH s U V) :=
  (continuousMackeyToH U V s).continuous

end Subgroup

namespace TauCeti

variable {G : Type*} [Group G]

private theorem mackeyCoset_comp_mk (s : G) (U V : Subgroup G) :
    mackeyCoset s U V ∘ QuotientGroup.mk = fun x : V ↦ ((x * s : G) : G ⧸ U) :=
  funext (mackeyCoset_mk s U V)

variable [TopologicalSpace G]

/-- The orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is continuous. -/
@[fun_prop]
theorem continuous_mackeyCoset [SeparatelyContinuousMul G] (s : G) (U V : Subgroup G) :
    Continuous (mackeyCoset s U V) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff, mackeyCoset_comp_mk]
  exact QuotientGroup.continuous_mk.comp ((continuous_mul_const s).comp continuous_subtypeVal)

/-- An orbit of `V` on `G ⧸ U` that meets the closure of another one is contained in it. -/
theorem range_mackeyCoset_subset_closure {s s' : G} {U V : Subgroup G}
    [ContinuousConstSMul V (G ⧸ U)]
    (h : (range (mackeyCoset s U V) ∩ closure (range (mackeyCoset s' U V))).Nonempty) :
    range (mackeyCoset s U V) ⊆ closure (range (mackeyCoset s' U V)) := by
  rw [range_eq_orbit (mackeyCoset_smul s U V), range_eq_orbit (mackeyCoset_smul s' U V)] at *
  obtain ⟨x, hx, hx'⟩ := h
  rw [← MulAction.orbit_eq_iff.2 hx]
  exact subset_closure.trans (MulAction.closure_orbit_subset_closure_orbit hx')

variable [SeparatelyContinuousMul G] {V : Subgroup G}

/-- For an open subgroup `V`, the orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is open. -/
theorem isOpenMap_mackeyCoset (hV : IsOpen (V : Set G)) (s : G) (U : Subgroup G) :
    IsOpenMap (mackeyCoset s U V) := by
  have hq : IsQuotientMap (QuotientGroup.mk : V → V ⧸ (mackeySubgroup s U V).subgroupOf V) :=
    QuotientGroup.isQuotientMap_mk _
  refine IsOpenMap.of_comp hq.continuous hq.surjective ?_
  rw [mackeyCoset_comp_mk]
  exact (QuotientGroup.isOpenMap_coe.comp (isOpenMap_mul_right s)).comp hV.isOpenMap_subtypeVal

/-- For an open subgroup `V`, the orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is an open embedding. In
particular the orbit of `sU` is open and homeomorphic to `V ⧸ (V ⊓ sUs⁻¹)`. -/
theorem isOpenEmbedding_mackeyCoset (hV : IsOpen (V : Set G)) (s : G) (U : Subgroup G) :
    IsOpenEmbedding (mackeyCoset s U V) :=
  .of_continuous_injective_isOpenMap (continuous_mackeyCoset s U V) (mackeyCoset_injective s U V)
    (isOpenMap_mackeyCoset hV s U)

/-- For an open subgroup `V`, the orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is a closed embedding. In
particular the orbit of `sU` is closed; it is open by `TauCeti.isOpenEmbedding_mackeyCoset`. -/
theorem isClosedEmbedding_mackeyCoset (hV : IsOpen (V : Set G)) (s : G) (U : Subgroup G) :
    IsClosedEmbedding (mackeyCoset s U V) := by
  refine ⟨(isOpenEmbedding_mackeyCoset hV s U).isEmbedding, ?_⟩
  -- All orbits of `V` are open, so each of them is closed.
  rw [range_eq_orbit (mackeyCoset_smul s U V)]
  refine isClosed_orbit_of_forall_isOpen_orbit (fun x ↦ ?_) _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  have h := (isOpenEmbedding_mackeyCoset hV a U).isOpen_range
  rw [range_eq_orbit (mackeyCoset_smul a U V)] at h
  simpa using h

/-- A compact subset of `G ⧸ U` meets only finitely many orbits of the open subgroup `V`. -/
theorem finite_setOf_inter_range_mackeyCoset_nonempty (hV : IsOpen (V : Set G)) (U : Subgroup G)
    (r : DoubleCoset.Quotient (V : Set G) (U : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk V U (r D) = D) {S : Set (G ⧸ U)} (hS : IsCompact S) :
    {D : DoubleCoset.Quotient (V : Set G) (U : Set G) |
      (S ∩ range (mackeyCoset (r D) U V)).Nonempty}.Finite := by
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun D ↦ range (mackeyCoset (r D) U V))
    (fun D ↦ (isOpenEmbedding_mackeyCoset hV (r D) U).isOpen_range)
    ((subset_univ S).trans (iUnion_range_mackeyCoset U V r hr).ge)
  refine T.finite_toSet.subset fun D ⟨t, htS, htD⟩ ↦ ?_
  obtain ⟨D', hD', ht⟩ := mem_iUnion₂.1 (hT htS)
  obtain rfl : D = D' := by
    simpa only [hr] using doubleCosetMk_eq_of_mem_range_mackeyCoset htD ht
  exact hD'

section Embedding

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {s : G}
  {U V : Subgroup G}

/-- **Countably many orbits are locally closed.** Let `U` be closed, `G ⧸ U` locally compact and `V`
σ-compact. If there are at most countably many double cosets in `V \ G / U`, every orbit of `V` on
`G ⧸ U` is locally closed. -/
theorem isLocallyClosed_range_mackeyCoset [LocallyCompactSpace (G ⧸ U)] [SigmaCompactSpace V]
    [Countable (DoubleCoset.Quotient (V : Set G) (U : Set G))] (hU : IsClosed (U : Set G)) (s : G) :
    IsLocallyClosed (range (mackeyCoset s U V)) := by
  -- `G ⧸ U` is Hausdorff because `U` is closed.
  have := hU
  have : Countable (MulAction.orbitRel.Quotient V (G ⧸ U)) := by
    refine Surjective.countable (f := fun D : DoubleCoset.Quotient (V : Set G) (U : Set G) ↦
      (Quotient.mk'' (D.out : G ⧸ U) : MulAction.orbitRel.Quotient V (G ⧸ U))) fun q ↦ ?_
    induction q using Quotient.inductionOn with | h t =>
    obtain ⟨D, u, rfl⟩ := mem_iUnion.1
      ((iUnion_range_mackeyCoset U V _ DoubleCoset.out_eq').ge (mem_univ t))
    refine ⟨D, (Quotient.sound' ?_).symm⟩
    induction u using QuotientGroup.induction_on with | H v =>
    exact ⟨v, (mackeyCoset_mk _ U V v).symm⟩
  rw [range_eq_orbit (mackeyCoset_smul s U V)]
  exact isLocallyClosed_orbit_of_countable _

/-- **Locally closed orbits are embedded.** Let `U` be closed, `G ⧸ U` locally compact
and `V` σ-compact. If the orbit of `sU` under `V` is locally closed in `G ⧸ U`, the orbit map
`V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is an embedding. -/
theorem isEmbedding_mackeyCoset_of_isLocallyClosed_range [LocallyCompactSpace (G ⧸ U)]
    [SigmaCompactSpace V] (hU : IsClosed (U : Set G))
    (h : IsLocallyClosed (range (mackeyCoset s U V))) : IsEmbedding (mackeyCoset s U V) :=
  -- `G ⧸ U` is Hausdorff because `U` is closed.
  have := hU
  isEmbedding_of_isLocallyClosed_range (mackeyCoset_injective s U V) (mackeyCoset_smul s U V) h

/-- If the orbit map `V ⧸ (V ⊓ sUs⁻¹) → G ⧸ U` is an embedding, then multiplication
`(u, v) ↦ u s⁻¹ v` is an open map from `U × V` to the double coset `U s⁻¹ V`, which is the preimage
of the orbit under `g ↦ g⁻¹ U`. -/
theorem isOpenMap_mul_inv_mul_invCosetPreimage (h : IsInducing (mackeyCoset s U V)) :
    IsOpenMap fun p : U × V ↦ (⟨p.1 * s⁻¹ * p.2,
      mem_invCosetPreimage_range_mackeyCoset_iff.2 ⟨p.1, p.2, rfl⟩⟩ :
        U.invCosetPreimage (range (mackeyCoset s U V))) := by
  -- The map is the pullback of `(x, v) ↦ (x, v⁻¹ s U)`, an open map from `G × V` to the product of
  -- `G` and the orbit, along `x ↦ (x, x⁻¹ U)`.
  have he : IsEmbedding (mackeyCoset s U V) := ⟨h, mackeyCoset_injective s U V⟩
  refine IsOpenMap.of_comp_eq_comp
    (f := Prod.map id fun v : V ↦ he.toHomeomorph ((v⁻¹ : V) : V ⧸ _))
    (i := fun p : U × V ↦ ((p.1 * s⁻¹ * p.2 : G), p.2))
    (j := fun x ↦ ((x : G), ⟨(((x : G)⁻¹ : G) : G ⧸ U),
      Subgroup.mem_invCosetPreimage.1 x.property⟩))
    (IsOpenMap.id.prodMap <|
      he.toHomeomorph.isOpenMap.comp QuotientGroup.isOpenQuotientMap_mk_inv.isOpenMap)
    ?_ ?_ (fun x y hxy ↦ Subtype.ext (congrArg Prod.fst hxy)) ?_ ?_
  · -- `u` is recovered from `(u s⁻¹ v, v)` by a continuous map.
    refine .of_comp (g := fun p : G × V ↦ (p.1 * (s⁻¹ * (p.2 : G))⁻¹, p.2)) (by fun_prop)
      (by fun_prop) ?_
    convert (IsInducing.subtypeVal (t := (U : Set G))).prodMap (IsInducing.id (X := V)) using 1
    ext p <;> simp [mul_assoc]
  · exact continuous_subtypeVal.prodMk <|
      (QuotientGroup.isOpenQuotientMap_mk_inv.continuous.comp continuous_subtypeVal).subtype_mk _
  · ext p <;> simp [QuotientGroup.eq, mul_assoc]
  · rintro ⟨y, v⟩ ⟨x, hx⟩
    obtain ⟨rfl, hx⟩ := Prod.ext_iff.1 hx
    have hm : (((x : G)⁻¹ : G) : G ⧸ U) = (((s⁻¹ * v : G)⁻¹ : G) : G ⧸ U) := by
      simpa using congrArg Subtype.val hx
    exact ⟨(⟨_, QuotientGroup.mk_inv_eq_mk_inv_iff.1 hm⟩, v), by simp [mul_assoc]⟩

end Embedding

end TauCeti
