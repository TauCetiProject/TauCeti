/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# Coherent covers: gluing maps, products, compact subsets and compact generation

A space `X` carries the topology coherent with a family of subsets `S i`
(`Topology.IsCoherentWith (Set.range S)`) when a set is open as soon as its trace on each `S i` is
open in `S i`. The union of the skeleta of a CW complex carries such a topology, and so does any
space covered by a family of subsets each point has a neighbourhood in.

When the `S i` cover `X`, this file records four consequences.

* Continuous maps on the `S i` which agree on overlaps glue to a continuous map on `X`
  (`ContinuousMap.liftCoherent`). This is the coherent analogue of Mathlib's
  `ContinuousMap.liftCover`, which asks instead that every point have a neighbourhood in some
  `S i`.
* If `Z` is locally compact, then `Z × X` carries the topology coherent with the products
  `Z × S i` (`Topology.IsCoherentWith.univ_prod`). In particular, with `Z` the unit interval,
  homotopies defined on the `S i` and agreeing on overlaps glue to a homotopy on `X`.
* If `X` and `Z` are the unions of increasing sequences `A n` and `B n` of locally compact
  subspaces and carry the topologies coherent with them, then `X × Z` carries the topology
  coherent with the products `A n ×ˢ B n` (`Topology.IsCoherentWith.prod`), although neither
  factor need be locally compact. Around a point of a set whose traces on the `A n ×ˢ B n` are
  open, the tube lemma and the local compactness of the `A n` and `B n` grow compact
  neighbourhoods `P k ×ˢ Q k` inside it stage by stage
  (`TauCeti.exists_mem_nhdsSetWithin_isCompact_prod_subset`). The unions of the `P k` and of the
  `Q k` are open, as each `P k` is a neighbourhood of the previous one within an `A n`
  (`Topology.IsCoherentWith.isOpen_iUnion_of_mem_nhdsSetWithin`). This is Hatcher's argument for
  products of CW complexes with countably many cells.
* If `X` is `T1` and the cover is an increasing sequence `A 0 ⊆ A 1 ⊆ ⋯`, every compact subset
  of `X` lies in some `A n` (`Topology.IsCoherentWith.exists_subset_of_isCompact`), so maps from
  compact spaces factor through a finite stage.

The covering hypothesis cannot be dropped in the second statement: points outside every `S i`
form an open discrete subspace of `X`, while their products with `Z` need not be discrete.

A space carrying the topology coherent with compactly generated subspaces is compactly generated
(`Topology.IsCoherentWith.uCompactlyGeneratedSpace`). With the third statement, the product of two
`k_ω`-spaces, unions of increasing sequences of compact Hausdorff subspaces carrying the topologies
coherent with them, is compactly generated.

Finally, a set is closed as soon as it meets every member of the family in a closed subset of `X`
(`Topology.IsCoherentWith.isClosed_of_forall_isClosed_inter`), a restatement of
`Topology.IsCoherentWith.isClosed_iff` with intersections in place of preimages in the subtypes.

A function is continuous on an open set `U` as soon as it is continuous on the intersection of `U`
with every member of the family (`Topology.IsCoherentWith.continuousOn_iff_of_isOpen`). So, for a
family of two sets `A` and `B`, a function continuous on `A ∩ U` and a function continuous on
`B ∩ U` which agree on `A ∩ B ∩ U` glue to a function that is continuous on `U`
(`Topology.IsCoherentWith.continuousOn_piecewise`).

A space carries the topology coherent with every locally finite family of closed sets covering it
(`Topology.IsCoherentWith.of_locallyFinite_closed_cover`), so continuous maps on the members of
such a cover which agree on overlaps glue to a continuous map.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Appendix, Theorem A.6.
* S. P. Franklin and B. V. Smith Thomas, *A survey of `k_ω`-spaces*, Topology Proc. 2 (1977),
  111–124.
-/

public section

universe u

open Set

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {ι : Type*} {S : ι → Set X}

namespace Topology.IsCoherentWith

/-- **Products with a locally compact space.** If `X` carries the topology coherent with a cover
`S i` and `Z` is locally compact, then `Z × X` carries the topology coherent with the products
`Z × S i`. -/
theorem univ_prod [LocallyCompactSpace Z] (hS : IsCoherentWith (range S)) (hSX : ⋃ i, S i = univ) :
    IsCoherentWith (range fun i ↦ (univ : Set Z) ×ˢ S i) := by
  refine .of_continuous_prop fun g hg ↦ ?_
  have hg' (i : ι) : ContinuousOn g (univ ×ˢ S i) := hg _ (mem_range_self i)
  -- Curry `g` to a map `G` from `X` into `C(Z, Prop)`; it is continuous on each `S i`, hence
  -- continuous, and `g` is recovered by evaluation, which is continuous as `Z` is locally compact.
  have hslice (x : X) : Continuous fun z ↦ g (z, x) := by
    obtain ⟨i, hx⟩ := mem_iUnion.1 (hSX ▸ mem_univ x)
    exact (hg' i).comp_continuous (continuous_id.prodMk continuous_const)
      fun z ↦ ⟨mem_univ z, hx⟩
  let G : X → C(Z, Prop) := fun x ↦ ⟨fun z ↦ g (z, x), hslice x⟩
  have hG : Continuous G := by
    refine hS.continuous_iff.2 <| forall_mem_range.2 fun i ↦ ?_
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun p : S i × Z ↦ g (p.2, p.1) :=
      (hg' i).comp_continuous (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst))
        fun p ↦ ⟨mem_univ _, p.1.property⟩
    exact (ContinuousMap.curry ⟨_, hc⟩).continuous
  exact continuous_eval.comp ((hG.comp continuous_snd).prodMk continuous_fst)

/-- **Open unions of growing sets.** In a space carrying the topology coherent with an increasing
sequence `A n`, an increasing sequence of sets `P k`, each a neighbourhood of the previous one
within `A (k + 1)`, has an open union. -/
theorem isOpen_iUnion_of_mem_nhdsSetWithin {A P : ℕ → Set X} (hA : Monotone A)
    (hAc : IsCoherentWith (range A)) (hPm : Monotone P)
    (hP : ∀ k, P (k + 1) ∈ 𝓝ˢ[A (k + 1)] (P k)) : IsOpen (⋃ k, P k) := by
  refine hAc.isOpen_iff.2 <| forall_mem_range.2 fun n ↦ isOpen_iff_forall_mem_open.2 fun z hz ↦ ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  -- An open set around `P (max k n) ∋ z` has its trace on `A n` in `P (max k n + 1)`.
  obtain ⟨O, hO, hPO, hOP⟩ := mem_nhdsSetWithin.1 (hP (max k n))
  exact ⟨(Subtype.val ⁻¹' O : Set (A n)),
    fun (w : A n) (hw : (w : X) ∈ O) ↦ mem_iUnion.2 ⟨_, hOP ⟨hw, hA (by omega) w.property⟩⟩,
    hO.preimage continuous_subtypeVal, hPO (hPm (le_max_left k n) hk)⟩

/-- **Products of `k_ω`-spaces.** Let `X` and `Z` be the unions of increasing sequences `A n` and
`B n` of subsets, locally compact in their subspace topologies, and carry the topologies coherent
with them. Then `X × Z` carries the topology coherent with the products `A n ×ˢ B n`. For
`k_ω`-spaces the `A n` and `B n` are compact Hausdorff. -/
theorem prod {A : ℕ → Set X} {B : ℕ → Set Z} (hA : Monotone A) (hAc : IsCoherentWith (range A))
    (hAX : ⋃ n, A n = univ) (hAL : ∀ n, LocallyCompactSpace (A n)) (hB : Monotone B)
    (hBc : IsCoherentWith (range B)) (hBZ : ⋃ n, B n = univ)
    (hBL : ∀ n, LocallyCompactSpace (B n)) :
    IsCoherentWith (range fun n ↦ A n ×ˢ B n) := by
  refine ⟨fun U hU ↦ isOpen_iff_forall_mem_open.2 fun ⟨x, z⟩ hxz ↦ ?_⟩
  -- The stages of the construction: compact `P ⊆ A j` and `Q ⊆ B j` with `P ×ˢ Q ⊆ U`.
  let Stage (j : ℕ) (PQ : Set X × Set Z) : Prop :=
    IsCompact PQ.1 ∧ IsCompact PQ.2 ∧ PQ.1 ⊆ A j ∧ PQ.2 ⊆ B j ∧ PQ.1 ×ˢ PQ.2 ⊆ U
  -- A stage at `j` has a stage at `j + 1` as neighbourhoods within `A (j + 1)` and `B (j + 1)`,
  -- as the trace of `U` on `A (j + 1) ×ˢ B (j + 1)` is open.
  have step (j : ℕ) (PQ : Set X × Set Z) (h : Stage j PQ) : ∃ PQ', Stage (j + 1) PQ' ∧
      PQ'.1 ∈ 𝓝ˢ[A (j + 1)] PQ.1 ∧ PQ'.2 ∈ 𝓝ˢ[B (j + 1)] PQ.2 := by
    have := hAL (j + 1)
    have := hBL (j + 1)
    have hPA := h.2.2.1.trans (hA j.le_succ)
    have hQB := h.2.2.2.1.trans (hB j.le_succ)
    have hUj : U ∈ 𝓝ˢ[A (j + 1) ×ˢ B (j + 1)] (PQ.1 ×ˢ PQ.2) := by
      have := mem_nhdsSet_subtype_iff_nhdsSetWithin.1
        ((hU _ (mem_range_self (j + 1))).mem_nhdsSet.2 (preimage_mono h.2.2.2.2))
      rw [Subtype.image_preimage_coe, inter_eq_right.2 (prod_mono hPA hQB)] at this
      exact Filter.mem_of_superset this (image_preimage_subset _ _)
    obtain ⟨P', hP', Q', hQ', hPQ'⟩ :=
      TauCeti.exists_mem_nhdsSetWithin_isCompact_prod_subset h.1 h.2.1 hPA hQB hUj
    exact ⟨(P', Q'), hPQ', hP', hQ'⟩
  choose! next hnext hnextA hnextB using step
  obtain ⟨N, hxN, hzN⟩ : ∃ N, x ∈ A N ∧ z ∈ B N := by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAX ▸ mem_univ x)
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hBZ ▸ mem_univ z)
    exact ⟨max n m, hA (le_max_left n m) hn, hB (le_max_right n m) hm⟩
  -- The stages grown from `({x}, {z})`; their unions are open and their product lies in `U`.
  let seq (k : ℕ) : Set X × Set Z := Nat.rec ({x}, {z}) (fun k PQ ↦ next (N + k) PQ) k
  have hseq (k : ℕ) : Stage (N + k) (seq k) := by
    induction k with
    | zero => exact ⟨isCompact_singleton, isCompact_singleton, singleton_subset_iff.2 hxN,
        singleton_subset_iff.2 hzN, by simpa [seq] using hxz⟩
    | succ k ih => exact hnext _ _ ih
  have hP (k : ℕ) := hnextA (N + k) (seq k) (hseq k)
  have hQ (k : ℕ) := hnextB (N + k) (seq k) (hseq k)
  -- Each stage lies in the next, a neighbourhood of it within a larger `A n` or `B n`.
  have hPm : Monotone fun k ↦ (seq k).1 := monotone_nat_of_le_succ fun k y hy ↦
    principal_inter_le_nhdsSetWithin (hP k) ⟨hy, hA (Nat.le_succ _) ((hseq k).2.2.1 hy)⟩
  have hQm : Monotone fun k ↦ (seq k).2 := monotone_nat_of_le_succ fun k y hy ↦
    principal_inter_le_nhdsSetWithin (hQ k) ⟨hy, hB (Nat.le_succ _) ((hseq k).2.2.2.1 hy)⟩
  refine ⟨(⋃ k, (seq k).1) ×ˢ ⋃ k, (seq k).2, ?_,
    (isOpen_iUnion_of_mem_nhdsSetWithin hA hAc hPm fun k ↦
      nhdsSetWithin_mono_right (hA (by omega)) (hP k)).prod
    (isOpen_iUnion_of_mem_nhdsSetWithin hB hBc hQm fun k ↦
      nhdsSetWithin_mono_right (hB (by omega)) (hQ k)),
    ⟨mem_iUnion.2 ⟨0, rfl⟩, mem_iUnion.2 ⟨0, rfl⟩⟩⟩
  rw [← iUnion_prod_of_monotone hPm hQm]
  exact iUnion_subset fun k ↦ (hseq k).2.2.2.2

/-- **Compact subsets of an increasing union lie in a finite stage.** If a `T1` space `X` is the
union of an increasing sequence `A n` and carries the topology coherent with it, then every compact
subset of `X` lies in some `A n`. -/
theorem exists_subset_of_isCompact [T1Space X] {A : ℕ → Set X} (hA : Monotone A)
    (hAc : IsCoherentWith (range A)) (hAX : ⋃ n, A n = univ) {K : Set X} (hK : IsCompact K) :
    ∃ n, K ⊆ A n := by
  by_contra! h
  -- Otherwise choose `x n ∈ K` outside `A n`. Only finitely many `x k` lie in a given `A m`, so
  -- every subset of the range `D` of `x` is closed: `D` is closed and discrete in `K`, hence
  -- finite, and then it lies in some `A m`, which `x m` does not.
  choose x hxK hxA using fun n ↦ not_subset.1 (h n)
  have hcl (E : Set X) (hE : E ⊆ range x) : IsClosed E := by
    refine hAc.isClosed_iff.2 <| forall_mem_range.2 fun m ↦ Finite.isClosed ?_
    refine ((finite_Iio m).image x).preimage Subtype.val_injective.injOn |>.subset fun y hy ↦ ?_
    obtain ⟨k, hk⟩ := hE hy
    exact ⟨k, lt_of_not_ge fun hmk ↦ hxA k (hk ▸ hA hmk y.property), hk⟩
  have hfin : (range x).Finite :=
    (hK.of_isClosed_subset (hcl _ Subset.rfl) (range_subset_iff.2 hxK)).finite <|
      isDiscrete_iff_forall_mem_exists_isClosed.2 fun E hE ↦ ⟨E, hcl E hE, inter_eq_left.2 hE⟩
  choose n hn using fun y ↦ mem_iUnion.1 (hAX ▸ mem_univ y)
  obtain ⟨m, hm⟩ := (hfin.image n).bddAbove
  exact hxA m (hA (hm (mem_image_of_mem n (mem_range_self m))) (hn (x m)))

/-- A space carrying the topology coherent with a family of compactly generated subspaces is
compactly generated. -/
theorem uCompactlyGeneratedSpace (hS : IsCoherentWith (range S))
    (hSc : ∀ i, UCompactlyGeneratedSpace.{u} (S i)) : UCompactlyGeneratedSpace.{u} X :=
  uCompactlyGeneratedSpace_of_isOpen fun _ hs ↦ hS.isOpen_iff.2 <| forall_mem_range.2 fun i ↦
    have := hSc i
    UCompactlyGeneratedSpace.isOpen fun K f ↦
      hs K ((⟨Subtype.val, continuous_subtypeVal⟩ : C(S i, X)).comp f)

/-- **Continuity on an open set.** If `X` carries the topology coherent with a family `S` of
subsets, then a function is continuous on an open set `U` as soon as it is continuous on the
intersection of `U` with each member of `S`. -/
theorem continuousOn_iff_of_isOpen {S : Set (Set X)} (hS : IsCoherentWith S) {U : Set X}
    (hU : IsOpen U) {f : X → Z} : ContinuousOn f U ↔ ∀ s ∈ S, ContinuousOn f (s ∩ U) := by
  refine ⟨fun h _ _ ↦ h.mono inter_subset_right, fun h ↦ (continuousOn_open_iff hU).2 fun t ht ↦
    hS.isOpen_iff.2 fun s hs ↦ ?_⟩
  have hsU := h s hs
  rw [← Subtype.image_preimage_val, IsInducing.subtypeVal.continuousOn_image_iff] at hsU
  exact hsU.isOpen_inter_preimage (hU.preimage continuous_subtypeVal) ht

/-- **Gluing two functions along a coherent pair.** Let `X` carry the topology coherent with two
subsets `A` and `B`, and let `U` be an open set. If `f` is continuous on `A ∩ U`, `g` is continuous
on `B ∩ U`, and they agree on `A ∩ B ∩ U`, then the function equal to `f` on `A` and to `g` off `A`
is continuous on `U`. -/
theorem continuousOn_piecewise {A B U : Set X} [∀ x, Decidable (x ∈ A)]
    (h : IsCoherentWith {A, B}) (hU : IsOpen U) {f g : X → Z} (hf : ContinuousOn f (A ∩ U))
    (hg : ContinuousOn g (B ∩ U)) (hfg : EqOn f g (A ∩ B ∩ U)) :
    ContinuousOn (A.piecewise f g) U := by
  refine (h.continuousOn_iff_of_isOpen hU).2 ?_
  rintro _ (rfl | rfl)
  · exact hf.congr ((piecewise_eqOn _ _ _).mono inter_subset_left)
  · exact hg.congr <| (eqOn_piecewise _).2
      ⟨fun x hx ↦ hfg ⟨⟨hx.2, hx.1.1⟩, hx.1.2⟩, eqOn_refl _ _⟩

/-- **Locally finite closed covers.** If `S i` is a locally finite family of closed subsets of `X`
covering `X`, then `X` carries the topology coherent with the `S i`. -/
theorem of_locallyFinite_closed_cover (hfin : LocallyFinite S) (hcover : ⋃ i, S i = univ)
    (hclosed : ∀ i, IsClosed (S i)) : IsCoherentWith (range S) := by
  refine of_continuous_prop fun f hf ↦ ?_
  exact hfin.continuous hcover hclosed (forall_mem_range.mp hf)

end Topology.IsCoherentWith

namespace ContinuousMap

variable (S) (φ : ∀ i, C(S i, Z))
  (hφ : ∀ (i j) (x : X) (hxi : x ∈ S i) (hxj : x ∈ S j), φ i ⟨x, hxi⟩ = φ j ⟨x, hxj⟩)
  (hS : Topology.IsCoherentWith (range S)) (hSX : ⋃ i, S i = univ)

/-- Continuous maps `φ i` on the members of a cover `S i` of `X` which agree on overlaps glue to a
continuous map on `X`, provided `X` carries the topology coherent with the cover. -/
noncomputable def liftCoherent : C(X, Z) :=
  mk (Set.liftCover S (fun i ↦ φ i) hφ hSX) <| hS.continuous_iff.2 <| forall_mem_range.2 fun i ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    simpa +unfoldPartialApp only [Set.domRestrict, Set.liftCover_coe] using map_continuous (φ i)

variable {S φ hφ hS hSX}

@[simp]
theorem liftCoherent_coe {i : ι} (x : S i) : liftCoherent S φ hφ hS hSX x = φ i x := by
  rw [liftCoherent, coe_mk, Set.liftCover_coe _]

@[simp]
theorem liftCoherent_restrict {i : ι} : (liftCoherent S φ hφ hS hSX).restrict (S i) = φ i := by
  ext
  simp only [restrict_apply, liftCoherent_coe]

end ContinuousMap

/-- If `X` carries the topology coherent with a family `S` of subsets, then a set which meets every
member of `S` in a closed set is closed. -/
theorem Topology.IsCoherentWith.isClosed_of_forall_isClosed_inter {X : Type*} [TopologicalSpace X]
    {S : Set (Set X)} (hS : IsCoherentWith S) {t : Set X} (ht : ∀ s ∈ S, IsClosed (t ∩ s)) :
    IsClosed t := by
  refine hS.isClosed_iff.2 fun s hs ↦ ?_
  have := (ht s hs).preimage (continuous_subtypeVal (p := (· ∈ s)))
  rwa [preimage_inter, Subtype.coe_preimage_self, inter_univ] at this
