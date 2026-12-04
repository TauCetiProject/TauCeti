/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Coherent
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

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
  neighbourhoods `P k ×ˢ Q k` inside it stage by stage, and the unions of the `P k` and of the
  `Q k` are open. This is Hatcher's argument for products of CW complexes with countably many
  cells.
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

/-- A compact subset `K` of a locally compact subspace `S`, inside an open set `u`, has a compact
neighbourhood in `S` inside `u`: a compact `L ⊆ S ∩ u` containing the trace on `S` of an open set
around `K`. -/
private theorem exists_isCompact_inter_subset {S K u : Set X} [LocallyCompactSpace S]
    (hK : IsCompact K) (hKS : K ⊆ S) (hu : IsOpen u) (hKu : K ⊆ u) :
    ∃ L, IsCompact L ∧ L ⊆ S ∩ u ∧ ∃ O, IsOpen O ∧ K ⊆ O ∧ O ∩ S ⊆ L := by
  have hK' : IsCompact ((↑) ⁻¹' K : Set S) := by
    rwa [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKS]
  obtain ⟨L, hL, hKL, hLu⟩ :=
    exists_compact_between hK' (hu.preimage continuous_subtypeVal) (preimage_mono hKu)
  obtain ⟨O, hO, hOL⟩ := isOpen_induced_iff.1 (isOpen_interior (s := L))
  refine ⟨(↑) '' L, hL.image continuous_subtypeVal, ?_, O, hO, fun k hk ↦ ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.property, hLu hz⟩
  · have hk' : (⟨k, hKS hk⟩ : S) ∈ interior L := hKL hk
    rwa [← hOL, mem_preimage] at hk'
  · rintro z ⟨hzO, hzS⟩
    exact ⟨⟨z, hzS⟩, interior_subset (by rw [← hOL, mem_preimage]; exact hzO), rfl⟩

/-- Compact sets `P ⊆ S` and `Q ⊆ T` of locally compact subspaces with `P ×ˢ Q` inside a set `U`
whose trace on `S ×ˢ T` is open have compact neighbourhoods `P' ⊆ S` and `Q' ⊆ T` in these
subspaces with `P' ×ˢ Q' ⊆ U`: compact sets containing the traces on `S` and `T` of open sets
around `P` and `Q`. -/
private theorem exists_isCompact_prod_subset {S : Set X} {T : Set Z} [LocallyCompactSpace S]
    [LocallyCompactSpace T] {U : Set (X × Z)} (hU : IsOpen ((↑) ⁻¹' U : Set (S ×ˢ T)))
    {P : Set X} {Q : Set Z} (hP : IsCompact P) (hQ : IsCompact Q) (hPS : P ⊆ S) (hQT : Q ⊆ T)
    (hPQ : P ×ˢ Q ⊆ U) :
    ∃ P' Q', (IsCompact P' ∧ IsCompact Q' ∧ P' ⊆ S ∧ Q' ⊆ T ∧ P' ×ˢ Q' ⊆ U) ∧
      (∃ O, IsOpen O ∧ P ⊆ O ∧ O ∩ S ⊆ P') ∧ ∃ O, IsOpen O ∧ Q ⊆ O ∧ O ∩ T ⊆ Q' := by
  -- By the tube lemma `P ×ˢ Q` lies in a product of open sets whose trace on `S ×ˢ T` lies in `U`.
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 hU
  rw [Subtype.preimage_coe_eq_preimage_coe_iff] at hWU
  obtain ⟨u, v, hu, hv, hPu, hQv, huv⟩ := generalized_tube_lemma hP hQ hW fun p hp ↦
    (hWU.symm.subset ⟨prod_mono hPS hQT hp, hPQ hp⟩).2
  obtain ⟨P', hP', hP'S, hO⟩ := exists_isCompact_inter_subset hP hPS hu hPu
  obtain ⟨Q', hQ', hQ'T, hO'⟩ := exists_isCompact_inter_subset hQ hQT hv hQv
  exact ⟨P', Q', ⟨hP', hQ', fun a ha ↦ (hP'S ha).1, fun b hb ↦ (hQ'T hb).1,
    fun p hp ↦ (hWU.subset ⟨⟨(hP'S hp.1).1, (hQ'T hp.2).1⟩,
      huv ⟨(hP'S hp.1).2, (hQ'T hp.2).2⟩⟩).2⟩, hO, hO'⟩

/-- Sets `P k ⊆ A (N + k)` each of which lies, together with the trace on `A (N + k + 1)` of an
open set around it, in the next one form an increasing sequence. -/
private theorem monotone_of_forall_exists {A : ℕ → Set X} (hA : Monotone A) {N : ℕ}
    {P : ℕ → Set X} (hPA : ∀ k, P k ⊆ A (N + k))
    (hP : ∀ k, ∃ O, IsOpen O ∧ P k ⊆ O ∧ O ∩ A (N + k + 1) ⊆ P (k + 1)) : Monotone P :=
  monotone_nat_of_le_succ fun k ↦ by
    obtain ⟨O, -, hPO, hOP⟩ := hP k
    exact fun x hx ↦ hOP ⟨hPO hx, hA (Nat.le_succ _) (hPA k hx)⟩

/-- If sets `P k ⊆ A (N + k)` each lie, together with the trace on `A (N + k + 1)` of an open set
around them, in the next one, their union is open in a space carrying the topology coherent with
the increasing sequence `A`. -/
private theorem isOpen_iUnion_of_forall_exists {A : ℕ → Set X} (hA : Monotone A)
    (hAc : IsCoherentWith (range A)) {N : ℕ} {P : ℕ → Set X} (hPA : ∀ k, P k ⊆ A (N + k))
    (hP : ∀ k, ∃ O, IsOpen O ∧ P k ⊆ O ∧ O ∩ A (N + k + 1) ⊆ P (k + 1)) :
    IsOpen (⋃ k, P k) := by
  refine hAc.isOpen_iff.2 <| forall_mem_range.2 fun n ↦ isOpen_iff_forall_mem_open.2 fun z hz ↦ ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 hz
  obtain ⟨O, hO, hPO, hOP⟩ := hP (max k n)
  refine ⟨(Subtype.val ⁻¹' O : Set (A n)),
    fun (w : A n) (hw : (w : X) ∈ O) ↦ mem_iUnion.2 ⟨_, hOP ⟨hw, hA (by omega) w.property⟩⟩,
    hO.preimage continuous_subtypeVal,
    hPO (monotone_of_forall_exists hA hPA hP (le_max_left k n) hk)⟩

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
  -- A stage at `j` lies in one at `j + 1` together with the traces on `A (j + 1)` and `B (j + 1)`
  -- of open sets around it, as the trace of `U` on `A (j + 1) ×ˢ B (j + 1)` is open.
  have step (j : ℕ) (PQ : Set X × Set Z) (h : Stage j PQ) : ∃ PQ', Stage (j + 1) PQ' ∧
      (∃ O, IsOpen O ∧ PQ.1 ⊆ O ∧ O ∩ A (j + 1) ⊆ PQ'.1) ∧
        ∃ O, IsOpen O ∧ PQ.2 ⊆ O ∧ O ∩ B (j + 1) ⊆ PQ'.2 := by
    have := hAL (j + 1)
    have := hBL (j + 1)
    obtain ⟨P', Q', hPQ', hO, hO'⟩ := exists_isCompact_prod_subset (hU _ (mem_range_self (j + 1)))
      h.1 h.2.1 (h.2.2.1.trans (hA j.le_succ)) (h.2.2.2.1.trans (hB j.le_succ)) h.2.2.2.2
    exact ⟨(P', Q'), hPQ', hO, hO'⟩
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
  have hPA (k : ℕ) : (seq k).1 ⊆ A (N + k) := (hseq k).2.2.1
  have hQB (k : ℕ) : (seq k).2 ⊆ B (N + k) := (hseq k).2.2.2.1
  have hP (k : ℕ) := hnextA (N + k) (seq k) (hseq k)
  have hQ (k : ℕ) := hnextB (N + k) (seq k) (hseq k)
  have hPm := monotone_of_forall_exists hA hPA hP
  have hQm := monotone_of_forall_exists hB hQB hQ
  refine ⟨(⋃ k, (seq k).1) ×ˢ ⋃ k, (seq k).2, ?_,
    (isOpen_iUnion_of_forall_exists hA hAc hPA hP).prod
      (isOpen_iUnion_of_forall_exists hB hBc hQB hQ),
    ⟨mem_iUnion.2 ⟨0, rfl⟩, mem_iUnion.2 ⟨0, rfl⟩⟩⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 ha
  obtain ⟨l, hl⟩ := mem_iUnion.1 hb
  exact (hseq (max k l)).2.2.2.2 ⟨hPm (le_max_left k l) hk, hQm (le_max_right k l) hl⟩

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
