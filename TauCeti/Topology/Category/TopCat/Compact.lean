/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Topology.Category.TopCat.Limits.Basic

/-!
# Compact subsets of colimits in `TopCat`

A space built as a sequential colimit of `T1` spaces along injective maps, such as the skeletal
filtration of the realization of a simplicial space, carries the final topology of its stages.
This file shows that compact subsets of such a colimit cannot spread over infinitely many stages,
and that the final topology is compactly generated as soon as the stages are.

* In the colimit of any diagram of `T1` spaces, a set whose preimage in every stage is finite is
  closed (`CategoryTheory.Limits.IsColimit.isClosed_of_forall_finite_preimage`), and since the
  same holds for all of its subsets, it is discrete
  (`TauCeti.TopCat.isDiscrete_of_forall_finite_preimage`).
* For a sequence of `T1` spaces along injective maps, every compact subset of the colimit lies in
  the image of one stage (`TauCeti.TopCat.exists_subset_range_ι_of_isCompact`). If the maps from
  the stages to the colimit are embeddings, the maps of the sequence are injective
  (`TauCeti.TopCat.injective_map_of_injective_ι_app`), and every continuous map from a compact
  space into the colimit therefore factors continuously through one stage
  (`TauCeti.TopCat.exists_lift_of_compactSpace`). This supplies the compact-support hypothesis
  of `TauCeti.isColimitMapCoconeToSSet` and `TauCeti.isColimitMapCoconeSingularHomology`, so
  that singular chains and singular homology of such a colimit are computed stagewise.
* If such a colimit is path connected, then for points `bₙ` of the stages compatible with the maps
  of the sequence, every point of a stage is joined to the base point within some later stage
  (`TauCeti.TopCat.exists_map_mem_pathComponent`), since a path in the colimit lies in one stage.
* A colimit of compactly generated spaces in `TopCat` is compactly generated
  (`TauCeti.TopCat.uCompactlyGeneratedSpace_of_isColimit`), so such a colimit needs no
  replacement of its topology by the associated compactly generated one.

For the compactness statement, a compact set `K` meeting points outside every stage contains a
sequence of points `x k` lying in a stage of strictly increasing index `n (k + 1)` but outside the
stage of index `n k`. Every stage meets the set of these points in finitely many of them, so the
set is closed and discrete in the colimit, and as a closed subset of `K` it is compact, hence
finite, which is impossible.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Proposition A.1, that a compact subset of a CW complex meets only finitely many cells.
* M. Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical
  Society, 1999, Section 2.4, on compact spaces and sequential colimits of `T1` spaces.
-/

public section

open CategoryTheory Limits Topology Set

universe w w' v u

namespace TauCeti.TopCat

section Colimit

variable {J : Type w} [Category.{w'} J] {F : J ⥤ TopCat.{u}} {c : Cocone F}

/-- In the colimit of a diagram of `T1` spaces in `TopCat`, a set meeting every stage in
finitely many points is discrete. -/
theorem isDiscrete_of_forall_finite_preimage [∀ j, T1Space (F.obj j)] (hc : IsColimit c)
    {S : Set c.pt} (hS : ∀ j, (c.ι.app j ⁻¹' S).Finite) : IsDiscrete S :=
  isDiscrete_iff_forall_mem_exists_isClosed.2 fun t ht ↦
    ⟨t, hc.isClosed_of_forall_finite_preimage fun j ↦ (hS j).subset (preimage_mono ht),
      inter_eq_left.2 ht⟩

/-- If the maps from the objects of a diagram in `TopCat` to the vertex of a cocone are injective,
then so are the maps of the diagram. -/
theorem injective_map_of_injective_ι_app (hι : ∀ j, Function.Injective (c.ι.app j)) {i j : J}
    (f : i ⟶ j) : Function.Injective (F.map f) :=
  ((hι j).of_comp_iff _).1 (by rw [← TopCat.coe_comp, c.w]; exact hι i)

/-- A colimit of compactly generated spaces in `TopCat` is compactly generated. -/
theorem uCompactlyGeneratedSpace_of_isColimit [∀ j, UCompactlyGeneratedSpace.{v} (F.obj j)]
    (hc : IsColimit c) : UCompactlyGeneratedSpace.{v} c.pt :=
  uCompactlyGeneratedSpace_of_isClosed fun s hs ↦ (TopCat.isClosed_iff_of_isColimit _ hc s).2
    fun j ↦ UCompactlyGeneratedSpace.isClosed fun S f ↦ hs S ((c.ι.app j).hom.comp f)

end Colimit

section Sequential

variable {F : ℕ ⥤ TopCat.{u}} {c : Cocone F}

/-- In a sequential colimit of `T1` spaces in `TopCat` along injective maps, every compact subset
lies in the image of a single stage. -/
theorem exists_subset_range_ι_of_isCompact
    (hF : ∀ ⦃i j : ℕ⦄ (hij : i ≤ j), Function.Injective (F.map (homOfLE hij)))
    [∀ n, T1Space (F.obj n)] (hc : IsColimit c) {K : Set c.pt} (hK : IsCompact K) :
    ∃ n, K ⊆ range (c.ι.app n) := by
  by_contra! h
  -- For each stage `n`, a point `pt n` of `K` outside stage `n`, and a stage `next n` containing
  -- it, as the stages cover the colimit; necessarily `n < next n`.
  choose pt hptK hpt using fun n ↦ not_subset.1 (h n)
  choose next hnext using fun n ↦ iUnion_eq_univ_iff.1 (iUnion_range_ι_of_isColimit hc) (pt n)
  have hlt (n : ℕ) : n < next n := by
    by_contra! hle
    exact hpt n (monotone_range_ι c hle (hnext n))
  -- Iterating `next` gives strictly increasing stages `idx k`, and points `x k` outside stage
  -- `idx k` but inside stage `idx (k + 1)`.
  let idx (k : ℕ) : ℕ := next^[k] 0
  have hidx_succ (k : ℕ) : idx (k + 1) = next (idx k) := Function.iterate_succ_apply' next k 0
  have hidx : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ hidx_succ k ▸ hlt (idx k)
  let x (k : ℕ) : c.pt := pt (idx k)
  have hx {k n : ℕ} (hk : x k ∈ range (c.ι.app n)) : idx k < n := by
    by_contra! hle
    exact hpt _ (monotone_range_ι c hle hk)
  have hle {j k : ℕ} (hjk : x j = x k) : k ≤ j :=
    Nat.lt_succ_iff.1 <| hidx.lt_iff_lt.1 <| hx <| hjk ▸ hidx_succ j ▸ hnext (idx j)
  have hinj : Function.Injective x := fun j k hjk ↦ le_antisymm (hle hjk.symm) (hle hjk)
  -- Stage `n` meets the points `x k` only for `k < n`, so their set is closed and discrete.
  have hfin (n : ℕ) : (c.ι.app n ⁻¹' range x).Finite := by
    refine (((finite_Iio n).image x).preimage
      (injective_ι_of_isColimit (fun _ _ f ↦ hF (leOfHom f)) hc n).injOn).subset ?_
    rintro y ⟨k, hk⟩
    exact ⟨k, (hidx.id_le k).trans_lt (hx ⟨y, hk.symm⟩), hk⟩
  have hcpt : IsCompact (range x) :=
    hK.of_isClosed_subset (hc.isClosed_of_forall_finite_preimage hfin)
      (range_subset_iff.2 fun k ↦ hptK _)
  exact infinite_range_of_injective hinj
    (hcpt.finite (isDiscrete_of_forall_finite_preimage hc hfin))

/-- In a sequential colimit of `T1` spaces in `TopCat` whose maps from the stages are embeddings,
every continuous map from a compact space factors continuously through a single stage. -/
theorem exists_lift_of_compactSpace [∀ n, T1Space (F.obj n)] (hc : IsColimit c)
    (hι : ∀ n, IsEmbedding (c.ι.app n)) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (g : C(X, c.pt)) : ∃ n, ∃ g' : C(X, F.obj n), (c.ι.app n).hom.comp g' = g := by
  obtain ⟨n, hn⟩ := exists_subset_range_ι_of_isCompact
    (fun _ _ hij ↦ injective_map_of_injective_ι_app (fun n ↦ (hι n).injective) (homOfLE hij)) hc
    (isCompact_range g.continuous)
  choose f hf using fun p ↦ hn ⟨p, rfl⟩
  have hfg : c.ι.app n ∘ f = g := funext hf
  exact ⟨n, ⟨f, (hι n).isInducing.continuous_iff.2 (hfg ▸ g.continuous)⟩, ContinuousMap.ext hf⟩

/-- Points `bₙ` of the stages of a sequence of spaces that are compatible with its successor maps
are compatible with all of its maps: `F.map (homOfLE h) (b m) = b n` for `m ≤ n`. -/
theorem map_homOfLE_apply_eq_of_forall_succ {b : ∀ n, F.obj n}
    (hb : ∀ n, F.map (homOfLE (n.le_add_right 1)) (b n) = b (n + 1)) {m n : ℕ} (hmn : m ≤ n) :
    F.map (homOfLE hmn) (b m) = b n := by
  induction n, hmn using Nat.le_induction with
  | base => rw [Subsingleton.elim (homOfLE _) (𝟙 m), F.map_id, TopCat.id_app]
  | succ n hmn ih =>
    rw [← homOfLE_comp hmn (n.le_add_right 1), F.map_comp, ConcreteCategory.comp_apply, ih, hb]

/-- In a path-connected sequential colimit of `T1` spaces in `TopCat` whose maps from the stages
are embeddings, with points `bₙ` of the stages compatible with the maps of the sequence, every point
of a stage is joined to the base point within some later stage: a path in the colimit from it to the
base point lies in a single stage. -/
theorem exists_map_mem_pathComponent [∀ n, T1Space (F.obj n)] (hc : IsColimit c)
    (hι : ∀ n, IsEmbedding (c.ι.app n)) [PathConnectedSpace c.pt] {b : ∀ n, F.obj n}
    (hb : ∀ n, F.map (homOfLE (n.le_add_right 1)) (b n) = b (n + 1)) {m : ℕ} (y : F.obj m) :
    ∃ (n : ℕ) (hmn : m ≤ n), F.map (homOfLE hmn) y ∈ pathComponent (b n) := by
  -- A path in the colimit from `y` to the base point lies in a single stage `l`.
  let γ := PathConnectedSpace.somePath (X := c.pt) (c.ι.app m y) (c.ι.app m (b m))
  obtain ⟨l, γ', hγ'⟩ := exists_lift_of_compactSpace hc hι γ.toContinuousMap
  -- Push `y` and the lifted path to the stage `max m l`, where `c.ι.app (max m l)` is injective.
  have hm : m ≤ max m l := le_max_left m l
  have hl : l ≤ max m l := le_max_right m l
  have hw (j : ℕ) (hj : j ≤ max m l) (z : F.obj j) :
      c.ι.app (max m l) (F.map (homOfLE hj) z) = c.ι.app j z :=
    ConcreteCategory.congr_hom (c.w (homOfLE hj)) z
  have hγ (t : unitInterval) : c.ι.app (max m l) (F.map (homOfLE hl) (γ' t)) = γ t :=
    (hw l hl _).trans (ContinuousMap.congr_fun hγ' t)
  refine ⟨max m l, hm, Joined.symm ⟨⟨(F.map (homOfLE hl)).hom.comp γ', ?_, ?_⟩⟩⟩
  · exact (hι _).injective ((hγ 0).trans (γ.source.trans (hw m hm y).symm))
  · exact (hι _).injective ((hγ 1).trans (γ.target.trans ((hw m hm _).symm.trans
      (congrArg _ (map_homOfLE_apply_eq_of_forall_succ hb hm)))))

end Sequential

end TauCeti.TopCat
