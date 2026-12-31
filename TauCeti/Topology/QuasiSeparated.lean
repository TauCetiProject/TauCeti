/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.QuasiSeparated
public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Topology.Spectral.Prespectral
import Mathlib.Topology.Constructible
import TauCeti.Topology.Compactness.Compact

/-!
# Quasi-separated sets and spaces

A set `s` in a topological space is quasi-separated if the intersection of two quasi-compact open
subsets of `s` is quasi-compact. This file extends the condition to nonempty finite families.
Mathlib has the statement for a quasi-separated space; here only `s` is quasi-separated, as for a
quasi-separated open subset of a scheme which is not quasi-separated. It also glues
quasi-separatedness along open covers of a prespectral space, for instance of a scheme.

## Main results

* `TauCeti.quasiSeparatedSpace_of_finite_nhds`: a space with finite neighborhoods at every point
  is quasi-separated.

* `IsQuasiSeparated.isCompact_sInter_of_nonempty`: the intersection of a nonempty finite set of
  quasi-compact open subsets of a quasi-separated set is quasi-compact.

* `QuasiSeparatedSpace.of_isOpenCover_of_isCompact_inter` and
  `QuasiSeparatedSpace.of_sup_eq_top`: a prespectral space covered by quasi-separated opens with
  quasi-compact pairwise intersections is quasi-separated.
-/

public section

open TopologicalSpace
open scoped Topology

/-- A space in which every point has a finite neighborhood is quasi-separated. -/
theorem TauCeti.quasiSeparatedSpace_of_finite_nhds {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, U.Finite) :
    QuasiSeparatedSpace X where
  inter_isCompact _ V _ hU _ _ :=
    ((hU.finite_of_finite_nhdsWithin fun x _ ↦ by
      obtain ⟨W, hW, hf⟩ := h x
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, hf⟩).inter_of_left V).isCompact

/-- The intersection of a nonempty finite set of quasi-compact open subsets of a quasi-separated set
is quasi-compact. -/
theorem IsQuasiSeparated.isCompact_sInter_of_nonempty {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsQuasiSeparated s) {S : Set (Set X)} (hf : S.Finite) (hne : S.Nonempty)
    (hsub : ∀ t ∈ S, t ⊆ s) (ho : ∀ t ∈ S, IsOpen t) (hc : ∀ t ∈ S, IsCompact t) :
    IsCompact (⋂₀ S) := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert t S _ hf ih =>
    simp only [Set.forall_mem_insert] at hsub ho hc
    obtain rfl | ⟨u, hu⟩ := S.eq_empty_or_nonempty
    · simpa using hc.1
    rw [Set.sInter_insert]
    exact hs _ _ hsub.1 ho.1 hc.1 ((Set.sInter_subset_of_mem hu).trans (hsub.2 u hu))
      (hf.isOpen_sInter ho.2) (ih ⟨u, hu⟩ hsub.2 ho.2 hc.2)

/-- A prespectral space covered by quasi-separated opens whose distinct pairwise intersections are
quasi-compact is quasi-separated. -/
theorem QuasiSeparatedSpace.of_isOpenCover_of_isCompact_inter {X ι : Type*} [TopologicalSpace X]
    [PrespectralSpace X] {U : ι → Opens X} (hcov : IsOpenCover U)
    (hU : ∀ i, IsQuasiSeparated (U i : Set X))
    (hInter : ∀ i j, i ≠ j → IsCompact ((U i : Set X) ∩ U j)) : QuasiSeparatedSpace X := by
  refine QuasiSeparatedSpace.of_isOpenCover hcov (fun i S hSc hSo ↦ ?_) hU
  -- Cover the compact open `S` by finitely many compact opens `W x`, each inside some `U (j x)`.
  have hnbhd (x : S) : ∃ (j : ι) (W : Set X),
      (IsOpen W ∧ IsCompact W) ∧ x.val ∈ W ∧ W ⊆ S ∩ U j := by
    obtain ⟨j, hj⟩ := hcov.exists_mem x.val
    exact ⟨j, PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open
      (⟨x.property, hj⟩ : x.val ∈ S ∩ U j) (hSo.inter (U j).isOpen)⟩
  choose j W hW hxW hWS using hnbhd
  obtain ⟨s, hs⟩ := hSc.elim_finite_subcover W (fun x ↦ (hW x).1)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  rw [hs.antisymm (Set.iUnion₂_subset fun x _ ↦ (hWS x).trans Set.inter_subset_left),
    Set.inter_iUnion₂]
  refine s.isCompact_biUnion fun x _ ↦ ?_
  have hWU : W x ⊆ U (j x) := (hWS x).trans Set.inter_subset_right
  by_cases hij : i = j x
  · rw [Set.inter_eq_right.mpr (hij ▸ hWU)]
    exact (hW x).2
  · rw [← Set.inter_eq_right.mpr hWU, ← Set.inter_assoc]
    exact hU (j x) _ _ Set.inter_subset_right ((U i).isOpen.inter (U (j x)).isOpen)
      (hInter i (j x) hij) hWU (hW x).1 (hW x).2

/-- A prespectral space covered by two quasi-separated opens with quasi-compact intersection is
quasi-separated. -/
theorem QuasiSeparatedSpace.of_sup_eq_top {X : Type*} [TopologicalSpace X] [PrespectralSpace X]
    {U V : Opens X} (hU : IsQuasiSeparated (U : Set X)) (hV : IsQuasiSeparated (V : Set X))
    (hInter : IsCompact ((U : Set X) ∩ V)) (hUV : U ⊔ V = ⊤) : QuasiSeparatedSpace X :=
  .of_isOpenCover_of_isCompact_inter (U := fun b : Bool ↦ cond b U V)
    (.mk (by simpa [iSup_bool_eq] using hUV))
    (by rintro (_ | _) <;> assumption)
    (by rintro (_ | _) (_ | _) h <;> simp_all [Set.inter_comm])
