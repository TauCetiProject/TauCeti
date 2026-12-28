/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.AdicCompletion.Algebra
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Kernels of maps out of an adic completion

For a finitely generated ideal `I`, suppose a map from the `I`-adic completion is surjective
on the original ring. Its kernel elements admit approximations in the restricted kernel.
If the target is separated for the image of `I`,
this identifies the kernel with the closure of the extended restricted kernel.
-/

public section

open Ideal Topology

namespace RingHom

variable {R T : Type*} [CommRing R] [CommRing T] {I : Ideal R}

local notation "Rhat" => AdicCompletion I R

/-- If the restriction is surjective, every kernel element admits an approximation
modulo each power of the extended ideal by an element of the restricted kernel. -/
theorem exists_mem_ker_comp_sub_mem_pow (g : Rhat →+* T) (fg : I.FG)
    (hs : Function.Surjective (g.comp (algebraMap R Rhat))) (x : Rhat) (hx : g x = 0) (n : ℕ) :
    ∃ y ∈ ker (g.comp (algebraMap R Rhat)),
      x - algebraMap R Rhat y ∈ I.map (algebraMap R Rhat) ^ n := by
  obtain ⟨d, hd⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow fg n x
  have ht := Ideal.mem_map_of_mem g hd
  rw [Ideal.map_map, map_sub, hx, zero_sub, neg_mem_iff] at ht
  obtain ⟨e, he, heq⟩ := (Ideal.mem_map_iff_of_surjective _ hs).mp ht
  refine ⟨d - e, ?_, ?_⟩
  · rw [mem_ker, map_sub, heq, comp_apply, sub_self]
  · rw [map_sub, sub_sub_eq_add_sub, add_sub_right_comm, ← Ideal.map_pow]
    exact add_mem hd (Ideal.mem_map_of_mem _ he)

variable [TopologicalSpace (AdicCompletion I R)]

/-- Let `g` map the completion at a finitely generated ideal to a ring separated for the
image ideal. If the completion carries the adic topology and the restriction of `g` to the
original ring is surjective, the kernel of `g` is the closure of the image of the kernel
of this restriction. -/
theorem coe_ker_eq_closure_image_ker_comp (g : Rhat →+* T) (fg : I.FG)
    (sep : IsHausdorff (I.map (g.comp (algebraMap R Rhat))) T)
    (h : IsAdic (I.map (algebraMap R Rhat)))
    (hs : Function.Surjective (g.comp (algebraMap R Rhat))) :
    (ker g : Set Rhat) =
      closure (algebraMap R Rhat '' (ker (g.comp (algebraMap R Rhat)) : Set R)) := by
  ext x
  rw [SetLike.mem_coe, mem_ker, mem_closure_iff_nhds_basis (h.hasBasis_nhds x)]
  constructor
  · intro hx n _
    obtain ⟨y, hy, hxy⟩ := g.exists_mem_ker_comp_sub_mem_pow fg hs x hx n
    exact ⟨_, ⟨y, hy, rfl⟩, _, neg_mem hxy, by simp only [neg_sub, add_sub_cancel]⟩
  · intro hx
    apply IsHausdorff.haus' (I := I.map (g.comp (algebraMap R Rhat)))
    intro n
    obtain ⟨_, ⟨y, hy, rfl⟩, d, hd, he⟩ := hx n trivial
    rw [SetLike.mem_coe, mem_ker, comp_apply] at hy
    have hxy : x - algebraMap R Rhat y ∈ I.map (algebraMap R Rhat) ^ n := by
      rw [← he]
      simpa using neg_mem hd
    have ht := Ideal.mem_map_of_mem g hxy
    rw [Ideal.map_pow, Ideal.map_map, map_sub, hy, sub_zero] at ht
    simpa [SModEq.sub_mem] using ht

/-- For a map from an adic completion to a separated ring that is surjective
on the original ring, the kernel is the closure of the extension of the restricted kernel. -/
theorem ker_eq_topologicalClosure_map_ker_comp [IsTopologicalRing Rhat] (g : Rhat →+* T) (fg : I.FG)
    (sep : IsHausdorff (I.map (g.comp (algebraMap R Rhat))) T)
    (h : IsAdic (I.map (algebraMap R Rhat)))
    (hs : Function.Surjective (g.comp (algebraMap R Rhat))) :
    ker g = ((ker (g.comp (algebraMap R Rhat))).map (algebraMap R Rhat)).topologicalClosure := by
  have hset := g.coe_ker_eq_closure_image_ker_comp fg sep h hs
  apply le_antisymm
  · rw [← SetLike.coe_subset_coe, hset, Submodule.topologicalClosure_coe]
    exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact Ideal.mem_map_of_mem _ hy)
  · apply Submodule.topologicalClosure_minimal _ _ (hset ▸ isClosed_closure)
    rw [Ideal.map_le_iff_le_comap, comap_ker]

end RingHom
