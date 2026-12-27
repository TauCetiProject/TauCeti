/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.AdicCompletion.Algebra
public import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.RingTheory.Ideal.Maps

/-!
# Kernels of maps out of a p-adic completion

If a ring homomorphism from the completion is surjective on the original ring, elements
of its kernel can be approximated within the restricted kernel. For a p-adically separated
target this identifies the kernel with the closure of the extended restricted kernel.
-/

public section

open Ideal Topology

namespace RingHom

variable {R T : Type*} [CommRing R] [CommRing T] {p : ℕ}

local notation "Rhat" => AdicCompletion (span {(p : R)}) R

/-- Correct an approximation modulo `p ^ n` by lifting the error divided by `p ^ n`. -/
theorem exists_mem_ker_comp_sub_mem_pow (g : Rhat →+* T)
    (hs : Function.Surjective (g.comp (algebraMap R Rhat))) (x : Rhat) (hx : g x = 0) (n : ℕ) :
    ∃ y ∈ ker (g.comp (algebraMap R Rhat)), x - algebraMap R Rhat y ∈ span {(p : Rhat)} ^ n := by
  obtain ⟨d, hd⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p : R)) n x
  rw [Ideal.map_pow, Ideal.map_span_natCast] at hd
  have ht : g (algebraMap R Rhat d) ∈ span {(p : T)} ^ n := by
    simpa [hx] using neg_mem (Ideal.map_mem_pow_of_le_comap g Ideal.span_natCast_le_comap hd)
  rw [span_singleton_pow, mem_span_singleton] at ht
  obtain ⟨t, ht⟩ := ht
  obtain ⟨e, rfl⟩ := hs t
  refine ⟨d - (p : R) ^ n * e, ?_, ?_⟩
  · rw [mem_ker, map_sub, map_mul, map_pow, map_natCast, comp_apply, ht, sub_self]
  · rw [map_sub, sub_sub_eq_add_sub, add_sub_right_comm, map_mul, map_pow, map_natCast]
    exact add_mem hd (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (subset_span (by simp)) n))

variable [TopologicalSpace (AdicCompletion (span {(p : R)}) R)] [IsHausdorff (span {(p : T)}) T]

/-- The kernel is the closure of the image of the kernel on the original ring. -/
theorem coe_ker_eq_closure_image_ker_comp (g : Rhat →+* T)
    (h : IsAdic (span {(p : Rhat)})) (hs : Function.Surjective (g.comp (algebraMap R Rhat))) :
    (ker g : Set Rhat) =
      closure (algebraMap R Rhat '' (ker (g.comp (algebraMap R Rhat)) : Set R)) := by
  ext x
  rw [SetLike.mem_coe, mem_ker, mem_closure_iff_nhds_basis (h.hasBasis_nhds x)]
  constructor
  · intro hx n _
    obtain ⟨y, hy, hxy⟩ := g.exists_mem_ker_comp_sub_mem_pow hs x hx n
    exact ⟨_, ⟨y, hy, rfl⟩, _, neg_mem hxy, by simp only [neg_sub, add_sub_cancel]⟩
  · intro hx
    apply IsHausdorff.haus' (I := span {(p : T)})
    intro n
    obtain ⟨_, ⟨y, hy, rfl⟩, d, hd, he⟩ := hx n trivial
    rw [SetLike.mem_coe, mem_ker, comp_apply] at hy
    have hxy : x - algebraMap R Rhat y ∈ span {(p : Rhat)} ^ n := by
      rw [← he]
      simpa using neg_mem hd
    simpa [SModEq.sub_mem, hy] using Ideal.map_mem_pow_of_le_comap g Ideal.span_natCast_le_comap hxy

/-- For a map from a p-adic completion to a p-adically separated ring that is surjective
on the original ring, the kernel is the closure of the extension of the restricted kernel. -/
theorem ker_eq_topologicalClosure_map_ker_comp [IsTopologicalRing Rhat] (g : Rhat →+* T)
    (h : IsAdic (span {(p : Rhat)})) (hs : Function.Surjective (g.comp (algebraMap R Rhat))) :
    ker g = ((ker (g.comp (algebraMap R Rhat))).map (algebraMap R Rhat)).topologicalClosure := by
  have hset := g.coe_ker_eq_closure_image_ker_comp h hs
  apply le_antisymm
  · rw [← SetLike.coe_subset_coe, hset, Submodule.topologicalClosure_coe]
    exact closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact Ideal.mem_map_of_mem _ hy)
  · apply Submodule.topologicalClosure_minimal _ _ (hset ▸ isClosed_closure)
    rw [Ideal.map_le_iff_le_comap, comap_ker]

end RingHom
