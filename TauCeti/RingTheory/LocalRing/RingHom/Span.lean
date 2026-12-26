/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Span.Pi
import TauCeti.RingTheory.LocalRing.Module

/-!
# Spanning families of vectors along local homomorphisms

A homomorphism `f : R → S` to a local ring that reflects units also reflects spanning families of
vectors: if the images of vectors of `R^κ`, for `κ` finite, span `S^κ`, then the vectors span
`R^κ`. The homomorphism need not be surjective. By Nakayama's lemma spanning can be checked over the
residue fields, and there a linear form that vanishes on the vectors extends to one that vanishes on
their images. For surjective `f`, where `S` need not be local, see
`RingHom.span_range_eq_top_of_span_range_comp_eq_top`.

## Main results

* `RingHom.span_range_comp_eq_top_iff_of_isLocalHom`: vectors of `R^κ` span if and only if their
  images span `S^κ`.
-/

public section

open TauCeti.IsLocalRing in
/-- Let `f : R → S` be a homomorphism to a local ring that reflects units, not necessarily
surjective, so that `R` is local too. Vectors `U i` of `R^κ`, for a finite type `κ`, span
`R^κ` if and only if their images span `S^κ`. -/
theorem RingHom.span_range_comp_eq_top_iff_of_isLocalHom {R S ι κ : Type*} [CommRing R]
    [CommRing S] [IsLocalRing S] [_root_.Finite κ] (f : R →+* S) [IsLocalHom f] {U : ι → κ → R} :
    Submodule.span S (Set.range fun i ↦ f ∘ U i) = ⊤ ↔ Submodule.span R (Set.range U) = ⊤ := by
  refine ⟨fun h ↦ ?_, Submodule.span_range_comp_eq_top f⟩
  have := f.domain_isLocalRing
  have := Fintype.ofFinite κ
  classical
  rw [span_eq_top_iff_span_image_residue_eq_top, ← Set.range_comp] at h ⊢
  -- otherwise a nonzero linear form `φ` over the residue field of `R` vanishes on the reductions
  -- of the `U i`, and so does its extension `ψ` to the residue field of `S`
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let F := IsLocalRing.ResidueField.map f
  let ψ := Fintype.linearCombination (IsLocalRing.ResidueField S) fun j ↦ F (φ (Pi.single j 1))
  have hφF (v : κ → R) : ψ (IsLocalRing.residue S ∘ f ∘ v) = F (φ (IsLocalRing.residue R ∘ v)) := by
    rw [LinearMap.pi_apply_eq_sum_univ φ]
    simp [ψ, F, Fintype.linearCombination_apply, ← Pi.single_apply, Pi.single_comm]
  have hψ : ψ = 0 := LinearMap.ext_on_range h fun i ↦ by
    simpa [hφF] using hle (Submodule.subset_span ⟨i, rfl⟩)
  refine hφ (LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_)
  have := LinearMap.congr_fun hψ (Pi.single j 1)
  rwa [Fintype.linearCombination_apply_single, one_smul, LinearMap.zero_apply, map_eq_zero] at this
