/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.KrullDimension
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
import Mathlib.RingTheory.Length
import TauCeti.Order.CompactlyGenerated

/-!
# Bounding the length of a `(𝔤, K)`-module by a subspace

Let `M` be a `(𝔤, K)`-module and let `E` be a subspace of it. Suppose that `E` sees every
irreducible subquotient of `M`: whenever `N ⋖ N'` are consecutive `(𝔤, K)`-submodules, `E` contains
a vector of `N'` that is not in `N`. Then `E` sees every strict inclusion `N < N'`, because the
lattice of `(𝔤, K)`-submodules is weakly atomic, so `N ↦ N ∩ E` is strictly monotone. When `E` has
finite dimension it follows that

* chains of `(𝔤, K)`-submodules of `M` have length at most `dim E`;
* `M` satisfies both chain conditions on `(𝔤, K)`-submodules, that is, it has finite length;
* `M` is generated over `𝔤` by a finite set.

Nothing is assumed about `M`, in particular neither admissibility nor finite generation. Such
subspaces come from infinitesimal characters in
`TauCeti/RepresentationTheory/GKModule/CenterFinite/FiniteLength.lean`.

## Main statements

* `TauCeti.GKModule.exists_mem_of_lt_of_forall_covBy`: a subspace that sees consecutive submodules
  sees all strict inclusions.
* `TauCeti.GKModule.krullDim_gkSubmodule_le_finrank`: the length is at most `dim E`.
* `TauCeti.GKModule.wellFoundedLT_and_wellFoundedGT_of_forall_covBy`: both chain conditions.
* `TauCeti.GKModule.exists_lieSpan_eq_top_of_forall_covBy`: finite generation over `𝔤`.

## References

* N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, for finitely generated admissible
  `(𝔤, K)`-modules and their finite length.
-/

public section

namespace TauCeti.GKModule

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {M : GKModule Ad V} {E : Submodule k V}

/-- If a subspace `E` contains, for all consecutive `(𝔤, K)`-submodules `N ⋖ N'`, a vector of `N'`
outside `N`, then it does so for every strict inclusion `N < N'`. -/
theorem exists_mem_of_lt_of_forall_covBy
    (hE : ∀ ⦃N N' : GKSubmodule M⦄, N ⋖ N' → ∃ v ∈ E, v ∈ N' ∧ v ∉ N) {N N' : GKSubmodule M}
    (h : N < N') : ∃ v ∈ E, v ∈ N' ∧ v ∉ N := by
  obtain ⟨X, Y, hNX, hXY, hYN'⟩ := exists_le_covBy_le_of_isCompactlyGenerated h
  obtain ⟨v, hv, hvY, hvX⟩ := hE hXY
  exact ⟨v, hv, hYN' hvY, fun h ↦ hvX (hNX h)⟩

/-- If a subspace `E` contains, for all consecutive `(𝔤, K)`-submodules `N ⋖ N'`, a vector of `N'`
outside `N`, then `N ↦ N ∩ E` is strictly monotone. -/
theorem strictMono_comap_subtype_of_forall_covBy
    (hE : ∀ ⦃N N' : GKSubmodule M⦄, N ⋖ N' → ∃ v ∈ E, v ∈ N' ∧ v ∉ N) :
    StrictMono fun N : GKSubmodule M ↦ N.toLieSubmodule.toSubmodule.comap E.subtype := by
  intro N N' h
  obtain ⟨v, hv, hvN', hvN⟩ := exists_mem_of_lt_of_forall_covBy hE h
  exact _root_.lt_iff_le_and_exists_mem_notMem.2 ⟨fun _ hw ↦ h.le hw, ⟨v, hv⟩, hvN', hvN⟩

variable [FiniteDimensional k E]

/-- **A bound for the length.** If a finite-dimensional subspace `E` contains, for all consecutive
`(𝔤, K)`-submodules `N ⋖ N'` of `M`, a vector of `N'` outside `N`, then chains of
`(𝔤, K)`-submodules of `M` have length at most `dim E`. -/
theorem krullDim_gkSubmodule_le_finrank
    (hE : ∀ ⦃N N' : GKSubmodule M⦄, N ⋖ N' → ∃ v ∈ E, v ∈ N' ∧ v ∉ N) :
    Order.krullDim (GKSubmodule M) ≤ Module.finrank k E := by
  refine (Order.krullDim_le_of_strictMono _
    (strictMono_comap_subtype_of_forall_covBy hE)).trans_eq ?_
  rw [← Module.coe_length, Module.length_eq_finrank]
  norm_cast

/-- If a finite-dimensional subspace `E` contains, for all consecutive `(𝔤, K)`-submodules
`N ⋖ N'` of `M`, a vector of `N'` outside `N`, then the `(𝔤, K)`-submodules of `M` satisfy both
chain conditions: `M` has finite length. -/
theorem wellFoundedLT_and_wellFoundedGT_of_forall_covBy
    (hE : ∀ ⦃N N' : GKSubmodule M⦄, N ⋖ N' → ∃ v ∈ E, v ∈ N' ∧ v ∉ N) :
    WellFoundedLT (GKSubmodule M) ∧ WellFoundedGT (GKSubmodule M) :=
  ⟨(strictMono_comap_subtype_of_forall_covBy hE).wellFoundedLT,
    (strictMono_comap_subtype_of_forall_covBy hE).wellFoundedGT⟩

/-- If a finite-dimensional subspace `E` contains, for all consecutive `(𝔤, K)`-submodules
`N ⋖ N'` of `M`, a vector of `N'` outside `N`, then `M` is generated over `𝔤` by a finite set,
namely one that spans a `K`-stable subspace containing `E`. -/
theorem exists_lieSpan_eq_top_of_forall_covBy
    (hE : ∀ ⦃N N' : GKSubmodule M⦄, N ⋖ N' → ∃ v ∈ E, v ∈ N' ∧ v ∉ N) :
    ∃ s : Finset V, LieSubmodule.lieSpan k 𝔤 (s : Set V) = ⊤ := by
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_finiteDimensional E).2 inferInstance
  obtain ⟨W, hW, htW⟩ := exists_finiteDimensional_subrepresentation_of_finset t
    fun v _ ↦ M.isGFinite v
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional W.toSubmodule).2 hW
  have hsW : W.toSubmodule ≤ (LieSubmodule.lieSpan k 𝔤 (s : Set V)).toSubmodule :=
    hs ▸ LieSubmodule.submodule_span_le_lieSpan
  have hsub : (s : Set V) ⊆ W.toSubmodule := hs ▸ Submodule.subset_span
  -- The `𝔤`-submodule generated by `s` is `K`-stable, and it contains `E`.
  let N := GKSubmodule.lieSpan M (s : Set V) fun g v hv ↦
    hsW (W.apply_mem_toSubmodule g (hsub hv))
  suffices N = ⊤ from ⟨s, by simpa [N] using congrArg GKSubmodule.toLieSubmodule this⟩
  by_contra hN
  obtain ⟨v, hv, -, hvN⟩ := exists_mem_of_lt_of_forall_covBy hE (lt_top_iff_ne_top.2 hN)
  refine hvN ((GKSubmodule.mem_lieSpan M).2 (hsW ?_))
  exact (ht ▸ Submodule.span_le.2 htW : E ≤ W.toSubmodule) hv

end TauCeti.GKModule
