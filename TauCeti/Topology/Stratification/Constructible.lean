/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.SpectralMap
public import TauCeti.Topology.Stratification.Finite

/-!
# Finite constructible stratifications with a property on each stratum

Constructible sheaves, and perfect-constructible complexes of sheaves, are those that are constant
with a finiteness condition on the strata of some finite stratification by constructible locally
closed subsets. This file isolates the topological part of these definitions: for a property `P` of
subsets of a topological space, `TauCeti.HasConstructibleStratification P` says that some finite
locally closed stratification (`TauCeti.FiniteStratification`) has constructible strata that all
satisfy `P`.

## Main declarations

* `TauCeti.HasConstructibleStratification`: the predicate.
* `TauCeti.HasConstructibleStratification.of_finite`: a partition indexed by any finite type
  gives a constructible stratification when each piece is constructible, locally closed, and
  satisfies the property.
* `TauCeti.hasConstructibleStratification_iff_exists_fin`: the same condition for families indexed
  by `Fin n`, whose members may be empty.
* `TauCeti.FiniteStratification.isConstructible_and_of_le`: for a property that passes to smaller
  subsets, a constructible refinement of a witnessing stratification is a witness.
* `TauCeti.HasConstructibleStratification.exists_mem`: each point lies in a subset with `P`.
* `TauCeti.HasConstructibleStratification.and`: a common stratification for two properties that
  pass to smaller subsets.
* `TauCeti.HasConstructibleStratification.preimage`: preimages along continuous maps preserving
  constructibility, with the spectral case `preimage_of_isSpectralMap`.
-/

public section

open Set Topology Function

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {P Q : Set X → Prop}

/-- The space has a finite stratification by constructible locally closed subsets that all satisfy
`P`. -/
def HasConstructibleStratification (P : Set X → Prop) : Prop :=
  ∃ S : FiniteStratification X, ∀ s ∈ S.parts, IsConstructible s ∧ P s

theorem hasConstructibleStratification_iff :
    HasConstructibleStratification P ↔
      ∃ S : FiniteStratification X, ∀ s ∈ S.parts, IsConstructible s ∧ P s :=
  Iff.rfl

/-- A constructible stratification with `P` on each stratum is the same as a finite family of
pairwise disjoint constructible locally closed subsets with `P` that cover the space. The members of
the family may be empty. -/
theorem hasConstructibleStratification_iff_exists_fin :
    HasConstructibleStratification P ↔ ∃ (n : ℕ) (Z : Fin n → Set X),
      (∀ i, IsConstructible (Z i) ∧ IsLocallyClosed (Z i)) ∧
      Pairwise (Disjoint on Z) ∧ ⋃ i, Z i = univ ∧ ∀ i, P (Z i) := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨n, Z, hZ, hd, hU, hP⟩ ↦ ?_⟩
  · let e := S.parts.equivFin.symm
    refine ⟨_, fun i ↦ (e i : Set X),
      fun i ↦ ⟨(hS _ (e i).property).1, S.isLocallyClosed _ (e i).property⟩,
      S.toFinpartition.disjoint.on_injective (Subtype.val_injective.comp e.injective)
        (fun i ↦ (e i).property), ?_, fun i ↦ (hS _ (e i).property).2⟩
    exact (e.surjective.iUnion_comp Subtype.val).trans
      (Set.sUnion_eq_iUnion.symm.trans S.sUnion_parts)
  · classical
    refine ⟨.ofErase (Finset.univ.image Z) ?_ ?_ ?_, ?_⟩
    · rw [Finset.coe_image, Finset.coe_univ, image_univ]
      exact hd.range_pairwise
    · rw [Finset.coe_image, Finset.coe_univ, image_univ, sUnion_range, hU]
    · simpa using fun i ↦ (hZ i).2
    · intro s hs
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (FiniteStratification.mem_ofErase_parts.1 hs).2
      exact ⟨(hZ i).1, hP i⟩

/-- A finite partition into constructible locally closed sets satisfying `P` gives a
constructible stratification with property `P`. -/
theorem HasConstructibleStratification.of_finite {ι : Type*} [Finite ι] {Z : ι → Set X}
    (hZ : ∀ i, IsConstructible (Z i) ∧ IsLocallyClosed (Z i))
    (hd : Pairwise (Disjoint on Z)) (hU : ⋃ i, Z i = univ)
    (hP : ∀ i, P (Z i)) : HasConstructibleStratification P :=
  let ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  hasConstructibleStratification_iff_exists_fin.2 ⟨n, Z ∘ e.symm, fun _ ↦ hZ _,
    hd.comp_of_injective e.symm.injective,
    (e.symm.surjective.iUnion_comp Z).trans hU, fun _ ↦ hP _⟩

/-- **Refinement of a witness.** If the strata of `T` satisfy a property `P` that passes to smaller
subsets, and `S` is a refinement of `T` with constructible strata, then `S` witnesses
`TauCeti.HasConstructibleStratification P`. -/
theorem FiniteStratification.isConstructible_and_of_le {S T : FiniteStratification X} (hST : S ≤ T)
    (hS : ∀ s ∈ S.parts, IsConstructible s) (hP : Antitone P) (hT : ∀ t ∈ T.parts, P t) :
    ∀ s ∈ S.parts, IsConstructible s ∧ P s := fun s hs ↦
  let ⟨t, ht, hst⟩ := le_def.1 hST s hs
  ⟨hS s hs, hP hst (hT t ht)⟩

namespace HasConstructibleStratification

/-- If the whole space satisfies `P`, the trivial stratification witnesses the property.
It has one stratum when the space is nonempty and none otherwise. -/
theorem of_univ (h : P univ) : HasConstructibleStratification P := by
  refine ⟨⊤, fun s hs ↦ ?_⟩
  obtain ⟨-, rfl⟩ := FiniteStratification.mem_top_parts.1 hs
  exact ⟨.univ, h⟩

/-- The predicate is monotone in the property. -/
theorem mono (hP : HasConstructibleStratification P) (h : ∀ s, P s → Q s) :
    HasConstructibleStratification Q :=
  let ⟨S, hS⟩ := hP
  ⟨S, fun s hs ↦ ⟨(hS s hs).1, h s (hS s hs).2⟩⟩

/-- Each point lies in a subset that satisfies `P`, namely its stratum. -/
theorem exists_mem (hP : HasConstructibleStratification P) (x : X) : ∃ s, x ∈ s ∧ P s :=
  let ⟨S, hS⟩ := hP
  let ⟨s, hs, hx⟩ := S.exists_mem x
  ⟨s, hx, (hS s hs).2⟩

/-- Two properties that pass to smaller subsets hold together on the strata of a common refinement
of their stratifications. -/
theorem and (hP : HasConstructibleStratification P) (hQ : HasConstructibleStratification Q)
    (hP' : Antitone P) (hQ' : Antitone Q) :
    HasConstructibleStratification fun s ↦ P s ∧ Q s := by
  obtain ⟨S, hS⟩ := hP
  obtain ⟨T, hT⟩ := hQ
  refine ⟨S ⊓ T, fun u hu ↦ ?_⟩
  obtain ⟨-, s, hs, t, ht, rfl⟩ := FiniteStratification.mem_inf_parts.1 hu
  exact ⟨(hS s hs).1.inter (hT t ht).1, hP' inter_subset_left (hS s hs).2,
    hQ' inter_subset_right (hT t ht).2⟩

/-- A continuous map that preserves constructible subsets under preimages pulls back a
constructible stratification with a property on each stratum. -/
theorem preimage (hP : HasConstructibleStratification P) {f : Y → X} (hf : Continuous f)
    (hc : ∀ s, IsConstructible s → IsConstructible (f ⁻¹' s))
    {R : Set Y → Prop} (h : ∀ s, P s → R (f ⁻¹' s)) : HasConstructibleStratification R := by
  obtain ⟨S, hS⟩ := hP
  refine ⟨S.comap f hf, fun u hu ↦ ?_⟩
  obtain ⟨-, s, hs, rfl⟩ := FiniteStratification.mem_comap_parts.1 hu
  exact ⟨hc s (hS s hs).1, h s (hS s hs).2⟩

/-- Constructible stratifications pull back along a spectral map from a quasi-separated space to a
quasi-compact space, for instance a spectral map of spectral spaces. -/
theorem preimage_of_isSpectralMap [CompactSpace X] [QuasiSeparatedSpace Y]
    (hP : HasConstructibleStratification P) {f : Y → X} (hf : IsSpectralMap f)
    {R : Set Y → Prop} (h : ∀ s, P s → R (f ⁻¹' s)) : HasConstructibleStratification R :=
  hP.preimage hf.continuous (fun _ hs ↦ hf.isConstructible_preimage hs) h

end HasConstructibleStratification

end TauCeti
