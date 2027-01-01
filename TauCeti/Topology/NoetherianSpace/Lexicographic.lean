/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Order.PiLex
public import Mathlib.Order.WellFoundedSet

/-!
# Lexicographic upper loci and finite images

Coordinate upper loci give lexicographic upper loci. In a noetherian space, a
map with closed upper loci and well-founded image takes only finitely many values.
-/

public section

open Topology TopologicalSpace

namespace TauCeti

variable {X β : Type*} [TopologicalSpace X]

/-- A lexicographic upper locus is closed if the weak and strict upper loci at its
coordinate thresholds are closed. -/
theorem isClosed_le_toLex_of_isClosed_le_of_isClosed_lt [LinearOrder β] (f : X → ℕ → β)
    (b : ℕ → β) (hle : ∀ i, IsClosed {x | b i ≤ f x i})
    (hlt : ∀ i, IsClosed {x | b i < f x i}) :
    IsClosed {x | toLex b ≤ toLex (f x)} := by
  classical
  rw [← isOpen_compl_iff]
  have h : {x | toLex b ≤ toLex (f x)}ᶜ =
      ⋃ i, ({x | b i ≤ f x i}ᶜ ∩ ⋂ j : Fin i, {x | b j < f x j}ᶜ) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, not_lt]
    constructor
    · rintro ⟨i, hi, hlt⟩
      exact ⟨i, hlt, fun j ↦ (hi j j.isLt).le⟩
    · rintro ⟨i, hi, hj⟩
      have hex : ∃ n, f x n < b n := ⟨i, hi⟩
      have hmin := Nat.find_min' hex hi
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      intro j hj'
      exact le_antisymm (hj ⟨j, hj'.trans_le hmin⟩)
        (le_of_not_gt (Nat.find_min hex hj'))
  rw [h]
  exact isOpen_iUnion fun i ↦ (hle i).isOpen_compl.inter
    (isOpen_iInter_of_finite fun j ↦ (hlt j).isOpen_compl)

/-- A map from a noetherian space to a linear order with closed upper loci
at its attained values has finite image if that image is well-founded. -/
theorem finite_range_of_isWF_range_of_isClosed_preimage_Ici [NoetherianSpace X]
    [LinearOrder β] (f : X → β) (hwf : (Set.range f).IsWF)
    (hclosed : ∀ b ∈ Set.range f, IsClosed (f ⁻¹' Set.Ici b)) :
    (Set.range f).Finite := by
  classical
  have finite_image (s : Closeds X) : (f '' (s : Set X)).Finite := by
    refine WellFounded.induction (C := fun t : Closeds X ↦ (f '' (t : Set X)).Finite)
      wellFounded_lt s ?_
    intro s ih
    by_contra hs
    have hsinf : (f '' (s : Set X)).Infinite := hs
    have hswf := hwf.mono (Set.image_subset_range f (s : Set X))
    let a := hswf.min hsinf.nonempty
    have ha : a ∈ f '' (s : Set X) := hswf.min_mem hsinf.nonempty
    have htinf : (f '' (s : Set X) \ {a}).Infinite := hsinf.sdiff (Set.finite_singleton a)
    have htwf : (f '' (s : Set X) \ {a}).IsWF := hswf.mono Set.sdiff_subset
    let b := htwf.min htinf.nonempty
    have hb : b ∈ f '' (s : Set X) \ {a} := htwf.min_mem htinf.nonempty
    have hab : a < b := (le_of_not_gt (hswf.not_lt_min hsinf.nonempty hb.1)).lt_of_ne
      (fun he ↦ hb.2 (Set.mem_singleton_iff.mpr he.symm))
    let t : Closeds X :=
      ⟨(s : Set X) ∩ f ⁻¹' Set.Ici b,
        s.isClosed.inter (hclosed b (Set.image_subset_range f (s : Set X) hb.1))⟩
    have hts : t < s := lt_of_le_not_ge (fun _ hx ↦ hx.1) (by
      intro h
      obtain ⟨x, hxs, hxa⟩ := ha
      have hbx : b ≤ f x := (h hxs).2
      exact hab.not_ge (hxa ▸ hbx))
    refine htinf ((ih t hts).subset ?_)
    rintro y ⟨⟨x, hxs, rfl⟩, hxa⟩
    exact ⟨x, ⟨hxs, le_of_not_gt (htwf.not_lt_min htinf.nonempty ⟨⟨x, hxs, rfl⟩, hxa⟩)⟩, rfl⟩
  simpa using finite_image ⊤

end TauCeti

namespace TauCeti

open scoped Topology

variable {X β : Type*} [TopologicalSpace X] [Preorder β]

/-- A finite-image map with closed upper loci at the attained values is bounded by its value
at each point on some neighborhood of that point. -/
theorem eventually_le_of_finite_range_of_isClosed_preimage_Ici (f : X → β)
    (hfin : (Set.range f).Finite) (hclosed : ∀ b ∈ Set.range f, IsClosed (f ⁻¹' Set.Ici b))
    (a : X) : ∀ᶠ x in 𝓝 a, f x ≤ f a := by
  classical
  let S : Set β := {b | b ∈ Set.range f ∧ ¬ b ≤ f a}
  let : Fintype S := (hfin.subset (show S ⊆ Set.range f from fun _ h ↦ h.1)).fintype
  let U := ⋃ b : S, f ⁻¹' Set.Ici (b : β)
  have hc : IsClosed U := isClosed_iUnion_of_finite fun b ↦ hclosed b b.property.1
  have ha : a ∈ Uᶜ := by
    intro ha
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp ha
    exact b.property.2 hb
  filter_upwards [hc.isOpen_compl.mem_nhds ha] with x hx
  by_contra hb
  exact hx (Set.mem_iUnion.mpr ⟨⟨f x, ⟨x, rfl⟩, hb⟩, le_rfl⟩)

end TauCeti
