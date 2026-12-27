/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Free
import TauCeti.RingTheory.DeltaRing.TensorProduct

/-!
# Adjoining Frobenius preimages in δ-rings

Frobenius on a δ-ring is surjective fpqc locally (Bhatt and Scholze, *Prisms and prismatic
cohomology*, Corollary 2.12). Given a family of elements of `A`, push out Frobenius on the
free δ-ring along the map classifying that family. Faithful flatness survives this base
change, even when `A` has p-torsion.

`TauCeti.DeltaRing.exists_faithfullyFlat_frobenius_preimages` gives the universal extension:
maps from it over `A` amount to choices of preimages in the target.
`TauCeti.DeltaRing.exists_faithfullyFlat_frobenius_preimage` gives the single-element result.
-/

public section

universe u v w

namespace TauCeti.DeltaRing

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]

/-- Adjoin Frobenius preimages of an arbitrary family by a faithfully flat δ-map.
Every choice of such preimages after a δ-map `f` determines a unique extension of `f`. -/
theorem exists_faithfullyFlat_frobenius_preimages {S : Type v} (x : S → A) :
    ∃ (B : Type (max u v)) (_ : CommRing B) (_ : DeltaRing p B) (i : A →+* B) (y : S → B),
      i.FaithfullyFlat ∧ IsDeltaMap p i ∧ (∀ s, frobenius p B (y s) = i (x s)) ∧
      ∀ {D : Type w} [CommRing D] [DeltaRing p D] {f : A →+* D}, IsDeltaMap p f →
        ∀ z : S → D, (∀ s, frobenius p D (z s) = f (x s)) →
          ∃! k : B →+* D, IsDeltaMap p k ∧ k.comp i = f ∧ ∀ s, k (y s) = z s := by
  let e := FreeDeltaRing.lift p S A x
  have hφ : IsDeltaMap p (frobenius p (FreeDeltaRing p S)) := isDeltaMap_frobenius
  obtain ⟨B, _, _, i, j, hi, hδ, hj, h, hup⟩ :=
    e.property.exists_faithfullyFlat_pushout hφ FreeDeltaRing.faithfullyFlat_frobenius
  refine ⟨B, inferInstance, inferInstance, i, fun s ↦ j (FreeDeltaRing.X s 0), hi, hδ, ?_, ?_⟩
  · intro s
    rw [← hj.map_frobenius, ← RingHom.comp_apply, ← h]
    simp [e]
  · intro D _ _ f hf z hz
    let g := FreeDeltaRing.lift p S D z
    have h : f.comp e.val = g.val.comp (frobenius p (FreeDeltaRing p S)) := by
      refine FreeDeltaRing.isDeltaMap_ext (hf.comp e.property) (g.property.comp hφ) fun s ↦ ?_
      rw [RingHom.comp_apply, RingHom.comp_apply, g.property.map_frobenius]
      simp [e, g, hz]
    obtain ⟨k, ⟨hk, hki, hkj⟩, hu⟩ :=
      hup hf g.property h
    refine ⟨k, ⟨hk, hki, fun s ↦ ?_⟩, ?_⟩
    · rw [← RingHom.comp_apply, hkj]
      simp [g]
    · rintro l ⟨hl, hli, hlz⟩
      refine hu l ⟨hl, hli, FreeDeltaRing.isDeltaMap_ext (hl.comp hj) g.property fun s ↦ ?_⟩
      simp [g, hlz]

/-- Frobenius is fpqc locally surjective on δ-rings. -/
theorem exists_faithfullyFlat_frobenius_preimage (x : A) :
    ∃ (B : Type u) (_ : CommRing B) (_ : DeltaRing p B) (i : A →+* B),
      i.FaithfullyFlat ∧ IsDeltaMap p i ∧ ∃ y, frobenius p B y = i x := by
  obtain ⟨B, _, _, i, y, hi, hδ, hy, _⟩ :=
    exists_faithfullyFlat_frobenius_preimages.{u, 0, u} (p := p) (fun _ : Unit ↦ x)
  exact ⟨B, inferInstance, inferInstance, i, hi, hδ, y (), hy ()⟩

end TauCeti.DeltaRing
