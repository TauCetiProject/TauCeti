/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Free
import TauCeti.RingTheory.DeltaRing.FreeAlgebra
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Adjoining Frobenius preimages in δ-rings

Frobenius on a δ-ring is surjective fpqc locally (Bhatt and Scholze, *Prisms and prismatic
cohomology*, Corollary 2.12). Given a family of elements of `A`, push out Frobenius on the
free δ-ring along the map classifying that family. Faithful flatness survives this base
change, even when `A` has p-torsion.

`TauCeti.DeltaRing.exists_faithfullyFlat_frobenius_preimages` gives the universal extension:
maps from it over `A` amount to choices of preimages in the target.
`TauCeti.DeltaRing.exists_faithfullyFlat_frobenius_preimage` gives the single-element result.

Applied to multiples `d s * z s` of new variables `z s`, the first result makes given elements
`d s` of `A` divide the Frobenius of new elements, in the universal way and after a faithfully flat
extension: `TauCeti.DeltaRing.exists_faithfullyFlat_frobenius_eq_mul`.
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

/-- Adjoin, for a family `d` of elements of a `δ`-ring `A`, elements `y s` and `z s` with
`φ (y s) = d s * z s`. The universal such `δ`-ring is faithfully flat over `A`: it arises by
adjoining Frobenius preimages `y s` of the elements `d s * z s` of the free `δ`-algebra on the
`z s`. -/
theorem exists_faithfullyFlat_frobenius_eq_mul {S : Type v} (d : S → A) :
    ∃ (B : Type (max u v)) (_ : CommRing B) (_ : DeltaRing p B) (i : A →+* B) (y z : S → B),
      i.FaithfullyFlat ∧ IsDeltaMap p i ∧ (∀ s, frobenius p B (y s) = i (d s) * z s) ∧
      ∀ {D : Type w} [CommRing D] [DeltaRing p D] {f : A →+* D}, IsDeltaMap p f →
        ∀ y' z' : S → D, (∀ s, frobenius p D (y' s) = f (d s) * z' s) →
          ∃! k : B →+* D, IsDeltaMap p k ∧ k.comp i = f ∧ (∀ s, k (y s) = y' s) ∧
            ∀ s, k (z s) = z' s := by
  let P := FreeDeltaAlgebra p A S
  obtain ⟨B, _, _, j, y, hj, hδ, hy, hup⟩ := exists_faithfullyFlat_frobenius_preimages (p := p)
    fun s : S ↦ algebraMap A P (d s) * FreeDeltaAlgebra.X s 0
  refine ⟨B, inferInstance, inferInstance, j.comp (algebraMap A P), y,
    fun s ↦ j (FreeDeltaAlgebra.X s 0), ?_, hδ.comp FreeDeltaAlgebra.isDeltaMap_algebraMap,
    fun s ↦ by rw [hy, map_mul, RingHom.comp_apply], ?_⟩
  · exact .comp (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance) hj
  intro D _ _ f hf y' z' h
  algebraize [f]
  let g := FreeDeltaAlgebra.lift p A S hf z'
  have hg (s : S) : g.val (FreeDeltaAlgebra.X s 0) = z' s := by simp [g]
  obtain ⟨k, ⟨hk, hkj, hky⟩, hu⟩ := hup g.property y' fun s ↦ by
    simp [h, hg, RingHom.algebraMap_toAlgebra]
  refine ⟨k, ⟨hk, ?_, hky, fun s ↦ ?_⟩, fun l ⟨hl, hli, hly, hlz⟩ ↦ hu l ⟨hl, ?_, hly⟩⟩
  · rw [← RingHom.comp_assoc, hkj]; exact g.val.comp_algebraMap
  · rw [← RingHom.comp_apply, hkj]; exact hg s
  · let l' : P →ₐ[A] D := { l.comp j with commutes' := fun a ↦ RingHom.congr_fun hli a }
    exact congrArg AlgHom.toRingHom (FreeDeltaAlgebra.isDeltaMap_ext (f := l') (g := g.val)
      (hl.comp hδ) g.property fun s ↦ (hlz s).trans (hg s).symm)

end TauCeti.DeltaRing
