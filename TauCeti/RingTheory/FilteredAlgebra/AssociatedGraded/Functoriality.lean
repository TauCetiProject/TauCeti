/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Basic

/-!
# Functoriality of the associated graded ring of a decreasing filtration

A ring homomorphism preserving a decreasing multiplicative filtration by two-sided ideals
induces a ring homomorphism on the direct sums of successive quotients.
-/

public section

namespace TauCeti.AlgFiltration

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]
  (F : AlgFiltration A) (G : AlgFiltration B) (f : A →+* B)
  (hf : ∀ n, F.ideal n ≤ (G.ideal n).comap f)

/-- The additive map on successive quotients induced by a filtered ring homomorphism. -/
def mapGradedPiece (n : ℕ) : F.GradedPiece n →+ G.GradedPiece n :=
  QuotientAddGroup.map _ _
    { toFun x := ⟨f x, hf n x.property⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' x y := Subtype.ext (map_add f (x : A) y) }
    fun _ hx ↦ hf (n + 1) hx

/-- The map of graded pieces applies the ring homomorphism to representatives. -/
@[simp]
theorem mapGradedPiece_mk (n : ℕ) (x : F.ideal n) :
    F.mapGradedPiece G f hf n (x : F.GradedPiece n) =
      ((⟨f x, hf n x.property⟩ : G.ideal n) : G.GradedPiece n) :=
  (rfl)

/-- The ring homomorphism on associated graded rings induced by a filtered homomorphism. -/
def mapGraded : F.AssociatedGraded →+* G.AssociatedGraded :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of G.GradedPiece n).comp (F.mapGradedPiece G f hf n))
    (by
      rw [AddMonoidHom.comp_apply, gOne_def, gradedZeroMk_apply, mapGradedPiece_mk,
        one_eq_of_gradedZeroMk, gradedZeroMk_apply]
      exact congrArg _ (congrArg _ (Subtype.ext (map_one f))))
    fun {i j} x y ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      simp only [AddMonoidHom.comp_apply, gMul_def, gradedMul_mk_mk, mapGradedPiece_mk,
        of_mk_mul_of_mk]
      exact congrArg _ (congrArg _ (Subtype.ext (map_mul f (x : A) y)))

/-- Homogeneous classes map to classes of the same degree. -/
@[simp]
theorem mapGraded_of_mk (n : ℕ) (x : F.ideal n) :
    F.mapGraded G f hf (DirectSum.of F.GradedPiece n (x : F.GradedPiece n)) =
      DirectSum.of G.GradedPiece n ((⟨f x, hf n x.property⟩ : G.ideal n) : G.GradedPiece n) := by
  rw [mapGraded, DirectSum.toSemiring_of]
  rfl

/-- The identity induces the identity on the associated graded ring. -/
@[simp]
theorem mapGraded_id :
    F.mapGraded F (RingHom.id A) (fun _ ↦ by simp) = RingHom.id F.AssociatedGraded := by
  refine DirectSum.ringHom_ext fun n x ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [mapGraded_of_mk]
  rfl

/-- Passage to associated graded rings commutes with composition. -/
theorem mapGraded_comp (H : AlgFiltration C) (g : B →+* C)
    (hg : ∀ n, G.ideal n ≤ (H.ideal n).comap g) :
    F.mapGraded H (g.comp f) (fun n ↦ by
        rw [← Ideal.comap_comap]
        exact (hf n).trans (Ideal.comap_mono (hg n))) =
      (G.mapGraded H g hg).comp (F.mapGraded G f hf) := by
  refine DirectSum.ringHom_ext fun n x ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [RingHom.comp_apply, mapGraded_of_mk, mapGraded_of_mk, mapGraded_of_mk]
  rfl

/-- A filtered map acts componentwise on the associated graded ring. -/
theorem mapGraded_apply (x : F.AssociatedGraded) (n : ℕ) :
    (F.mapGraded G f hf x) n = F.mapGradedPiece G f hf n (x n) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [mapGraded_of_mk]
    by_cases h : n = i
    · subst n
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same, mapGradedPiece_mk]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | add x y hx hy => rw [map_add, DFinsupp.add_apply, hx, hy, DFinsupp.add_apply, map_add]

end TauCeti.AlgFiltration
