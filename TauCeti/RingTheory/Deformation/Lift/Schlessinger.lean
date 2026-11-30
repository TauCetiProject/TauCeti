/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Lift.Pullback
public import TauCeti.RingTheory.Deformation.PredeformationFunctor

/-!
# Gluing lifts and strict classes over Artinian coefficient rings

Lifts in a fixed basis glue uniquely over a fibre product of coefficient rings. For strict
classes, one first changes basis on the surjective leg to make the lifts agree over the common
quotient. This gives Schlessinger's condition (H1). Over the residue field the strict kernel is
trivial, so the two conjugating matrices also glue, giving (H2). More generally, the comparison
is injective whenever strict stabilizers lift along the surjective leg.

The gluing results are supplied by `TauCeti.RingTheory.Deformation.Lift.Pullback`. For the
application to deformation functors, see B. Mazur, *Deforming Galois representations*,
MSRI Publ. 16 (1989), §§1.1–1.2.
-/

public section

open CategoryTheory Limits Matrix

namespace TauCeti.Deformation

variable {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
  {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k}

open ArtinLocalAlg

variable (Λ ρbar)

/-- The framed lifting functor, equipped with its unique residue-field point. -/
def liftPredeformationFunctor (hρ : IsLocallyConstant ρbar) : PredeformationFunctor Λ k :=
  ⟨liftFunctor Λ ρbar, (inferInstance : Subsingleton (Lift ρbar (residue Λ k))),
    Lift.nonempty_residue_iff.mpr hρ⟩

/-- The functor of strict classes, equipped with its unique residue-field point. -/
def strictClassPredeformationFunctor (hρ : IsLocallyConstant ρbar) : PredeformationFunctor Λ k :=
  ⟨strictClassFunctor Λ ρbar, (inferInstance : Subsingleton (StrictClass ρbar (residue Λ k))),
    (Lift.nonempty_residue_iff.mpr hρ).map StrictClass.mk⟩

variable {Λ ρbar}

@[simp]
theorem liftPredeformationFunctor_obj (hρ : IsLocallyConstant ρbar) :
    (liftPredeformationFunctor Λ ρbar hρ).obj = liftFunctor Λ ρbar :=
  (rfl)

@[simp]
theorem strictClassPredeformationFunctor_obj (hρ : IsLocallyConstant ρbar) :
    (strictClassPredeformationFunctor Λ ρbar hρ).obj = strictClassFunctor Λ ρbar :=
  (rfl)

/-- Framed lifts satisfy the Rim–Schlessinger condition. -/
instance (hρ : IsLocallyConstant ρbar) :
    (liftPredeformationFunctor Λ ρbar hρ).IsDeformationFunctor := by
  apply PredeformationFunctor.isDeformationFunctor_iff_isPullback.mpr
  intro A₁ A₂ B f g hg
  rw [liftPredeformationFunctor_obj, Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, pullback_condition]
  · intro ρ σ h
    simp only [liftFunctor_map_apply Λ ρbar _ ρ, liftFunctor_map_apply Λ ρbar _ σ] at h
    exact Lift.eq_of_map_pullback_eq f g hg h.1 h.2
  · intro ρ σ h
    have h' : ρ.map f = σ.map g := by
      -- The equality from Types.isPullback_iff is over the functor's object at B.
      -- Expose the Lift carrier because simp leaves Eq's implicit type argument alone.
      change @Eq (Lift ρbar B) _ _ at h
      simpa only [liftFunctor_map_apply Λ ρbar _ ρ, liftFunctor_map_apply Λ ρbar _ σ] using h
    obtain ⟨τ, hτ⟩ := (Lift.existsUnique_map_pullback f g hg h').exists
    refine ⟨τ, ?_⟩
    simp only [liftFunctor_map_apply Λ ρbar _ τ]
    exact hτ

/-- The comparison map for strict classes is surjective over any coefficient fibre product
with a surjective leg. -/
theorem strictClassFunctor_surjective_fiberProductMap
    {A₁ A₂ B : ArtinLocalAlg Λ k} (f : A₁ ⟶ B) (g : A₂ ⟶ B)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Surjective (fiberProductMap (strictClassFunctor Λ ρbar) f g hg) := by
  intro w
  have hw := w.property
  simp only [strictClassFunctor_map_apply Λ ρbar _ w.val.1,
    strictClassFunctor_map_apply Λ ρbar _ w.val.2] at hw
  obtain ⟨z, hz⟩ := StrictClass.exists_map_pullback f g hg hw
  refine ⟨z, ?_⟩
  simp only [Subtype.ext_iff, Prod.ext_iff,
    fiberProductMap_fst (strictClassFunctor Λ ρbar) f g hg z,
    fiberProductMap_snd (strictClassFunctor Λ ρbar) f g hg z,
    strictClassFunctor_map_apply Λ ρbar _ z]
  exact hz

/-- Strict classes of lifts satisfy Schlessinger's condition (H1). -/
instance (hρ : IsLocallyConstant ρbar) :
    (strictClassPredeformationFunctor Λ ρbar hρ).SatisfiesH1 where
  surjective_fiberProductMap := by
    intro A₁ A₂ B f g hg
    rw [strictClassPredeformationFunctor_obj]
    exact strictClassFunctor_surjective_fiberProductMap f g hg.surjective

/-- The comparison map for strict classes is injective if strict stabilizers of the
second projections of lifts over the fibre product lift along the surjective leg. -/
theorem strictClassFunctor_injective_fiberProductMap
    {A₁ A₂ B : ArtinLocalAlg Λ k}
    (f : A₁ ⟶ B) (g : A₂ ⟶ B) (hg : Function.Surjective g.hom.left.hom)
    (hlift : ∀ ρ : Lift ρbar (pullback f g hg),
      Function.Surjective ((ρ.map (pullbackSnd f g hg)).strictStabilizerMap g)) :
    Function.Injective (fiberProductMap (strictClassFunctor Λ ρbar) f g hg) := by
  intro x y hxy
  simp only [Subtype.ext_iff, Prod.ext_iff, fiberProductMap_fst, fiberProductMap_snd] at hxy
  simp only [strictClassFunctor_map_apply Λ ρbar _ x,
    strictClassFunctor_map_apply Λ ρbar _ y] at hxy
  obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective x
  exact StrictClass.eq_of_stabilizers_lift_of_map_pullback_eq f g hg (hlift ρ) hxy.1 hxy.2

/-- Strict classes glue uniquely over the residue field for any two coefficient algebras. -/
theorem strictClassFunctor_bijective_fiberProductMap_toResidue
    (A₁ A₂ : ArtinLocalAlg Λ k) :
    Function.Bijective (fiberProductMap (strictClassFunctor Λ ρbar)
      (toResidue A₁) (toResidue A₂) (toResidue_surjective _)) := by
  exact ⟨strictClassFunctor_injective_fiberProductMap
    (toResidue A₁) (toResidue A₂) (toResidue_surjective _)
    (fun _ a ↦ ⟨1, Subsingleton.elim _ a⟩),
    strictClassFunctor_surjective_fiberProductMap
      (toResidue A₁) (toResidue A₂) (toResidue_surjective _)⟩

/-- Strict classes of lifts satisfy Schlessinger's condition (H2). -/
instance (hρ : IsLocallyConstant ρbar) :
    (strictClassPredeformationFunctor Λ ρbar hρ).SatisfiesH2 where
  bijective_fiberProductMap A := by
    rw [strictClassPredeformationFunctor_obj]
    exact strictClassFunctor_bijective_fiberProductMap_toResidue A (dualNumbers Λ k)

end TauCeti.Deformation
