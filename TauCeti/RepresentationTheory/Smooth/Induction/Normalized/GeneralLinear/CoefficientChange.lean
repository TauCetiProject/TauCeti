/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CoefficientChange
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.CoefficientChange
import TauCeti.Topology.Algebra.Group.Profinite.Section

/-!
# Change of coefficients for normalized parabolic induction to `GL m F`

Let `F` be a nonarchimedean local field with residue field of order `q`, let `B` be a commutative
algebra over `A`, and let `r` be a unit of `A` with `r² = q`. For a standard parabolic subgroup `P`
of `GL m F` with block diagonal subgroup `M`, and a smooth representation `σ` of `M` over `A`,

`B ⊗_A i_P^G(σ) ≅ i_P^G(B ⊗_A σ)`

by `b ⊗ f ↦ (g ↦ b ⊗ f(g))`, where the functor over `A` is normalized by `r` and the functor over
`B` by the image of `r` in `B`. This is the general comparison
`TauCeti.SmoothRep.normalizedParabolicIndExtendScalarsIso`: the group `GL m F` is locally profinite,
and `P` is closed with compact quotient.

## Main definitions

* `TauCeti.SmoothRep.normalizedParabolicIndGLExtendScalarsIso`: the natural isomorphism.

## References

* M.-F. Vignéras, *Représentations `l`-modulaires d'un groupe réductif `p`-adique avec `l ≠ p`*,
  Progress in Mathematics 137, Birkhäuser (1996), Ch. I §5, for
  smooth and compact induction over general coefficient rings.
-/

public section

open CategoryTheory Matrix Representation ValuativeRel
open scoped TensorProduct

namespace TauCeti.SmoothRep

universe u b v v' w

variable {A : Type u} [CommRing A] (B : Type b) [CommRing B] [Algebra A B] {m : Type v'} [Fintype m]
  [DecidableEq m] {α : Type*} [LinearOrder α] {F : Type v} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] (b : m → α) (r : Aˣ)

/-- The hypotheses of the general comparison hold for a standard parabolic subgroup `P` of `GL m F`:
the quotient `GL m F ⧸ P` is Hausdorff, and the projection to it has a continuous section. -/
private theorem t2Space_and_exists_section :
    T2Space (GL m F ⧸ blockTriangularGroup F b) ∧
      ∃ s : GL m F ⧸ blockTriangularGroup F b → GL m F, Continuous s ∧
        ∀ q, (s q : GL m F ⧸ blockTriangularGroup F b) = q := by
  have hP : IsClosed (blockTriangularGroup F b : Set (GL m F)) := by
    convert (isClosed_setOfPred_blockTriangular (R := F) (b := b)).preimage Units.continuous_val
    exact Set.ext fun _ ↦ mem_blockTriangularGroup_iff
  exact ⟨inferInstance,
    (blockTriangularGroup F b).exists_continuous_section_of_weaklyLocallyCompactSpace hP
      |>.imp fun _ h ↦ ⟨h.1, h.2.1⟩⟩

/-- **Normalized parabolic induction for `GL m F` commutes with scalar extension**, for the standard
parabolic subgroup of the ranking `b`: the isomorphisms `B ⊗_A i_P^G(σ) ≅ i_P^G(B ⊗_A σ)`, natural
in the smooth representation `σ` of the block diagonal matrices. The functor over `A` is normalized
by `r`, which stands for a square root of the order of the residue field, and the functor over `B`
by the image of `r` in `B`. The algebra `B` need not be flat over `A`. -/
noncomputable def normalizedParabolicIndGLExtendScalarsIso :
    normalizedParabolicIndGL.{u, v, v', max b w} A (F := F) b r ⋙
        extendScalars.{max v v' w} B ≅
      extendScalars.{max v v' w} B ⋙ normalizedParabolicIndGL.{b, v, v', max b w} B b
        (Units.map (algebraMap A B : A →* B) r) :=
  have := (t2Space_and_exists_section (F := F) b).1
  normalizedParabolicIndExtendScalarsIso.{u, b, max v v', max v v', w} B
    (t2Space_and_exists_section b).2
    (continuousLeviProjection b F) _ _ _ r

variable {b} (W : SmoothRep.{max b v v' w} A (leviSubgroup b F)) (c : B)
  (f : ((normalizedParabolicIndGL.{u, v, v', max b w} A b r).obj W).obj)

-- As for `indFunctor`, the evaluation lemmas are not `@[simp]`: `simp` first normalizes the functor
-- objects in the types of their left sides.

/-- The comparison for normalized parabolic induction to `GL m F` sends `c ⊗ f` to
`g ↦ c ⊗ f(g)`. -/
theorem normalizedParabolicIndGLExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val (g : GL m F) :
    (((normalizedParabolicIndGLExtendScalarsIso.{u, b, v, v', w} B b r).hom.app W).hom.hom
      (c ⊗ₜ[A] f)).val.val g = c ⊗ₜ[A] f.val.val g := by
  have := (t2Space_and_exists_section (F := F) b).1
  unfold normalizedParabolicIndGLExtendScalarsIso
  exact normalizedParabolicIndExtendScalarsIso_hom_app_hom_hom_apply_tmul_val_val.{u, b, max v v',
    max v v', w} B _ (continuousLeviProjection b F) _ _ _ r W c f g

/-- The inverse of the comparison for normalized parabolic induction to `GL m F` sends the function
`g ↦ c ⊗ f(g)` to `c ⊗ f`. -/
theorem normalizedParabolicIndGLExtendScalarsIso_inv_app_hom_hom_apply_eq
    (F' : ((normalizedParabolicIndGL.{b, v, v', max b w} B b
      (Units.map (algebraMap A B : A →* B) r)).obj ((extendScalars.{max v v' w} B).obj W)).obj)
    (hF : ∀ g, F'.val.val g = c ⊗ₜ[A] f.val.val g) :
    ((normalizedParabolicIndGLExtendScalarsIso.{u, b, v, v', w} B b r).inv.app W).hom.hom F' =
      c ⊗ₜ[A] f := by
  have := (t2Space_and_exists_section (F := F) b).1
  unfold normalizedParabolicIndGLExtendScalarsIso
  exact normalizedParabolicIndExtendScalarsIso_inv_app_hom_hom_apply_eq.{u, b, max v v', max v v',
    w} B _ (continuousLeviProjection b F) _ _ _ r W c f F' hF

end TauCeti.SmoothRep
