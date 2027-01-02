/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
public import TauCeti.RepresentationTheory.Langlands.LGroup.ProjectiveGeneralLinear
public import TauCeti.RepresentationTheory.Langlands.LHom.GeneralLinear.SpecialLinear
public import TauCeti.RepresentationTheory.Langlands.LHom.Twist
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ScalarTwist

/-!
# The L-homomorphism from the L-group of `GL_n` to the L-group of `SL_n`

The inclusion `SL_n → GL_n` has as its dual the projection `GL_n → PGL_n` of dual groups. All
Galois actions are trivial, so this projection is an L-homomorphism from the L-group of `GL_n` to
the L-group of `SL_n`. On parameters it describes the restriction of representations from `GL_n` to
`SL_n`. The projection is unchanged by the twist by a character, and two L-homomorphisms to the
L-group of `GL_n` with the same homomorphism of affine groups have the same projection exactly when
they are twists of each other by a character of `W`. The condition on the homomorphisms of affine
groups cannot be omitted: for `n = 1` the identity and `x ↦ x⁻¹` have the same projection, because
`PGL₁` is trivial, but they are not twists of each other.

## Main definitions

* `TauCeti.Langlands.LHom.generalLinearToProjective`: the projection.

## Main results

* `TauCeti.Langlands.LHom.projGenLinGroupContinuousMulEquiv_pointHom_generalLinearToProjective`: its
  value on points.
* `TauCeti.Langlands.LHom.pointHom_generalLinearToProjective_surjective`: it is surjective on points
  over a local ring.
* `TauCeti.Langlands.LHom.generalLinearToProjective_comp_specialLinearToGeneralLinear`: the
  composite with the L-homomorphism from the L-group of `PGL_n` is given by the central isogeny
  `SL_n → PGL_n`.
* `TauCeti.Langlands.LHom.generalLinearToProjective_comp_scalarTwist`: the projection forgets
  twists.
* `TauCeti.Langlands.LHom.generalLinearToProjective_comp_eq_iff`: L-homomorphisms with the same
  projection are twists of each other.

## References

* A. Borel, *Automorphic L-functions*, §§2 and 15.1.
* J.-P. Labesse, R. P. Langlands, *L-indistinguishability for SL(2)*, Canad. J. Math. 31 (1979),
  726–785.
-/

public section

noncomputable section

open CategoryTheory Matrix SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] {W : Type*} [Group W] [TopologicalSpace W]
  {n : ℕ}

variable (E W n) in
/-- **The projection `GL_n(E) × W → PGL_n(E) × W`**, as an L-homomorphism from the L-group of `GL_n`
to the L-group of `SL_n`. -/
def generalLinearToProjective :
    LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))
      (1 : W →* Aut (ProjectiveGeneralLinear.coordinateHopfAlgebra n E)) :=
  ofEquivariant (ProjectiveGeneralLinear.conjugationMap n E) (by simp)

@[simp]
theorem generalLinearToProjective_hom :
    (generalLinearToProjective E W n).hom = ProjectiveGeneralLinear.conjugationMap n E :=
  ofEquivariant_hom ..

@[simp]
theorem generalLinearToProjective_cocycle : (generalLinearToProjective E W n).cocycle = 1 :=
  ofEquivariant_cocycle ..

variable {A : _root_.CommHopfAlgCat.{u} E} {σ : W →* Aut A}

section Semiring

variable [IsTopologicalSemiring E]

/-- The projection takes `(t, w)` to `([t], w)` for the image `[t]` of `t` in the automorphism group
`PGL_n(E)` of the matrix algebra. -/
@[simp]
theorem pointHom_generalLinearToProjective_apply
    (x : LGroup (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n)) E) :
    (generalLinearToProjective E W n).pointHom x =
      ⟨ProjectiveGeneralLinear.pointOfMatrix n (GeneralLinear.pointsMulEquiv n x.left), x.right⟩ :=
  SemidirectProduct.ext (by
    rw [pointHom_left, generalLinearToProjective_cocycle, CrossedCocycle.one_apply, mul_one,
      generalLinearToProjective_hom, ProjectiveGeneralLinear.pointOfMatrix_pointsMulEquiv])
    (by simp)

/-- The projection from the L-group of `GL_n` to the L-group of `SL_n` is surjective. -/
theorem pointHom_generalLinearToProjective_surjective [IsLocalRing E] :
    Function.Surjective (generalLinearToProjective E W n).pointHom := fun y ↦ by
  obtain ⟨g, hg⟩ := ProjectiveGeneralLinear.pointOfMatrix_surjective n y.left
  exact ⟨⟨(GeneralLinear.pointsMulEquiv n).symm g, y.right⟩,
    SemidirectProduct.ext (by simpa using hg) (by simp)⟩

/-- **From `PGL_n` to `SL_n`**: the composite of the L-homomorphisms from the L-group of `PGL_n` to
that of `GL_n` and from there to that of `SL_n` is the L-homomorphism of the central isogeny
`SL_n → PGL_n`. -/
theorem generalLinearToProjective_comp_specialLinearToGeneralLinear :
    (generalLinearToProjective E W n).comp (specialLinearToGeneralLinear E W n) =
      ofEquivariant (SpecialLinear.conjugationMap n E) (by simp) :=
  LHom.ext (by simp [SpecialLinear.conjugationMap_def]) <| CrossedCocycle.ext fun w ↦ by
    rw [comp_cocycle_apply]
    simp [-BialgHom.mapDomain_apply]

/-- The cocycle of the projection of an L-homomorphism `φ` is the image of the cocycle of `φ` in
`PGL_n(E)`. -/
theorem generalLinearToProjective_comp_cocycle_apply
    (φ : LHom σ (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))) (w : W) :
    ((generalLinearToProjective E W n).comp φ).cocycle w =
      ProjectiveGeneralLinear.pointOfMatrix n (GeneralLinear.pointsMulEquiv n (φ.cocycle w)) := by
  rw [comp_cocycle_apply, generalLinearToProjective_hom, generalLinearToProjective_cocycle,
    CrossedCocycle.one_apply, mul_one, ProjectiveGeneralLinear.pointOfMatrix_pointsMulEquiv]

/-- **The projection is admissible.** -/
@[simp]
theorem isAdmissible_generalLinearToProjective {E : Type u} [Field E] [CharZero E]
    [TopologicalSpace E] [IsTopologicalSemiring E] :
    (generalLinearToProjective E W n).IsAdmissible :=
  isAdmissible_ofEquivariant ..

end Semiring

variable [IsTopologicalRing E]

/-- **The projection on points** is `(t, w) ↦ ([t], w)` for the class `[t]` of `t` in
`PGL(n, E)`. -/
theorem projGenLinGroupContinuousMulEquiv_pointHom_generalLinearToProjective [IsLocalRing E]
    [IsOpenUnits E] (x : LGroup (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n)) E) :
    LGroup.projGenLinGroupContinuousMulEquiv rfl E ((generalLinearToProjective E W n).pointHom x) =
      (ProjGenLinGroup.mk (LGroup.generalLinearContinuousMulEquiv rfl E x).1, x.right) := by
  rw [pointHom_generalLinearToProjective_apply, LGroup.projGenLinGroupContinuousMulEquiv_apply,
    ProjectiveGeneralLinear.pointsMulEquivProjGenLinGroup_pointOfMatrix,
    LGroup.generalLinearContinuousMulEquiv_apply]

/-! ### Twists -/

/-- **The projection to the L-group of `SL_n` forgets twists by characters.** -/
@[simp]
theorem generalLinearToProjective_comp_scalarTwist (χ : W →ₜ* Eˣ) :
    (generalLinearToProjective E W n).comp (scalarTwist n χ) = generalLinearToProjective E W n :=
  LHom.ext (by simp) <| CrossedCocycle.ext fun w ↦ by
    rw [generalLinearToProjective_comp_cocycle_apply, scalarTwist_cocycle_apply,
      MulEquiv.apply_symm_apply, generalLinearToProjective_cocycle, CrossedCocycle.one_apply,
      ProjectiveGeneralLinear.pointOfMatrix_eq_one_iff, GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨χ w, rfl⟩

/-- **L-homomorphisms with the same projection to the L-group of `SL_n` are twists of each other**:
if `φ` and `ψ` have the same homomorphism of affine groups, then they have the same projection
exactly when `ψ` is the twist of `φ` by a character of `W`. -/
theorem generalLinearToProjective_comp_eq_iff
    {φ ψ : LHom σ (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))} (h : φ.hom = ψ.hom) :
    (generalLinearToProjective E W n).comp φ = (generalLinearToProjective E W n).comp ψ ↔
      ∃ χ : W →ₜ* Eˣ, (scalarTwist n χ).comp φ = ψ := by
  refine ⟨fun hφ ↦ ?_, fun ⟨χ, hχ⟩ ↦ by
    rw [← hχ, ← comp_assoc, generalLinearToProjective_comp_scalarTwist]⟩
  let r (φ : LHom σ (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))) :
      W →ₜ* GL (Fin n) E :=
    ⟨.mk' (fun w ↦ GeneralLinear.pointsMulEquiv n (φ.cocycle w)) fun w w' ↦ by
        simp [φ.cocycle.apply_mul, pointsAction_one],
      (GeneralLinear.continuous_pointsMulEquiv n).comp φ.continuous_cocycle⟩
  obtain ⟨χ, hχ⟩ := (ContinuousMonoidHom.projGenLinGroupMk_comp_eq_iff (ρ := r φ) (ρ' := r ψ)).1 <|
    MonoidHom.ext fun w ↦ (ProjectiveGeneralLinear.pointOfMatrix_eq_pointOfMatrix_iff (R := E) n).1
      (by
        have hw := DFunLike.congr_fun (congrArg cocycle hφ) w
        rwa [generalLinearToProjective_comp_cocycle_apply,
          generalLinearToProjective_comp_cocycle_apply] at hw)
  refine ⟨χ, LHom.ext (by simpa using h) <| CrossedCocycle.ext fun w ↦
    (GeneralLinear.pointsMulEquiv n).injective ?_⟩
  have hw : ((scalarTwist n χ).comp φ).cocycle w = φ.cocycle w * (scalarTwist n χ).cocycle w := by
    rw [comp_cocycle_apply, scalarTwist_hom]
    simp
  rw [hw, scalarTwist_cocycle_apply, map_mul, MulEquiv.apply_symm_apply,
    ← GeneralLinearGroup.scalar_commute]
  exact (MonoidHom.scalarTwist_apply _ _ w).symm.trans (DFunLike.congr_fun hχ w)

end TauCeti.Langlands.LHom
