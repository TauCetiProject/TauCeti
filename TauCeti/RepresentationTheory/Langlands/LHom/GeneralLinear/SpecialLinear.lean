/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.SpecialLinear
public import TauCeti.RepresentationTheory.Langlands.LHom.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.ClosedImmersion
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.RepresentationTheory.Langlands.LHom.ClosedSubgroup

/-!
# The L-homomorphism from the L-group of `PGL_n` to the L-group of `GL_n`

The projection `GL_n → PGL_n` has as its dual the inclusion `SL_n → GL_n` of dual groups. All Galois
actions are trivial, so this inclusion is an L-homomorphism from the L-group of `PGL_n` to the
L-group of `GL_n`. On parameters it describes the pull-back of representations from `PGL_n` to
`GL_n`, that is, the representations of `GL_n` with trivial central character. Accordingly, an
L-homomorphism to the L-group of `GL_n` factors through the L-group of `PGL_n` exactly when its
determinant is trivial, and the factorization is unique.

## Main definitions

* `TauCeti.Langlands.LHom.specialLinearToGeneralLinear`: the inclusion.

## Main results

* `TauCeti.Langlands.LHom.generalLinearContinuousMulEquiv_pointHom_specialLinearToGeneralLinear`:
  its value on points.
* `TauCeti.Langlands.LHom.specialLinearToGeneralLinear_comp_injective`: an L-homomorphism to the
  L-group of `PGL_n` is determined by its composite with the inclusion.
* `TauCeti.Langlands.LHom.exists_specialLinearToGeneralLinear_comp_eq_iff`: the L-homomorphisms that
  factor through the L-group of `PGL_n` are those with trivial determinant.
* `exists_specialLinearToGeneralLinear_comp_eq_ofContinuousMonoidHom_iff` in the same namespace: for
  the L-homomorphism of `r : W → GL_n(E)` the condition is `det r(w) = 1` for all `w`.

## References

* A. Borel, *Automorphic L-functions*, §§2 and 15.1.
-/

public section

noncomputable section

open CategoryTheory Matrix SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] {W : Type*} [Group W] [TopologicalSpace W]
  {n : ℕ}

variable (E W n) in
/-- **The inclusion `SL_n(E) × W → GL_n(E) × W`**, as an L-homomorphism from the L-group of `PGL_n`
to the L-group of `GL_n`. -/
def specialLinearToGeneralLinear :
    LHom (1 : W →* Aut (SpecialLinear.coordinateHopfAlgebra E n))
      (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n)) :=
  ofEquivariant (SpecialLinear.coordinateMap E n) (by simp)

@[simp]
theorem specialLinearToGeneralLinear_hom :
    (specialLinearToGeneralLinear E W n).hom = SpecialLinear.coordinateMap E n :=
  ofEquivariant_hom ..

@[simp]
theorem specialLinearToGeneralLinear_cocycle : (specialLinearToGeneralLinear E W n).cocycle = 1 :=
  ofEquivariant_cocycle ..

/-- **The inclusion is admissible.** -/
@[simp]
theorem isAdmissible_specialLinearToGeneralLinear {E : Type u} [Field E] [CharZero E]
    [TopologicalSpace E] [IsTopologicalSemiring E] :
    (specialLinearToGeneralLinear E W n).IsAdmissible :=
  isAdmissible_ofEquivariant ..

section Semiring

variable [IsTopologicalSemiring E] {A : _root_.CommHopfAlgCat.{u} E} {σ : W →* Aut A}

/-- An L-homomorphism to the L-group of `PGL_n` is determined by its composite with the inclusion in
the L-group of `GL_n`. -/
theorem specialLinearToGeneralLinear_comp_injective :
    Function.Injective fun φ : LHom σ (1 : W →* Aut (SpecialLinear.coordinateHopfAlgebra E n)) ↦
      (specialLinearToGeneralLinear E W n).comp φ :=
  ofEquivariant_comp_injective (CommHopfAlgCat.mkQuotient_surjective _ _) _

/-- **L-homomorphisms into the L-group of `PGL_n`.** An L-homomorphism to the L-group of `GL_n`
factors through the L-group of `PGL_n` exactly when its determinant is trivial. -/
theorem exists_specialLinearToGeneralLinear_comp_eq_iff
    {φ : LHom σ (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E n))} :
    (∃ ψ : LHom σ (1 : W →* Aut (SpecialLinear.coordinateHopfAlgebra E n)),
        (specialLinearToGeneralLinear E W n).comp ψ = φ) ↔
      (determinantZPow E W n 1).comp φ = ofCocycle σ 1 continuous_const := by
  rw [specialLinearToGeneralLinear,
    exists_ofEquivariant_comp_eq_iff (CommHopfAlgCat.mkQuotient_surjective _ _),
    SpecialLinear.exists_coordinateMap_comp_eq_iff, LHom.ext_iff, CrossedCocycle.ext_iff]
  refine and_congr ?_ (forall_congr' fun w ↦ ?_)
  · have h : (determinantZPow E W n 1).hom ≫ φ.hom = CommHopfAlgCat.ofHom
        (GeneralLinear.coordinateBialgHomOfGroupLike E
          (φ.hom.hom.mapGroupLike (GeneralLinear.determinantGroupLike E n))) := by
      rw [determinantZPow_hom, zpow_one, ← GeneralLinear.comp_coordinateBialgHomOfGroupLike]
      rfl
    rw [comp_hom, h, ofCocycle_hom, ← GeneralLinear.coordinateBialgHomOfGroupLike_one]
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    exact GeneralLinear.coordinateBialgHomOfGroupLike_injective E
      (congrArg _root_.CommHopfAlgCat.Hom.hom h)
  · rw [← SetLike.mem_coe, MonoidHom.coe_range,
      SpecialLinear.mem_range_mapDomain_coordinateMap_iff, comp_cocycle_apply,
      determinantZPow_cocycle, CrossedCocycle.one_apply, mul_one, ofCocycle_cocycle,
      CrossedCocycle.one_apply, determinantZPow_hom, zpow_one, CommHopfAlgCat.hom_ofHom,
      ← (GeneralLinear.pointsMulEquiv (R := E) (A := E) 1).map_eq_one_iff,
      ← GeneralLinearGroup.det_injective_of_subsingleton.eq_iff, map_one,
      GeneralLinear.det_pointsMulEquiv_mapDomain_coordinateBialgHomOfGroupLike,
      GeneralLinear.characterValue_determinantGroupLike, ← Units.val_eq_one,
      GeneralLinear.pointsMulEquiv_apply, GeneralLinearGroup.val_det_apply]

end Semiring

variable [IsTopologicalRing E]

/-- **The inclusion on points** is `(t, w) ↦ (t, w)`. -/
theorem generalLinearContinuousMulEquiv_pointHom_specialLinearToGeneralLinear
    (x : LGroup (1 : W →* Aut (SpecialLinear.coordinateHopfAlgebra E n)) E) :
    LGroup.generalLinearContinuousMulEquiv rfl E
        ((specialLinearToGeneralLinear E W n).pointHom x) =
      ((LGroup.specialLinearContinuousMulEquiv rfl E x).1.toGL, x.right) := by
  rw [LGroup.generalLinearContinuousMulEquiv_apply, LGroup.specialLinearContinuousMulEquiv_apply,
    SpecialLinear.toGL_pointsMulEquiv, pointHom_left, pointHom_right,
    specialLinearToGeneralLinear_cocycle, CrossedCocycle.one_apply, mul_one,
    specialLinearToGeneralLinear_hom, BialgHom.mapDomain_apply]

/-- **Parameters with values in `SL_n`.** The L-homomorphism of a continuous homomorphism
`r : W → GL_n(E)` factors through the L-group of `PGL_n` exactly when every `r(w)` has determinant
one. -/
theorem exists_specialLinearToGeneralLinear_comp_eq_ofContinuousMonoidHom_iff {m : ℕ}
    {r : W →ₜ* GL (Fin n) E} :
    (∃ ψ : LHom (1 : W →* Aut (GeneralLinear.coordinateHopfAlgebra E m))
        (1 : W →* Aut (SpecialLinear.coordinateHopfAlgebra E n)),
        (specialLinearToGeneralLinear E W n).comp ψ = ofContinuousMonoidHom m r) ↔
      ∀ w, GeneralLinearGroup.det (r w) = 1 := by
  rw [exists_specialLinearToGeneralLinear_comp_eq_iff, comp_ofContinuousMonoidHom, LHom.ext_iff,
    CrossedCocycle.ext_iff, ofContinuousMonoidHom_hom, ofCocycle_hom, and_iff_right rfl]
  refine forall_congr' fun w ↦ ?_
  rw [ofContinuousMonoidHom_cocycle_apply, ofCocycle_cocycle, CrossedCocycle.one_apply,
    EmbeddingLike.map_eq_one_iff, ← GeneralLinearGroup.det_injective_of_subsingleton.eq_iff,
    map_one]
  simp

end TauCeti.Langlands.LHom
