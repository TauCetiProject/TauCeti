/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinear
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.RepresentationTheory.Langlands.LiftedComponentGroup
public import TauCeti.Topology.Algebra.Group.Connected
import Mathlib.Analysis.Complex.Convex

/-!
# Rigid centralizers for general linear parameters with scalar centralizer

For a parameter whose centralizer in GLₙ is the centre, the rigid centralizer for
the central subgroup μₙ is the inverse image of the centre under scalar
multiplication from SLₙ × ℂˣ. Its identity component is the second factor.
Thus `rigidScalarCentralizer` models Kaletha’s S⁺_φ for Z = μₙ in the scalar case: it is then the
lifted centralizer `MonoidHom.liftedCentralizer`, by `liftedCentralizer_scalarCover`.
In particular the rigid component group in rank two has order two.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.4.
-/

public section

noncomputable section

namespace TauCeti.Langlands

open Matrix

section Algebra

variable (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The inverse image of the scalar centralizer under the multiplication map. -/
def rigidScalarCentralizer :=
  (Subgroup.center _).comap (GeneralLinearGroup.scalarCover ι R)

/-- If the centralizer of a homomorphism to `GL ι R` is the centre, its lifted centralizer along the
multiplication map is `rigidScalarCentralizer`. -/
theorem liftedCentralizer_scalarCover {D : Type*} [Group D] {ψ : D →* GL ι R}
    (hψ : Subgroup.centralizer (Set.range ψ) = Subgroup.center _) :
    ψ.liftedCentralizer (GeneralLinearGroup.scalarCover ι R) = rigidScalarCentralizer ι R :=
  ψ.liftedCentralizer_eq_comap_center _ hψ

/-- Membership depends only on the special linear coordinate. -/
@[simp]
theorem mem_rigidScalarCentralizer_iff {x : SpecialLinearGroup ι R × Rˣ} :
    x ∈ rigidScalarCentralizer ι R ↔ x.1 ∈ Subgroup.center (SpecialLinearGroup ι R) := by
  rw [rigidScalarCentralizer, GeneralLinearGroup.comap_center_scalarCover,
    Subgroup.mem_prod]
  simp

/-- Projection of the lifted centralizer onto the special linear centre. -/
def rigidScalarProjection :
    rigidScalarCentralizer ι R →* Subgroup.center (SpecialLinearGroup ι R) :=
  (MonoidHom.fst _ _).comp ((MulEquiv.subgroupCongr
    (GeneralLinearGroup.comap_center_scalarCover ι R)).trans
      (Subgroup.prodEquiv _ _)).toMonoidHom

@[simp]
theorem coe_rigidScalarProjection (x : rigidScalarCentralizer ι R) :
    (rigidScalarProjection ι R x : SpecialLinearGroup ι R) = x.val.1 := by rfl

/-- Every central determinant-one matrix lifts to the rigid centralizer. -/
theorem rigidScalarProjection_surjective : Function.Surjective (rigidScalarProjection ι R) :=
  Prod.fst_surjective.comp ((MulEquiv.subgroupCongr
    (GeneralLinearGroup.comap_center_scalarCover ι R)).trans (Subgroup.prodEquiv _ _)).surjective

end Algebra

/-- The kernel of projection to the special linear centre is the identity component
of the rigid centralizer, namely the scalar factor `1 × ℂˣ`. -/
theorem ker_rigidScalarProjection (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (rigidScalarProjection ι ℂ).ker =
      Subgroup.connectedComponentOfOne (rigidScalarCentralizer ι ℂ) := by
  apply le_antisymm
  · rintro ⟨⟨g, z⟩, hx⟩ h
    have hg := congrArg Subtype.val (MonoidHom.mem_ker.mp h)
    rw [coe_rigidScalarProjection] at hg
    have : g = 1 := hg
    subst g
    let i : ℂˣ →ₜ* SpecialLinearGroup ι ℂ × ℂˣ :=
      ⟨MonoidHom.inr _ _, continuous_const.prodMk continuous_id⟩
    exact i.mk_mem_connectedComponentOfOne (H := rigidScalarCentralizer ι ℂ)
      (fun _ ↦ (mem_rigidScalarCentralizer_iff ι ℂ).mpr (Subgroup.one_mem _)) z
  · have hc : Continuous (rigidScalarProjection ι ℂ) := by
      apply continuous_induced_rng.mpr
      simpa only [Function.comp_def, coe_rigidScalarProjection] using
        (continuous_subtypeVal (p := (· ∈ rigidScalarCentralizer ι ℂ))).fst
    intro x hx
    have h := Subgroup.map_connectedComponentOfOne_le hc (Subgroup.mem_map_of_mem _ hx)
    rwa [Subgroup.connectedComponentOfOne_eq_bot, Subgroup.mem_bot] at h

variable (n : ℕ) [NeZero n]

/-- The rigid component group for a scalar centralizer is μₙ. -/
def rigidScalarComponentEquiv :
    (rigidScalarCentralizer (Fin n) ℂ ⧸
      Subgroup.connectedComponentOfOne (rigidScalarCentralizer (Fin n) ℂ)) ≃*
        rootsOfUnity n ℂ :=
  (QuotientGroup.liftEquiv _ (rigidScalarProjection_surjective (Fin n) ℂ)
    (ker_rigidScalarProjection (Fin n)).symm).trans
      (SpecialLinearGroup.centerMulEquivRootsOfUnityFin n (NeZero.pos n) ℂ)

/-- The root of unity of a component is the first diagonal entry of its SL representative. -/
@[simp]
theorem coe_rigidScalarComponentEquiv_mk (x : rigidScalarCentralizer (Fin n) ℂ) :
    ((rigidScalarComponentEquiv n (QuotientGroup.mk x) : ℂˣ) : ℂ) =
      (x.val.1 : Matrix (Fin n) (Fin n) ℂ) 0 0 := by
  rw [rigidScalarComponentEquiv, MulEquiv.trans_apply, QuotientGroup.liftEquiv_mk,
    SpecialLinearGroup.coe_centerMulEquivRootsOfUnityFin_apply, coe_rigidScalarProjection]
  rfl

end TauCeti.Langlands
