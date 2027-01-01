/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Empty
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Torus
public import TauCeti.RepresentationTheory.Langlands.LGroup.Diagonalizable

/-!
# The L-group of a torus from its root datum

Let `G` be a reductive group over a field `k` with an absolute root datum `D`, and let `W` be a
group with a homomorphism `f : W → Γ_k` to the absolute Galois group of `k`. The dual group of `G`
is a pinned group with a root model for the dual of `D`. The group `W` acts on the dual group by a
lift of its action on the dual based root datum, and the L-group of `G` is the semidirect product of
the dual group and `W`.

This file computes the L-group when `G` is a torus `T`. The dual of `D` then has no roots. So the
dual group is the diagonalizable group with character group `X_*(T)`, and the lift is the action of
`W` on `X_*(T)`. Hence the L-group of `G` is that of the torus `T`, which was defined without root
data by `TauCeti.TorusCommHopfAlgCat.dualAction`. In particular it depends neither on the choice of
the pinned group and its root model, nor on the choice of the lift.

## Main definitions

* `TauCeti.Langlands.LGroup.mulEquivOfIsEmpty`: the L-group of a pinned action for a root datum
  without roots, as a semidirect product with the homomorphisms from the weights to the units.
* `TauCeti.AbsoluteRootData.lGroupMulEquivOfIsEmpty`: the L-group of a group without roots is the
  L-group of its torus.
* `TauCeti.AbsoluteRootData.lGroupMulEquivOfTorus`: the L-group of a torus, as a reductive group, is
  its L-group as a torus.

## Main results

* `TauCeti.AbsoluteRootData.continuous_lGroupMulEquivOfTorus`,
  `TauCeti.AbsoluteRootData.continuous_lGroupMulEquivOfTorus_symm`: this is also an isomorphism of
  topological groups if `W` and the coefficient ring have topologies. The same holds for
  `lGroupMulEquivOfIsEmpty`.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open TauCeti.SplitMaximalTorus.RootModel TauCeti.TorusCommHopfAlgCat

namespace TauCeti

universe u

namespace Langlands.LGroup

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [IsEmpty ι] {R : Type u} [CommRing R]
  [ConnectedSpace (PrimeSpectrum R)] {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.Smooth R H] {r : ℕ} {P : RootDatum ι X Y} {b : P.Base} {p : Pinning R H r}
  {M : p.torus.RootModel p.borel b} {W : Type*} [Group W] {a : W →* b.basedAut}
  (L : M.PinnedAction a) (A : Type*) [CommRing A] [Algebra R A]

/-- **The L-group of a pinned action without roots** is the semidirect product of `W` with the
homomorphisms `t` from the weights to `Aˣ`, on which `w` acts by `t ↦ t ∘ (a w)⁻¹`. -/
def mulEquivOfIsEmpty :
    LGroup L.coordinate A ≃* (Multiplicative X →* Aˣ) ⋊[((P.weightRepresentation
      b.basedAut.subtype).toMulAut.dualAction Aˣ).comp a] W :=
  (SemidirectProduct.congr (M.pointsMulEquivOfIsEmpty A) (.refl W) fun w ↦
    MulEquiv.ext fun t ↦ by simp).symm

@[simp]
theorem mulEquivOfIsEmpty_left (x : LGroup L.coordinate A) :
    (mulEquivOfIsEmpty L A x).left = (M.pointsMulEquivOfIsEmpty A).symm x.left := (rfl)

@[simp]
theorem mulEquivOfIsEmpty_right (x : LGroup L.coordinate A) :
    (mulEquivOfIsEmpty L A x).right = x.right := (rfl)

@[simp]
theorem mulEquivOfIsEmpty_symm_left (x : (Multiplicative X →* Aˣ) ⋊[((P.weightRepresentation
      b.basedAut.subtype).toMulAut.dualAction Aˣ).comp a] W) :
    ((mulEquivOfIsEmpty L A).symm x).left = M.torusPoints x.left :=
  M.pointsMulEquivOfIsEmpty_apply x.left

@[simp]
theorem mulEquivOfIsEmpty_symm_right (x : (Multiplicative X →* Aˣ) ⋊[((P.weightRepresentation
      b.basedAut.subtype).toMulAut.dualAction Aˣ).comp a] W) :
    ((mulEquivOfIsEmpty L A).symm x).right = x.right := (rfl)

end Langlands.LGroup

namespace AbsoluteRootData

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y)
  {W : Type*} [Group W] {f : W →* Field.absoluteGaloisGroup k}
  {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {p : Pinning R H r}
  {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp f))

section IsEmpty

variable [IsEmpty ι] (A : Type*) [CommRing A] [Algebra R A]

/-- **The L-group of a reductive group without roots is the L-group of its torus.** -/
def lGroupMulEquivOfIsEmpty :
    Langlands.LGroup L.coordinate A ≃* Langlands.LGroup ((D.torusObj.dualAction R).comp f) A :=
  Langlands.LGroup.congr (D.dualGroupIsoOfIsEmpty N) (.refl W)
    (fun w ↦ by
      rw [MonoidHom.comp_apply, MulEquiv.refl_apply]
      exact D.coordinate_hom_comp_dualGroupIsoOfIsEmpty_hom L w) A

/-- On the dual group the isomorphism reads a point as a homomorphism on `Y`, and identifies `Y`
with the cocharacters of the torus. -/
@[simp]
theorem lGroupMulEquivOfIsEmpty_left (x : Langlands.LGroup L.coordinate A) :
    (D.lGroupMulEquivOfIsEmpty L A x).left = (DiagonalizableGroup.pointsMulEquiv (R := R)).symm
      (((N.pointsMulEquivOfIsEmpty A).symm x.left).comp
        D.cocharacterEquiv.symm.toAddMonoidHom.toMultiplicative) :=
  (Langlands.LGroup.congr_left ..).trans (D.mapDomain_dualGroupIsoOfIsEmpty_inv N x.left)

@[simp]
theorem lGroupMulEquivOfIsEmpty_right (x : Langlands.LGroup L.coordinate A) :
    (D.lGroupMulEquivOfIsEmpty L A x).right = x.right :=
  Langlands.LGroup.congr_right ..

/-- On the dual group the inverse isomorphism is the inclusion of the maximal torus, after the
identification of `Y` with the cocharacters. -/
@[simp]
theorem lGroupMulEquivOfIsEmpty_symm_left
    (x : Langlands.LGroup ((D.torusObj.dualAction R).comp f) A) :
    ((D.lGroupMulEquivOfIsEmpty L A).symm x).left =
      N.torusPoints ((DiagonalizableGroup.pointsMulEquiv x.left).comp
        D.cocharacterEquiv.toAddMonoidHom.toMultiplicative) := by
  rw [lGroupMulEquivOfIsEmpty, Langlands.LGroup.congr_symm, Langlands.LGroup.congr_left,
    Iso.symm_inv, ← mapDomain_dualGroupIsoOfIsEmpty_hom, MulEquiv.symm_apply_apply]

@[simp]
theorem lGroupMulEquivOfIsEmpty_symm_right
    (x : Langlands.LGroup ((D.torusObj.dualAction R).comp f) A) :
    ((D.lGroupMulEquivOfIsEmpty L A).symm x).right = x.right := by
  rw [lGroupMulEquivOfIsEmpty, Langlands.LGroup.congr_symm, Langlands.LGroup.congr_right,
    MulEquiv.refl_symm, MulEquiv.refl_apply]

variable [TopologicalSpace W] [TopologicalSpace A]

/-- The isomorphism `lGroupMulEquivOfIsEmpty` is continuous. -/
@[fun_prop]
theorem continuous_lGroupMulEquivOfIsEmpty : Continuous (D.lGroupMulEquivOfIsEmpty L A) :=
  Langlands.LGroup.continuous_congr _ _ _ A continuous_id

/-- The inverse of the isomorphism `lGroupMulEquivOfIsEmpty` is continuous. -/
@[fun_prop]
theorem continuous_lGroupMulEquivOfIsEmpty_symm :
    Continuous (D.lGroupMulEquivOfIsEmpty L A).symm := by
  rw [lGroupMulEquivOfIsEmpty, Langlands.LGroup.congr_symm]
  exact Langlands.LGroup.continuous_congr _ _ _ A continuous_id

end IsEmpty

section Torus

variable {T : TorusCommHopfAlgCat k} (D : AbsoluteRootData T.obj ι X Y)
  {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp f))
  (A : Type*) [CommRing A] [Algebra R A]

/-- **The L-group of a torus, as a reductive group, is its L-group as a torus**, for every choice of
the root datum `D`, of the pinned dual group with its root model `N`, and of the lift `L`. -/
def lGroupMulEquivOfTorus : Langlands.LGroup L.coordinate A ≃*
    Langlands.LGroup ((T.dualAction R).comp f) A :=
  have := D.isEmpty_iff_torus.mpr T.property
  (D.lGroupMulEquivOfIsEmpty L A).trans <| Langlands.LGroup.congr
    (TorusCommHopfAlgCat.dualGroupIso R D.torusObjIso) (.refl W)
    (fun w ↦ by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.refl_apply]
      exact dualAction_hom_comp_dualGroupIso_hom R D.torusObjIso (f w)) A

/-- On the dual group the isomorphism reads a point as a homomorphism on `Y`, and identifies `Y`
with the cocharacters of `T`. -/
@[simp]
theorem lGroupMulEquivOfTorus_left (x : Langlands.LGroup L.coordinate A) :
    haveI := D.isEmpty_iff_torus.mpr T.property
    (D.lGroupMulEquivOfTorus L A x).left = (DiagonalizableGroup.pointsMulEquiv (R := R)).symm
      ((((N.pointsMulEquivOfIsEmpty A).symm x.left).comp
        D.cocharacterEquiv.symm.toAddMonoidHom.toMultiplicative).comp
          (MultiplicativeTypeCommHopfAlgCat.cocharacterMap
            (toMultiplicativeTypeMap D.torusObjIso.inv)).toAddMonoidHom.toMultiplicative) := by
  have := D.isEmpty_iff_torus.mpr T.property
  rw [lGroupMulEquivOfTorus, MulEquiv.trans_apply, Langlands.LGroup.congr_left,
    lGroupMulEquivOfIsEmpty_left, dualGroupIso_inv, _root_.CommHopfAlgCat.hom_ofHom,
    ← DiagonalizableGroup.pointsMap, DiagonalizableGroup.pointsMap_pointsMulEquiv_symm_apply]

@[simp]
theorem lGroupMulEquivOfTorus_right (x : Langlands.LGroup L.coordinate A) :
    (D.lGroupMulEquivOfTorus L A x).right = x.right := by
  have := D.isEmpty_iff_torus.mpr T.property
  rw [lGroupMulEquivOfTorus, MulEquiv.trans_apply, Langlands.LGroup.congr_right,
    MulEquiv.refl_apply, lGroupMulEquivOfIsEmpty_right]

/-- On the dual group the inverse isomorphism is the inclusion of the maximal torus, after the
identification of `Y` with the cocharacters of `T`. -/
@[simp]
theorem lGroupMulEquivOfTorus_symm_left (x : Langlands.LGroup ((T.dualAction R).comp f) A) :
    ((D.lGroupMulEquivOfTorus L A).symm x).left =
      N.torusPoints (((DiagonalizableGroup.pointsMulEquiv x.left).comp
        (MultiplicativeTypeCommHopfAlgCat.cocharacterMap
          (toMultiplicativeTypeMap D.torusObjIso.hom)).toAddMonoidHom.toMultiplicative).comp
            D.cocharacterEquiv.toAddMonoidHom.toMultiplicative) := by
  have := D.isEmpty_iff_torus.mpr T.property
  rw [lGroupMulEquivOfTorus, MulEquiv.symm_trans_apply, lGroupMulEquivOfIsEmpty_symm_left,
    Langlands.LGroup.congr_symm, Langlands.LGroup.congr_left, Iso.symm_inv, dualGroupIso_hom,
    _root_.CommHopfAlgCat.hom_ofHom, ← DiagonalizableGroup.pointsMap,
    DiagonalizableGroup.pointsMulEquiv_pointsMap]

@[simp]
theorem lGroupMulEquivOfTorus_symm_right (x : Langlands.LGroup ((T.dualAction R).comp f) A) :
    ((D.lGroupMulEquivOfTorus L A).symm x).right = x.right := by
  have := D.isEmpty_iff_torus.mpr T.property
  rw [lGroupMulEquivOfTorus, MulEquiv.symm_trans_apply, lGroupMulEquivOfIsEmpty_symm_right,
    Langlands.LGroup.congr_symm, Langlands.LGroup.congr_right, MulEquiv.refl_symm,
    MulEquiv.refl_apply]

variable [TopologicalSpace W] [TopologicalSpace A]

/-- The isomorphism `lGroupMulEquivOfTorus` is continuous. -/
@[fun_prop]
theorem continuous_lGroupMulEquivOfTorus : Continuous (D.lGroupMulEquivOfTorus L A) := by
  have := D.isEmpty_iff_torus.mpr T.property
  rw [lGroupMulEquivOfTorus, MulEquiv.coe_trans]
  exact (Langlands.LGroup.continuous_congr _ _ _ A continuous_id).comp (by fun_prop)

/-- The inverse of the isomorphism `lGroupMulEquivOfTorus` is continuous. -/
@[fun_prop]
theorem continuous_lGroupMulEquivOfTorus_symm :
    Continuous (D.lGroupMulEquivOfTorus L A).symm := by
  have := D.isEmpty_iff_torus.mpr T.property
  rw [lGroupMulEquivOfTorus, MulEquiv.symm_trans, MulEquiv.coe_trans, Langlands.LGroup.congr_symm]
  exact (D.continuous_lGroupMulEquivOfIsEmpty_symm L A).comp
    (Langlands.LGroup.continuous_congr _ _ _ A continuous_id)

end Torus

end AbsoluteRootData

end TauCeti
