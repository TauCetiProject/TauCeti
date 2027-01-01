/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Empty
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.DualTorus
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
* `TauCeti.AbsoluteRootData.dualGroupIso`: the dual group of a group without roots is the
  diagonalizable group of the cocharacters of the torus.
* `TauCeti.AbsoluteRootData.lGroupMulEquiv`: the L-group of a group without roots is the L-group of
  its torus.
* `TauCeti.AbsoluteRootData.lGroupMulEquivOfTorus`: the L-group of a torus, as a reductive group, is
  its L-group as a torus.

## Main results

* `TauCeti.AbsoluteRootData.coordinate_hom_comp_dualGroupIso_hom`: the action on the dual group is
  the action on the cocharacters.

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
  (N : p.torus.RootModel p.borel D.base.flip)

/-- The characters of the maximal torus of the dual group of `G` are the cocharacters of the maximal
torus of `G`. -/
def dualCharacterMulEquiv : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ≃*
    Multiplicative (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat D.torusObj)) :=
  AddEquiv.toMultiplicative (N.characterEquiv.symm.trans D.cocharacterEquiv).toAddEquiv

@[simp]
theorem dualCharacterMulEquiv_ofAdd_characterEquiv (y : Y) :
    D.dualCharacterMulEquiv N (.ofAdd (N.characterEquiv y)) = .ofAdd (D.cocharacterEquiv y) := by
  simp [dualCharacterMulEquiv]

section IsEmpty

variable [IsEmpty ι]

/-- **The dual group of a reductive group without roots** is the diagonalizable group whose
characters are the cocharacters of the maximal torus. -/
def dualGroupIso : H ≅ _root_.CommHopfAlgCat.of R (MonoidAlgebra R
    (Multiplicative (MultiplicativeTypeCommHopfAlgCat.cocharacterLattice
      (toMultiplicativeTypeCommHopfAlgCat D.torusObj)))) :=
  p.torus.isoOfDefiningIdealEqBot (N.definingIdeal_eq_bot p.reductive) ≪≫
    _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.domCongrBialgEquiv R R (D.dualCharacterMulEquiv N))

/-- The isomorphism of the dual group with a diagonalizable group restricts functions to the maximal
torus and then identifies the characters with cocharacters. -/
theorem dualGroupIso_hom_hom_apply (h : H) :
    (D.dualGroupIso N).hom.hom h =
      MonoidAlgebra.domCongrBialgEquiv R R (D.dualCharacterMulEquiv N)
        (p.torus.coordinateMap.hom h) := by
  simp only [dualGroupIso, Iso.trans_hom, SplitMaximalTorus.isoOfDefiningIdealEqBot_hom,
    CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  -- The morphism underlying `CommHopfAlgCat.isoMk` is the given equivalence, by definition.
  rfl

variable {N} (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp f))

/-- The identification of characters with cocharacters is equivariant: a Galois element acts on the
characters of the dual group as on the cocharacters of the torus. -/
theorem dualCharacterMulEquiv_characterAut (σ : Field.absoluteGaloisGroup k)
    (x : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
    D.dualCharacterMulEquiv N (N.characterAut
        (D.base.dualGaloisAction D.basedGaloisAction σ : D.rootDatum.flip.Aut) x) =
      (MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation
        (toMultiplicativeTypeCommHopfAlgCat D.torusObj)).toMulAut σ
          (D.dualCharacterMulEquiv N x) := by
  -- Without roots every automorphism preserves the base.
  have h τ : D.torusGaloisAction τ ∈ D.base.basedAut :=
    RootPairing.Base.mem_basedAut_iff_forall_mem_support.mpr isEmptyElim
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  have hy := D.cocharacterEquiv_dualGaloisAction_torusGaloisAction_smul σ
    (N.characterEquiv.symm x)
  rw [← D.galoisAction_eq_torusGaloisAction h] at hy
  simpa [dualCharacterMulEquiv] using congrArg Multiplicative.ofAdd hy

/-- **The action on the dual group of a reductive group without roots is the Galois action on the
cocharacters of its torus.** -/
theorem coordinate_hom_comp_dualGroupIso_hom (w : W) :
    (L.coordinate w).asIso.hom ≫ (D.dualGroupIso N).hom =
      (D.dualGroupIso N).hom ≫ (D.torusObj.dualAction R (f w)).asIso.hom := by
  refine CommHopfAlgCat.hom_ext (BialgHom.ext fun h ↦ ?_)
  have hL := DFunLike.congr_fun (L.coordinateMap_comp_coordinate w) h
  rw [BialgHom.comp_apply, BialgHom.comp_apply] at hL
  rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, BialgHom.comp_apply,
    dualGroupIso_hom_hom_apply, dualGroupIso_hom_hom_apply, hL]
  generalize p.torus.coordinateMap.hom h = x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x c =>
    refine (congrArg _ (MonoidAlgebra.mapDomain_single ..)).trans ?_
    refine (MonoidAlgebra.domCongrBialgEquiv_single ..).trans ?_
    refine .trans ?_ (congrArg _ (MonoidAlgebra.domCongrBialgEquiv_single ..)).symm
    refine .trans ?_ (MonoidHom.diagonalizableAction_single ..).symm
    exact congrArg (MonoidAlgebra.single · c) (D.dualCharacterMulEquiv_characterAut (f w) x)

/-- **The L-group of a reductive group without roots is the L-group of its torus.** -/
abbrev lGroupMulEquiv (A : Type*) [CommRing A] [Algebra R A] :
    Langlands.LGroup L.coordinate A ≃* Langlands.LGroup ((D.torusObj.dualAction R).comp f) A :=
  Langlands.LGroup.congr (D.dualGroupIso N) (.refl W)
    (D.coordinate_hom_comp_dualGroupIso_hom L) A

end IsEmpty

variable {N} (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp f))

/-- **The L-group of a torus, as a reductive group, is its L-group as a torus**, for every choice of
the root datum `D`, of the pinned dual group with its root model `N`, and of the lift `L`. -/
abbrev lGroupMulEquivOfTorus (hG : torusCommHopfAlgProperty k G) (A : Type*) [CommRing A]
    [Algebra R A] : Langlands.LGroup L.coordinate A ≃*
      Langlands.LGroup ((dualAction (⟨G, hG⟩ : TorusCommHopfAlgCat k) R).comp f) A :=
  have := D.isEmpty_iff_torus.mpr hG
  (D.lGroupMulEquiv L A).trans <| Langlands.LGroup.congr
    (TorusCommHopfAlgCat.dualGroupIso R (D.torusObjIso hG)) (.refl W)
    (fun w ↦ dualAction_hom_comp_dualGroupIso_hom R (D.torusObjIso hG) (f w)) A

end AbsoluteRootData

end TauCeti
