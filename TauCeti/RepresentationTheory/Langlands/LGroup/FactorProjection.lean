/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.InducedAction
public import TauCeti.RepresentationTheory.Langlands.LGroup.InducedAction
public import TauCeti.RepresentationTheory.Langlands.LGroup.Induction

/-!
# The projection of the L-group of an induced action to one factor

Let `U` be a subgroup of finite index of a group `Γ`, let `U` act on an affine group `G = Spec H`
over `k` through `ρ : U →* Aut H`, and let `Γ` act on the power `G ^ (Γ ⧸ U)` by the induced action
`CommHopfAlgCat.inducedAction ρ s`. This file defines the homomorphism
`G ^ (Γ ⧸ U) (K) ⋊ U → G(K) ⋊ U` given by the projection to the factor of the coset of `1`. If the
points of `G ^ (Γ ⧸ U)` are viewed as elements of the coinduced group, that is as maps from `Γ` to
`G(K)`, then this projection is the evaluation at `1`. So it does not depend on the choice of
representatives of the cosets.

For the L-group of a Weil restriction `Res_{E/F} G'`, a parameter `φ` of `Res_{E/F} G'` over `F`
gives a parameter of `G'` over `E`: restrict `φ` to the Weil group of `E` and apply this projection.
Let `V` be a finite-dimensional representation of the L-group of `G'`, and let
`TauCeti.ConstantGroup.factorInduced ρ s V` be the representation of the L-group of `Res_{E/F} G'`
that it induces. This file shows that the weights of the second representation on `φ`, relative to
the cardinality `q_F` of the residue field of `F`, are those of `V` on the parameter of `G'`,
relative to `q_E`, with their multiplicities multiplied by `[E : F]`. In particular the first
representation has integer weights exactly when the second one does. So integrality can be tested on
`Res_{E/F} G'` over the smaller field.

## Main definitions

* `TauCeti.Langlands.LGroup.toFactor`: the homomorphism `G ^ (Γ ⧸ U) (K) ⋊ U → G(K) ⋊ U`.

## Main results

* `TauCeti.Langlands.LGroup.toFactor_left_eq_inducedEquivCoind`: the homomorphism is the evaluation
  at `1` on the coinduced group.
* `TauCeti.Langlands.LGroup.continuous_toFactor`: the homomorphism is continuous.
* `TauCeti.Langlands.LGroup.representation_corestrict_factorProjection`: the pullback of an
  algebraic representation of `G ⋊ U` to `G ^ (Γ ⧸ U) ⋊ U`.
* `TauCeti.Langlands.LGroup.isGeometric_representation_factorInduced_comp_iff` and
  `TauCeti.Langlands.LGroup.weightMultiset_representation_factorInduced`: the weights of the
  representation induced from one factor.
* `TauCeti.Langlands.LGroup.isGeometric_representation_factorInduced_weilTransfer_iff` and
  `TauCeti.Langlands.LGroup.weightMultiset_representation_factorInduced_weilTransfer`: the case of a
  finite extension of nonarchimedean local fields.

## References

* A. Borel, *Automorphic L-functions*, §§4–5, for the L-group of a Weil restriction.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, for parameters with integer weights on test representations.
-/

public section

noncomputable section

open CategoryTheory CommHopfAlgCat SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.Comodule
  TauCeti.ConstantGroup

namespace TauCeti.Langlands.LGroup

universe u v w

section Projection

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type v} [Group Γ]
  {U : Subgroup Γ} [Finite (Γ ⧸ U)] (ρ : U →* Aut H) (s : U.LeftTransversal) (K : Type w)
  [CommRing K] [Algebra k K]

/-- **The projection of the L-group of an induced action to one factor.** It is the homomorphism
`G ^ (Γ ⧸ U) (K) ⋊ U → G(K) ⋊ U` that is the identity on `U` and is given on `G ^ (Γ ⧸ U)` by the
equivariant projection `CommHopfAlgCat.includeBaseFactor` to the factor of the coset of `1`. -/
def toFactor : LGroup ((inducedAction.{u, u} ρ s).comp U.subtype) K →* LGroup ρ K :=
  map (includeBaseFactor.{u, u} ρ s) (.id U) (fun x ↦ by
    rw [MonoidHom.id_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
      includeBaseFactor_inducedAction_coe.{u, u}]) K

/-- The projection to one factor is a case of `TauCeti.Langlands.LGroup.map`. -/
theorem toFactor_def : toFactor ρ s K =
    map (includeBaseFactor.{u, u} ρ s) (.id U) (fun x ↦ by
      rw [MonoidHom.id_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
        includeBaseFactor_inducedAction_coe.{u, u}]) K :=
  (rfl)

/-- The projection to one factor is continuous. -/
@[fun_prop]
theorem continuous_toFactor [TopologicalSpace K] [TopologicalSpace U] :
    Continuous (toFactor ρ s K) :=
  continuous_map _ _ _ K continuous_id

variable {K}

@[simp]
theorem toFactor_left (x : LGroup ((inducedAction.{u, u} ρ s).comp U.subtype) K) :
    (toFactor ρ s K x).left = BialgHom.mapDomain (includeBaseFactor.{u, u} ρ s).hom x.left := by
  rw [toFactor, map_left]

@[simp]
theorem toFactor_right (x : LGroup ((inducedAction.{u, u} ρ s).comp U.subtype) K) :
    (toFactor ρ s K x).right = x.right := by
  rw [toFactor, map_right, MonoidHom.id_apply]

@[simp]
theorem toFactor_inl (g : WithConv (tensorPower k H (Γ ⧸ U) →ₐ[k] K)) :
    toFactor ρ s K (inl g) = inl (BialgHom.mapDomain (includeBaseFactor.{u, u} ρ s).hom g) := by
  rw [toFactor, map_inl]

@[simp]
theorem toFactor_inr (x : U) : toFactor ρ s K (inr x) = inr x := by
  rw [toFactor, map_inr, MonoidHom.id_apply]

/-- The projection to one factor commutes with the projections to `U`. -/
@[simp]
theorem rightHom_comp_toFactor : rightHom.comp (toFactor ρ s K) = rightHom := by
  ext1 x
  rw [MonoidHom.comp_apply, rightHom_eq_right, rightHom_eq_right, toFactor_right]

/-- **The projection to one factor is the evaluation at `1`** on the coinduced group. -/
theorem toFactor_left_eq_inducedEquivCoind
    (x : LGroup ((inducedAction.{u, u} ρ s).comp U.subtype) K) :
    (toFactor ρ s K x).left =
      ((inducedEquivCoind ρ s K ⟨x.left, x.right⟩).left : Γ → WithConv (H →ₐ[k] K)) 1 := by
  rw [toFactor_left, mapDomain_includeBaseFactor.{u, w, u}, inducedEquivCoind_left_coe]
  -- Both sides are the coordinate at the coset of `1`, moved by the representative `r` of this
  -- coset. The right side has the coset of `1⁻¹` and the element `1 * r`.
  refine congrArg₂ (fun (u : U) p ↦ pointsAction ρ K u p) (Subtype.ext ?_)
    (congrArg (iteratedTensorProductPointsMulEquiv k (CommAlgCat.of k K)
      (fun _ : Γ ⧸ U ↦ H) x.left) ?_) <;> simp

end Projection

section Representation

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type u} [Group Γ]
  [Finite Γ] {U : Subgroup Γ} (ρ : U →* Aut H) (s : U.LeftTransversal) (V : Type*)

/-- **Pullback of representations along the projection to one factor.** The representation of
`G ^ (Γ ⧸ U) (K) ⋊ U` given by the pullback of an algebraic representation `V` of `G ⋊ U` is the
composite of that of `G(K) ⋊ U` with the projection. -/
theorem representation_corestrict_factorProjection [AddCommMonoid V] [Module k V]
    [Comodule k (action ρ).coordinateHopfAlgebra V] (K : Type u) [CommRing K] [Algebra k K] :
    letI := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
    representation ((inducedAction.{u, u} ρ s).comp U.subtype) K V =
      (representation ρ K V).comp (toFactor ρ s K) := by
  rw [factorProjection_def, toFactor]
  exact representation_corestrict_mapNormal _ V

variable [AddCommGroup V] [Module k V] [Comodule k (action ρ).coordinateHopfAlgebra V]
  [Module.Flat k H] [Module.Finite k V] {K : Type u} [Field K] [Algebra k K] [Algebra ℚ K]

section Weights

variable {W W' N : Type*} [Group W] [Group W'] [CommGroup N]
  {φ : W →* LGroup (inducedAction.{u, u} ρ s) K}
  {φ' : W' →* LGroup ((inducedAction.{u, u} ρ s).comp U.subtype) K} {ψ : W' →* W} {d : W →* N}
  {q : ℝ} {f : ℕ}

/-- **Integer weights and induction from one factor.** Let `φ' : W' → G ^ (Γ ⧸ U) (K) ⋊ U` be the
restriction of `φ : W → G ^ (Γ ⧸ U) (K) ⋊ Γ`, with finite image on the kernel of `d ∘ ψ`, for a
homomorphism `d` from `W` to a commutative group whose values on `W'` are the `f`-th powers of its
values on `W`. Let `f ≠ 0` and `q ≥ 0`. Then the representation induced from one factor has integer
weights relative to `q` on `φ` exactly when `V` has integer weights relative to `q ^ f` on the
projection of `φ'` to `G(K) ⋊ U`. -/
theorem isGeometric_representation_factorInduced_comp_iff (h : IsRestriction φ φ' ψ)
    (hd : (φ' '' ((d.comp ψ).ker : Set W')).Finite) (hf : f ≠ 0) (hq : 0 ≤ q)
    (hdψ : (d.comp ψ).range = (d ^ f).range) :
    Representation.IsGeometric
        ((representation (inducedAction.{u, u} ρ s) K (factorInduced ρ s V)).comp φ) q ↔
      Representation.IsGeometric
        ((representation ρ K V).comp ((toFactor ρ s K).comp φ')) (q ^ f) := by
  let := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
  rw [← MonoidHom.comp_assoc, ← representation_corestrict_factorProjection]
  exact isGeometric_representation_induced_comp_iff _ V U.subtype_injective h hd hf hq hdψ

/-- **The weights of the representation induced from one factor.** In the situation of
`TauCeti.Langlands.LGroup.isGeometric_representation_factorInduced_comp_iff`, let
`d w ^ f = d (ψ w')` for `w` in `W` and `w'` in `W'`. The weights of the representation induced from
one factor at `φ w` relative to `q` are those of `V` at the projection of `φ' w'` relative to
`q ^ f`, each with its multiplicity multiplied by the index of `U` in `Γ`. -/
theorem weightMultiset_representation_factorInduced (h : IsRestriction φ φ' ψ)
    (hd : (φ' '' ((d.comp ψ).ker : Set W')).Finite) (hf : f ≠ 0) (hq : 0 ≤ q) {w : W} {w' : W'}
    (hw : d w ^ f = d (ψ w')) :
    weightMultiset q (representation (inducedAction.{u, u} ρ s) K (factorInduced ρ s V) (φ w)) =
      U.index • weightMultiset (q ^ f) (representation ρ K V (toFactor ρ s K (φ' w'))) := by
  let := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
  rw [← MonoidHom.comp_apply (representation ρ K V), ← representation_corestrict_factorProjection]
  exact (weightMultiset_representation_induced _ V U.subtype_injective h hd hf hq hw).trans
    (by rw [U.range_subtype])

end Weights

section Local

open _root_.ValuativeRel ClassFieldTheory

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  {ι : E →ₐ[F] SeparableClosure F} {φ : WeilGroup F →* LGroup (inducedAction.{u, u} ρ s) K}
  {φ' : WeilGroup E →* LGroup ((inducedAction.{u, u} ρ s).comp U.subtype) K}

/-- **Integer weights for a Weil restriction.** Let `φ'` be the restriction to `W_E` of a
homomorphism `φ` from `W_F` to the L-group of the induced action, and let the kernel of `φ'` be
open. The representation induced from one factor has integer weights on `φ` relative to the
cardinality `q_F` of the residue field of `F` exactly when `V` has integer weights on the projection
of `φ'` to `G(K) ⋊ U` relative to the cardinality `q_E` of that of `E`. -/
theorem isGeometric_representation_factorInduced_weilTransfer_iff
    (h : IsRestriction φ φ' (weilTransfer F E ι)) (hφ' : IsOpen (φ'.ker : Set (WeilGroup E))) :
    Representation.IsGeometric
        ((representation (inducedAction.{u, u} ρ s) K (factorInduced ρ s V)).comp φ)
          (Nat.card 𝓀[F]) ↔
      Representation.IsGeometric
        ((representation ρ K V).comp ((toFactor ρ s K).comp φ')) (Nat.card 𝓀[E]) := by
  let := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
  rw [← MonoidHom.comp_assoc, ← representation_corestrict_factorProjection]
  exact isGeometric_representation_induced_weilTransfer_iff _ V U.subtype_injective h hφ'

/-- **The weights for a Weil restriction.** In the situation of
`TauCeti.Langlands.LGroup.isGeometric_representation_factorInduced_weilTransfer_iff`, let `w ∈ W_F`
and `w' ∈ W_E` have the same degree. The weights of the representation induced from one factor at
`φ w` relative to `q_F` are those of `V` at the projection of `φ' w'` relative to `q_E`, each with
its multiplicity multiplied by `[E : F]`. -/
theorem weightMultiset_representation_factorInduced_weilTransfer
    (h : IsRestriction φ φ' (weilTransfer F E ι)) (hφ' : IsOpen (φ'.ker : Set (WeilGroup E)))
    {w : WeilGroup F} {w' : WeilGroup E} (hw : weilDegree F w = weilDegree E w') :
    weightMultiset (Nat.card 𝓀[F])
        (representation (inducedAction.{u, u} ρ s) K (factorInduced ρ s V) (φ w)) =
      Module.finrank F E •
        weightMultiset (Nat.card 𝓀[E]) (representation ρ K V (toFactor ρ s K (φ' w'))) := by
  let := Corestrict (M := V) (factorProjection ρ s).hom.toCoalgHom
  rw [← MonoidHom.comp_apply (representation ρ K V), ← representation_corestrict_factorProjection]
  exact weightMultiset_representation_induced_weilTransfer _ V U.subtype_injective h hφ' hw

end Local

end Representation

end TauCeti.Langlands.LGroup
