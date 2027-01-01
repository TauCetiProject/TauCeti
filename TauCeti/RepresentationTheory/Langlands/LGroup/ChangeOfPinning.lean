/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Equivariance
public import TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients.Basic

/-!
# The L-group does not depend on the pinning

The L-group of a reductive group is the semidirect product of the `K`-points of a pinned dual group
with `Γ`, for the action of `Γ` that lifts the action on the dual based root datum. This file
compares the L-groups for two pinned groups over a domain of characteristic zero, for example over
`ℤ`.

Let `G` and `G'` be pinned groups with root models for based root data on which `Γ` acts, let `g` be
an equivalence of the root data that intertwines these actions, and let `L` and `L'` be lifts of the
actions to `G` and `G'`. An isomorphism `G' ≅ G` that is pinned over `g` is unique and
equivariant, so its inverse induces an isomorphism `G(K) ⋊ Γ ≅ G'(K) ⋊ Γ` over `Γ`. It is natural in
`K`, and it is compatible with composition of equivalences. The existence of a pinned isomorphism
over `g` is the isomorphism theorem for pinned groups. It is a hypothesis here.

If both pinnings belong to the same group and a rational point `x` conjugates one to the other, the
isomorphism is `(y, γ) ↦ (x y x⁻¹, γ)`. By `changeOfPinning_eq` it is the same for all such `x`.

An absolute root datum of a reductive group `G` over a field gives a based root datum with a Galois
action. Another choice of the maximal torus and of the base gives a canonically equivalent one, and
the equivalence of the dual root data intertwines the dual Galois actions
(`TauCeti.AbsoluteRootData.autCongr_comparison_dualGaloisAction`). So `changeOfPinning` compares
the L-groups for the two choices.

The acting group is arbitrary. For the Weil form of the L-group, restrict the lifts to the Weil
group with `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.comp`.

## Main definitions

* `TauCeti.Langlands.LGroup.changeOfPinning`: the isomorphism of L-groups given by a pinned
  isomorphism.
* `TauCeti.Langlands.LGroup.changeOfPinningContinuousMulEquiv`: the same isomorphism for topological
  groups.

## Main results

* `TauCeti.Langlands.LGroup.changeOfPinning_inl_torusPoints`: the isomorphism on the dual tori.
* `TauCeti.Langlands.LGroup.changeOfPinning_trans` and
  `TauCeti.Langlands.LGroup.mapValue_changeOfPinning`: compatibility with composition and with
  change of coefficients.
* `TauCeti.Langlands.LGroup.changeOfPinning_eq`: the isomorphism depends only on the equivalence of
  root data.
* `TauCeti.Langlands.LGroup.changeOfPinning_innerAut_left`: the case of conjugate pinnings.

## References

* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.SplitMaximalTorus TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.Langlands.LGroup

universe u

variable {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y''] {R : Type u} [CommRing R] [IsDomain R]
  [CharZero R] {H H' H'' : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.FiniteType R H'] [Algebra.FiniteType R H''] [Algebra.Smooth R H] [Algebra.Smooth R H']
  [Algebra.Smooth R H''] {r : ℕ} {p : Pinning R H r} {p' : Pinning R H' r} {p'' : Pinning R H'' r}
  {Γ : Type*} [Group Γ] (K : Type*) [CommRing K] [Algebra R K]
  {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} {P'' : RootDatum ι'' X'' Y''} {b : P.Base}
  {b' : P'.Base} {b'' : P''.Base} {M : p.torus.RootModel p.borel b}
  {M' : p'.torus.RootModel p'.borel b'} {M'' : p''.torus.RootModel p''.borel b''}
  {g : P.Equiv P'} {g' : P'.Equiv P''} {e : H ≅ H'} {e' : H' ≅ H''} {a : Γ →* b.basedAut}
  {a' : Γ →* b'.basedAut} {a'' : Γ →* b''.basedAut} (he : M.IsPinnedIso M' g e)
  (he' : M'.IsPinnedIso M'' g' e') (L : M.PinnedAction a) (L' : M'.PinnedAction a')
  (L'' : M''.PinnedAction a'') (ha : ∀ γ, (a' γ : P'.Aut) = g.autCongr (a γ : P.Aut))
  (ha' : ∀ γ, (a'' γ : P''.Aut) = g'.autCongr (a' γ : P'.Aut))

/-- **Change of pinning.** A pinned isomorphism over an equivalence of root data that intertwines
two based actions of `Γ` gives, through its inverse, an isomorphism of the L-groups for the lifts of
these actions. It is the identity on `Γ`. -/
def changeOfPinning : LGroup L.coordinate K ≃* LGroup L'.coordinate K :=
  congr e (.refl Γ) (fun γ ↦ he.coordinate_hom_comp L L' (ha γ)) K

@[simp]
theorem changeOfPinning_left (x : LGroup L.coordinate K) :
    (changeOfPinning K he L L' ha x).left = BialgHom.mapDomain e.inv.hom x.left :=
  congr_left ..

/-- **The change of pinning lies over `Γ`.** -/
@[simp]
theorem changeOfPinning_right (x : LGroup L.coordinate K) :
    (changeOfPinning K he L L' ha x).right = x.right :=
  congr_right ..

@[simp]
theorem changeOfPinning_inl (x : WithConv (H →ₐ[R] K)) :
    changeOfPinning K he L L' ha (inl x) = inl (BialgHom.mapDomain e.inv.hom x) :=
  congr_inl ..

/-- The change of pinning preserves the section `Γ → G(K) ⋊ Γ`. -/
@[simp]
theorem changeOfPinning_inr (γ : Γ) : changeOfPinning K he L L' ha (inr γ) = inr γ :=
  congr_inr ..

/-- **The change of pinning on the tori.** The point of a homomorphism `t : X → Kˣ` goes to the
point of `t ∘ g⁻¹ : X' → Kˣ`. -/
@[simp↓]
theorem changeOfPinning_inl_torusPoints (t : Multiplicative X →* Kˣ) :
    changeOfPinning K he L L' ha (inl (M.torusPoints t)) =
      inl (M'.torusPoints (t.comp g.weightEquiv.symm.toAddMonoidHom.toMultiplicative)) := by
  rw [changeOfPinning_inl, ← Iso.symm_hom, he.symm.mapDomain_torusPoints,
    RootPairing.Equiv.weightEquiv_symm]

/-- **The change of pinning depends only on the equivalence of root data.** -/
theorem changeOfPinning_eq {f : H ≅ H'} (hf : M.IsPinnedIso M' g f) :
    changeOfPinning K he L L' ha = changeOfPinning K hf L L' ha := by
  obtain rfl := he.eq hf
  rfl

/-- The identity gives the identity of the L-group. -/
@[simp]
theorem changeOfPinning_refl :
    changeOfPinning K (.refl M) L L (fun γ ↦ by simp) = .refl _ :=
  congr_refl K

/-- **Changes of pinning compose.** -/
@[simp]
theorem changeOfPinning_trans :
    (changeOfPinning K he L L' ha).trans (changeOfPinning K he' L' L'' ha') =
      changeOfPinning K (he.trans he') L L''
        (fun γ ↦ by rw [ha', ha, RootPairing.Equiv.autCongr_comp, MulEquiv.trans_apply]) :=
  congr_trans ..

/-- The inverse of a change of pinning is the change of pinning for the inverse isomorphism. -/
@[simp]
theorem changeOfPinning_symm :
    (changeOfPinning K he L L' ha).symm =
      changeOfPinning K he.symm L' L (fun γ ↦ by
        rw [ha, ← MulEquiv.trans_apply, ← RootPairing.Equiv.autCongr_comp,
          RootPairing.Equiv.symm_comp_self, RootPairing.Equiv.autCongr_id, MulEquiv.refl_apply]) :=
  congr_symm ..

/-- **The change of pinning is natural in the coefficients.** -/
theorem mapValue_changeOfPinning {K' : Type*} [CommRing K'] [Algebra R K'] (f : K →ₐ[R] K')
    (x : LGroup L.coordinate K) :
    mapValue _ f (changeOfPinning K he L L' ha x) =
      changeOfPinning K' he L L' ha (mapValue _ f x) :=
  mapValue_congr ..

/-- The change of pinning is continuous. By `changeOfPinning_symm` this also applies to its
inverse. -/
theorem continuous_changeOfPinning [TopologicalSpace K] [TopologicalSpace Γ] :
    Continuous (changeOfPinning K he L L' ha) :=
  continuous_congr _ _ _ K continuous_id

section Topology

variable [TopologicalSpace K] [TopologicalSpace Γ]

/-- **Change of pinning for topological groups**: the isomorphism
`TauCeti.Langlands.LGroup.changeOfPinning` of the L-groups is a homeomorphism. -/
def changeOfPinningContinuousMulEquiv : LGroup L.coordinate K ≃ₜ* LGroup L'.coordinate K where
  toMulEquiv := changeOfPinning K he L L' ha
  continuous_toFun := continuous_changeOfPinning ..
  continuous_invFun := by
    have h : Continuous (changeOfPinning K he L L' ha).symm := by
      rw [changeOfPinning_symm]
      exact continuous_changeOfPinning ..
    -- The field `invFun` of an equivalence is the function of its inverse by definition.
    exact h

/-- The underlying group isomorphism of `changeOfPinningContinuousMulEquiv` is `changeOfPinning`. -/
@[simp]
theorem coe_changeOfPinningContinuousMulEquiv :
    (changeOfPinningContinuousMulEquiv K he L L' ha : _ ≃* _) = changeOfPinning K he L L' ha :=
  (rfl)

@[simp]
theorem changeOfPinningContinuousMulEquiv_apply (x : LGroup L.coordinate K) :
    changeOfPinningContinuousMulEquiv K he L L' ha x = changeOfPinning K he L L' ha x :=
  (rfl)

@[simp]
theorem changeOfPinningContinuousMulEquiv_symm_apply (x : LGroup L'.coordinate K) :
    (changeOfPinningContinuousMulEquiv K he L L' ha).symm x =
      (changeOfPinning K he L L' ha).symm x :=
  (rfl)

end Topology

section Conjugate

variable {p₂ : Pinning R H r} {M₂ : p₂.torus.RootModel p₂.borel b'} (L₂ : M₂.PinnedAction a')
  {x : WithConv (H →ₐ[R] R)} (hx : M.IsPinnedIso M₂ g (H.innerAut x).asIso)

/-- **Conjugate pinnings.** If conjugation by the point `x` carries one pinning of a group to
another, then the change of pinning is conjugation by `x` on `G(K)`. -/
theorem changeOfPinning_innerAut_left (z : LGroup L.coordinate K) :
    (changeOfPinning K hx L L₂ ha z).left =
      AlgHom.mapValue (Algebra.ofId R K) x * z.left *
        (AlgHom.mapValue (Algebra.ofId R K) x)⁻¹ := by
  rw [← CommHopfAlgCat.pointsAction_innerAut, CommHopfAlgCat.pointsAction_apply,
    changeOfPinning_left, Aut.inv_asIso, Iso.symm_hom]

end Conjugate

end TauCeti.Langlands.LGroup
