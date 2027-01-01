/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isogeny
public import TauCeti.RepresentationTheory.Langlands.LGroup.ChangeOfPinning
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.GroupTheory.CrossedCocycle.SemidirectLift

/-!
# The homomorphism of L-groups given by an isogeny

Let `G₁ → G₂` be a central isogeny of reductive groups, with maximal tori `T₁ → T₂` and dual groups
`G₁^∨` and `G₂^∨`. The inclusion `X_*(T₁) → X_*(T₂)` of the cocharacter lattices is a morphism from
the dual root datum of `G₁` to that of `G₂`. A homomorphism `G₂^∨ → G₁^∨` of pinned dual groups over
this morphism is unique and equivariant for the actions of the Galois group `Γ`, so it induces a
homomorphism of L-groups `G₂^∨(K) ⋊ Γ → G₁^∨(K) ⋊ Γ` over `Γ`. Over a field of characteristic zero
it is a central isogeny on dual groups, and the kernel on L-groups is the group of homomorphisms
`X_*(T₂) ⧸ X_*(T₁) → Kˣ`. Over other base rings this formula for the kernel is proved if the torus
contains the kernel of the homomorphism of dual groups.

This file treats pinned homomorphisms over an arbitrary morphism `f : P → P'` of root data that
intertwines two based actions of a group `Γ`. The base ring is a domain of characteristic zero, for
example `ℤ`. The pinned homomorphism over `f` is a hypothesis here. Over a field of characteristic
zero it exists if `f` maps simple roots to simple roots, by
`TauCeti.SplitMaximalTorus.RootModel.existsUnique_hom_of_rootPairingHom`. For the dual
groups, `f` is the flip of the morphism of root data given by `X^*(T₂) → X^*(T₁)`. It intertwines
the dual actions by `RootPairing.Base.dualGaloisAction_toHom_comp_flip`.

## Main definitions

* `TauCeti.Langlands.LGroup.pinnedHom`: the homomorphism of L-groups given by a pinned
  homomorphism.
* `TauCeti.Langlands.LGroup.pinnedHomKerEquiv`: its kernel, if the torus contains the kernel of the
  homomorphism of affine groups.

## Main results

* `TauCeti.Langlands.LGroup.pinnedHom_inl_torusPoints`: the homomorphism on the dual tori.
* `TauCeti.Langlands.LGroup.pinnedHom_eq`: it depends only on the morphism of root data.
* `TauCeti.Langlands.LGroup.pinnedHom_comp_pinnedHom` and
  `TauCeti.Langlands.LGroup.mapValue_pinnedHom`: compatibility with composition and with change of
  coefficients.
* `TauCeti.Langlands.LGroup.pinnedHom_surjective`: over a base field of characteristic zero, a
  pinned homomorphism is surjective on L-groups with coefficients in an algebraically closed field
  if the morphism of root data is injective on weights.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §§4.1 and 5.3.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.16.
* A. Borel, *Automorphic L-functions*, §2.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.SplitMaximalTorus TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.Langlands.LGroup

universe u

variable {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y''] {P : RootDatum ι X Y}
  {P' : RootDatum ι' X' Y'} {P'' : RootDatum ι'' X'' Y''} {b : P.Base} {b' : P'.Base}
  {b'' : P''.Base} {Γ : Type*} [Group Γ] {a : Γ →* b.basedAut} {a' : Γ →* b'.basedAut}
  {a'' : Γ →* b''.basedAut} {r r' r'' : ℕ} {f : P.Hom P'} {f' : P'.Hom P''}
  (K : Type*)

section Domain

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
  {H H' H'' : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.FiniteType R H'] [Algebra.FiniteType R H''] [Algebra.Smooth R H] [Algebra.Smooth R H']
  [Algebra.Smooth R H''] {p : Pinning R H r} {p' : Pinning R H' r'} {p'' : Pinning R H'' r''}
  [CommRing K] [Algebra R K] {M : p.torus.RootModel p.borel b}
  {M' : p'.torus.RootModel p'.borel b'} {M'' : p''.torus.RootModel p''.borel b''}
  {φ : H ⟶ H'} {φ' : H' ⟶ H''} (h : M.IsPinnedHom M' f φ) (h' : M'.IsPinnedHom M'' f' φ')
  (L : M.PinnedAction a) (L' : M'.PinnedAction a') (L'' : M''.PinnedAction a'')
  (ha : ∀ γ, (a' γ : P'.Aut).toHom.comp f = f.comp (a γ : P.Aut).toHom)
  (ha' : ∀ γ, (a'' γ : P''.Aut).toHom.comp f' = f'.comp (a' γ : P'.Aut).toHom)

/-- **The homomorphism of L-groups given by a pinned homomorphism.** Over a domain of characteristic
zero, a pinned homomorphism `Spec H' → Spec H` over a morphism of root data that intertwines two
based actions of `Γ` gives a homomorphism of the L-groups for the lifts of these actions. It is the
identity on `Γ`. -/
def pinnedHom : LGroup L'.coordinate K →* LGroup L.coordinate K :=
  map φ (.id Γ) (fun γ ↦ h.coordinate_hom_comp L L' (ha γ)) K

/-- The definition of `pinnedHom`: it is the homomorphism of L-groups given by `φ` and the identity
of `Γ`. -/
theorem pinnedHom_def : pinnedHom K h L L' ha =
    map φ (.id Γ) (fun γ ↦ h.coordinate_hom_comp L L' (ha γ)) K :=
  (rfl)

@[simp]
theorem pinnedHom_left (x : LGroup L'.coordinate K) :
    (pinnedHom K h L L' ha x).left = BialgHom.mapDomain φ.hom x.left :=
  map_left ..

/-- **The homomorphism of L-groups lies over `Γ`.** -/
@[simp]
theorem pinnedHom_right (x : LGroup L'.coordinate K) :
    (pinnedHom K h L L' ha x).right = x.right :=
  map_right ..

@[simp]
theorem pinnedHom_inl (x : WithConv (H' →ₐ[R] K)) :
    pinnedHom K h L L' ha (inl x) = inl (BialgHom.mapDomain φ.hom x) :=
  map_inl ..

/-- The homomorphism of L-groups preserves the section `Γ → G(K) ⋊ Γ`. -/
@[simp]
theorem pinnedHom_inr (γ : Γ) : pinnedHom K h L L' ha (inr γ) = inr γ :=
  map_inr ..

/-- **The homomorphism of L-groups on the tori.** The point of a homomorphism `t : X' → Kˣ` goes to
the point of `t ∘ f : X → Kˣ`. -/
@[simp↓]
theorem pinnedHom_inl_torusPoints (t : Multiplicative X' →* Kˣ) :
    pinnedHom K h L L' ha (inl (M'.torusPoints t)) =
      inl (M.torusPoints (t.comp f.weightMap.toAddMonoidHom.toMultiplicative)) := by
  rw [pinnedHom_inl, h.mapDomain_torusPoints]

/-- **The homomorphism of L-groups depends only on the morphism of root data.** -/
theorem pinnedHom_eq {ψ : H ⟶ H'} (hψ : M.IsPinnedHom M' f ψ) :
    pinnedHom K h L L' ha = pinnedHom K hψ L L' ha := by
  obtain rfl := h.eq hψ
  rfl

/-- The identity gives the identity of the L-group. -/
@[simp]
theorem pinnedHom_id :
    pinnedHom K (.id M) L L (fun γ ↦ by simp) = .id _ :=
  map_id K

/-- **The homomorphisms of L-groups compose.** -/
@[simp]
theorem pinnedHom_comp_pinnedHom :
    (pinnedHom K h L L' ha).comp (pinnedHom K h' L' L'' ha') =
      pinnedHom K (h'.comp h) L L'' (fun γ ↦ by
        rw [← RootPairing.Hom.comp_assoc, ha', RootPairing.Hom.comp_assoc, ha,
          RootPairing.Hom.comp_assoc]) :=
  map_comp_map ..

/-- For a pinned isomorphism the homomorphism of L-groups is the inverse of the change of
pinning. -/
theorem pinnedHom_apply_eq_changeOfPinning_symm {p' : Pinning R H' r}
    {M' : p'.torus.RootModel p'.borel b'} {g : P.Equiv P'} {e : H ≅ H'} (he : M.IsPinnedIso M' g e)
    (L' : M'.PinnedAction a') (ha : ∀ γ, (a' γ : P'.Aut) = g.autCongr (a γ : P.Aut))
    (x : LGroup L'.coordinate K) :
    pinnedHom K he.isPinnedHom L L' (fun γ ↦ by
        rw [ha, RootPairing.Equiv.autCongr_toHom_comp]) x =
      (changeOfPinning K he L L' ha).symm x := by
  rw [changeOfPinning_symm]
  exact SemidirectProduct.ext (by rw [pinnedHom_left, changeOfPinning_left, Iso.symm_inv])
    (by rw [pinnedHom_right, changeOfPinning_right])

/-- **The homomorphism of L-groups is natural in the coefficients.** -/
theorem mapValue_pinnedHom {K' : Type*} [CommRing K'] [Algebra R K'] (q : K →ₐ[R] K')
    (x : LGroup L'.coordinate K) :
    mapValue _ q (pinnedHom K h L L' ha x) = pinnedHom K' h L L' ha (mapValue _ q x) :=
  mapValue_map ..

/-- The homomorphism of L-groups is continuous. -/
theorem continuous_pinnedHom [TopologicalSpace K] [TopologicalSpace Γ] :
    Continuous (pinnedHom K h L L' ha) :=
  continuous_map _ _ _ K continuous_id

variable (hker : p'.torus.definingIdeal ≤ CommHopfAlgCat.kernelHopfIdeal φ)

/-- **The kernel of the homomorphism of L-groups.** If the torus contains the kernel of
`Spec H' → Spec H`, then the kernel on L-groups is the group of homomorphisms `X' ⧸ f X → Kˣ`. Over
a field of characteristic zero, if `f` is injective on coweights, the hypothesis holds by
`TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom.definingIdeal_le_kernelHopfIdeal`. -/
def pinnedHomKerEquiv :
    (Multiplicative (X' ⧸ f.weightMap.range) →* Kˣ) ≃* (pinnedHom K h L L' ha).ker :=
  (kernelPointsMulEquiv h.hom_comp_coordinateMap hker K).trans <|
    (kerMapEquiv _ _ Function.injective_id).trans <|
      MulEquiv.subgroupCongr (by rw [pinnedHom_def, map_def])

/-- The element of the kernel attached to `χ : X' ⧸ f X → Kˣ` is the point of the torus given by `χ`
on the classes of weights. -/
@[simp]
theorem coe_pinnedHomKerEquiv_apply (χ : Multiplicative (X' ⧸ f.weightMap.range) →* Kˣ) :
    (pinnedHomKerEquiv K h L L' ha hker χ : LGroup L'.coordinate K) =
      inl (M'.torusPoints (χ.comp f.weightMap.range.mkQ.toAddMonoidHom.toMultiplicative)) := by
  rw [← coe_kernelPointsMulEquiv_apply h.hom_comp_coordinateMap hker, pinnedHomKerEquiv,
    MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    coe_kerMapEquiv_apply]

/-- An element of the kernel is the point of the torus given by the homomorphism `X' ⧸ f X → Kˣ`
attached to it. -/
@[simp]
theorem inl_torusPoints_pinnedHomKerEquiv_symm (x : (pinnedHom K h L L' ha).ker) :
    inl (M'.torusPoints (((pinnedHomKerEquiv K h L L' ha hker).symm x).comp
      f.weightMap.range.mkQ.toAddMonoidHom.toMultiplicative)) = (x : LGroup L'.coordinate K) := by
  rw [← coe_pinnedHomKerEquiv_apply K h L L' ha hker, MulEquiv.apply_symm_apply]

/-- The parametrization of the kernel is natural in the coefficients. -/
theorem mapValue_pinnedHomKerEquiv {K' : Type*} [CommRing K'] [Algebra R K'] (q : K →ₐ[R] K')
    (χ : Multiplicative (X' ⧸ f.weightMap.range) →* Kˣ) :
    mapValue _ q (pinnedHomKerEquiv K h L L' ha hker χ : LGroup L'.coordinate K) =
      pinnedHomKerEquiv K' h L L' ha hker ((Units.map q.toMonoidHom).comp χ) := by
  rw [coe_pinnedHomKerEquiv_apply, coe_pinnedHomKerEquiv_apply, mapValue_inl,
    M'.mapValue_torusPoints, MonoidHom.comp_assoc]

end Domain

/-- **Surjectivity on L-groups.** Over a base field of characteristic zero, a pinned homomorphism
over a morphism of root data that is injective on weights is surjective on L-groups with
coefficients in an algebraically closed field. -/
theorem pinnedHom_surjective {k : Type u} [Field k] [CharZero k]
    {H H' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.FiniteType k H']
    [Algebra.Smooth k H] [Algebra.Smooth k H'] {p : Pinning k H r} {p' : Pinning k H' r'}
    [Field K] [IsAlgClosed K] [Algebra k K] {M : p.torus.RootModel p.borel b}
    {M' : p'.torus.RootModel p'.borel b'} {φ : H ⟶ H'} (h : M.IsPinnedHom M' f φ)
    (L : M.PinnedAction a) (L' : M'.PinnedAction a')
    (ha : ∀ γ, (a' γ : P'.Aut).toHom.comp f = f.comp (a γ : P.Aut).toHom)
    (hf : Function.Injective f.weightMap) : Function.Surjective (pinnedHom K h L L' ha) :=
  map_surjective _ _ _ K
    (CommHopfAlgCat.mapDomain_surjective_of_injective K φ (h.injective hf)) Function.surjective_id

end TauCeti.Langlands.LGroup
