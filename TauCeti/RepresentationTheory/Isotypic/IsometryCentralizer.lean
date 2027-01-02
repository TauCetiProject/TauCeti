/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Symplectic.Generation
public import TauCeti.LinearAlgebra.Dual.Contragredient.Pairing
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.BilinearForm
public import TauCeti.RepresentationTheory.Admissible
public import TauCeti.RepresentationTheory.Isotypic.PairedFamily
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.InvariantForm.Twisted
import TauCeti.RepresentationTheory.Isotypic
import TauCeti.RepresentationTheory.Isotypic.Commutant

/-!
# The centralizer of a representation in the isometry group of an invariant form

Let `ρ` be a semisimple representation with finite multiplicities of a group `G` on `V`
(`Representation.HasFiniteMultiplicities`), for instance a finite-dimensional one, let `τ` be an
automorphism of `G`, and let `Φ` be a nondegenerate bilinear form on `V` with

* `Φ (ρ g v) (ρ (τ g) v') = Φ v v'` for all `g` in `G`;
* `Φ v u = b * Φ u (ρ t v)`, for a scalar `b` and an element `t` of `G`.

For `τ = 1`, `t = 1` and `b = ±1` this is an invariant symmetric or skew-symmetric form; in
characteristic different from two, that is an orthogonal or symplectic representation. For a
subgroup `G` of index two in a group `L`, an element `s` of `L` outside `G`, `τ g = s g s⁻¹` and
`t = s²`, it is a conjugate-dual form of sign `b`, as carried by the restriction to `G` of a
parameter of a unitary group.

This file computes the group of the isometries of `Φ` that commute with `ρ`. Assume that the
irreducible constituents of `ρ` are absolutely irreducible, as is automatic for finite-dimensional
`ρ` over an algebraically closed field, and list them as a paired family
(`Representation.IsPairedFamily`): constituents `Mᵢ` paired with themselves, and pairs `(Pₗ, Qₗ)` of
inequivalent constituents paired with each other. Then the group is

`∏ i, Aut (Hom_G(Mᵢ, ρ), hᵢ) × ∏ l, GL (Hom_G(Pₗ, ρ))`,

where `hᵢ` is the form that `Φ` induces on the multiplicity space
(`Representation.IsPairedFamily.isometryCentralizerEquiv`). This decomposition needs neither finite
multiplicities nor the nondegeneracy of `Φ`, only that for each `l` the pairing induced by `Φ`
identifies `Hom_G(Qₗ, ρ)` with the dual of `Hom_G(Pₗ, ρ)`. Each `hᵢ` is symmetric or alternating. So
if `Φ` is nondegenerate, the multiplicities are finite and the field is algebraically closed, the
group is a product of orthogonal groups `O(m)`, symplectic groups `Sp(2n)` and general linear groups
`GL(p)`, where `m`, `2n` and `p` are the multiplicities. This product is finite if `V` is
finite-dimensional (`Representation.IsPairedFamily.nonempty_isometryCentralizer_mulEquiv`,
`Representation.exists_isometryCentralizer_mulEquiv`). In characteristic different from two, `hᵢ` is
symmetric or alternating according to whether the sign of `Mᵢ` agrees with that of `Φ` or is
opposite.

Over `ℂ` this is related to centralizers of Langlands parameters of classical groups as follows.
If the dual group is a full isometry group, such as a symplectic group, the centralizer of a
parameter in it is the group computed here. If it is a special orthogonal group, the centralizer is
the subgroup of the elements of determinant one on `V`. For a unitary group, the centralizer of a
parameter is the group computed here for its conjugate-dual restriction to the index-two subgroup.

The centralizer is taken in the units of `V →ₗ[k] V`, which contain the image of
`Representation.asGroupHom`, and the isometry group `LinearMap.isometryGroup` is pulled back to
these units.

## Main definitions

* `Representation.IsPairedFamily.isometryCentralizerEquiv`: the group of isometries commuting with
  `ρ` as a product over the constituents.

## Main results

* `Representation.IsPairedFamily.nonempty_isometryCentralizer_mulEquiv`: the matrix groups
  occurring in this product, for a given paired family, finite multiplicities and a nondegenerate
  `Φ`, over a field in which every element is a square.
* `Representation.exists_isometryCentralizer_mulEquiv`: over an algebraically closed field, for a
  finite-dimensional semisimple `ρ` and a nondegenerate `Φ`, the group is a finite product of
  orthogonal, symplectic and general linear groups.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical
  L-values, and restriction problems in the representation theory of classical groups*,
  Astérisque 346 (2012), §4.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*,
  Mem. Amer. Math. Soc. 235 (2015), no. 1108, §2.1.
-/

public section

open Module TauCeti Matrix

universe u

namespace Representation

variable {k G : Type*} {V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V] {τ : G ≃* G}
  {ρ : Representation k G V} {Φ : LinearMap.BilinForm k V}

section Structure

variable {I K : Type*} {W : I ⊕ K ⊕ K → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module k (W x)]
  {σ : ∀ x, Representation k G (W x)} {β : ∀ i, W (.inl i) →ₗ[k] W (.inl i) →ₗ[k] k}
  {β' : ∀ l, W (.inr (.inl l)) →ₗ[k] W (.inr (.inr l)) →ₗ[k] k} {b : k} {t : G}

namespace IsPairedFamily

/-- An endomorphism `T` of `ρ` preserves `Φ` if it preserves the forms on the multiplicity spaces
of the self-paired constituents and the pairings of the multiplicity spaces of the constituents
exchanged with each other. -/
private theorem apply_apply_eq_of_forall [ρ.IsSemisimpleRepresentation]
    (hF : IsPairedFamily τ ρ σ β β') (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')
    (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) (T : IntertwiningMap ρ ρ)
    (h : ∀ i f f', multiplicityPairing ρ ρ _ _ Φ (β i) (T.comp f) (T.comp f') =
      multiplicityPairing ρ ρ (σ _) (σ _) Φ (β i) f f')
    (h' : ∀ l f f', multiplicityPairing ρ ρ _ _ Φ (β' l) (T.comp f) (T.comp f') =
      multiplicityPairing ρ ρ (σ _) (σ _) Φ (β' l) f f') (v v' : V) :
    Φ (T v) (T v') = Φ v v' := by
  obtain ⟨hσ, hσσ, hρ, -, hβ, hnd, hβ', hnd', -⟩ := hF
  have hirr x := (hσ x).isIrreducible
  have hfd x := (hσ x).finiteDimensional
  -- It suffices to compare on the images of `f : σ x → ρ` and `f' : σ y → ρ`.
  suffices key : ∀ x y (f : IntertwiningMap (σ x) ρ) (f' : IntertwiningMap (σ y) ρ) w w',
      Φ (T (f w)) (T (f' w')) = Φ (f w) (f' w') from
    LinearMap.congr_fun₂ (linearMap_ext_of_forall_apply hρ
      (S := Φ.compl₁₂ T.toLinearMap T.toLinearMap) (T := Φ) fun x f w ↦
        linearMap_ext_of_forall_apply hρ fun y f' w' ↦ key x y f f' w w') v v'
  -- Unpaired components stay orthogonal.
  have hne {x y} (h : x ≠ y) : IsEmpty ((σ x).Equiv (σ y)) :=
    not_nonempty_iff.1 fun e ↦ h (hσσ x y e)
  have hperf {x y} {γ : W x →ₗ[k] W y →ₗ[k] k} (h : γ.Nondegenerate) : γ.IsPerfPair :=
    .of_injective h.1.injective h.2.flip_injective
  have hend x := (hσ x).algebraMap_intertwiningMap_surjective
  have hr {x y l} {γ : W x →ₗ[k] W y →ₗ[k] k} (hγ : ∀ g w w', γ (σ x g w) (σ y (τ g) w') = γ w w')
      (hγn : γ.Nondegenerate) (hl : l ≠ y) (f : IntertwiningMap (σ x) ρ)
      (f' : IntertwiningMap (σ l) ρ) (w w') : Φ (T (f w)) (T (f' w')) = Φ (f w) (f' w') :=
    have := hne hl
    have h0 := apply_apply_eq_zero_of_isEmpty_equiv_right hΦ (hperf hγn).bijective_right hγ
    by rw [← IntertwiningMap.comp_apply, ← IntertwiningMap.comp_apply, h0, h0]
  have hl {x y l} {γ : W x →ₗ[k] W y →ₗ[k] k} (hγ : ∀ g w w', γ (σ x g w) (σ y (τ g) w') = γ w w')
      (hγn : γ.Nondegenerate) (hl : l ≠ x) (f : IntertwiningMap (σ l) ρ)
      (f' : IntertwiningMap (σ y) ρ) (w w') : Φ (T (f w)) (T (f' w')) = Φ (f w) (f' w') :=
    have := hne hl
    have h0 := apply_apply_eq_zero_of_isEmpty_equiv_left hΦ (hperf hγn).bijective_left hγ
    by rw [← IntertwiningMap.comp_apply, ← IntertwiningMap.comp_apply, h0, h0]
  have hpq (l y) (f : IntertwiningMap (σ (.inr (.inl l))) ρ) (f' : IntertwiningMap (σ y) ρ)
      (w w') : Φ (T (f w)) (T (f' w')) = Φ (f w) (f' w') := by
    obtain rfl | hy := eq_or_ne y (.inr (.inr l))
    · have := multiplicityPairing_mul_apply hΦ (hperf (hnd' l)).bijective_right (hend _) (hβ' l)
      rw [← IntertwiningMap.comp_apply, ← IntertwiningMap.comp_apply, ← this, h', this]
    · exact hr (hβ' l) (hnd' l) hy f f' w w'
  rintro (i | l | l) y f f' w w'
  · obtain rfl | hy := eq_or_ne y (.inl i)
    · have := multiplicityPairing_mul_apply hΦ (hperf (hnd i)).bijective_right (hend _) (hβ i)
      rw [← IntertwiningMap.comp_apply, ← IntertwiningMap.comp_apply, ← this, h, this]
    · exact hr (hβ i) (hnd i) hy f f' w w'
  · exact hpq l y f f' w w'
  · obtain i | l' | l' := y
    · exact hl (hβ i) (hnd i) (by simp) f f' w w'
    · -- The sign condition exchanges the two members of a pair.
      rw [hs, hs (f' w'), ← T.isIntertwining, ← f.isIntertwining, hpq]
    · exact hl (hβ' l') (hnd' l') (by simp) f f' w w'

variable [ρ.IsSemisimpleRepresentation] (hF : IsPairedFamily τ ρ σ β β')

/-- The equivalence `Representation.centralizerEquiv` for the members of a paired family. -/
private noncomputable abbrev centralizerEquivPi :
    Subgroup.centralizer (Set.range ρ.asGroupHom) ≃*
      ∀ x, LinearMap.GeneralLinearGroup k (IntertwiningMap (σ x) ρ) :=
  ρ.centralizerEquiv (fun x ↦ (hF.isAbsolutelyIrreducible x).isIrreducible)
    (fun x ↦ (hF.isAbsolutelyIrreducible x).algebraMap_intertwiningMap_surjective)
    hF.eq_of_nonempty_equiv hF.exists_nonempty_equiv

/-- The isometries of `Φ` commuting with `ρ` preserve the pairings of multiplicity spaces. -/
private theorem multiplicityPairing_centralizerEquiv
    (u : (Subgroup.centralizer (Set.range ρ.asGroupHom) ⊓ Φ.isometryGroup.comap
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) : Subgroup _))
    {x y : I ⊕ K ⊕ K} (γ : W x →ₗ[k] W y →ₗ[k] k) (f : IntertwiningMap (σ x) ρ)
    (f' : IntertwiningMap (σ y) ρ) :
    multiplicityPairing ρ ρ (σ x) (σ y) Φ γ
        ((hF.centralizerEquivPi (Subgroup.inclusion inf_le_left u) x).val f)
        ((hF.centralizerEquivPi (Subgroup.inclusion inf_le_left u) y).val f') =
      multiplicityPairing ρ ρ (σ x) (σ y) Φ γ f f' := by
  rw [centralizerEquiv_apply_apply, centralizerEquiv_apply_apply]
  refine multiplicityPairing_comp_comp (fun v v' ↦ ?_) f f'
  simpa using LinearMap.mem_isometryGroup_iff.1 (Subgroup.mem_comap.1 u.property.2) v v'

/-- The action of the isometries of `Φ` commuting with `ρ` on the multiplicity spaces indexed by
`I` and by the first copy of `K`. -/
private noncomputable def isometryCentralizerHom :
    (Subgroup.centralizer (Set.range ρ.asGroupHom) ⊓ Φ.isometryGroup.comap
        (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) : Subgroup _) →*
      (∀ i, (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i)).isometryGroup) ×
        ∀ l, LinearMap.GeneralLinearGroup k (IntertwiningMap (σ (.inr (.inl l))) ρ) :=
  let e := hF.centralizerEquivPi.toMonoidHom.comp (Subgroup.inclusion inf_le_left)
  .prod
    (.pi fun i ↦ ((LinearMap.GeneralLinearGroup.generalLinearEquiv k _).toMonoidHom.comp
        ((Pi.evalMonoidHom _ (Sum.inl i)).comp e)).codRestrict
          (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i)).isometryGroup fun u ↦
            LinearMap.mem_isometryGroup_iff.2
              (multiplicityPairing_centralizerEquiv hF u (β i)))
    (.pi fun l ↦ (Pi.evalMonoidHom _ (Sum.inr (Sum.inl l))).comp e)

/-- On the multiplicity space of a self-paired constituent, `isometryCentralizerHom` is the
corresponding component of `Representation.centralizerEquiv`. This unfolds the definition. -/
private theorem toLinearMap_isometryCentralizerHom_fst
    (u : (Subgroup.centralizer (Set.range ρ.asGroupHom) ⊓ Φ.isometryGroup.comap
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) : Subgroup _))
    (i : I) : ((isometryCentralizerHom hF u).1 i).val.toLinearMap =
      (hF.centralizerEquivPi (Subgroup.inclusion inf_le_left u) (.inl i)).val :=
  rfl

/-- On the multiplicity space of a constituent indexed by the first copy of `K`,
`isometryCentralizerHom` is the corresponding component of `Representation.centralizerEquiv`. This
unfolds the definition. -/
private theorem isometryCentralizerHom_snd
    (u : (Subgroup.centralizer (Set.range ρ.asGroupHom) ⊓ Φ.isometryGroup.comap
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) : Subgroup _))
    (l : K) : (isometryCentralizerHom hF u).2 l =
      hF.centralizerEquivPi (Subgroup.inclusion inf_le_left u) (.inr (.inl l)) :=
  rfl

variable (hbij : ∀ l, Function.Bijective
  (multiplicityPairing ρ ρ (σ (.inr (.inl l))) (σ (.inr (.inr l))) Φ (β' l)).flip)

/-- An isometry of `Φ` commuting with `ρ` acts on the multiplicity spaces of two constituents
exchanged with each other by automorphisms contragredient to each other. -/
private theorem generalLinearEquiv_centralizerEquivPi_inr_inr
    (u : (Subgroup.centralizer (Set.range ρ.asGroupHom) ⊓ Φ.isometryGroup.comap
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) : Subgroup _))
    (l : K) : LinearMap.GeneralLinearGroup.generalLinearEquiv k _
        (hF.centralizerEquivPi (Subgroup.inclusion inf_le_left u) (.inr (.inr l))) =
      LinearMap.pairingContragredient _ (hbij l)
        (LinearMap.GeneralLinearGroup.generalLinearEquiv k _ ((isometryCentralizerHom hF u).2 l)) :=
  (LinearMap.eq_pairingContragredient_iff _ (hbij l) _ _).2 fun f f' ↦ by
    rw [isometryCentralizerHom_snd, LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
      LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv]
    exact multiplicityPairing_centralizerEquiv hF u (β' l) f f'

include hbij in
private theorem isometryCentralizerHom_injective :
    Function.Injective (isometryCentralizerHom (Φ := Φ) hF) := by
  intro u u' h
  refine Subgroup.inclusion_injective inf_le_left (hF.centralizerEquivPi.injective (funext ?_))
  rintro (i | l | l)
  · exact Units.ext <| (toLinearMap_isometryCentralizerHom_fst hF u i).symm.trans <|
      (congrArg (fun p ↦ (p.1 i).val.toLinearMap) h).trans
        (toLinearMap_isometryCentralizerHom_fst hF u' i)
  · rw [← isometryCentralizerHom_snd, ← isometryCentralizerHom_snd, h]
  · apply (LinearMap.GeneralLinearGroup.generalLinearEquiv k _).injective
    rw [generalLinearEquiv_centralizerEquivPi_inr_inr hF hbij,
      generalLinearEquiv_centralizerEquivPi_inr_inr hF hbij, h]

variable (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v')

include hΦ hbij in
private theorem isometryCentralizerHom_surjective (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) :
    Function.Surjective (isometryCentralizerHom (Φ := Φ) hF) := by
  rintro ⟨a, c⟩
  -- On the second copy of `K`, take the contragredient of `c`.
  obtain ⟨A, hAi, hAl, hAr⟩ : ∃ A : ∀ x, LinearMap.GeneralLinearGroup k (IntertwiningMap (σ x) ρ),
      (∀ i, LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (A (.inl i)) = (a i).val) ∧
      (∀ l, A (.inr (.inl l)) = c l) ∧
      ∀ l, LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (A (.inr (.inr l))) =
        LinearMap.pairingContragredient _ (hbij l)
          (LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (c l)) :=
    ⟨Sum.rec (fun _ ↦ (LinearMap.GeneralLinearGroup.generalLinearEquiv k _).symm _)
      (Sum.rec c fun _ ↦ (LinearMap.GeneralLinearGroup.generalLinearEquiv k _).symm _),
      fun _ ↦ MulEquiv.apply_symm_apply _ _, fun _ ↦ rfl, fun _ ↦ MulEquiv.apply_symm_apply _ _⟩
  obtain ⟨u, rfl⟩ := hF.centralizerEquivPi.surjective A
  have hA (x) (f : IntertwiningMap (σ x) ρ) : (ρ.centralizerEquivUnits u).val.comp f =
      LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (hF.centralizerEquivPi u x) f := by
    rw [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv, centralizerEquiv_apply_apply]
  have hu : u.val ∈ Φ.isometryGroup.comap
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) := by
    refine Subgroup.mem_comap.2 (LinearMap.mem_isometryGroup_iff.2 fun v v' ↦ ?_)
    simpa using hF.apply_apply_eq_of_forall hΦ hs (ρ.centralizerEquivUnits u).val
      (fun i f f' ↦ by
        rw [hA, hA, hAi]
        exact LinearMap.mem_isometryGroup_iff.1 (a i).property f f')
      (fun l f f' ↦ by
        rw [hA, hA, hAl, hAr]
        exact LinearMap.apply_pairingContragredient _ (hbij l) _ f f') v v'
  have hincl : Subgroup.inclusion inf_le_left ⟨u.val, u.property, hu⟩ = u :=
    Subtype.ext (by rw [Subgroup.coe_inclusion])
  refine ⟨⟨u.val, u.property, hu⟩, Prod.ext (funext fun i ↦ Subtype.ext
    (LinearEquiv.toLinearMap_injective ?_)) (funext fun l ↦ ?_)⟩
  · rw [toLinearMap_isometryCentralizerHom_fst, hincl, ← hAi,
      LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap]
  · rw [isometryCentralizerHom_snd, hincl, hAl]

/-- **The isometries commuting with a representation.** Let `ρ` be a semisimple
representation of `G`, and `Φ` a form on its space which is invariant for an automorphism `τ` of
`G`, `Φ (ρ g v) (ρ (τ g) v') = Φ v v'`, and satisfies the sign condition
`Φ v u = b * Φ u (ρ t v)`. Let the absolutely irreducible representations `σ x` list the
constituents of `ρ` as a paired family (`Representation.IsPairedFamily`), indexed by `I ⊕ K ⊕ K`:
those indexed by `I` are paired with themselves by `β i`, and those indexed by the
two copies of `K` are exchanged by `β' l`. Assume that for each `l` in `K` the pairing of
multiplicity spaces induced by `Φ` and `β' l` identifies the second one with the dual of the first.
This holds if `Φ` is nondegenerate and the multiplicities are finite
(`Representation.IsPairedFamily.bijective_flip_multiplicityPairing_swap`), and it is no condition if
`K` is empty. Then the centralizer of the image of `ρ` in the isometry group of `Φ` is

`∏ i : I, Aut (Hom_G(σ i, ρ), hᵢ) × ∏ l : K, GL (Hom_G(σ l, ρ))`,

where `hᵢ` is the form `Representation.multiplicityPairing` induced by `Φ` and `β i` on the
multiplicity space `Hom_G(σ i, ρ)`, and `σ l` is the constituent indexed by `l` in the first copy
of `K`. The action on the multiplicity spaces is by composition. -/
noncomputable def isometryCentralizerEquiv (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) :
    (Subgroup.centralizer (Set.range ρ.asGroupHom) ⊓ Φ.isometryGroup.comap
        (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) : Subgroup _) ≃*
      (∀ i, (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i)).isometryGroup) ×
        ∀ l, LinearMap.GeneralLinearGroup k (IntertwiningMap (σ (.inr (.inl l))) ρ) :=
  .ofBijective (isometryCentralizerHom (Φ := Φ) hF)
    ⟨isometryCentralizerHom_injective hF hbij, isometryCentralizerHom_surjective hF hbij hΦ hs⟩

private theorem isometryCentralizerEquiv_apply (hs : ∀ u v, Φ v u = b * Φ u (ρ t v))
    (u : (Subgroup.centralizer (Set.range ρ.asGroupHom) ⊓ Φ.isometryGroup.comap
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) : Subgroup _)) :
    hF.isometryCentralizerEquiv hbij hΦ hs u = isometryCentralizerHom hF u := by
  rw [isometryCentralizerEquiv]
  exact MulEquiv.ofBijective_apply _ _ u

/-- An isometry commuting with `ρ` acts on the multiplicity space of a self-paired constituent by
composition. -/
@[simp]
theorem isometryCentralizerEquiv_fst_apply_apply (hs : ∀ u v, Φ v u = b * Φ u (ρ t v))
    (u : (Subgroup.centralizer (Set.range ρ.asGroupHom) ⊓ Φ.isometryGroup.comap
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) : Subgroup _))
    (i : I) (f : IntertwiningMap (σ (.inl i)) ρ) (w : W (.inl i)) :
    ((hF.isometryCentralizerEquiv hbij hΦ hs u).1 i).val f w = u.val.val (f w) := by
  rw [← LinearEquiv.coe_toLinearMap, isometryCentralizerEquiv_apply,
    toLinearMap_isometryCentralizerHom_fst]
  simp

/-- An isometry commuting with `ρ` acts on the multiplicity space of a constituent indexed by the
first copy of `K` by composition. -/
@[simp]
theorem isometryCentralizerEquiv_snd_apply_apply (hs : ∀ u v, Φ v u = b * Φ u (ρ t v))
    (u : (Subgroup.centralizer (Set.range ρ.asGroupHom) ⊓ Φ.isometryGroup.comap
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) : Subgroup _))
    (l : K) (f : IntertwiningMap (σ (.inr (.inl l))) ρ) (w : W (.inr (.inl l))) :
    ((hF.isometryCentralizerEquiv hbij hΦ hs u).2 l).val f w = u.val.val (f w) := by
  rw [isometryCentralizerEquiv_apply, isometryCentralizerHom_snd]
  simp

/-- The isometry with given actions on the multiplicity spaces sends `f w`, for an equivariant map
`f` from a self-paired constituent to `ρ`, to `a i f w`, where `a i` is the given isometry of
the multiplicity space. -/
@[simp]
theorem isometryCentralizerEquiv_symm_apply_inl (hs : ∀ u v, Φ v u = b * Φ u (ρ t v))
    (p : (∀ i, (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i)).isometryGroup) ×
      ∀ l, LinearMap.GeneralLinearGroup k (IntertwiningMap (σ (.inr (.inl l))) ρ))
    (i : I) (f : IntertwiningMap (σ (.inl i)) ρ) (w : W (.inl i)) :
    ((hF.isometryCentralizerEquiv hbij hΦ hs).symm p).val.val (f w) = (p.1 i).val f w := by
  rw [← isometryCentralizerEquiv_fst_apply_apply hF hbij hΦ hs, MulEquiv.apply_symm_apply]

/-- The isometry with given actions on the multiplicity spaces sends `f w`, for an equivariant map
`f` from a constituent indexed by `l` in the first copy of `K` to `ρ`, to `c l f w`, where `c l` is
the given automorphism of the multiplicity space. The constituents indexed by the second
copy of `K` are treated in
`Representation.IsPairedFamily.isometryCentralizerEquiv_symm_apply_inr_inr`. -/
@[simp]
theorem isometryCentralizerEquiv_symm_apply_inr_inl (hs : ∀ u v, Φ v u = b * Φ u (ρ t v))
    (p : (∀ i, (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i)).isometryGroup) ×
      ∀ l, LinearMap.GeneralLinearGroup k (IntertwiningMap (σ (.inr (.inl l))) ρ))
    (l : K) (f : IntertwiningMap (σ (.inr (.inl l))) ρ) (w : W (.inr (.inl l))) :
    ((hF.isometryCentralizerEquiv hbij hΦ hs).symm p).val.val (f w) = (p.2 l).val f w := by
  rw [← isometryCentralizerEquiv_snd_apply_apply hF hbij hΦ hs, MulEquiv.apply_symm_apply]

/-- The isometry with given actions on the multiplicity spaces acts on the multiplicity space of a
constituent indexed by `l` in the second copy of `K` by the contragredient
(`LinearMap.pairingContragredient`) of the given automorphism `c l`, for the pairing induced by `Φ`
and `β' l`. -/
@[simp]
theorem isometryCentralizerEquiv_symm_apply_inr_inr (hs : ∀ u v, Φ v u = b * Φ u (ρ t v))
    (p : (∀ i, (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i)).isometryGroup) ×
      ∀ l, LinearMap.GeneralLinearGroup k (IntertwiningMap (σ (.inr (.inl l))) ρ))
    (l : K) (f : IntertwiningMap (σ (.inr (.inr l))) ρ) (w : W (.inr (.inr l))) :
    ((hF.isometryCentralizerEquiv hbij hΦ hs).symm p).val.val (f w) =
      LinearMap.pairingContragredient _ (hbij l)
        (LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (p.2 l)) f w := by
  obtain ⟨u, rfl⟩ := (hF.isometryCentralizerEquiv hbij hΦ hs).surjective p
  rw [MulEquiv.symm_apply_apply, isometryCentralizerEquiv_apply,
    ← generalLinearEquiv_centralizerEquivPi_inr_inr hF hbij]
  simp

include hF hΦ in
/-- **The centralizer as a product of orthogonal, symplectic and general linear groups.** In the
situation of `Representation.IsPairedFamily.isometryCentralizerEquiv`, let every element of the base
field be a square, for instance let the field be algebraically closed. Let `Φ` be nondegenerate and
`ρ` have finite multiplicities. The form on the multiplicity space `Hom_G(σ i, ρ)` of a self-paired
constituent `σ i` is symmetric or alternating. The `σ i` for which it is not alternating contribute
the orthogonal groups `O(m)`, with `m` the multiplicity; those for which it is alternating
contribute the symplectic groups `Sp(m)`, with `m` even; and each pair of exchanged constituents
contributes the general linear group `GL(m)`. In characteristic different from two, the first case
occurs when the sign of `β i` agrees with that of `Φ`, the second when it is opposite
(`Representation.multiplicityPairing_isSymm_of_sign`,
`Representation.multiplicityPairing_isAlt_of_sign`). -/
theorem nonempty_isometryCentralizer_mulEquiv (hsq : ∀ a : k, IsSquare a)
    (hfin : ρ.HasFiniteMultiplicities) (hΦnd : Φ.Nondegenerate)
    (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) :
    Nonempty ((Subgroup.centralizer (Set.range ρ.asGroupHom) ⊓ Φ.isometryGroup.comap
        (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) : Subgroup _) ≃*
      ((∀ i : {i // ¬ LinearMap.BilinForm.IsAlt
            (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i))},
          Matrix.orthogonalGroup (Fin (finrank k (IntertwiningMap (σ (.inl i)) ρ))) k) ×
        ∀ i : {i // LinearMap.BilinForm.IsAlt
            (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i))},
          GLSymplecticFin (finrank k (IntertwiningMap (σ (.inl i)) ρ) / 2) k) ×
        ∀ l, GL (Fin (finrank k (IntertwiningMap (σ (.inr (.inl l))) ρ))) k) := by
  classical
  have hfd (x) : FiniteDimensional k (IntertwiningMap (σ x) ρ) :=
    have := (hF.isAbsolutelyIrreducible x).isIrreducible
    hfin.finiteDimensional (σ x)
  have hnd := hF.multiplicityPairing_self_nondegenerate hΦ hΦnd
  have hO (i : {i // ¬ LinearMap.BilinForm.IsAlt
      (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i))}) :=
    ((multiplicityPairing_isSymm_or_isAlt (β i) hΦ hs
      (hF.isAbsolutelyIrreducible (.inl i))).resolve_right
        i.property).nonempty_isometryGroup_mulEquiv_orthogonalGroup hsq (hnd i)
          fun h ↦ (i.property h).elim
  have hSp (i : {i // LinearMap.BilinForm.IsAlt
      (multiplicityPairing ρ ρ (σ (.inl i)) (σ (.inl i)) Φ (β i))}) :=
    i.property.nonempty_isometryGroup_mulEquiv_GLSymplecticFin (hnd i)
  exact ⟨(hF.isometryCentralizerEquiv
    (fun l ↦ hF.bijective_flip_multiplicityPairing_swap hΦ hΦnd l) hΦ hs).trans (.prodCongr
    (((MulEquiv.mk (Equiv.piEquivPiSubtypeProd _ _) fun _ _ ↦ rfl).trans .prodComm).trans
      (.prodCongr (.piCongrRight fun i ↦ (hO i).some) (.piCongrRight fun i ↦ (hSp i).some)))
    (.piCongrRight fun l ↦ (Matrix.GeneralLinearGroup.toLin' (finBasis k _)).symm))⟩

end IsPairedFamily

end Structure

/-- **The centralizer of a semisimple finite-dimensional representation in the isometry group of an
invariant form**, over an algebraically closed field, is a finite product of orthogonal groups
`O(m)`, symplectic groups `Sp(2n)` and general linear groups `GL(p)`, with positive `m`, `n` and
`p`. Here `Φ` is a nondegenerate form on the space of `ρ`, invariant for an automorphism `τ` of the
group, with the sign condition `Φ v u = b * Φ u (ρ t v)`. The factors are described by
`Representation.IsPairedFamily.nonempty_isometryCentralizer_mulEquiv`. -/
theorem exists_isometryCentralizer_mulEquiv [IsAlgClosed k]
    [FiniteDimensional k V] [ρ.IsSemisimpleRepresentation]
    (hΦ : ∀ g v v', Φ (ρ g v) (ρ (τ g) v') = Φ v v') (hΦnd : Φ.Nondegenerate) {b : k} {t : G}
    (hs : ∀ u v, Φ v u = b * Φ u (ρ t v)) :
    ∃ (I J K : Type u) (_ : Finite I) (_ : Finite J) (_ : Finite K) (m : I → ℕ) (n : J → ℕ)
      (p : K → ℕ), (∀ i, 0 < m i) ∧ (∀ j, 0 < n j) ∧ (∀ l, 0 < p l) ∧
      Nonempty ((Subgroup.centralizer (Set.range ρ.asGroupHom) ⊓ Φ.isometryGroup.comap
          (LinearMap.GeneralLinearGroup.generalLinearEquiv k V : _ →* (V ≃ₗ[k] V)) : Subgroup _) ≃*
        ((∀ i, Matrix.orthogonalGroup (Fin (m i)) k) × ∀ j, GLSymplecticFin (n j) k) ×
          ∀ l, GL (Fin (p l)) k) := by
  obtain ⟨I, K, σ, β, β', hF⟩ := exists_isPairedFamily
    (fun U hU ↦ hU.isAbsolutelyIrreducible) hΦ hΦnd hs
  have := hF.finite
  have : Finite I := .sum_left (K ⊕ K)
  have : Finite (K ⊕ K) := .sum_right I
  have : Finite K := .sum_left K
  have hpos (x) : 0 < finrank k (IntertwiningMap (σ x).toRepresentation ρ) :=
    have := hF.nontrivial_intertwiningMap x
    finrank_pos
  refine ⟨_, _, K, inferInstance, inferInstance, inferInstance, _, _, _, fun i ↦ hpos _,
    fun i ↦ ?_, fun l ↦ hpos _, hF.nonempty_isometryCentralizer_mulEquiv hΦ
      IsAlgClosed.isSquare ρ.hasFiniteMultiplicities_of_finiteDimensional hΦnd hs⟩
  exact Nat.div_pos (Nat.le_of_dvd (hpos _) (LinearMap.BilinForm.IsAlt.even_finrank i.property
    (hF.multiplicityPairing_self_nondegenerate hΦ hΦnd i)).two_dvd) two_pos

end Representation
