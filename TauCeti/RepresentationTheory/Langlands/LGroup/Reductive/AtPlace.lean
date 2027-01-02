/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Archimedean.DecompositionMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.AlgebraicClosure
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Decomposition
public import TauCeti.RepresentationTheory.Langlands.LGroup.Reductive

/-!
# The L-group of a reductive group at a place

Let `G` be a reductive group over a number field `F` with an absolute root datum `D`, and let
`G^∨(A) ⋊ W_F` be the Weil form of its L-group. This file describes its restriction to a place `v`
of `F`, that is, its pull-back along the local Weil map `W_{F_v} → W_F`.

Let `v` be finite, and let `j : Fᵃˡᵍ → (F_v)ᵃˡᵍ` be an embedding over `F`. The Weil group `W_{F_v}`
acts on the based root datum of `G` through the homomorphisms
`W_{F_v} → Gal((F_v)ᵃˡᵍ/F_v) → Gal(Fᵃˡᵍ/F)`, where the second one is restriction along `j`. This is
the action for the group `G_{F_v}` if its characters are identified with those of `G` through `j`.
The homomorphism `(g, w) ↦ (g, ι_j w)` from the L-group for this action to the L-group over `W_F` is
injective, where `ι_j : W_{F_v} → W_F` is the local Weil map, and its image is the inverse image of
`ι_j (W_{F_v})`. For another embedding `j'` there is an element `z` of `W_F` with `j = j' ∘ z` such
that conjugation by `z` in the L-group over `W_F` takes the homomorphism for `j` to the homomorphism
for `j'`, if the dual groups are identified by the action of `z`.

Let `v` be unramified in the splitting field `E` of `D`. Then the inertia group of `W_{F_v}` acts
trivially on `G^∨`, and an element `w` acts as `Fr ^ deg w` for an arithmetic Frobenius element `Fr`
in `Gal(E/F)` at a prime above `v`. So these places are an explicit set of places for the theorem
that inertia acts trivially at almost all places.

At a complex place the Weil group `ℂˣ` acts trivially on `G^∨`. At a real place the Weil group `W_ℝ`
acts through `Gal(ℂ/ℝ)`, by the action of the decomposition group of the place.

## Main definitions

All in the namespace `TauCeti.AbsoluteRootData`:

* `lGroupAtPlace N A j`: the homomorphism from the L-group at a finite place to the L-group over
  `W_F`.
* `lGroupAtRealPlace N A hτ`: the homomorphism from the L-group at a real place to the L-group over
  `W_F`.

## Main results

In the same namespace:

* `dualGroupAction_localWeilToAbsoluteGaloisGroup_coordinate`: the local action on the dual group is
  the restriction of the global one.
* `lGroupAtPlace_injective` and `lGroupAtRealPlace_injective`: the homomorphisms from the L-groups
  at the places are injective.
* `exists_forall_lGroupAtPlace_eq_conj` and `exists_forall_lGroupAtRealPlace_eq_conj`: the
  dependence on the embedding of the algebraic closures or in `ℂ`.
* `range_inertiaToWeil_le_ker_pinnedAction_coordinate_comp_localWeilMap`: inertia acts trivially on
  the dual group at the places that are unramified in the splitting field.
* `exists_isArithFrobAt_pinnedAction_coordinate_localWeilMap_eq_zpow`: at these places the action on
  the dual group is given by a Frobenius element.
* `pinnedAction_coordinate_globalComplexWeilMap`: the Weil group at a complex place acts trivially.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §2.
* J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain NumberField SemidirectProduct TauCeti.ClassFieldTheory
  TauCeti.SplitMaximalTorus.RootModel
open Field.absoluteGaloisGroup (toAlgEquiv)

namespace TauCeti.AbsoluteRootData

universe u

variable {F : Type} [Field F] [NumberField F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y)

section LGroup

variable {K : Type u} [Field K] [CharZero K] {H : _root_.CommHopfAlgCat.{u} K}
  [Algebra.Smooth K H] {r : ℕ} {p : Pinning K H r}
  (N : p.torus.RootModel p.borel D.base.flip) (A : Type*) [CommRing A] [Algebra K A]

/-! ### Finite places -/

section FinitePlace

variable {v : HeightOneSpectrum (𝓞 F)}
  (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F))

/-- **The local action on the dual group is the restriction of the global one.** The action of
`W_{F_v}` on the dual group through its map to `Gal(Fᵃˡᵍ/F)` given by an embedding `j` of algebraic
closures is the pull-back of the action of `W_F` along the local Weil map of `j`. -/
theorem dualGroupAction_localWeilToAbsoluteGaloisGroup_coordinate :
    (D.dualGroupAction N j.localWeilToAbsoluteGaloisGroup).coordinate =
      (D.dualGroupAction N
        (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _)).coordinate.comp
          (j.restrictSeparableClosure.localWeilMap : _ →* GlobalWeilGroup F) := by
  rw [← j.globalWeilToAbsoluteGaloisGroup_comp_localWeilMap_restrictSeparableClosure,
    dualGroupAction_comp_coordinate]

/-- **The L-group at a finite place.** Let `W_{F_v}` act on the dual group of `G` through its map to
`Gal(Fᵃˡᵍ/F)` given by an embedding `j` of algebraic closures. This is the homomorphism
`(g, w) ↦ (g, ι_j w)` from the L-group for this action to the Weil form of the L-group of `G`, for
the local Weil map `ι_j : W_{F_v} → W_F`. By `TauCeti.AbsoluteRootData.range_lGroupMap` its image is
the inverse image of `ι_j (W_{F_v})`. It is continuous, by
`TauCeti.Langlands.LGroup.continuous_map`. -/
abbrev lGroupAtPlace : D.LGroup N j.localWeilToAbsoluteGaloisGroup A →*
    D.LGroup N (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _) A :=
  D.lGroupMap N A (j.restrictSeparableClosure.localWeilMap : _ →* GlobalWeilGroup F)
    j.globalWeilToAbsoluteGaloisGroup_comp_localWeilMap_restrictSeparableClosure

/-- **The homomorphism from the L-group at a finite place to the L-group over `W_F` is
injective.** -/
theorem lGroupAtPlace_injective : Function.Injective (D.lGroupAtPlace N A j) :=
  D.lGroupMap_injective N _ A _ j.restrictSeparableClosure.localWeilMap_injective

/-- **The L-group at a finite place and the embedding of algebraic closures.** For two embeddings
`j` and `j'` of `Fᵃˡᵍ` in `(F_v)ᵃˡᵍ` there is an element `z` of `W_F` with `j = j' ∘ z` such that
the homomorphism for `j'` maps `(z(g), w)` to the conjugate by `z` of the image of `(g, w)` under
the homomorphism for `j`. -/
theorem exists_forall_lGroupAtPlace_eq_conj
    (j j' : AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F)) :
    ∃ z : GlobalWeilGroup F,
      (∀ x, j' (toAlgEquiv (globalWeilToAbsoluteGaloisGroup F z) x) = j x) ∧
        ∀ (g : WithConv (H →ₐ[K] A)) (w : WeilGroup (v.adicCompletion F)),
          D.lGroupAtPlace N A j' ⟨CommHopfAlgCat.pointsAction (D.dualGroupAction N
              (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _)).coordinate A z g, w⟩ =
            inr z * D.lGroupAtPlace N A j ⟨g, w⟩ * (inr z)⁻¹ := by
  obtain ⟨z, hz, h⟩ :=
    AlgHom.exists_forall_localWeilMap_restrictSeparableClosure_eq_conj j j'
  exact ⟨z, hz, fun g w ↦ SemidirectProduct.ext (by simp) (by simp [h])⟩

end FinitePlace

/-! ### Real places -/

section RealPlace

variable {τ : SeparableClosure F →+* ℂ}
  (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap F (SeparableClosure F))))

/-- **The L-group at a real place.** Let `W_ℝ` act on the dual group of `G` through its projection
to `Gal(ℂ/ℝ)` and the decomposition map `Gal(ℂ/ℝ) → Gal(Fᵃˡᵍ/F)` of a real place. This is the
homomorphism from the L-group for this action to the Weil form of the L-group of `G` that is given
by the local Weil map `W_ℝ → W_F`. -/
abbrev lGroupAtRealPlace :
    D.LGroup N ((realDecompositionMap hτ).comp (WeilGroupReal.toGalois : WeilGroupReal →* _)) A →*
      D.LGroup N (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _) A :=
  D.lGroupMap N A (globalRealWeilMap hτ : _ →* GlobalWeilGroup F) <| MonoidHom.ext fun x ↦
    globalWeilToAbsoluteGaloisGroup_globalRealWeilMap hτ x

/-- **The homomorphism from the L-group at a real place to the L-group over `W_F` is
injective.** -/
theorem lGroupAtRealPlace_injective : Function.Injective (D.lGroupAtRealPlace N A hτ) :=
  D.lGroupMap_injective N _ A _ (globalRealWeilMap_injective hτ)

/-- **The L-group at a real place and the complex embedding.** Let `σ` be the image in `Gal(Fˢ/F)`
of an element of `W_F`, and let `τ' = τ ∘ σ⁻¹`. Then there is an element `z` of `W_F` with the same
image `σ` such that the homomorphism for `τ'` maps `(z(g), w)` to the conjugate by `z` of the image
of `(g, w)` under the homomorphism for `τ`. -/
theorem exists_forall_lGroupAtRealPlace_eq_conj {τ' : SeparableClosure F →+* ℂ}
    (hτ' : ComplexEmbedding.IsReal (τ'.comp (algebraMap F (SeparableClosure F))))
    (y : GlobalWeilGroup F) (hy : τ.comp ((globalWeilToAbsolute F y).symm :
      SeparableClosure F →+* SeparableClosure F) = τ') :
    ∃ z : GlobalWeilGroup F, globalWeilToAbsolute F z = globalWeilToAbsolute F y ∧
      ∀ (g : WithConv (H →ₐ[K] A)) (w : WeilGroupReal),
        D.lGroupAtRealPlace N A hτ' ⟨CommHopfAlgCat.pointsAction (D.dualGroupAction N
            (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _)).coordinate A z g, w⟩ =
          inr z * D.lGroupAtRealPlace N A hτ ⟨g, w⟩ * (inr z)⁻¹ := by
  obtain ⟨z, hz, h⟩ := exists_globalRealWeilMap_eq_conj hτ hτ' y hy
  exact ⟨z, hz, fun g w ↦ SemidirectProduct.ext (by simp) (by simp [h])⟩

end RealPlace

end LGroup

/-! ### The action of the local Weil groups on the dual group -/

section Action

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.Smooth R H] {r : ℕ} {p : Pinning R H r} {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction (D.base.dualGaloisAction (D.basedGaloisAction.comp
    (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _))))

/-- The global Weil group maps onto the Galois group of the splitting field. -/
theorem restrictSplittingField_comp_globalWeil_surjective :
    Function.Surjective (D.restrictSplittingField.comp
      (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _)) :=
  D.restrictSplittingField_comp_surjective (denseRange_globalWeilToAbsoluteGaloisGroup F)

section Unramified

variable {v : HeightOneSpectrum (𝓞 F)}
  (j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))

/-- **The local Weil group and the splitting field.** Let `v` be a finite place of `F` that is
unramified in the splitting field `E` of `D`. Then there is an arithmetic Frobenius element `Fr` in
`Gal(E/F)` at a prime of `E` above `v` such that the composite `W_{F_v} → W_F → Gal(E/F)` is
`w ↦ Fr ^ deg w`. -/
theorem exists_isArithFrobAt_restrictSplittingField_localWeilMap_eq_zpow
    (hv : v ∉ Chebotarev.ramifiedPrimes F D.splittingField) :
    ∃ P : Ideal (𝓞 D.splittingField), P.IsPrime ∧ P.under (𝓞 F) = v.asIdeal ∧
      ∃ Fr : Gal(D.splittingField/F), IsArithFrobAt (𝓞 F) Fr P ∧
        ∀ w : WeilGroup (v.adicCompletion F),
          D.restrictSplittingField (globalWeilToAbsoluteGaloisGroup F (j.localWeilMap w)) =
            Fr ^ (weilDegree _ w).toAdd := by
  obtain ⟨P, hP, hPv, Fr, hFr, h⟩ := j.exists_isArithFrobAt_restrictNormalHom_localWeilMap_eq_zpow
    D.splittingField.toIntermediateField hv
  refine ⟨P, hP, hPv, Fr, hFr, fun w ↦
    .trans (AlgEquiv.ext fun x ↦ Subtype.ext ?_) (h w)⟩
  rw [D.coe_restrictSplittingField_apply, Field.absoluteGaloisGroup.smul_def]
  exact (AlgEquiv.restrictNormalHom_apply _ _ x).symm

/-- **Inertia acts trivially on the dual group at the places that are unramified in the splitting
field of `D`**, for every embedding `j` of `Fˢ` in `(F_v)ˢ`. These are all but finitely many finite
places of `F`. -/
theorem range_inertiaToWeil_le_ker_pinnedAction_coordinate_comp_localWeilMap
    (hv : v ∉ Chebotarev.ramifiedPrimes F D.splittingField) :
    (inertiaToWeil (v.adicCompletion F)).range ≤
      (L.coordinate.comp (j.localWeilMap : _ →* GlobalWeilGroup F)).ker := by
  obtain ⟨-, -, -, Fr, -, h⟩ :=
    D.exists_isArithFrobAt_restrictSplittingField_localWeilMap_eq_zpow j hv
  rintro _ ⟨σ, rfl⟩
  have hσ := h (inertiaToWeil _ σ)
  rw [weilDegree_inertiaToWeil, toAdd_one, zpow_zero] at hσ
  rw [← MonoidHom.comap_ker, D.ker_pinnedAction_coordinate_eq_comap L, Subgroup.mem_comap,
    Subgroup.mem_comap, MonoidHom.mem_ker]
  refine (D.splittingAction_restrictSplittingField _).symm.trans ?_
  exact (congrArg D.splittingAction hσ).trans (map_one _)

/-- **The action on the dual group at an unramified place is given by a Frobenius element.** Let `v`
be a finite place of `F` that is unramified in the splitting field `E` of `D`. Then there is an
arithmetic Frobenius element `Fr` in `Gal(E/F)` at a prime of `E` above `v` such that every element
`w` of `W_{F_v}` acts on the dual group as `Fr ^ deg w`. -/
theorem exists_isArithFrobAt_pinnedAction_coordinate_localWeilMap_eq_zpow
    (hv : v ∉ Chebotarev.ramifiedPrimes F D.splittingField) :
    ∃ P : Ideal (𝓞 D.splittingField), P.IsPrime ∧ P.under (𝓞 F) = v.asIdeal ∧
      ∃ Fr : Gal(D.splittingField/F), IsArithFrobAt (𝓞 F) Fr P ∧
        ∀ w : WeilGroup (v.adicCompletion F), L.coordinate (j.localWeilMap w) =
          (D.descendSplittingField L
            D.restrictSplittingField_comp_globalWeil_surjective).coordinate Fr ^
              (weilDegree _ w).toAdd := by
  obtain ⟨P, hP, hPv, Fr, hFr, h⟩ :=
    D.exists_isArithFrobAt_restrictSplittingField_localWeilMap_eq_zpow j hv
  refine ⟨P, hP, hPv, Fr, hFr, fun w ↦ ?_⟩
  rw [← map_zpow, ← h w]
  exact (D.descendSplittingField_coordinate_apply L _ _).symm

end Unramified

/-- **The Weil group `ℂˣ` of a complex embedding acts trivially on the dual group.** This
is the action of the local Weil group at the place of the embedding if this place is complex. -/
theorem pinnedAction_coordinate_globalComplexWeilMap (τ : SeparableClosure F →+* ℂ)
    (z : WeilGroupComplex) : L.coordinate (globalComplexWeilMap τ z) = 1 := by
  rw [← MonoidHom.mem_ker, D.ker_pinnedAction_coordinate_eq_comap L]
  simp

end Action

end TauCeti.AbsoluteRootData
