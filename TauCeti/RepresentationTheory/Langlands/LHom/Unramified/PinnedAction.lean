/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.PinnedAction
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Archimedean.DecompositionMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Decomposition
public import TauCeti.RepresentationTheory.Langlands.LHom.Unramified.WeilGroup
import TauCeti.Analysis.Normed.Group.Int
import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IdentityComponent

/-!
# The local action on the dual group and L-homomorphisms at almost all places

Let `F` be a number field, and let the global Weil group `W_F` act on the dual group of a reductive
group over `F` through its map to the absolute Galois group. For a finite place `v`, an embedding
`j` of `Fˢ` in `(F_v)ˢ` gives the local Weil map `j.localWeilMap : W_{F_v} → W_F`, and the action of
`W_{F_v}` on the dual group is the restriction along this map. This file shows that for all but
finitely many `v` and every `j` the inertia group of `W_{F_v}` acts trivially on the dual group.

For the canonical homomorphism from `W_F` to the absolute Galois group, the places that are
unramified in the splitting field `E` of the absolute root datum have this property. At such a place
an element `w` of `W_{F_v}` acts as `Fr ^ deg w` for an arithmetic Frobenius element `Fr` in
`Gal(E/F)` at a prime above `v`. At a complex place the Weil group `ℂˣ` acts trivially.

Let `φ` be an L-homomorphism over `W_F` between the complex L-groups of two reductive groups. Then
for all but finitely many `v` and every `j`, the inertia group acts trivially on both dual groups
and the crossed cocycle of the restriction of `φ` is trivial on it. These are the conditions under
which `φ` maps the conjugacy classes over Frobenius in the unramified L-group of the first group at
`v` to those of the second, as in the statement of functoriality.

## Main results

In the namespace `TauCeti.AbsoluteRootData`:

* `range_inertiaToWeil_le_ker_pinnedAction_coordinate_comp_localWeilMap`: inertia acts trivially on
  the dual group at the places that are unramified in the splitting field.
* `exists_isArithFrobAt_pinnedAction_coordinate_localWeilMap_eq_zpow`: at these places the action on
  the dual group is given by a Frobenius element.
* `pinnedAction_coordinate_globalComplexWeilMap`: the Weil group at a complex place acts trivially.
* `eventually_range_inertiaToWeil_le_ker_pinnedAction_coordinate_comp_localWeilMap`:
  inertia acts trivially on the dual group at almost all places.

In the namespace `TauCeti.Langlands.LHom`:

* `eventually_range_inertiaToWeil_le_ker_coordinate_and_le_ker_cocycle_comap_localWeilMap`:
  L-homomorphisms between reductive groups at almost all places.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§2, 8 and 15.
-/

public section

open CategoryTheory Filter IsDedekindDomain NumberField TauCeti.ClassFieldTheory
  TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti

universe u

variable {F : Type} [Field F] [NumberField F] {f : GlobalWeilGroup F →* Field.absoluteGaloisGroup F}

namespace AbsoluteRootData

/-! ### The action of the local Weil groups on the dual group -/

section Action

variable {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : AbsoluteRootData G ι X Y)
  {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.Smooth R H] {r : ℕ} {p : Pinning R H r} {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction (D.base.dualGaloisAction (D.basedGaloisAction.comp
    (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _))))

/-- The global Weil group maps onto the Galois group of the splitting field. -/
theorem restrictSplittingField_comp_globalWeilToAbsoluteGaloisGroup_surjective :
    Function.Surjective (D.restrictSplittingField.comp
      (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _)) :=
  D.restrictSplittingField_surjective.comp (globalWeilToAbsoluteGaloisGroup_surjective F)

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
            D.restrictSplittingField_comp_globalWeilToAbsoluteGaloisGroup_surjective).coordinate
              Fr ^ (weilDegree _ w).toAdd := by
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

/-- **Inertia acts trivially on the dual group at almost all places.** Let `G` be a reductive group
over a number field `F` with an absolute root datum, and let `W_F` act on a pinned dual group of `G`
through a continuous homomorphism to the absolute Galois group. Then for all but finitely many
finite places `v` of `F` and every embedding `j` of `Fˢ` in `(F_v)ˢ`, the inertia group of `W_{F_v}`
acts trivially on the dual group, for the action restricted along the local Weil map of `j`. -/
theorem eventually_range_inertiaToWeil_le_ker_pinnedAction_coordinate_comp_localWeilMap
    {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData G ι X Y) {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
    {H : _root_.CommHopfAlgCat.{u} R} [Algebra.Smooth R H] {r : ℕ}
    {p : Pinning R H r} {N : p.torus.RootModel p.borel D.base.flip}
    (L : N.PinnedAction (D.base.dualGaloisAction (D.basedGaloisAction.comp f)))
    (hf : Continuous f) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      ∀ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
        (inertiaToWeil (v.adicCompletion F)).range ≤
          (L.coordinate.comp (j.localWeilMap : _ →* GlobalWeilGroup F)).ker :=
  MonoidHom.eventually_range_inertiaToWeil_le_ker_comp_localWeilMap _
    ((D.isOpen_ker_pinnedAction_coordinate L hf).mem_nhds (one_mem _))

end AbsoluteRootData

namespace Langlands.LHom

/-- **L-homomorphisms between reductive groups are unramified at almost all places.** Let `G₁` and
`G₂` be reductive groups over a number field `F`, and let `φ = (h, a)` be an L-homomorphism over the
global Weil group `W_F` between their L-groups, with coefficients in a normed domain `E` such as `ℂ`
(`NormSMulClass ℤ E`), admissible or not. Then for all but finitely many finite places `v` of `F`
and every embedding `j` of `Fˢ` in `(F_v)ˢ`, the inertia group of `W_{F_v}` acts trivially on the
two dual groups, and the crossed cocycle of the restriction of `φ` along the local Weil map of `j`
is trivial on it. -/
theorem eventually_range_inertiaToWeil_le_ker_coordinate_and_le_ker_cocycle_comap_localWeilMap
    {G₁ G₂ : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι₁ X₁ Y₁ ι₂ X₂ Y₂ : Type*} [AddCommGroup X₁]
    [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂] (D₁ : AbsoluteRootData G₁ ι₁ X₁ Y₁)
    (D₂ : AbsoluteRootData G₂ ι₂ X₂ Y₂) {E : Type u} [NormedCommRing E] [NormSMulClass ℤ E]
    [IsDomain E] {H₁ H₂ : _root_.CommHopfAlgCat.{u} E} [Algebra.Smooth E H₁]
    [Algebra.Smooth E H₂] {r₁ r₂ : ℕ} {p₁ : Pinning E H₁ r₁} {p₂ : Pinning E H₂ r₂}
    {N₁ : p₁.torus.RootModel p₁.borel D₁.base.flip}
    {N₂ : p₂.torus.RootModel p₂.borel D₂.base.flip}
    (L₁ : N₁.PinnedAction (D₁.base.dualGaloisAction (D₁.basedGaloisAction.comp f)))
    (L₂ : N₂.PinnedAction (D₂.base.dualGaloisAction (D₂.basedGaloisAction.comp f)))
    (φ : LHom L₁.coordinate L₂.coordinate) (hf : Continuous f) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      ∀ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
        (inertiaToWeil (v.adicCompletion F)).range ≤
            (L₁.coordinate.comp (j.localWeilMap : _ →* GlobalWeilGroup F)).ker ∧
          (inertiaToWeil (v.adicCompletion F)).range ≤
            (L₂.coordinate.comp (j.localWeilMap : _ →* GlobalWeilGroup F)).ker ∧
          (inertiaToWeil (v.adicCompletion F)).range ≤ (φ.comap j.localWeilMap).cocycle.ker := by
  have := charZero_of_normSMulClass_int E
  filter_upwards [
    D₁.eventually_range_inertiaToWeil_le_ker_pinnedAction_coordinate_comp_localWeilMap L₁ hf,
    D₂.eventually_range_inertiaToWeil_le_ker_pinnedAction_coordinate_comp_localWeilMap L₂ hf,
    φ.eventually_range_inertiaToWeil_le_ker_cocycle_comap_localWeilMap
      ((D₂.isOpen_ker_pinnedAction_coordinate L₂ hf).mem_nhds (one_mem _))] with v h₁ h₂ h j
  exact ⟨h₁ j, h₂ j, h j⟩

end Langlands.LHom

end TauCeti
