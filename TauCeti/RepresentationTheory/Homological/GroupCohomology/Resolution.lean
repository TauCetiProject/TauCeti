/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.Ext.Projective.Resolution

/-!
# Group cohomology from a projective resolution, through a comparison map

For a projective resolution `P` of the trivial representation `k` of `G`, Mathlib's
`groupCohomologyIso A n P : Hⁿ(G, A) ≅ Hⁿ(Hom(P, A))` is defined through `Ext`. This file makes its
inverse explicit: given a chain map `φ` from the bar resolution of `G` to `P` lying over the
identity of `k`, it is the map induced on cohomology by

`Hom(P, A) ⟶ Hom(bar, A) ≅ Fun(Gⁿ, A)`,

precomposition with `φ` followed by the identification of `Hom(bar, A)` with the inhomogeneous
cochains. This is how an explicit comparison map computes a cohomology isomorphism that Mathlib
constructs abstractly, such as Shapiro's isomorphism or the periodicity isomorphism of a finite
cyclic group.

The explicit form also shows that `groupCohomologyIso A n P` is natural in the coefficients `A`:
it carries Mathlib's map `groupCohomology.map (MonoidHom.id G) φ n` induced by `φ : A ⟶ B` to the
map on the cohomology of `Hom(P, -)` given by postcomposition with `φ`. The comparison is natural
already on cochains, so it is a morphism between the short exact sequences of cochain complexes
that a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of representations induces on `Hom(P, -)` and on
the inhomogeneous cochains. Hence `groupCohomologyIso` also carries Mathlib's connecting map
`groupCohomology.δ : Hⁱ(G, X₃) ⟶ Hʲ(G, X₁)` to the connecting map of the long exact cohomology
sequence of `Hom(P, -)`: the identification respects the long exact sequences.

## Main results

* `TauCeti.Rep.groupCohomologyIso_inv_eq_homologyMap`: the inverse of `groupCohomologyIso A n P` is
  the map on cohomology induced by a comparison map from the bar resolution to `P`.
* `Rep.groupCohomologyIso_barResolution_inv`: for the bar resolution, the inverse is induced
  by the inhomogeneous cochain comparison.
* `TauCeti.Rep.inhomogeneousCochainsIso_inv_naturality`: the identification of `Hom(bar, A)` with
  the inhomogeneous cochains is natural in `A`.
* `TauCeti.Rep.linearYonedaObjToInhomogeneousCochains`: the comparison `Hom(P, A) ⟶ Fun(G^•, A)`, a
  natural quasi-isomorphism.
* `TauCeti.Rep.groupCohomologyIso_hom_naturality`, `TauCeti.Rep.groupCohomologyIso_inv_naturality`:
  `groupCohomologyIso A n P` is natural in `A`.
* `TauCeti.Rep.δ_comp_groupCohomologyIso_inv`,
  `TauCeti.Rep.groupCohomology_δ_comp_groupCohomologyIso_hom`: `groupCohomologyIso` intertwines
  the connecting maps of the two long exact cohomology sequences.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter I, §7 (comparison of projective resolutions).
-/

public section

open CategoryTheory

namespace TauCeti.Rep

universe u

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)

/-- **Group cohomology from a projective resolution, through a comparison map.** For a projective
resolution `P` of the trivial representation `k` and a chain map `φ` from the bar resolution to `P`
lying over the identity of `k`, the inverse of `groupCohomologyIso A n P` is the map on cohomology
induced by precomposition with `φ`, followed by the identification of `Hom(bar, A)` with the
inhomogeneous cochains. -/
theorem groupCohomologyIso_inv_eq_homologyMap (P : ProjectiveResolution (Rep.trivial k G k))
    (φ : (Rep.barResolution k G).complex ⟶ P.complex)
    (comm : φ.f 0 ≫ P.π.f 0 = (Rep.barResolution k G).π.f 0) (n : ℕ) :
    (groupCohomologyIso A n P).inv = HomologicalComplex.homologyMap
      ((HomologicalComplex.unopFunctor _ _).map
        ((((linearYoneda k (Rep k G)).obj A).rightOp.mapHomologicalComplex _).map φ).op ≫
        (groupCohomology.inhomogeneousCochainsIso A).inv) n := by
  have hext := ProjectiveResolution.extIsoHomologyLinearYonedaObj_hom_comp_homologyMap (k := k)
    (Rep.barResolution k G) P φ comm n (Y := A)
  have hinhom : (isoOfQuasiIsoAt
      (HomotopyEquiv.ofIso (groupCohomology.inhomogeneousCochainsIso A)).hom n).inv =
      HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).inv n :=
    Iso.inv_ext ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      ((congrArg (HomologicalComplex.homologyMap · n)
        (groupCohomology.inhomogeneousCochainsIso A).hom_inv_id).trans
        (HomologicalComplex.homologyMap_id _ n)))
  -- `groupCohomologyIso` is `groupCohomologyIsoExt` followed by the `Ext` computation from `P`,
  -- and the inverse of `groupCohomologyIsoExt` is the `Ext` computation from the bar resolution
  -- followed by the inverse of the inhomogeneous cochain isomorphism.
  have h₁ : (groupCohomologyIso A n P).inv = _ := Iso.trans_inv _ _
  have h₂ : (groupCohomologyIsoExt A n).inv =
      ((Rep.barResolution k G).extIsoHomologyLinearYonedaObj (R := k) A n).hom ≫
        (isoOfQuasiIsoAt
          (HomotopyEquiv.ofIso (groupCohomology.inhomogeneousCochainsIso A)).hom n).inv :=
    (rfl)
  rw [h₁, h₂, hinhom, ← hext]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Iso.inv_hom_id_assoc _ _).trans
    (HomologicalComplex.homologyMap_comp _ _ n).symm)

/-- For the bar resolution, the inverse group cohomology isomorphism is induced by the inverse
of the inhomogeneous cochain isomorphism. -/
theorem _root_.Rep.groupCohomologyIso_barResolution_inv (n : ℕ) :
    (groupCohomologyIso A n (Rep.barResolution k G)).inv =
      HomologicalComplex.homologyMap (groupCohomology.inhomogeneousCochainsIso A).inv n := by
  let X : ChainComplex (Rep.{u} k G) ℕ := Rep.barComplex k G
  let e := (groupCohomology.inhomogeneousCochainsIso A).inv
  have h₀ : HomologicalComplex.Hom.f (𝟙 X) 0 ≫ (Rep.barResolution k G).π.f 0 =
      (Rep.barResolution k G).π.f 0 := Category.id_comp _
  have hid := ChainComplex.homologyMap_linearYonedaFunctor_map_id k A X n
  exact (groupCohomologyIso_inv_eq_homologyMap A (Rep.barResolution k G) (𝟙 X) h₀ n).trans
    ((HomologicalComplex.homologyMap_comp _ e n).trans
      ((congrArg (· ≫ HomologicalComplex.homologyMap e n) hid).trans (Category.id_comp _)))

variable {A} in
/-- The identification of the inhomogeneous cochains with `Hom(bar, -)` is natural in the
coefficients: postcomposing a cochain on the bar resolution with `φ : A ⟶ B` corresponds to
applying `φ` to the values of an inhomogeneous cochain, Mathlib's
`groupCohomology.cochainsMap (MonoidHom.id G) φ`. -/
@[reassoc]
theorem inhomogeneousCochainsIso_inv_naturality {B : Rep.{u} k G} (φ : A ⟶ B) :
    (groupCohomology.inhomogeneousCochainsIso A).inv ≫
        groupCohomology.cochainsMap (MonoidHom.id G) φ =
      (Rep.barComplex k G).linearYonedaObjMap k φ ≫
        (groupCohomology.inhomogeneousCochainsIso B).inv := by
  ext i (g : (Rep.barComplex k G).X i ⟶ A) x
  -- The inverse of `inhomogeneousCochainsIso` is `Rep.freeLiftLEquiv`, evaluation on basis
  -- elements, and Mathlib's `cochainsMap` applies `φ` to values, so both sides evaluate `g ≫ φ`
  -- on the basis element of `x`; the left side does so by definition. The isomorphism is built by
  -- `isoOfComponents` between complexes whose shapes `up ℕ` and `(down ℕ).symm` agree only by
  -- unfolding, so its simp lemmas do not fire on these components.
  exact congrArg (fun c ↦ ((groupCohomology.inhomogeneousCochainsIso B).inv.f i).hom c x)
    ((Rep.barComplex k G).linearYonedaObjMap_f_hom_apply k φ i g).symm

variable {A} in
/-- The comparison `Hom(P, -) ⟶ Hom(bar, -) ≅ Fun(G^•, -)` of cochain complexes, precomposition
with the comparison map `ProjectiveResolution.lift` from the bar resolution to `P` followed by the
identification with the inhomogeneous cochains, is natural in the coefficients: it commutes with
postcomposition by `φ : A ⟶ B` and with Mathlib's `groupCohomology.cochainsMap (MonoidHom.id G) φ`.
-/
@[reassoc]
theorem linearYonedaFunctor_map_lift_comp_inhomogeneousCochainsIso_inv_naturality
    {B : Rep.{u} k G} (φ : A ⟶ B) (P : ProjectiveResolution (Rep.trivial k G k)) :
    P.complex.linearYonedaObjMap k φ ≫
        (TauCeti.ChainComplex.linearYonedaFunctor k B).map
          (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P).op ≫
        (groupCohomology.inhomogeneousCochainsIso B).inv =
      ((TauCeti.ChainComplex.linearYonedaFunctor k A).map
          (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P).op ≫
        (groupCohomology.inhomogeneousCochainsIso A).inv) ≫
        groupCohomology.cochainsMap (MonoidHom.id G) φ :=
  -- Postcomposition with `φ` commutes with precomposition with the comparison map from the bar
  -- resolution to `P`, and then with the identification of `Hom(bar, -)` with the inhomogeneous
  -- cochains.
  (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map_assoc k
    (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P) φ
    (groupCohomology.inhomogeneousCochainsIso B).inv).trans <|
  (congrArg (_ ≫ ·) (inhomogeneousCochainsIso_inv_naturality φ).symm).trans
    (Category.assoc _ _ _).symm

/-- **The comparison of a projective resolution with the inhomogeneous cochains.** For a projective
resolution `P` of the trivial representation `k`, it is the cochain map
`Hom(P, A) ⟶ Hom(bar, A) ≅ Fun(G^•, A)`, precomposition with the comparison map from the bar
resolution to `P` followed by the identification with the inhomogeneous cochains. -/
noncomputable def linearYonedaObjToInhomogeneousCochains
    (P : ProjectiveResolution (Rep.trivial k G k)) :
    P.complex.linearYonedaObj k A ⟶ groupCohomology.inhomogeneousCochains A :=
  (TauCeti.ChainComplex.linearYonedaFunctor k A).map
      (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P).op ≫
    (groupCohomology.inhomogeneousCochainsIso A).inv

variable {A} in
/-- The comparison `Hom(P, A) ⟶ Fun(G^•, A)` is natural in the coefficients `A`. -/
@[reassoc]
theorem linearYonedaObjToInhomogeneousCochains_naturality {B : Rep.{u} k G} (φ : A ⟶ B)
    (P : ProjectiveResolution (Rep.trivial k G k)) :
    P.complex.linearYonedaObjMap k φ ≫ linearYonedaObjToInhomogeneousCochains B P =
      linearYonedaObjToInhomogeneousCochains A P ≫
        groupCohomology.cochainsMap (MonoidHom.id G) φ :=
  linearYonedaFunctor_map_lift_comp_inhomogeneousCochainsIso_inv_naturality φ P

/-- The comparison `Hom(P, A) ⟶ Fun(G^•, A)` is a quasi-isomorphism: the comparison map from the
bar resolution to `P` is a homotopy equivalence. -/
instance quasiIso_linearYonedaObjToInhomogeneousCochains
    (P : ProjectiveResolution (Rep.trivial k G k)) :
    QuasiIso (linearYonedaObjToInhomogeneousCochains A P) := by
  have h := homotopyEquivalences_le_quasiIso _ _ _
    (TauCeti.ChainComplex.homotopyEquivalences_linearYonedaFunctor_map k A
      ⟨ProjectiveResolution.homotopyEquiv (Rep.barResolution k G) P, rfl⟩)
  have h' : QuasiIso (groupCohomology.inhomogeneousCochainsIso A).inv := inferInstance
  exact quasiIso_comp (hφ := h) (hφ' := h')

variable {A} in
/-- **Group cohomology from a projective resolution is natural in the coefficients**, inverse
form: for a morphism `φ : A ⟶ B` of representations and a projective resolution `P` of the trivial
representation `k`, the inverses of the identifications `groupCohomologyIso` carry the map on the
cohomology of `Hom(P, -)` given by postcomposition with `φ` to Mathlib's map
`groupCohomology.map (MonoidHom.id G) φ n`. -/
@[reassoc]
theorem groupCohomologyIso_inv_naturality {B : Rep.{u} k G} (φ : A ⟶ B)
    (P : ProjectiveResolution (Rep.trivial k G k)) (n : ℕ) :
    HomologicalComplex.homologyMap (P.complex.linearYonedaObjMap k φ) n ≫
        (groupCohomologyIso B n P).inv =
      (groupCohomologyIso A n P).inv ≫ groupCohomology.map (MonoidHom.id G) φ n := by
  have hβ := (ProjectiveResolution.lift_commutes_zero (𝟙 _) (Rep.barResolution k G) P).trans
    (Category.comp_id _)
  rw [groupCohomologyIso_inv_eq_homologyMap A P _ hβ,
    groupCohomologyIso_inv_eq_homologyMap B P _ hβ]
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n)
      (linearYonedaFunctor_map_lift_comp_inhomogeneousCochainsIso_inv_naturality φ P)).trans
      (HomologicalComplex.homologyMap_comp _ _ n))

variable {A} in
/-- **Group cohomology from a projective resolution is natural in the coefficients**: for a
morphism `φ : A ⟶ B` of representations and a projective resolution `P` of the trivial
representation `k`, the identifications `groupCohomologyIso` carry Mathlib's map
`groupCohomology.map (MonoidHom.id G) φ n : Hⁿ(G, A) ⟶ Hⁿ(G, B)` to the map on the cohomology of
`Hom(P, -)` given by postcomposition with `φ`. -/
@[reassoc]
theorem groupCohomologyIso_hom_naturality {B : Rep.{u} k G} (φ : A ⟶ B)
    (P : ProjectiveResolution (Rep.trivial k G k)) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) φ n ≫ (groupCohomologyIso B n P).hom =
      (groupCohomologyIso A n P).hom ≫
        HomologicalComplex.homologyMap (P.complex.linearYonedaObjMap k φ) n := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    groupCohomologyIso_inv_naturality]

section LongExactSequence

variable {X : ShortComplex (Rep.{u} k G)} (hX : X.ShortExact)
  (P : ProjectiveResolution (Rep.trivial k G k))

/-- **Group cohomology from a projective resolution respects the long exact sequences**, inverse
form: for a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of representations and a projective
resolution `P` of the trivial representation `k`, the inverses of the identifications
`groupCohomologyIso` carry the connecting map `Hⁱ(Hom(P, X₃)) ⟶ Hʲ(Hom(P, X₁))` of the short exact
sequence of cochain complexes `Hom(P, X₁) ⟶ Hom(P, X₂) ⟶ Hom(P, X₃)` to Mathlib's connecting map
`groupCohomology.δ hX i j hij`. -/
@[reassoc]
theorem δ_comp_groupCohomologyIso_inv (i j : ℕ) (hij : i + 1 = j) :
    (P.complex.shortExact_map_linearYonedaObjFunctor k hX).δ i j hij ≫
        (groupCohomologyIso X.X₁ j P).inv =
      (groupCohomologyIso X.X₃ i P).inv ≫ groupCohomology.δ hX i j hij := by
  have hβ := (ProjectiveResolution.lift_commutes_zero (𝟙 _) (Rep.barResolution k G) P).trans
    (Category.comp_id _)
  -- The comparison maps of cochains form a morphism from the short exact sequence of the
  -- `Hom(P, Xᵢ)` to that of the inhomogeneous cochains of the `Xᵢ`, and Mathlib's
  -- `groupCohomology.δ` is the connecting map of the latter. The components of `ψ` are the
  -- cochain maps of `groupCohomologyIso_inv_eq_homologyMap`, written with `linearYonedaFunctor`.
  let ψ : X.map (P.complex.linearYonedaObjFunctor k) ⟶
      X.map (groupCohomology.cochainsFunctor k G) :=
    { τ₁ := (TauCeti.ChainComplex.linearYonedaFunctor k X.X₁).map
          (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P).op ≫
        (groupCohomology.inhomogeneousCochainsIso X.X₁).inv
      τ₂ := (TauCeti.ChainComplex.linearYonedaFunctor k X.X₂).map
          (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P).op ≫
        (groupCohomology.inhomogeneousCochainsIso X.X₂).inv
      τ₃ := (TauCeti.ChainComplex.linearYonedaFunctor k X.X₃).map
          (ProjectiveResolution.lift (𝟙 _) (Rep.barResolution k G) P).op ≫
        (groupCohomology.inhomogeneousCochainsIso X.X₃).inv
      comm₁₂ :=
        (linearYonedaFunctor_map_lift_comp_inhomogeneousCochainsIso_inv_naturality X.f P).symm
      comm₂₃ :=
        (linearYonedaFunctor_map_lift_comp_inhomogeneousCochainsIso_inv_naturality X.g P).symm }
  rw [groupCohomologyIso_inv_eq_homologyMap X.X₁ P _ hβ,
    groupCohomologyIso_inv_eq_homologyMap X.X₃ P _ hβ]
  exact HomologicalComplex.HomologySequence.δ_naturality ψ _ _ i j hij

/-- **Group cohomology from a projective resolution respects the long exact sequences**: for a
short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of representations and a projective resolution `P` of
the trivial representation `k`, the identifications `groupCohomologyIso` carry Mathlib's
connecting map `groupCohomology.δ hX i j hij` to the connecting map
`Hⁱ(Hom(P, X₃)) ⟶ Hʲ(Hom(P, X₁))` of the short exact sequence of cochain complexes
`Hom(P, X₁) ⟶ Hom(P, X₂) ⟶ Hom(P, X₃)`. -/
@[reassoc]
theorem groupCohomology_δ_comp_groupCohomologyIso_hom (i j : ℕ) (hij : i + 1 = j) :
    groupCohomology.δ hX i j hij ≫ (groupCohomologyIso X.X₁ j P).hom =
      (groupCohomologyIso X.X₃ i P).hom ≫
        (P.complex.shortExact_map_linearYonedaObjFunctor k hX).δ i j hij :=
  -- Proved in term mode: `rw` cannot rewrite the goal, in which the hypothesis `i + 1 = j` is the
  -- relation `(ComplexShape.up ℕ).Rel i j` of the cochain complexes only by unfolding.
  (Iso.inv_comp_eq _).1 <|
    (((Iso.comp_inv_eq _).1 (δ_comp_groupCohomologyIso_inv hX P i j hij)).trans
      (Category.assoc _ _ _)).symm

end LongExactSequence

end TauCeti.Rep
