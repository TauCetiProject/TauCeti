/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.OuterAction
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.AtPlace

/-!
# Local classes of an L-group do not depend on the choice of the pinned dual group

The L-group of a reductive group is formed with a pinned dual group and a lift of the Galois action
on the dual based root datum. Two choices give isomorphic L-groups
(`TauCeti.Langlands.LGroup.changeOfPinning` and `TauCeti.Langlands.LGroup.outerCongr`). This file
gives the corresponding bijections of the sets of local classes at a place. They are cases of
`TauCeti.Langlands.LGroup.LocalClasses.congr`, by
`TauCeti.Langlands.LGroup.LocalClasses.changeOfPinning_eq_congr` and
`TauCeti.Langlands.LGroup.LocalClasses.outerCongr_eq_congr`.

## Main definitions

* `TauCeti.Langlands.LGroup.LocalClasses.changeOfPinning`: the bijection given by a pinned
  isomorphism over an equivalence of root data.
* `TauCeti.Langlands.LGroup.LocalClasses.outerCongr`: the bijection given by an isomorphism under
  which the outer actions correspond.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§2, 6 and 8.
-/

public section

noncomputable section

open CategoryTheory TauCeti.SplitMaximalTorus.RootModel
open TauCeti.CommHopfAlgCat (outerAutCongr)

namespace TauCeti.Langlands.LGroup

universe u

section ChangeOfPinning

variable {ι₁ X₁ Y₁ ι₁' X₁' Y₁' : Type*} [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₁']
  [AddCommGroup Y₁'] {E : Type u} [CommRing E] [IsDomain E] [CharZero E]
  {A A' : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E A] [Algebra.Smooth E A]
  [Algebra.FiniteType E A'] [Algebra.Smooth E A'] {r : ℕ} {p : Pinning E A r} {p' : Pinning E A' r}
  {W : Type*} [Group W] {P₁ : RootDatum ι₁ X₁ Y₁} {P₁' : RootDatum ι₁' X₁' Y₁'} {b₁ : P₁.Base}
  {b₁' : P₁'.Base} {M : p.torus.RootModel p.borel b₁} {M' : p'.torus.RootModel p'.borel b₁'}
  {g₁ : P₁.Equiv P₁'} {e : A ≅ A'} {a₁ : W →* b₁.basedAut} {a₁' : W →* b₁'.basedAut}
  (he : M.IsPinnedIso M' g₁ e) (L : M.PinnedAction a₁) (L' : M'.PinnedAction a₁')
  (ha₁ : ∀ w, (a₁' w : P₁'.Aut) = g₁.autCongr (a₁ w : P₁.Aut))

/-- **Change of pinning for local classes.** Let `G ≅ G'` be a pinned isomorphism over an
equivalence of root data that intertwines the based actions of `W`. It gives a bijection of the sets
of local classes for `G` and for `G'`. -/
def LocalClasses.changeOfPinning {W' : Type*} [Group W'] (ι : W' →* W) (I : Subgroup W')
    [I.Normal] (R : Type*) [CommRing R] [Algebra E R] :
    LocalClasses L.coordinate ι I R ≃ LocalClasses L'.coordinate ι I R :=
  LocalClasses.congr e fun w ↦ he.coordinate_hom_comp L L' (ha₁ (ι w))

/-- The bijection for a change of pinning is a case of
`TauCeti.Langlands.LGroup.LocalClasses.congr`, whose lemmas compute it. -/
theorem LocalClasses.changeOfPinning_eq_congr {W' : Type*} [Group W'] (ι : W' →* W)
    (I : Subgroup W') [I.Normal] (R : Type*) [CommRing R] [Algebra E R] :
    LocalClasses.changeOfPinning he L L' ha₁ ι I R =
      LocalClasses.congr e fun w ↦ he.coordinate_hom_comp L L' (ha₁ (ι w)) :=
  (rfl)

end ChangeOfPinning

section OuterAction

variable {E : Type u} [Field E] [IsAlgClosed E] [CharZero E] {A A' : _root_.CommHopfAlgCat.{u} E}
  [Algebra.FiniteType E A] [Algebra.Smooth E A] [Algebra.FiniteType E A'] [Algebra.Smooth E A']
  {r : ℕ} {P : Pinning E A r} {P' : Pinning E A' r} {W : Type*} [Group W] {σ : W →* Aut A}
  {σ' : W →* Aut A'} (hσ : ∀ w, σ w ∈ P.pinnedAut) (hσ' : ∀ w, σ' w ∈ P'.pinnedAut) (e : A ≅ A')
  (he : ∀ w, outerAutCongr e (QuotientGroup.mk (σ w)) = QuotientGroup.mk (σ' w))

/-- **Local classes depend only on the outer action.** Let `W` act on `G` and `G'` by pinned
automorphisms, and let `e` be an isomorphism under which the outer actions correspond. Its pinned
representative gives this bijection of the sets of local classes. -/
def LocalClasses.outerCongr {W' : Type*} [Group W'] (ι : W' →* W) (I : Subgroup W')
    [I.Normal] (R : Type*) [CommRing R] [Algebra E R] :
    LocalClasses σ ι I R ≃ LocalClasses σ' ι I R :=
  LocalClasses.congr (P.pinnedIso P' e) fun w ↦
    Pinning.hom_comp_pinnedIso_hom (hσ (ι w)) (hσ' (ι w)) (he (ι w))

/-- The bijection for corresponding outer actions is a case of
`TauCeti.Langlands.LGroup.LocalClasses.congr`, whose lemmas compute it. -/
theorem LocalClasses.outerCongr_eq_congr {W' : Type*} [Group W'] (ι : W' →* W) (I : Subgroup W')
    [I.Normal] (R : Type*) [CommRing R] [Algebra E R] :
    LocalClasses.outerCongr hσ hσ' e he ι I R = LocalClasses.congr (P.pinnedIso P' e) fun w ↦
      Pinning.hom_comp_pinnedIso_hom (hσ (ι w)) (hσ' (ι w)) (he (ι w)) :=
  (rfl)

end OuterAction

end TauCeti.Langlands.LGroup
