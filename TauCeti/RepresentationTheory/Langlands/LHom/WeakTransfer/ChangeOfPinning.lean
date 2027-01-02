/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.ChangeOfPinning
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.Basic

/-!
# Weak transfer does not depend on the choice of the pinned dual groups

The L-group of a reductive group is formed with a pinned dual group and a lift of the Galois action
on the dual based root datum. Two choices give isomorphic L-groups, and the isomorphisms give
bijections of the L-homomorphisms between two reductive groups
(`TauCeti.Langlands.LHom.changeOfPinning` and `TauCeti.Langlands.LHom.outerCongr`). They also give
bijections of the local classes at every place. This file shows that weak transfer and weak
functoriality along an L-homomorphism correspond to each other under these bijections.

As for L-homomorphisms, there are two forms. In the first one the based root data are given, and the
isomorphisms are pinned isomorphisms over equivalences of the root data. In the second one only the
outer actions are given, over an algebraically closed field of characteristic zero.

## Main definitions

* `TauCeti.Langlands.LGroup.LocalClasses.changeOfPinning`: the bijection of local classes given by
  a pinned isomorphism over an equivalence of root data.
* `TauCeti.Langlands.LGroup.LocalClasses.outerCongr`: the bijection of local classes given by an
  isomorphism under which the outer actions correspond.

## Main results

* `TauCeti.Langlands.LHom.isWeakTransfer_changeOfPinning_iff` and
  `TauCeti.Langlands.LHom.isWeaklyFunctorial_changeOfPinning_iff`: independence of the pinned
  groups and of the root data.
* `TauCeti.Langlands.LHom.isWeakTransfer_outerCongr_iff` and
  `TauCeti.Langlands.LHom.isWeaklyFunctorial_outerCongr_iff`: the same for given outer actions.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§2 and 15.
-/

public section

noncomputable section

open CategoryTheory TauCeti.SplitMaximalTorus.RootModel
open TauCeti.CommHopfAlgCat (outerAutCongr)

namespace TauCeti.Langlands

universe u

open LGroup (LocalClasses)

/-! ### Given root data -/

section ChangeOfPinning

variable {ι₁ X₁ Y₁ ι₁' X₁' Y₁' ι₂ X₂ Y₂ ι₂' X₂' Y₂' : Type*} [AddCommGroup X₁] [AddCommGroup Y₁]
  [AddCommGroup X₁'] [AddCommGroup Y₁'] [AddCommGroup X₂] [AddCommGroup Y₂] [AddCommGroup X₂']
  [AddCommGroup Y₂'] {E : Type u} [CommRing E] [IsDomain E] [CharZero E]
  {A A' B B' : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E A] [Algebra.Smooth E A]
  [Algebra.FiniteType E A'] [Algebra.Smooth E A'] [Algebra.FiniteType E B] [Algebra.Smooth E B]
  [Algebra.FiniteType E B'] [Algebra.Smooth E B'] {r s : ℕ} {p : Pinning E A r}
  {p' : Pinning E A' r} {q : Pinning E B s} {q' : Pinning E B' s} {W : Type*} [Group W]
  {P₁ : RootDatum ι₁ X₁ Y₁} {P₁' : RootDatum ι₁' X₁' Y₁'} {P₂ : RootDatum ι₂ X₂ Y₂}
  {P₂' : RootDatum ι₂' X₂' Y₂'} {b₁ : P₁.Base} {b₁' : P₁'.Base} {b₂ : P₂.Base} {b₂' : P₂'.Base}
  {M : p.torus.RootModel p.borel b₁} {M' : p'.torus.RootModel p'.borel b₁'}
  {N : q.torus.RootModel q.borel b₂} {N' : q'.torus.RootModel q'.borel b₂'} {g₁ : P₁.Equiv P₁'}
  {g₂ : P₂.Equiv P₂'} {e : A ≅ A'} {d : B ≅ B'} {a₁ : W →* b₁.basedAut} {a₁' : W →* b₁'.basedAut}
  {a₂ : W →* b₂.basedAut} {a₂' : W →* b₂'.basedAut}
  (he : M.IsPinnedIso M' g₁ e) (L : M.PinnedAction a₁) (L' : M'.PinnedAction a₁')
  (ha₁ : ∀ w, (a₁' w : P₁'.Aut) = g₁.autCongr (a₁ w : P₁.Aut))
  (hd : N.IsPinnedIso N' g₂ d) (K : N.PinnedAction a₂) (K' : N'.PinnedAction a₂')
  (ha₂ : ∀ w, (a₂' w : P₂'.Aut) = g₂.autCongr (a₂ w : P₂.Aut))

/-- **Change of pinning for local classes.** Let `G ≅ G'` be a pinned isomorphism over an
equivalence of root data that intertwines the based actions of `W`. It gives a bijection of the sets
of local classes for `G` and for `G'`. This is a case of
`TauCeti.Langlands.LGroup.LocalClasses.congr`, whose lemmas compute it. -/
abbrev LGroup.LocalClasses.changeOfPinning {W' : Type*} [Group W'] (ι : W' →* W) (I : Subgroup W')
    [I.Normal] (R : Type*) [CommRing R] [Algebra E R] :
    LocalClasses L.coordinate ι I R ≃ LocalClasses L'.coordinate ι I R :=
  LocalClasses.congr e fun w ↦ he.coordinate_hom_comp L L' (ha₁ (ι w))

namespace LHom

variable [TopologicalSpace E] [IsTopologicalSemiring E] [TopologicalSpace W] {P : Type*}
  {Wl : P → Type*} [∀ v, Group (Wl v)] [∀ v, TopologicalSpace (Wl v)] {ι : ∀ v, Wl v →ₜ* W}
  {I : ∀ v, Subgroup (Wl v)} [∀ v, (I v).Normal] {φ : LHom L.coordinate K.coordinate}

/-- **Weak transfer does not depend on the choice of the pinned groups and the root data**: weak
transfer along `φ` is weak transfer along the L-homomorphism that corresponds to `φ` for the other
choices, if the classes are transported accordingly. -/
theorem isWeakTransfer_changeOfPinning_iff
    {c : ∀ v, LocalClasses L.coordinate (ι v : Wl v →* W) (I v) E}
    {c' : ∀ v, LocalClasses K.coordinate (ι v : Wl v →* W) (I v) E} :
    (changeOfPinning he L L' ha₁ hd K K' ha₂ φ).IsWeakTransfer ι I
        (fun v ↦ .changeOfPinning he L L' ha₁ (ι v : Wl v →* W) (I v) E (c v))
        (fun v ↦ .changeOfPinning hd K K' ha₂ (ι v : Wl v →* W) (I v) E (c' v)) ↔
      φ.IsWeakTransfer ι I c c' := by
  rw [changeOfPinning_eq_congr]
  exact isWeakTransfer_congr_iff ..

/-- **Weak functoriality does not depend on the choice of the pinned groups and the root data.** -/
theorem isWeaklyFunctorial_changeOfPinning_iff
    {𝒜 : Set (∀ v, LocalClasses L.coordinate (ι v : Wl v →* W) (I v) E)}
    {ℬ : Set (∀ v, LocalClasses K.coordinate (ι v : Wl v →* W) (I v) E)} :
    (changeOfPinning he L L' ha₁ hd K K' ha₂ φ).IsWeaklyFunctorial ι I
        ((fun c v ↦ .changeOfPinning he L L' ha₁ (ι v : Wl v →* W) (I v) E (c v)) '' 𝒜)
        ((fun c v ↦ .changeOfPinning hd K K' ha₂ (ι v : Wl v →* W) (I v) E (c v)) '' ℬ) ↔
      φ.IsWeaklyFunctorial ι I 𝒜 ℬ := by
  rw [changeOfPinning_eq_congr]
  exact isWeaklyFunctorial_congr_iff ..

end LHom

end ChangeOfPinning

/-! ### Given outer actions -/

section OuterAction

variable {E : Type u} [Field E] [IsAlgClosed E] [CharZero E]
  {A A' B B' : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E A] [Algebra.Smooth E A]
  [Algebra.FiniteType E A'] [Algebra.Smooth E A'] [Algebra.FiniteType E B] [Algebra.Smooth E B]
  [Algebra.FiniteType E B'] [Algebra.Smooth E B'] {r s : ℕ} {P : Pinning E A r}
  {P' : Pinning E A' r} {Q : Pinning E B s} {Q' : Pinning E B' s} {W : Type*} [Group W]
  {σ : W →* Aut A} {σ' : W →* Aut A'} {τ : W →* Aut B} {τ' : W →* Aut B'}
  (hσ : ∀ w, σ w ∈ P.pinnedAut) (hσ' : ∀ w, σ' w ∈ P'.pinnedAut) (e : A ≅ A')
  (he : ∀ w, outerAutCongr e (QuotientGroup.mk (σ w)) = QuotientGroup.mk (σ' w))
  (hτ : ∀ w, τ w ∈ Q.pinnedAut) (hτ' : ∀ w, τ' w ∈ Q'.pinnedAut) (d : B ≅ B')
  (hd : ∀ w, outerAutCongr d (QuotientGroup.mk (τ w)) = QuotientGroup.mk (τ' w))

/-- **Local classes depend only on the outer action.** Let `W` act on `G` and `G'` by pinned
automorphisms, and let `e` be an isomorphism under which the outer actions correspond. Its pinned
representative gives this bijection of the sets of local classes. This is a case of
`TauCeti.Langlands.LGroup.LocalClasses.congr`, whose lemmas compute it. -/
abbrev LGroup.LocalClasses.outerCongr {W' : Type*} [Group W'] (ι : W' →* W) (I : Subgroup W')
    [I.Normal] (R : Type*) [CommRing R] [Algebra E R] :
    LocalClasses σ ι I R ≃ LocalClasses σ' ι I R :=
  LocalClasses.congr (P.pinnedIso P' e) fun w ↦
    Pinning.hom_comp_pinnedIso_hom (hσ (ι w)) (hσ' (ι w)) (he (ι w))

namespace LHom

variable [TopologicalSpace E] [IsTopologicalSemiring E] [TopologicalSpace W] {Pl : Type*}
  {Wl : Pl → Type*} [∀ v, Group (Wl v)] [∀ v, TopologicalSpace (Wl v)] {ι : ∀ v, Wl v →ₜ* W}
  {I : ∀ v, Subgroup (Wl v)} [∀ v, (I v).Normal] {φ : LHom σ τ}

/-- **Weak transfer depends only on the outer actions**: it corresponds to weak transfer for two
other groups under isomorphisms that carry the outer actions of `W` to each other. -/
theorem isWeakTransfer_outerCongr_iff {c : ∀ v, LocalClasses σ (ι v : Wl v →* W) (I v) E}
    {c' : ∀ v, LocalClasses τ (ι v : Wl v →* W) (I v) E} :
    (outerCongr hσ hσ' e he hτ hτ' d hd φ).IsWeakTransfer ι I
        (fun v ↦ .outerCongr hσ hσ' e he (ι v : Wl v →* W) (I v) E (c v))
        (fun v ↦ .outerCongr hτ hτ' d hd (ι v : Wl v →* W) (I v) E (c' v)) ↔
      φ.IsWeakTransfer ι I c c' := by
  rw [outerCongr_eq_congr]
  exact isWeakTransfer_congr_iff ..

/-- **Weak functoriality depends only on the outer actions.** -/
theorem isWeaklyFunctorial_outerCongr_iff
    {𝒜 : Set (∀ v, LocalClasses σ (ι v : Wl v →* W) (I v) E)}
    {ℬ : Set (∀ v, LocalClasses τ (ι v : Wl v →* W) (I v) E)} :
    (outerCongr hσ hσ' e he hτ hτ' d hd φ).IsWeaklyFunctorial ι I
        ((fun c v ↦ .outerCongr hσ hσ' e he (ι v : Wl v →* W) (I v) E (c v)) '' 𝒜)
        ((fun c v ↦ .outerCongr hτ hτ' d hd (ι v : Wl v →* W) (I v) E (c v)) '' ℬ) ↔
      φ.IsWeaklyFunctorial ι I 𝒜 ℬ := by
  rw [outerCongr_eq_congr]
  exact isWeaklyFunctorial_congr_iff ..

end LHom

end OuterAction

end TauCeti.Langlands
