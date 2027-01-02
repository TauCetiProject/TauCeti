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

## Main results

* `TauCeti.Langlands.LGroup.LocalClasses.changeOfPinning_eq` and
  `TauCeti.Langlands.LGroup.LocalClasses.outerCongr_eq`: the first bijection depends only on the
  equivalence of root data, and the second only on the isomorphism up to inner automorphisms.
* `TauCeti.Langlands.LGroup.LocalClasses.changeOfPinning_trans` and
  `TauCeti.Langlands.LGroup.LocalClasses.outerCongr_trans`: the bijections compose.
* `TauCeti.Langlands.LGroup.LocalClasses.changeOfPinning_eq_outerCongr`: the first bijection is a
  case of the second.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§2, 6 and 8.
-/

public section

noncomputable section

open CategoryTheory TauCeti.SplitMaximalTorus.RootModel
open TauCeti.CommHopfAlgCat (outerAutCongr outerAutCongr_mk outerAutCongr_refl outerAutCongr_symm
  outerAutCongr_trans)

namespace TauCeti.Langlands.LGroup

universe u

section ChangeOfPinning

variable {ι₁ X₁ Y₁ ι₁' X₁' Y₁' ι₁'' X₁'' Y₁'' : Type*} [AddCommGroup X₁] [AddCommGroup Y₁]
  [AddCommGroup X₁'] [AddCommGroup Y₁'] [AddCommGroup X₁''] [AddCommGroup Y₁''] {E : Type u}
  [CommRing E] [IsDomain E] [CharZero E] {A A' A'' : _root_.CommHopfAlgCat.{u} E}
  [Algebra.FiniteType E A] [Algebra.Smooth E A] [Algebra.FiniteType E A'] [Algebra.Smooth E A']
  [Algebra.FiniteType E A''] [Algebra.Smooth E A''] {r : ℕ} {p : Pinning E A r}
  {p' : Pinning E A' r} {p'' : Pinning E A'' r} {W : Type*} [Group W] {P₁ : RootDatum ι₁ X₁ Y₁}
  {P₁' : RootDatum ι₁' X₁' Y₁'} {P₁'' : RootDatum ι₁'' X₁'' Y₁''} {b₁ : P₁.Base} {b₁' : P₁'.Base}
  {b₁'' : P₁''.Base} {M : p.torus.RootModel p.borel b₁} {M' : p'.torus.RootModel p'.borel b₁'}
  {M'' : p''.torus.RootModel p''.borel b₁''} {g₁ : P₁.Equiv P₁'} {g₁' : P₁'.Equiv P₁''} {e : A ≅ A'}
  {e' : A' ≅ A''} {a₁ : W →* b₁.basedAut} {a₁' : W →* b₁'.basedAut} {a₁'' : W →* b₁''.basedAut}
  (he : M.IsPinnedIso M' g₁ e) (he' : M'.IsPinnedIso M'' g₁' e') (L : M.PinnedAction a₁)
  (L' : M'.PinnedAction a₁') (L'' : M''.PinnedAction a₁'')
  (ha₁ : ∀ w, (a₁' w : P₁'.Aut) = g₁.autCongr (a₁ w : P₁.Aut))
  (ha₁' : ∀ w, (a₁'' w : P₁''.Aut) = g₁'.autCongr (a₁' w : P₁'.Aut)) {W' : Type*} [Group W']
  (ι : W' →* W) (I : Subgroup W') [I.Normal] (R : Type*) [CommRing R] [Algebra E R]

/-- **Change of pinning for local classes.** Let `G ≅ G'` be a pinned isomorphism over an
equivalence of root data that intertwines the based actions of `W`. It gives a bijection of the sets
of local classes for `G` and for `G'`. -/
def LocalClasses.changeOfPinning :
    LocalClasses L.coordinate ι I R ≃ LocalClasses L'.coordinate ι I R :=
  LocalClasses.congr e fun w ↦ he.coordinate_hom_comp L L' (ha₁ (ι w))

/-- The bijection for a change of pinning is the transport along the pinned isomorphism. So the
results on `TauCeti.Langlands.LGroup.LocalClasses.congr` apply to it. -/
theorem LocalClasses.changeOfPinning_eq_congr : LocalClasses.changeOfPinning he L L' ha₁ ι I R =
    LocalClasses.congr e fun w ↦ he.coordinate_hom_comp L L' (ha₁ (ι w)) :=
  (rfl)

variable {ι I R}

@[simp]
theorem LocalClasses.mem_changeOfPinning_iff (c : LocalClasses L.coordinate ι I R)
    {h' : I ≤ (L'.coordinate.comp ι).ker}
    {x : ConjClass (unramifiedAction L'.coordinate ι I h') R} :
    x ∈ LocalClasses.changeOfPinning he L L' ha₁ ι I R c h' ↔
      (ConjClass.unramifiedCongr e (fun w ↦ he.coordinate_hom_comp L L' (ha₁ (ι w)))
        (h'.trans (Aut.ker_eq_of_iso (ρ := L.coordinate.comp ι) (ρ' := L'.coordinate.comp ι) e
          fun w ↦ he.coordinate_hom_comp L L' (ha₁ (ι w))).ge) h' R).symm x ∈ c _ := by
  rw [changeOfPinning_eq_congr, mem_congr_iff]

/-- The inverse of the change of pinning is given by the inverse image under the bijection of
classes. -/
@[simp]
theorem LocalClasses.mem_changeOfPinning_symm_iff (c : LocalClasses L'.coordinate ι I R)
    {h : I ≤ (L.coordinate.comp ι).ker} {x : ConjClass (unramifiedAction L.coordinate ι I h) R} :
    x ∈ (LocalClasses.changeOfPinning he L L' ha₁ ι I R).symm c h ↔
      ConjClass.unramifiedCongr e (fun w ↦ he.coordinate_hom_comp L L' (ha₁ (ι w))) h
        (h.trans (Aut.ker_eq_of_iso (ρ := L.coordinate.comp ι) (ρ' := L'.coordinate.comp ι) e
          fun w ↦ he.coordinate_hom_comp L L' (ha₁ (ι w))).le) R x ∈ c _ := by
  rw [changeOfPinning_eq_congr, mem_congr_symm_iff]

/-- **The bijection depends only on the equivalence of root data**, and not on the pinned
isomorphism over it. -/
theorem LocalClasses.changeOfPinning_eq {f : A ≅ A'} (hf : M.IsPinnedIso M' g₁ f) :
    LocalClasses.changeOfPinning he L L' ha₁ ι I R =
      LocalClasses.changeOfPinning hf L L' ha₁ ι I R := by
  obtain rfl := he.eq hf
  rfl

/-- The identity gives the identity. -/
@[simp]
theorem LocalClasses.changeOfPinning_refl :
    LocalClasses.changeOfPinning (.refl M) L L (fun w ↦ by simp) ι I R = .refl _ := by
  rw [changeOfPinning_eq_congr, congr_refl]

/-- **Changes of pinning compose.** -/
@[simp]
theorem LocalClasses.changeOfPinning_trans :
    (LocalClasses.changeOfPinning he L L' ha₁ ι I R).trans
        (LocalClasses.changeOfPinning he' L' L'' ha₁' ι I R) =
      LocalClasses.changeOfPinning (he.trans he') L L''
        (fun w ↦ by rw [ha₁', ha₁, RootPairing.Equiv.autCongr_comp, MulEquiv.trans_apply])
        ι I R := by
  simp only [changeOfPinning_eq_congr, congr_trans]

/-- The inverse of a change of pinning is the change of pinning for the inverse isomorphism. This is
not a simp lemma, because it would prevent the cancellation of the bijection with its inverse. -/
theorem LocalClasses.changeOfPinning_symm :
    (LocalClasses.changeOfPinning he L L' ha₁ ι I R).symm =
      LocalClasses.changeOfPinning he.symm L' L
        (fun w ↦ by rw [← RootPairing.Equiv.autCongr_symm, MulEquiv.eq_symm_apply, ha₁]) ι I R := by
  simp only [changeOfPinning_eq_congr, congr_symm]

end ChangeOfPinning

section OuterAction

variable {E : Type u} [Field E] [IsAlgClosed E] [CharZero E]
  {A A' A'' : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E A] [Algebra.Smooth E A]
  [Algebra.FiniteType E A'] [Algebra.Smooth E A'] [Algebra.FiniteType E A''] [Algebra.Smooth E A'']
  {r : ℕ} {P : Pinning E A r} {P' : Pinning E A' r} {P'' : Pinning E A'' r} {W : Type*} [Group W]
  {σ : W →* Aut A} {σ' : W →* Aut A'} {σ'' : W →* Aut A''} (hσ : ∀ w, σ w ∈ P.pinnedAut)
  (hσ' : ∀ w, σ' w ∈ P'.pinnedAut) (hσ'' : ∀ w, σ'' w ∈ P''.pinnedAut) (e : A ≅ A')
  (he : ∀ w, outerAutCongr e (QuotientGroup.mk (σ w)) = QuotientGroup.mk (σ' w)) (e' : A' ≅ A'')
  (he' : ∀ w, outerAutCongr e' (QuotientGroup.mk (σ' w)) = QuotientGroup.mk (σ'' w))
  {W' : Type*} [Group W'] (ι : W' →* W) (I : Subgroup W') [I.Normal] (R : Type*) [CommRing R]
  [Algebra E R]

/-- **Local classes depend only on the outer action.** Let `W` act on `G` and `G'` by pinned
automorphisms, and let `e` be an isomorphism under which the outer actions correspond. Its pinned
representative gives this bijection of the sets of local classes. -/
def LocalClasses.outerCongr : LocalClasses σ ι I R ≃ LocalClasses σ' ι I R :=
  LocalClasses.congr (P.pinnedIso P' e) fun w ↦
    Pinning.hom_comp_pinnedIso_hom (hσ (ι w)) (hσ' (ι w)) (he (ι w))

/-- The bijection is the transport along the pinned representative of `e`. So the results on
`TauCeti.Langlands.LGroup.LocalClasses.congr` apply to it. -/
theorem LocalClasses.outerCongr_eq_congr :
    LocalClasses.outerCongr hσ hσ' e he ι I R = LocalClasses.congr (P.pinnedIso P' e) fun w ↦
      Pinning.hom_comp_pinnedIso_hom (hσ (ι w)) (hσ' (ι w)) (he (ι w)) :=
  (rfl)

variable {ι I R}

@[simp]
theorem LocalClasses.mem_outerCongr_iff (c : LocalClasses σ ι I R) {h' : I ≤ (σ'.comp ι).ker}
    {x : ConjClass (unramifiedAction σ' ι I h') R} :
    x ∈ LocalClasses.outerCongr hσ hσ' e he ι I R c h' ↔
      (ConjClass.unramifiedCongr (P.pinnedIso P' e)
        (fun w ↦ Pinning.hom_comp_pinnedIso_hom (hσ (ι w)) (hσ' (ι w)) (he (ι w)))
        (h'.trans (Aut.ker_eq_of_iso (ρ := σ.comp ι) (ρ' := σ'.comp ι) (P.pinnedIso P' e)
          fun w ↦ Pinning.hom_comp_pinnedIso_hom (hσ (ι w)) (hσ' (ι w)) (he (ι w))).ge)
        h' R).symm x ∈ c _ := by
  rw [outerCongr_eq_congr, mem_congr_iff]

/-- The inverse of the bijection is given by the inverse image under the bijection of classes. -/
@[simp]
theorem LocalClasses.mem_outerCongr_symm_iff (c : LocalClasses σ' ι I R) {h : I ≤ (σ.comp ι).ker}
    {x : ConjClass (unramifiedAction σ ι I h) R} :
    x ∈ (LocalClasses.outerCongr hσ hσ' e he ι I R).symm c h ↔
      ConjClass.unramifiedCongr (P.pinnedIso P' e)
        (fun w ↦ Pinning.hom_comp_pinnedIso_hom (hσ (ι w)) (hσ' (ι w)) (he (ι w))) h
        (h.trans (Aut.ker_eq_of_iso (ρ := σ.comp ι) (ρ' := σ'.comp ι) (P.pinnedIso P' e)
          fun w ↦ Pinning.hom_comp_pinnedIso_hom (hσ (ι w)) (hσ' (ι w)) (he (ι w))).le)
        R x ∈ c _ := by
  rw [outerCongr_eq_congr, mem_congr_symm_iff]

/-- **The bijection depends only on the class of `e` up to inner automorphisms.** -/
theorem LocalClasses.outerCongr_eq {e₂ : A ≅ A'} (h : ∃ g, e₂ = A.innerConjugationIso g ≪≫ e)
    (he₂ : ∀ w, outerAutCongr e₂ (QuotientGroup.mk (σ w)) = QuotientGroup.mk (σ' w)) :
    LocalClasses.outerCongr hσ hσ' e he ι I R = LocalClasses.outerCongr hσ hσ' e₂ he₂ ι I R := by
  simp only [outerCongr_eq_congr, P.pinnedIso_eq_pinnedIso_iff.mpr h]

/-- For one pinning, the identity gives the identity. -/
@[simp]
theorem LocalClasses.outerCongr_refl :
    LocalClasses.outerCongr hσ hσ (.refl A)
      (fun w ↦ by rw [outerAutCongr_refl, MulEquiv.refl_apply]) ι I R = .refl _ := by
  simp only [outerCongr_eq_congr, Pinning.pinnedIso_refl, congr_refl]

/-- **The bijections compose.** -/
@[simp]
theorem LocalClasses.outerCongr_trans :
    (LocalClasses.outerCongr hσ hσ' e he ι I R).trans
        (LocalClasses.outerCongr hσ' hσ'' e' he' ι I R) =
      LocalClasses.outerCongr hσ hσ'' (e ≪≫ e')
        (fun w ↦ by rw [← outerAutCongr_trans, MulEquiv.trans_apply, he, he']) ι I R := by
  simp only [outerCongr_eq_congr, congr_trans, Pinning.pinnedIso_trans]

/-- The inverse is the bijection given by the inverse of `e`. This is not a simp lemma, because it
would prevent the cancellation of the bijection with its inverse. -/
theorem LocalClasses.outerCongr_symm :
    (LocalClasses.outerCongr hσ hσ' e he ι I R).symm = LocalClasses.outerCongr hσ' hσ e.symm
      (fun w ↦ by rw [← outerAutCongr_symm, MulEquiv.symm_apply_eq, he]) ι I R := by
  simp only [outerCongr_eq_congr, congr_symm, Pinning.pinnedIso_symm]

/-- **The change of pinning is the bijection given by the outer action.** A pinned isomorphism over
an equivalence of root data is its own pinned representative. -/
theorem LocalClasses.changeOfPinning_eq_outerCongr {ι₁ X₁ Y₁ ι₁' X₁' Y₁' : Type*} [AddCommGroup X₁]
    [AddCommGroup Y₁] [AddCommGroup X₁'] [AddCommGroup Y₁'] {P₁ : RootDatum ι₁ X₁ Y₁}
    {P₁' : RootDatum ι₁' X₁' Y₁'} {b₁ : P₁.Base} {b₁' : P₁'.Base}
    {M : P.torus.RootModel P.borel b₁} {M' : P'.torus.RootModel P'.borel b₁'} {g₁ : P₁.Equiv P₁'}
    {a₁ : W →* b₁.basedAut} {a₁' : W →* b₁'.basedAut} {e} (he : M.IsPinnedIso M' g₁ e)
    (L : M.PinnedAction a₁) (L' : M'.PinnedAction a₁')
    (ha₁ : ∀ w, (a₁' w : P₁'.Aut) = g₁.autCongr (a₁ w : P₁.Aut)) :
    LocalClasses.changeOfPinning he L L' ha₁ ι I R =
      LocalClasses.outerCongr L.coordinate_mem_pinnedAut L'.coordinate_mem_pinnedAut e
        (fun w ↦ by rw [outerAutCongr_mk, he.conjAut_coordinate L L' (ha₁ w)]) ι I R := by
  simp only [outerCongr_eq_congr, changeOfPinning_eq_congr,
    Pinning.pinnedIso_eq_self_iff.mpr ⟨_, isPinnedIso_iff.mp he⟩]

end OuterAction

end TauCeti.Langlands.LGroup
