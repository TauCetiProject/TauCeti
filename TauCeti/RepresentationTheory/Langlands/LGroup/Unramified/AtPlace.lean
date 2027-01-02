/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Aut.Conjugation
public import TauCeti.GroupTheory.Subgroup.RangeConj
public import TauCeti.RepresentationTheory.Langlands.LGroup.ConjClass
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso

/-!
# Conjugacy classes of an L-group at an unramified place

Let `W` act on an affine group `G` over a ring `k`, for example the Weil group of a number field on
the dual group of a reductive group. Let `ι : W' → W` be a homomorphism and `I` a normal subgroup of
`W'`, for example the local Weil map at a finite place `v` and the inertia group at `v`. If `I` acts
trivially on `G`, then `W' ⧸ I` acts on `G`. The parameter at `v` of a representation of the
reductive group that is spherical at `v` is a `G(K)`-conjugacy class of `G(K) ⋊ (W' ⧸ I)`.

This file defines this action and compares the classes for different choices of `G` and `ι`. An
isomorphism `G ≅ G'` that intertwines the actions of `W'` identifies the classes for `G` and `G'`.
This applies to two choices of the dual group of a reductive group. There are two special cases. If
`ι` is replaced by its conjugate by `u ∈ W`, then the action of `u` identifies the classes for the
two maps. The classes for a pull-back of the action along `W → Q` are those for the composite
`W' → Q`. Sets of classes are transported accordingly.

## Main definitions

* `TauCeti.Langlands.LGroup.unramifiedAction`: the action of `W' ⧸ I`.
* `TauCeti.Langlands.LGroup.ConjClass.unramifiedCongr`: the bijection between the classes over
  `W' ⧸ I` for two isomorphic affine groups.
* `TauCeti.Langlands.LGroup.ConjClass.unramifiedConjEquiv`: the bijection between the classes over
  `W' ⧸ I` for two conjugate homomorphisms `W' → W`.
* `TauCeti.Langlands.LGroup.ConjClass.unramifiedComapEquiv`: the bijection between the classes over
  `W' ⧸ I` for an action and for its pull-back along a homomorphism `W → Q`.
* `TauCeti.Langlands.LGroup.LocalClasses`: sets of local classes at a place, with the transport
  `TauCeti.Langlands.LGroup.LocalClasses.congr` and its special cases
  `TauCeti.Langlands.LGroup.LocalClasses.conj` and `TauCeti.Langlands.LGroup.LocalClasses.comap`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§6 and 8.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands

universe u

namespace LGroup

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W W' : Type*} [Group W]
  [Group W'] (σ : W →* Aut H) (ι ι' : W' →* W) (I : Subgroup W') [I.Normal]

/-- **The action at an unramified place.** If the normal subgroup `I` of `W'` acts trivially on `G`
through `ι : W' → W`, this is the action of `W' ⧸ I` on `G`. -/
def unramifiedAction (h : I ≤ (σ.comp ι).ker) : W' ⧸ I →* Aut H :=
  QuotientGroup.lift I (σ.comp ι) h

@[simp]
theorem unramifiedAction_mk (h : I ≤ (σ.comp ι).ker) (w : W') :
    unramifiedAction σ ι I h w = σ (ι w) :=
  QuotientGroup.lift_mk ..

/-- The action at a place that the trivial action of `W` induces is trivial. -/
@[simp]
theorem unramifiedAction_one (h : I ≤ ((1 : W →* Aut H).comp ι).ker) :
    unramifiedAction 1 ι I h = 1 :=
  QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun w ↦ by simp

@[simp]
theorem pointsAction_unramifiedAction_mk (h : I ≤ (σ.comp ι).ker) (K : Type*) [CommRing K]
    [Algebra k K] (w : W') :
    pointsAction (unramifiedAction σ ι I h) K w = pointsAction σ K (ι w) :=
  pointsAction_congr (unramifiedAction_mk σ ι I h w) K

instance [Finite σ.range] (h : I ≤ (σ.comp ι).ker) : Finite (unramifiedAction σ ι I h).range :=
  Finite.Set.subset (σ.range : Set (Aut H)) <| by
    rintro _ ⟨q, rfl⟩
    induction q using QuotientGroup.induction_on with | H w => simp

variable {σ ι ι' I} {u : W}

section Congr

variable {H' H'' : _root_.CommHopfAlgCat.{u} k} {Q Q' : Type*} [Group Q] [Group Q']
  {σ' : Q →* Aut H'} {σ'' : Q' →* Aut H''} {κ : W' →* Q} {κ' : W' →* Q'} (e : H ≅ H')
  (he : ∀ w, (σ (ι w)).asIso.hom ≫ e.hom = e.hom ≫ (σ' (κ w)).asIso.hom) (e' : H' ≅ H'')
  (he' : ∀ w, (σ' (κ w)).asIso.hom ≫ e'.hom = e'.hom ≫ (σ'' (κ' w)).asIso.hom)

variable (h : I ≤ (σ.comp ι).ker) (h' : I ≤ (σ'.comp κ).ker) (h'' : I ≤ (σ''.comp κ').ker)
  (K : Type*) [CommRing K] [Algebra k K]

include he in
/-- An isomorphism of affine groups that intertwines two actions of `W'` intertwines the actions of
`W' ⧸ I`. -/
theorem unramifiedAction_comp_iso (q : W' ⧸ I) :
    (unramifiedAction σ ι I h q).asIso.hom ≫ e.hom =
      e.hom ≫ (unramifiedAction σ' κ I h' q).asIso.hom := by
  induction q using QuotientGroup.induction_on with | H w =>
  rw [unramifiedAction_mk, unramifiedAction_mk, he]

/-- **Change of the affine group.** Let `W'` act on `G` through `ι : W' → W` and on `G'` through
`κ : W' → Q`. An isomorphism `G ≅ G'` that intertwines these actions gives a bijection between the
classes at the place. For example, `G` and `G'` can be two choices of the dual group of a reductive
group over a number field, or its dual group and that of its base change to a completion. As in
`TauCeti.Langlands.LGroup.congr`, the isomorphism is given on coordinate rings. -/
def ConjClass.unramifiedCongr :
    ConjClass (unramifiedAction σ ι I h) K ≃ ConjClass (unramifiedAction σ' κ I h') K :=
  ConjClass.congr e (.refl _) (fun q ↦ by
    rw [MulEquiv.refl_apply, unramifiedAction_comp_iso e he h h']) K

/-- The bijection at a place is a case of the bijection of classes for isomorphic actions. So the
results on `TauCeti.Langlands.LGroup.ConjClass.congr` apply to it. -/
theorem ConjClass.unramifiedCongr_eq_congr : unramifiedCongr e he h h' K =
    ConjClass.congr e (.refl _) (fun q ↦ by
      rw [MulEquiv.refl_apply, unramifiedAction_comp_iso e he h h']) K :=
  (rfl)

@[simp]
theorem ConjClass.unramifiedCongr_mk (x : LGroup (unramifiedAction σ ι I h) K) :
    unramifiedCongr e he h h' K (.mk x) =
      .mk ⟨BialgHom.mapDomain e.inv.hom x.left, x.right⟩ := by
  rw [unramifiedCongr, ConjClass.congr_mk]
  exact congrArg _ (SemidirectProduct.ext (by simp) (by simp))

/-- The bijection for a change of the affine group lies over `W' ⧸ I`. -/
@[simp]
theorem ConjClass.right_unramifiedCongr (c : ConjClass (unramifiedAction σ ι I h) K) :
    (unramifiedCongr e he h h' K c).right = c.right := by
  simp [unramifiedCongr]

@[simp]
theorem ConjClass.unramifiedCongr_symm_mk (x : LGroup (unramifiedAction σ' κ I h') K) :
    (unramifiedCongr e he h h' K).symm (.mk x) =
      .mk ⟨BialgHom.mapDomain e.hom.hom x.left, x.right⟩ := by
  rw [Equiv.symm_apply_eq, unramifiedCongr_mk]
  exact congrArg _ (SemidirectProduct.ext (mapDomain_inv_mapDomain_hom e _).symm rfl)

/-- The inverse of the bijection for a change of the affine group lies over `W' ⧸ I`. -/
@[simp]
theorem ConjClass.right_unramifiedCongr_symm (c : ConjClass (unramifiedAction σ' κ I h') K) :
    ((unramifiedCongr e he h h' K).symm c).right = c.right := by
  simp [unramifiedCongr]

/-- The inverse of the bijection is the bijection for the inverse isomorphism. This is not a simp
lemma, because it would prevent the cancellation of the bijection with its inverse. -/
theorem ConjClass.unramifiedCongr_symm : (unramifiedCongr e he h h' K).symm =
    unramifiedCongr e.symm (fun w ↦ (CommSq.mk (he w).symm).horiz_inv.w.symm) h' h K := by
  simp only [unramifiedCongr_eq_congr, ConjClass.congr_symm, MulEquiv.refl_symm]

/-- The identity gives the identity. -/
@[simp]
theorem ConjClass.unramifiedCongr_refl (he : ∀ w, (σ (ι w)).asIso.hom ≫ (Iso.refl H).hom =
    (Iso.refl H).hom ≫ (σ (ι w)).asIso.hom) :
    unramifiedCongr (.refl H) he h h K = .refl _ := by
  rw [unramifiedCongr_eq_congr, ConjClass.congr_refl]

/-- The bijections for changes of the affine group compose. -/
@[simp]
theorem ConjClass.unramifiedCongr_trans :
    (unramifiedCongr e he h h' K).trans (unramifiedCongr e' he' h' h'' K) =
      unramifiedCongr (e ≪≫ e') (fun w ↦ by simp [reassoc_of% (he w), he']) h h'' K := by
  have hrefl : (MulEquiv.refl (W' ⧸ I)).trans (.refl _) = .refl _ := MulEquiv.ext fun _ ↦ by simp
  simp only [unramifiedCongr_eq_congr, ConjClass.congr_trans, hrefl]

end Congr

section Conj

variable (hι : ∀ w, ι' w = u * ι w * u⁻¹) (h : I ≤ (σ.comp ι).ker) (h' : I ≤ (σ.comp ι').ker)
  (K : Type*) [CommRing K] [Algebra k K]

include hι in
/-- If `ι'` is the conjugate of `ι` by `u`, then the action of `u` intertwines the two actions of
`W' ⧸ I`. -/
theorem unramifiedAction_comp_asIso (q : W' ⧸ I) :
    (unramifiedAction σ ι I h q).asIso.hom ≫ (σ u).asIso.hom =
      (σ u).asIso.hom ≫ (unramifiedAction σ ι' I h' q).asIso.hom :=
  unramifiedAction_comp_iso _ (fun w ↦ by simp [hι]) h h' q

/-- **Change of the homomorphism in its conjugacy class.** If `ι'` is the conjugate of `ι` by `u`,
then the class of `(g, q)` for `ι` corresponds to the class of `(u(g), q)` for `ι'`. For local Weil
maps this transports the identification of the local dual group with the global one. -/
def ConjClass.unramifiedConjEquiv :
    ConjClass (unramifiedAction σ ι I h) K ≃ ConjClass (unramifiedAction σ ι' I h') K :=
  unramifiedCongr (σ u).asIso (fun w ↦ by simp [hι]) h h' K

/-- The identification of classes for conjugate homomorphisms is the case of the isomorphism `σ u`
of the bijection for a change of the affine group. -/
theorem ConjClass.unramifiedConjEquiv_eq_unramifiedCongr : unramifiedConjEquiv hι h h' K =
    unramifiedCongr (σ u).asIso (fun w ↦ by simp [hι]) h h' K :=
  (rfl)

/-- The identification of classes for conjugate homomorphisms is the bijection of classes given by
the action of `u`. -/
theorem ConjClass.unramifiedConjEquiv_eq_congr : unramifiedConjEquiv hι h h' K =
    ConjClass.congr (σ u).asIso (.refl _) (fun q ↦ by
      rw [MulEquiv.refl_apply, unramifiedAction_comp_asIso hι h h']) K :=
  (rfl)

@[simp]
theorem ConjClass.unramifiedConjEquiv_mk (x : LGroup (unramifiedAction σ ι I h) K) :
    unramifiedConjEquiv hι h h' K (.mk x) = .mk ⟨pointsAction σ K u x.left, x.right⟩ := by
  rw [unramifiedConjEquiv, unramifiedCongr_mk]
  exact congrArg _ (SemidirectProduct.ext (by simp [pointsAction_apply]) (by simp))

/-- The identification of classes for conjugate homomorphisms lies over `W' ⧸ I`. -/
@[simp]
theorem ConjClass.right_unramifiedConjEquiv (c : ConjClass (unramifiedAction σ ι I h) K) :
    (unramifiedConjEquiv hι h h' K c).right = c.right := by
  simp [unramifiedConjEquiv]

/-- For `u = 1` the identification of classes is the identity. -/
@[simp]
theorem ConjClass.unramifiedConjEquiv_one :
    unramifiedConjEquiv (ι := ι) (u := 1) (fun _ ↦ by simp) h h K = .refl _ :=
  Equiv.ext fun c ↦ by induction c using InlConjClasses.ind with | h x => simp

@[simp]
theorem ConjClass.unramifiedConjEquiv_symm_mk (x : LGroup (unramifiedAction σ ι' I h') K) :
    (unramifiedConjEquiv hι h h' K).symm (.mk x) =
      .mk ⟨(pointsAction σ K u)⁻¹ x.left, x.right⟩ := by
  rw [Equiv.symm_apply_eq, unramifiedConjEquiv_mk, MulAut.apply_inv_self]

/-- The inverse of the identification of classes for conjugate homomorphisms lies over `W' ⧸ I`. -/
@[simp]
theorem ConjClass.right_unramifiedConjEquiv_symm (c : ConjClass (unramifiedAction σ ι' I h') K) :
    ((unramifiedConjEquiv hι h h' K).symm c).right = c.right := by
  simp [unramifiedConjEquiv]

/-- The inverse of the identification of classes for `u` is the identification for `u⁻¹`. This is
not a simp lemma, because it would prevent the cancellation of the identification with its inverse.
-/
theorem ConjClass.unramifiedConjEquiv_symm :
    (unramifiedConjEquiv hι h h' K).symm =
      unramifiedConjEquiv (u := u⁻¹) (fun w ↦ by simp [hι, mul_assoc]) h' h K :=
  Equiv.ext fun c ↦ by induction c using InlConjClasses.ind with | h x => simp

/-- The composite of the identifications of classes for `u` and `u'` is the identification for
`u' * u`. -/
@[simp]
theorem ConjClass.unramifiedConjEquiv_trans {ι'' : W' →* W} {u' : W}
    (hι' : ∀ w, ι'' w = u' * ι' w * u'⁻¹) (h'' : I ≤ (σ.comp ι'').ker) :
    (unramifiedConjEquiv hι h h' K).trans (unramifiedConjEquiv hι' h' h'' K) =
      unramifiedConjEquiv (u := u' * u) (fun w ↦ by simp [hι, hι', mul_assoc]) h h'' K :=
  Equiv.ext fun c ↦ by induction c using InlConjClasses.ind with | h x => simp

end Conj

section Comap

variable (K : Type*) [CommRing K] [Algebra k K] {Q : Type*} [Group Q] {σ : Q →* Aut H}
  {κ : W →* Q} {ι' : W' →* Q}
  (hι : ∀ w, ι' w = κ (ι w)) (h : I ≤ (σ.comp ι').ker) (h' : I ≤ ((σ.comp κ).comp ι).ker)

include hι in
/-- The action of `W' ⧸ I` for the pull-back of an action along `κ` and for `ι` is the action for
`κ ∘ ι`. -/
theorem unramifiedAction_comp : unramifiedAction (σ.comp κ) ι I h' = unramifiedAction σ ι' I h :=
  QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun w ↦ by simp [hι]

/-- **Local classes and pull-back.** The classes at a place for the pull-back of an action of `Q`
along `κ : W → Q` and for `ι : W' → W` are the classes for the action of `Q` and `ι' = κ ∘ ι`. -/
def ConjClass.unramifiedComapEquiv :
    ConjClass (unramifiedAction σ ι' I h) K ≃
      ConjClass (unramifiedAction (σ.comp κ) ι I h') K :=
  unramifiedCongr (.refl H) (fun w ↦ by simp [hι]) h h' K

/-- The identification of classes for a pull-back is the case of the identity of `G` of the
bijection for a change of the affine group. -/
theorem ConjClass.unramifiedComapEquiv_eq_unramifiedCongr : unramifiedComapEquiv K hι h h' =
    unramifiedCongr (.refl H) (fun w ↦ by simp [hι]) h h' K :=
  (rfl)

/-- The identification of classes for a pull-back is the bijection of classes given by the
identity. -/
theorem ConjClass.unramifiedComapEquiv_eq_congr : unramifiedComapEquiv K hι h h' =
    ConjClass.congr (.refl H) (.refl _) (fun q ↦ by simp [unramifiedAction_comp hι h h']) K :=
  (rfl)

@[simp]
theorem ConjClass.unramifiedComapEquiv_mk (x : LGroup (unramifiedAction σ ι' I h) K) :
    unramifiedComapEquiv K hι h h' (.mk x) = .mk ⟨x.left, x.right⟩ := by
  rw [unramifiedComapEquiv, unramifiedCongr_mk]
  exact congrArg _ (SemidirectProduct.ext (by simp) (by simp))

/-- The identification of classes for a pull-back lies over `W' ⧸ I`. -/
@[simp]
theorem ConjClass.right_unramifiedComapEquiv (c : ConjClass (unramifiedAction σ ι' I h) K) :
    (unramifiedComapEquiv K hι h h' c).right = c.right := by
  simp [unramifiedComapEquiv]

@[simp]
theorem ConjClass.unramifiedComapEquiv_symm_mk
    (x : LGroup (unramifiedAction (σ.comp κ) ι I h') K) :
    (unramifiedComapEquiv K hι h h').symm (.mk x) = .mk ⟨x.left, x.right⟩ := by
  rw [Equiv.symm_apply_eq, unramifiedComapEquiv_mk]

/-- The inverse of the identification of classes for a pull-back lies over `W' ⧸ I`. -/
@[simp]
theorem ConjClass.right_unramifiedComapEquiv_symm
    (c : ConjClass (unramifiedAction (σ.comp κ) ι I h') K) :
    ((unramifiedComapEquiv K hι h h').symm c).right = c.right := by
  induction c using InlConjClasses.ind with | h x => simp

/-- For the identity of `Q` the identification of classes is the identity. -/
@[simp]
theorem ConjClass.unramifiedComapEquiv_id (hι : ∀ w, ι' w = MonoidHom.id Q (ι' w)) :
    unramifiedComapEquiv (κ := .id Q) K hι h h = .refl _ :=
  -- The actions `σ.comp id` and `σ` agree only by definition, so the lemma is given as a term.
  Equiv.ext fun c ↦ by
    induction c using InlConjClasses.ind with
    | h x => exact unramifiedComapEquiv_mk (κ := .id Q) K hι h h x

/-- The composite of the identifications of classes for the pull-backs along `κ` and `κ'` is the
identification for the pull-back along `κ ∘ κ'`. -/
@[simp]
theorem ConjClass.unramifiedComapEquiv_trans {W₁ : Type*} [Group W₁] {κ' : W₁ →* W}
    {ι₁ : W' →* W₁} (hι' : ∀ w, ι w = κ' (ι₁ w))
    (h'' : I ≤ (((σ.comp κ).comp κ').comp ι₁).ker) :
    (unramifiedComapEquiv K hι h h').trans (unramifiedComapEquiv K hι' h' h'') =
      unramifiedComapEquiv (κ := κ.comp κ') K (fun w ↦ by simp [hι, hι']) h h'' :=
  Equiv.ext fun c ↦ by
    induction c using InlConjClasses.ind with
    | h x =>
      rw [Equiv.trans_apply, unramifiedComapEquiv_mk, unramifiedComapEquiv_mk]
      -- The actions `(σ.comp κ).comp κ'` and `σ.comp (κ.comp κ')` agree only by definition.
      exact (unramifiedComapEquiv_mk (κ := κ.comp κ') K _ h h'' x).symm

end Comap

section LocalClasses

variable {K : Type*} [CommRing K] [Algebra k K]

variable (σ ι I K) in
/-- **Sets of local classes at a place.** If `I` acts trivially through `ι : W' → W`, this is a set
of `G(K)`-conjugacy classes of `G(K) ⋊ (W' ⧸ I)`. If `I` acts nontrivially there is no information.
The spherical parameters at a place of a representation are such a set. -/
abbrev LocalClasses : Type _ :=
  ∀ h : I ≤ (σ.comp ι).ker, Set (ConjClass (unramifiedAction σ ι I h) K)

section Congr

variable {H' H'' : _root_.CommHopfAlgCat.{u} k} {Q Q' : Type*} [Group Q] [Group Q']
  {σ' : Q →* Aut H'} {σ'' : Q' →* Aut H''} {κ : W' →* Q} {κ' : W' →* Q'} (e : H ≅ H')
  (he : ∀ w, (σ (ι w)).asIso.hom ≫ e.hom = e.hom ≫ (σ' (κ w)).asIso.hom) (e' : H' ≅ H'')
  (he' : ∀ w, (σ' (κ w)).asIso.hom ≫ e'.hom = e'.hom ≫ (σ'' (κ' w)).asIso.hom)

/-- **Transport of local classes along a change of the affine group.** An isomorphism `G ≅ G'` that
intertwines the actions of `W'` through `ι : W' → W` and through `κ : W' → Q` gives a bijection
between the sets of local classes for `G` and for `G'`. -/
def LocalClasses.congr : LocalClasses σ ι I K ≃ LocalClasses σ' κ I K :=
  have hker : (σ.comp ι).ker = (σ'.comp κ).ker := Aut.ker_eq_of_iso e he
  .piCongr (.ofIff (by rw [hker])) fun h ↦
    Equiv.setCongr (ConjClass.unramifiedCongr e he h (h.trans hker.le) K)

theorem LocalClasses.congr_apply (c : LocalClasses σ ι I K) (h : I ≤ (σ.comp ι).ker)
    (h' : I ≤ (σ'.comp κ).ker) :
    LocalClasses.congr e he c h' = ConjClass.unramifiedCongr e he h h' K '' c h := by
  rw [LocalClasses.congr]
  exact Equiv.piCongr_apply_apply (.ofIff _) _ c h

@[simp]
theorem LocalClasses.mem_congr_iff (c : LocalClasses σ ι I K) {h' : I ≤ (σ'.comp κ).ker}
    {x : ConjClass (unramifiedAction σ' κ I h') K} :
    x ∈ LocalClasses.congr e he c h' ↔ (ConjClass.unramifiedCongr e he
      (h'.trans (Aut.ker_eq_of_iso (ρ := σ.comp ι) (ρ' := σ'.comp κ) e he).ge) h' K).symm x ∈
        c _ := by
  rw [LocalClasses.congr_apply e he c, Set.mem_image_equiv]

/-- The inverse of the transport is given by the inverse image under the bijection of classes. -/
@[simp]
theorem LocalClasses.mem_congr_symm_iff (c : LocalClasses σ' κ I K) {h : I ≤ (σ.comp ι).ker}
    {x : ConjClass (unramifiedAction σ ι I h) K} :
    x ∈ (LocalClasses.congr e he).symm c h ↔ ConjClass.unramifiedCongr e he h
      (h.trans (Aut.ker_eq_of_iso (ρ := σ.comp ι) (ρ' := σ'.comp κ) e he).le) K x ∈ c _ := by
  obtain ⟨d, rfl⟩ := (LocalClasses.congr e he).surjective c
  rw [Equiv.symm_apply_apply, mem_congr_iff, Equiv.symm_apply_apply]

/-- The inverse of the transport is the transport along the inverse isomorphism. This is not a simp
lemma, because it would prevent the cancellation of the transport with its inverse. For `simp`,
`TauCeti.Langlands.LGroup.LocalClasses.mem_congr_symm_iff` computes the inverse. -/
theorem LocalClasses.congr_symm : (LocalClasses.congr (I := I) (K := K) e he).symm =
    LocalClasses.congr e.symm (fun w ↦ (CommSq.mk (he w).symm).horiz_inv.w.symm) :=
  Equiv.ext fun c ↦ funext fun h ↦ Set.ext fun x ↦ by
    rw [mem_congr_symm_iff, mem_congr_iff, ← ConjClass.unramifiedCongr_symm e he, Equiv.symm_symm]

/-- Transport along the identity is the identity. -/
@[simp]
theorem LocalClasses.congr_refl (he : ∀ w, (σ (ι w)).asIso.hom ≫ (Iso.refl H).hom =
    (Iso.refl H).hom ≫ (σ (ι w)).asIso.hom) :
    LocalClasses.congr (I := I) (K := K) (.refl H) he = .refl _ :=
  Equiv.ext fun c ↦ funext fun h ↦ Set.ext fun x ↦ by simp

/-- Transports along changes of the affine group compose. -/
@[simp]
theorem LocalClasses.congr_trans :
    (LocalClasses.congr (I := I) (K := K) e he).trans (LocalClasses.congr e' he') =
      LocalClasses.congr (e ≪≫ e') fun w ↦ by simp [reassoc_of% (he w), he'] :=
  Equiv.ext fun c ↦ funext fun h'' ↦ by
    have h' : I ≤ (σ'.comp κ).ker := h''.trans (Aut.ker_eq_of_iso e' he').ge
    have h : I ≤ (σ.comp ι).ker := h'.trans (Aut.ker_eq_of_iso e he).ge
    rw [Equiv.trans_apply, LocalClasses.congr_apply e' he' _ h', LocalClasses.congr_apply e he c h,
      LocalClasses.congr_apply _ _ c h, ← Set.image_comp, ← Equiv.coe_trans,
      ConjClass.unramifiedCongr_trans]

end Congr

/-- **Transport of local classes** to the conjugate `ι'` of `ι` by `u`, by the action of `u` on the
points of `G`. -/
def LocalClasses.conj (c : LocalClasses σ ι I K) (hι : ∀ w, ι' w = u * ι w * u⁻¹) :
    LocalClasses σ ι' I K :=
  LocalClasses.congr (σ u).asIso (fun w ↦ by simp [hι]) c

/-- Transport to a conjugate of `ι` is a case of the transport along a change of the affine group.
-/
theorem LocalClasses.conj_eq_congr (c : LocalClasses σ ι I K) (hι : ∀ w, ι' w = u * ι w * u⁻¹) :
    c.conj hι = LocalClasses.congr (σ u).asIso (fun w ↦ by simp [hι]) c :=
  (rfl)

theorem LocalClasses.conj_apply (c : LocalClasses σ ι I K) (hι : ∀ w, ι' w = u * ι w * u⁻¹)
    (h : I ≤ (σ.comp ι).ker) (h' : I ≤ (σ.comp ι').ker) :
    c.conj hι h' = ConjClass.unramifiedConjEquiv hι h h' K '' c h := by
  rw [c.conj_eq_congr, LocalClasses.congr_apply _ _ c h,
    ConjClass.unramifiedConjEquiv_eq_unramifiedCongr]

@[simp]
theorem LocalClasses.mem_conj_iff (c : LocalClasses σ ι I K) (hι : ∀ w, ι' w = u * ι w * u⁻¹)
    {h' : I ≤ (σ.comp ι').ker} {x : ConjClass (unramifiedAction σ ι' I h') K} :
    x ∈ c.conj hι h' ↔ (ConjClass.unramifiedConjEquiv hι
      (h'.trans (MonoidHom.ker_comp_eq_of_conj hι σ).le) h' K).symm x ∈ c _ := by
  rw [c.conj_apply hι, Set.mem_image_equiv]

/-- Transport by `1` is the identity. -/
@[simp]
theorem LocalClasses.conj_one (c : LocalClasses σ ι I K) (hι : ∀ w, ι w = 1 * ι w * 1⁻¹) :
    c.conj hι = c :=
  funext fun h ↦ by rw [c.conj_apply hι h, ConjClass.unramifiedConjEquiv_one]; simp

/-- Transport by `u` and then by `u'` is transport by `u' * u`. -/
@[simp]
theorem LocalClasses.conj_conj (c : LocalClasses σ ι I K) (hι : ∀ w, ι' w = u * ι w * u⁻¹)
    {ι'' : W' →* W} {u' : W} (hι' : ∀ w, ι'' w = u' * ι' w * u'⁻¹) :
    (c.conj hι).conj hι' = c.conj (u := u' * u) (fun w ↦ by simp [hι, hι', mul_assoc]) :=
  funext fun h'' ↦ by
    have h' := h''.trans (MonoidHom.ker_comp_eq_of_conj hι' σ).le
    have h := h'.trans (MonoidHom.ker_comp_eq_of_conj hι σ).le
    rw [LocalClasses.conj_apply _ hι' h', c.conj_apply hι h, c.conj_apply _ h, ← Set.image_comp,
      ← Equiv.coe_trans, ConjClass.unramifiedConjEquiv_trans]

/-- Every set of local classes for a conjugate of `ι` is the transport of a unique set of local
classes for `ι`. -/
theorem LocalClasses.conj_bijective (hι : ∀ w, ι' w = u * ι w * u⁻¹) :
    Function.Bijective fun c : LocalClasses σ ι I K ↦ c.conj hι := by
  simpa only [LocalClasses.conj_eq_congr] using (LocalClasses.congr (σ u).asIso _).bijective

/-- **Transport of local classes along a pull-back**: a set of local classes for an action of `Q`
and `ι' = κ ∘ ι`, as a set of local classes for the pull-back of the action along `κ : W → Q` and
`ι`. -/
def LocalClasses.comap {Q : Type*} [Group Q] {σ : Q →* Aut H} {κ : W →* Q} {ι' : W' →* Q}
    (c : LocalClasses σ ι' I K) (hι : ∀ w, ι' w = κ (ι w)) : LocalClasses (σ.comp κ) ι I K :=
  LocalClasses.congr (.refl H) (fun w ↦ by simp [hι]) c

/-- Transport along a pull-back is a case of the transport along a change of the affine group. -/
theorem LocalClasses.comap_eq_congr {Q : Type*} [Group Q] {σ : Q →* Aut H} {κ : W →* Q}
    {ι' : W' →* Q} (c : LocalClasses σ ι' I K) (hι : ∀ w, ι' w = κ (ι w)) :
    c.comap hι = LocalClasses.congr (.refl H) (fun w ↦ by simp [hι]) c :=
  (rfl)

theorem LocalClasses.comap_apply {Q : Type*} [Group Q] {σ : Q →* Aut H} {κ : W →* Q}
    {ι' : W' →* Q} (c : LocalClasses σ ι' I K) (hι : ∀ w, ι' w = κ (ι w))
    (h : I ≤ (σ.comp ι').ker) (h' : I ≤ ((σ.comp κ).comp ι).ker) :
    c.comap hι h' = ConjClass.unramifiedComapEquiv K hι h h' '' c h := by
  rw [c.comap_eq_congr, LocalClasses.congr_apply _ _ c h,
    ConjClass.unramifiedComapEquiv_eq_unramifiedCongr]

@[simp]
theorem LocalClasses.mem_comap_iff {Q : Type*} [Group Q] {σ : Q →* Aut H} {κ : W →* Q}
    {ι' : W' →* Q} (c : LocalClasses σ ι' I K) (hι : ∀ w, ι' w = κ (ι w))
    {h' : I ≤ ((σ.comp κ).comp ι).ker} {x : ConjClass (unramifiedAction (σ.comp κ) ι I h') K} :
    x ∈ c.comap hι h' ↔ (ConjClass.unramifiedComapEquiv K hι
      (fun w hw ↦ by simpa [MonoidHom.mem_ker, hι] using h' hw) h').symm x ∈ c _ := by
  rw [c.comap_apply hι, Set.mem_image_equiv]

/-- Transport along the pull-back by the identity is the identity. -/
@[simp]
theorem LocalClasses.comap_id (c : LocalClasses σ ι I K) (hι : ∀ w, ι w = MonoidHom.id W (ι w)) :
    c.comap (κ := .id W) hι = c :=
  funext fun h ↦ by
    -- The actions `σ.comp id` and `σ` agree only by definition, so the lemma is given as a term.
    refine (c.comap_apply (κ := .id W) hι h h).trans ?_
    rw [ConjClass.unramifiedComapEquiv_id, Equiv.coe_refl, Set.image_id]

/-- Transport along the pull-back by `κ` and then by `κ'` is transport along the pull-back by
`κ ∘ κ'`. -/
@[simp]
theorem LocalClasses.comap_comap {Q W₁ : Type*} [Group Q] [Group W₁] {σ : Q →* Aut H} {κ : W →* Q}
    {ι' : W' →* Q} (c : LocalClasses σ ι' I K) (hι : ∀ w, ι' w = κ (ι w)) {κ' : W₁ →* W}
    {ι₁ : W' →* W₁} (hι' : ∀ w, ι w = κ' (ι₁ w)) :
    (c.comap hι).comap hι' = c.comap (κ := κ.comp κ') (fun w ↦ by simp [hι, hι']) :=
  funext fun h'' ↦ by
    have h' : I ≤ ((σ.comp κ).comp ι).ker := fun w hw ↦ by
      simpa [MonoidHom.mem_ker, hι'] using h'' hw
    have h : I ≤ (σ.comp ι').ker := fun w hw ↦ by simpa [MonoidHom.mem_ker, hι] using h' hw
    rw [LocalClasses.comap_apply _ hι' h', c.comap_apply hι h, ← Set.image_comp,
      ← Equiv.coe_trans, ConjClass.unramifiedComapEquiv_trans]
    -- The actions `(σ.comp κ).comp κ'` and `σ.comp (κ.comp κ')` agree only by definition.
    exact (c.comap_apply (κ := κ.comp κ') _ h h'').symm

/-- Transport along the pull-back by `κ` commutes with transport to a conjugate: the conjugation by
`u` after the pull-back corresponds to the conjugation by `κ u` before it. -/
theorem LocalClasses.conj_comap {Q : Type*} [Group Q] {σ : Q →* Aut H} {κ : W →* Q} {ι' : W' →* Q}
    {ι₁ : W' →* W} (c : LocalClasses σ ι' I K) (hι : ∀ w, ι' w = κ (ι w))
    (hu : ∀ w, ι₁ w = u * ι w * u⁻¹) :
    (c.comap hι).conj hu =
      (c.conj (ι' := κ.comp ι₁) (u := κ u) fun w ↦ by simp [hι, hu]).comap fun _ ↦ rfl := by
  have hκ : pointsAction (σ.comp κ) K u = pointsAction σ K (κ u) :=
    pointsAction_congr (MonoidHom.comp_apply ..) K
  ext h x
  induction x using InlConjClasses.ind with | h x => simp [hκ]

/-- Every set of local classes for a pull-back is the transport of a unique set of local classes. -/
theorem LocalClasses.comap_bijective {Q : Type*} [Group Q] {σ : Q →* Aut H} {κ : W →* Q}
    {ι' : W' →* Q} (hι : ∀ w, ι' w = κ (ι w)) :
    Function.Bijective fun c : LocalClasses σ ι' I K ↦ c.comap hι := by
  simpa only [LocalClasses.comap_eq_congr] using (LocalClasses.congr (.refl H) _).bijective

end LocalClasses

end LGroup

end TauCeti.Langlands
