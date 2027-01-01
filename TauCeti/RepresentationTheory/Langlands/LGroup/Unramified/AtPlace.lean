/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.FiniteRange
public import TauCeti.GroupTheory.Subgroup.RangeConj
public import TauCeti.RepresentationTheory.Langlands.LGroup.ConjClass

/-!
# Conjugacy classes of an L-group at an unramified place

Let `W` act on an affine group `G` over a ring `k`, for example the Weil group of a number field on
the dual group of a reductive group. Let `ι : W' → W` be a homomorphism and `I` a normal subgroup of
`W'`, for example the local Weil map at a finite place `v` and the inertia group at `v`. If `I` acts
trivially on `G`, then `W' ⧸ I` acts on `G`. The parameter at `v` of a representation of the
reductive group that is spherical at `v` is a `G(K)`-conjugacy class of `G(K) ⋊ (W' ⧸ I)`.

This file defines this action and compares the classes for different choices of `ι`. If `ι` is
replaced by its conjugate by `u ∈ W`, then the action of `u` identifies the classes for the two
maps. The classes for a pull-back of the action along `W → Q` are those for the composite `W' → Q`.
Sets of classes are transported accordingly.

## Main definitions

* `TauCeti.Langlands.LGroup.unramifiedAction`: the action of `W' ⧸ I`.
* `TauCeti.Langlands.LGroup.ConjClass.unramifiedConjEquiv`: the bijection between the classes over
  `W' ⧸ I` for two conjugate homomorphisms `W' → W`.
* `TauCeti.Langlands.LGroup.ConjClass.unramifiedComapEquiv`: the bijection between the classes over
  `W' ⧸ I` for an action and for its pull-back along a homomorphism `W → Q`.
* `TauCeti.Langlands.LGroup.LocalClasses`: sets of local classes at a place, with the transports
  `TauCeti.Langlands.LGroup.LocalClasses.conj` and `TauCeti.Langlands.LGroup.LocalClasses.comap`.

## Main results

* `TauCeti.Langlands.LGroup.ConjClass.isSemisimple_unramifiedConjEquiv_iff`: the bijection for
  conjugate homomorphisms preserves and detects semisimple classes.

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

section Conj

variable (hι : ∀ w, ι' w = u * ι w * u⁻¹) (h : I ≤ (σ.comp ι).ker) (h' : I ≤ (σ.comp ι').ker)
  (K : Type*) [CommRing K] [Algebra k K]

include hι in
/-- If `ι'` is the conjugate of `ι` by `u`, then the action of `u` intertwines the two actions of
`W' ⧸ I`. -/
theorem unramifiedAction_comp_asIso (q : W' ⧸ I) :
    (unramifiedAction σ ι I h q).asIso.hom ≫ (σ u).asIso.hom =
      (σ u).asIso.hom ≫ (unramifiedAction σ ι' I h' q).asIso.hom := by
  induction q using QuotientGroup.induction_on with | H w =>
  rw [unramifiedAction_mk, unramifiedAction_mk, hι]
  simp

/-- **Change of the homomorphism in its conjugacy class.** If `ι'` is the conjugate of `ι` by `u`,
then the class of `(g, q)` for `ι` corresponds to the class of `(u(g), q)` for `ι'`. For local Weil
maps this transports the identification of the local dual group with the global one. -/
def ConjClass.unramifiedConjEquiv :
    ConjClass (unramifiedAction σ ι I h) K ≃ ConjClass (unramifiedAction σ ι' I h') K :=
  ConjClass.congr (σ u).asIso (.refl _) (fun q ↦ by
      rw [MulEquiv.refl_apply, unramifiedAction_comp_asIso hι h h']) K

/-- The identification of classes for conjugate homomorphisms is the bijection of classes given by
the action of `u`. -/
theorem ConjClass.unramifiedConjEquiv_eq_congr : unramifiedConjEquiv hι h h' K =
    ConjClass.congr (σ u).asIso (.refl _) (fun q ↦ by
      rw [MulEquiv.refl_apply, unramifiedAction_comp_asIso hι h h']) K :=
  (rfl)

@[simp]
theorem ConjClass.unramifiedConjEquiv_mk (x : LGroup (unramifiedAction σ ι I h) K) :
    unramifiedConjEquiv hι h h' K (.mk x) = .mk ⟨pointsAction σ K u x.left, x.right⟩ := by
  rw [unramifiedConjEquiv, ConjClass.congr_mk]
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
  ConjClass.congr (.refl H) (.refl _) (fun q ↦ by simp [unramifiedAction_comp hι h h']) K

/-- The identification of classes for a pull-back is the bijection of classes given by the
identity. -/
theorem ConjClass.unramifiedComapEquiv_eq_congr : unramifiedComapEquiv K hι h h' =
    ConjClass.congr (.refl H) (.refl _) (fun q ↦ by simp [unramifiedAction_comp hι h h']) K :=
  (rfl)

@[simp]
theorem ConjClass.unramifiedComapEquiv_mk (x : LGroup (unramifiedAction σ ι' I h) K) :
    unramifiedComapEquiv K hι h h' (.mk x) = .mk ⟨x.left, x.right⟩ := by
  rw [unramifiedComapEquiv, ConjClass.congr_mk]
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

section Semisimple

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {σ : W →* Aut H}
  {K : Type u} [Field K] [Algebra k K] [PerfectField K]

/-- The identification of classes for conjugate homomorphisms preserves and detects semisimple
classes, if the field `K` is perfect. -/
@[simp]
theorem ConjClass.isSemisimple_unramifiedConjEquiv_iff [Finite σ.range]
    (hι : ∀ w, ι' w = u * ι w * u⁻¹) (h : I ≤ (σ.comp ι).ker) (h' : I ≤ (σ.comp ι').ker)
    {c : ConjClass (unramifiedAction σ ι I h) K} :
    (unramifiedConjEquiv hι h h' K c).IsSemisimple ↔ c.IsSemisimple := by
  rw [unramifiedConjEquiv_eq_congr, isSemisimple_congr_iff]

end Semisimple

section LocalClasses

variable {K : Type*} [CommRing K] [Algebra k K]

variable (σ ι I K) in
/-- **Sets of local classes at a place.** If `I` acts trivially through `ι : W' → W`, this is a set
of `G(K)`-conjugacy classes of `G(K) ⋊ (W' ⧸ I)`. If `I` acts nontrivially there is no information.
The spherical parameters at a place of a representation are such a set. -/
abbrev LocalClasses : Type _ :=
  ∀ h : I ≤ (σ.comp ι).ker, Set (ConjClass (unramifiedAction σ ι I h) K)

/-- **Transport of local classes** to the conjugate `ι'` of `ι` by `u`, by the action of `u` on the
points of `G`. -/
def LocalClasses.conj (c : LocalClasses σ ι I K) (hι : ∀ w, ι' w = u * ι w * u⁻¹) :
    LocalClasses σ ι' I K := fun h' ↦
  have h := h'.trans (MonoidHom.ker_comp_eq_of_conj hι σ).le
  ConjClass.unramifiedConjEquiv hι h h' K '' c h

theorem LocalClasses.conj_apply (c : LocalClasses σ ι I K) (hι : ∀ w, ι' w = u * ι w * u⁻¹)
    (h : I ≤ (σ.comp ι).ker) (h' : I ≤ (σ.comp ι').ker) :
    c.conj hι h' = ConjClass.unramifiedConjEquiv hι h h' K '' c h :=
  (rfl)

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
    Function.Bijective fun c : LocalClasses σ ι I K ↦ c.conj hι :=
  Function.bijective_iff_has_inverse.2
    ⟨fun d h ↦ ConjClass.unramifiedConjEquiv hι h
        (h.trans (MonoidHom.ker_comp_eq_of_conj hι σ).ge) K ⁻¹' d _,
      fun c ↦ by ext; simp, fun d ↦ by ext; simp⟩

/-- **Transport of local classes along a pull-back**: a set of local classes for an action of `Q`
and `ι' = κ ∘ ι`, as a set of local classes for the pull-back of the action along `κ : W → Q` and
`ι`. -/
def LocalClasses.comap {Q : Type*} [Group Q] {σ : Q →* Aut H} {κ : W →* Q} {ι' : W' →* Q}
    (c : LocalClasses σ ι' I K) (hι : ∀ w, ι' w = κ (ι w)) : LocalClasses (σ.comp κ) ι I K :=
  fun h' ↦
    have h : I ≤ (σ.comp ι').ker := fun w hw ↦ by simpa [MonoidHom.mem_ker, hι] using h' hw
    ConjClass.unramifiedComapEquiv K hι h h' '' c h

theorem LocalClasses.comap_apply {Q : Type*} [Group Q] {σ : Q →* Aut H} {κ : W →* Q}
    {ι' : W' →* Q} (c : LocalClasses σ ι' I K) (hι : ∀ w, ι' w = κ (ι w))
    (h : I ≤ (σ.comp ι').ker) (h' : I ≤ ((σ.comp κ).comp ι).ker) :
    c.comap hι h' = ConjClass.unramifiedComapEquiv K hι h h' '' c h :=
  (rfl)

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
    Function.Bijective fun c : LocalClasses σ ι' I K ↦ c.comap hι :=
  Function.bijective_iff_has_inverse.2
    ⟨fun d h ↦ ConjClass.unramifiedComapEquiv K hι h
        (fun w hw ↦ by simpa [MonoidHom.mem_ker, hι] using h hw) ⁻¹' d _,
      fun c ↦ by ext; simp, fun d ↦ by ext; simp⟩

end LocalClasses

end LGroup

end TauCeti.Langlands
