/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.ConjClass
import TauCeti.GroupTheory.Subgroup.RangeConj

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

/-- **Change of the homomorphism in its conjugacy class.** If `ι'` is the conjugate of `ι` by `u`,
then the class of `(g, q)` for `ι` corresponds to the class of `(u(g), q)` for `ι'`. For local Weil
maps this transports the identification of the local dual group with the global one. -/
def ConjClass.unramifiedConjEquiv :
    ConjClass (unramifiedAction σ ι I h) K ≃ ConjClass (unramifiedAction σ ι' I h') K :=
  ConjClass.congr (σ u).asIso (.refl _) (fun q ↦ by
    induction q using QuotientGroup.induction_on with | H w =>
    rw [MulEquiv.refl_apply, unramifiedAction_mk, unramifiedAction_mk, hι]
    simp) K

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

/-- The inverse of the identification of classes for `u` is the identification for `u⁻¹`. -/
@[simp]
theorem ConjClass.unramifiedConjEquiv_symm :
    (unramifiedConjEquiv hι h h' K).symm =
      unramifiedConjEquiv (u := u⁻¹) (fun w ↦ by simp [hι, mul_assoc]) h' h K :=
  Equiv.ext fun c ↦ by
    induction c using InlConjClasses.ind with | h x => simp [Equiv.symm_apply_eq]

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

/-- **Local classes and pull-back.** The classes at a place for the pull-back of an action of `Q`
along `κ : W → Q` and for `ι : W' → W` are the classes for the action of `Q` and `ι' = κ ∘ ι`. -/
def ConjClass.unramifiedComapEquiv :
    ConjClass (unramifiedAction σ ι' I h) K ≃
      ConjClass (unramifiedAction (σ.comp κ) ι I h') K :=
  ConjClass.congr (.refl H) (.refl _) (fun q ↦ by
    induction q using QuotientGroup.induction_on with | H w => simp [hι]) K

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

end Comap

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

end LocalClasses

end LGroup

end TauCeti.Langlands
