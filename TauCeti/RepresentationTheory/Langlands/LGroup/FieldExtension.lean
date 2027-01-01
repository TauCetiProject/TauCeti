/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.BaseChange
public import TauCeti.RepresentationTheory.Langlands.LGroup.ChangeOfPinning

/-!
# The L-group after extension of the ground field

Let `G` be a reductive group over a field `k` with an absolute root datum `D`, and let `L` be a lift
of the Galois action on the dual based root datum to a pinned group `G'` over a domain `R` of
characteristic zero. So `G'(A) ⋊ Γ_k` is the L-group of `G` with coefficients in an `R`-algebra `A`,
where `Γ_k` is the absolute Galois group.

Let `K / k` be a field extension and let `φ` be an embedding over `k` of the algebraic closure of
`k` in that of `K`, for example for a number field `k` and a completion `K`. The absolute root datum
`D.baseChange φ` of `G_K` has the same root datum as `D`, so `G'` is also the dual group of `G_K`.
This file shows that the L-group of `G_K` is the pullback of the L-group of `G` along the
restriction `Γ_K → Γ_k` given by `φ`.

Another embedding is `φ ∘ γ` with `γ` in `Γ_k`. The two L-groups of `G_K` are isomorphic through the
action of `γ` on `G'`. This isomorphism is the change of pinning for the canonical equivalence
`TauCeti.AbsoluteRootData.comparison_baseChange_comp_toAlgEquiv` of root data, and it becomes
conjugation by `γ` in the L-group of `G`.

For the Weil form, restrict the lifts to the Weil groups with
`TauCeti.SplitMaximalTorus.RootModel.PinnedAction.comp`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.baseChange`: the lift for `G_K` given by
  one for `G`.
* `TauCeti.Langlands.LGroup.ofFieldExtension`: the homomorphism from the L-group of `G_K` to that
  of `G`.
* `TauCeti.Langlands.LGroup.changeOfEmbedding`: the isomorphism between the L-groups of `G_K` for
  two embeddings.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.coordinate_eq_comp_restrictAbsoluteGaloisGroup`:
  every lift for `G_K` is the restriction of that for `G`.
* `TauCeti.Langlands.LGroup.existsUnique_ofFieldExtension_eq`: the L-group of `G_K` is a pullback.
* `TauCeti.Langlands.LGroup.changeOfEmbedding_def`: the change of embedding is a change of pinning.
* `TauCeti.Langlands.LGroup.ofFieldExtension_changeOfEmbedding`: the change of embedding is
  conjugation by `γ` in the L-group of `G`.

## References

* A. Borel, *Automorphic L-functions*, §§2 and 3.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations
  and Galois representations*, arXiv:1009.0785v3, §2.1.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.SplitMaximalTorus TauCeti.SplitMaximalTorus.RootModel
open Field.absoluteGaloisGroup (toAlgEquiv)

universe u w

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : TauCeti.FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : TauCeti.AbsoluteRootData G ι X Y}
  {φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K}

section Restriction

variable {R : Type w} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {H : _root_.CommHopfAlgCat.{w} R} [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ}
  {p : TauCeti.Pinning R H r}
  {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction (D.base.dualGaloisAction D.basedGaloisAction))

namespace TauCeti.SplitMaximalTorus.RootModel.PinnedAction

variable (φ) in
/-- **The lift for `G_K` given by one for `G`**, by restriction along `φ`. The extension is that of
the ground field of `G`, as in `TauCeti.AbsoluteRootData.baseChange`. The pinned group and its
coefficient ring `R` stay the same. -/
def baseChange : N.PinnedAction
    ((D.baseChange φ).base.dualGaloisAction (D.baseChange φ).basedGaloisAction) :=
  .ofIsPinnedIso (L.coordinate.comp
        (toAlgEquiv.symm.toMonoidHom.comp φ.restrictAbsoluteGaloisGroup.toMonoidHom))
    fun σ ↦ by
      rw [D.dualGaloisAction_baseChange]
      exact L.isPinnedIso_coordinate _

@[simp]
theorem baseChange_coordinate : (L.baseChange φ).coordinate =
    L.coordinate.comp
        (toAlgEquiv.symm.toMonoidHom.comp φ.restrictAbsoluteGaloisGroup.toMonoidHom) :=
  ofIsPinnedIso_coordinate _ _

end TauCeti.SplitMaximalTorus.RootModel.PinnedAction

end Restriction

variable {R : Type w} [CommRing R] [IsDomain R] [CharZero R] {H : _root_.CommHopfAlgCat.{w} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {p : TauCeti.Pinning R H r}
  {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction (D.base.dualGaloisAction D.basedGaloisAction))
  (L' : N.PinnedAction
    ((D.baseChange φ).base.dualGaloisAction (D.baseChange φ).basedGaloisAction))

namespace TauCeti.SplitMaximalTorus.RootModel.PinnedAction

/-- **The action on the dual group of `G_K` is the restriction of that for `G`**, for every lift. -/
theorem coordinate_eq_comp_restrictAbsoluteGaloisGroup : L'.coordinate =
    L.coordinate.comp
        (toAlgEquiv.symm.toMonoidHom.comp φ.restrictAbsoluteGaloisGroup.toMonoidHom) := by
  rw [Subsingleton.elim L' (L.baseChange φ), baseChange_coordinate]

end TauCeti.SplitMaximalTorus.RootModel.PinnedAction

namespace TauCeti.Langlands.LGroup

variable (A : Type*) [CommRing A] [Algebra R A]

/-- **The homomorphism from the L-group of `G_K` to the L-group of `G`** given by an embedding `φ`
of the algebraic closures: the identity of the dual group and the restriction `Γ_K → Γ_k`. -/
def ofFieldExtension : LGroup L'.coordinate A →* LGroup L.coordinate A :=
  map (𝟙 H) (toAlgEquiv.symm.toMonoidHom.comp φ.restrictAbsoluteGaloisGroup.toMonoidHom)
    (fun σ ↦ by simp [L.coordinate_eq_comp_restrictAbsoluteGaloisGroup L']) A

/-- The definition of `ofFieldExtension`, in terms of the functoriality of the L-group. -/
theorem ofFieldExtension_def : ofFieldExtension L L' A =
    map (𝟙 H) (toAlgEquiv.symm.toMonoidHom.comp φ.restrictAbsoluteGaloisGroup.toMonoidHom)
      (fun σ ↦ by simp [L.coordinate_eq_comp_restrictAbsoluteGaloisGroup L']) A :=
  (rfl)

@[simp]
theorem ofFieldExtension_left (x : LGroup L'.coordinate A) :
    (ofFieldExtension L L' A x).left = x.left := by
  simp [ofFieldExtension]

@[simp]
theorem ofFieldExtension_right (x : LGroup L'.coordinate A) :
    (ofFieldExtension L L' A x).right =
      toAlgEquiv.symm (φ.restrictAbsoluteGaloisGroup x.right) :=
  map_right ..

@[simp]
theorem ofFieldExtension_inl (g : WithConv (H →ₐ[R] A)) :
    ofFieldExtension L L' A (inl g) = inl g := by
  simp [ofFieldExtension]

@[simp]
theorem ofFieldExtension_inr (σ : Field.absoluteGaloisGroup K) :
    ofFieldExtension L L' A (inr σ) = inr (toAlgEquiv.symm (φ.restrictAbsoluteGaloisGroup σ)) :=
  map_inr ..

/-- **The L-group of `G_K` is the pullback of the L-group of `G`** along `Γ_K → Γ_k`. -/
theorem existsUnique_ofFieldExtension_eq {x : LGroup L.coordinate A}
    {σ : Field.absoluteGaloisGroup K}
    (h : x.right = toAlgEquiv.symm (φ.restrictAbsoluteGaloisGroup σ)) :
    ∃! y : LGroup L'.coordinate A, ofFieldExtension L L' A y = x ∧ y.right = σ :=
  existsUnique_map_eq _ _ _ A (by simp [Function.bijective_id]) h

/-- The homomorphism from the L-group of `G_K` to that of `G` is natural in the coefficients. -/
theorem mapValue_ofFieldExtension {B : Type*} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (x : LGroup L'.coordinate A) :
    mapValue _ f (ofFieldExtension L L' A x) = ofFieldExtension L L' B (mapValue _ f x) :=
  mapValue_map ..

/-- The homomorphism from the L-group of `G_K` to that of `G` is continuous. -/
theorem continuous_ofFieldExtension [TopologicalSpace A] :
    Continuous (ofFieldExtension L L' A) :=
  continuous_map _ _ _ A φ.restrictAbsoluteGaloisGroup.continuous_toFun

section Embedding

variable (γ : Field.absoluteGaloisGroup k) (L'' : N.PinnedAction
  ((D.baseChange (φ.comp (toAlgEquiv γ).toAlgHom)).base.dualGaloisAction
    (D.baseChange (φ.comp (toAlgEquiv γ).toAlgHom)).basedGaloisAction))

/-- **The L-group of `G_K` for another embedding of the algebraic closures.** The L-group for
`φ ∘ γ` is isomorphic to that for `φ`, through the action of `γ` on the dual group and the identity
of `Γ_K`. -/
def changeOfEmbedding : LGroup L''.coordinate A ≃* LGroup L'.coordinate A :=
  changeOfPinning A (L.isPinnedIso_coordinate γ) L'' L'
    (D.dualGaloisAction_baseChange_eq_autCongr φ γ)

/-- **The change of embedding is a change of pinning**, for the dual action of `γ` on the root datum
and its lift to the dual group. -/
theorem changeOfEmbedding_def : changeOfEmbedding L L' A γ L'' =
    changeOfPinning A (L.isPinnedIso_coordinate γ) L'' L'
      (D.dualGaloisAction_baseChange_eq_autCongr φ γ) :=
  (rfl)

/-- On the dual group the change of embedding is the action of `γ`. -/
@[simp]
theorem changeOfEmbedding_left (x : LGroup L''.coordinate A) :
    (changeOfEmbedding L L' A γ L'' x).left =
      CommHopfAlgCat.pointsAction L.coordinate A γ x.left := by
  rw [changeOfEmbedding, changeOfPinning_left, CommHopfAlgCat.pointsAction_apply,
    Aut.inv_asIso, Iso.symm_hom]

@[simp]
theorem changeOfEmbedding_right (x : LGroup L''.coordinate A) :
    (changeOfEmbedding L L' A γ L'' x).right = x.right :=
  changeOfPinning_right ..

@[simp]
theorem changeOfEmbedding_inl (g : WithConv (H →ₐ[R] A)) :
    changeOfEmbedding L L' A γ L'' (inl g) =
      inl (CommHopfAlgCat.pointsAction L.coordinate A γ g) :=
  SemidirectProduct.ext (by simp) (by simp)

@[simp]
theorem changeOfEmbedding_inr (σ : Field.absoluteGaloisGroup K) :
    changeOfEmbedding L L' A γ L'' (inr σ) = inr σ :=
  changeOfPinning_inr ..

/-- The change of embedding is natural in the coefficients. -/
theorem mapValue_changeOfEmbedding {B : Type*} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (x : LGroup L''.coordinate A) :
    mapValue _ f (changeOfEmbedding L L' A γ L'' x) =
      changeOfEmbedding L L' B γ L'' (mapValue _ f x) :=
  mapValue_changeOfPinning ..

/-- The change of embedding is continuous. -/
theorem continuous_changeOfEmbedding [TopologicalSpace A] :
    Continuous (changeOfEmbedding L L' A γ L'') :=
  continuous_changeOfPinning ..

/-- **The change of embedding is conjugation by `γ` in the L-group of `G`.** -/
theorem ofFieldExtension_changeOfEmbedding (x : LGroup L''.coordinate A) :
    ofFieldExtension L L' A (changeOfEmbedding L L' A γ L'' x) =
      inr γ * ofFieldExtension L L'' A x * (inr γ)⁻¹ := by
  rw [ofFieldExtension, ofFieldExtension, ← map_congr_eq_conj A _ _ (γ := γ) fun σ ↦ ?_]
  · exact congrArg _ (SemidirectProduct.ext (by
      rw [changeOfEmbedding_left, congr_left, CommHopfAlgCat.pointsAction_apply, Aut.inv_asIso,
        Iso.symm_hom]) (by simp))
  · simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      ContinuousMonoidHom.coe_toMonoidHom]
    rw [φ.restrictAbsoluteGaloisGroup_comp (toAlgEquiv γ), map_mul, map_mul, map_inv,
      MulEquiv.symm_apply_apply]

end Embedding

end TauCeti.Langlands.LGroup
