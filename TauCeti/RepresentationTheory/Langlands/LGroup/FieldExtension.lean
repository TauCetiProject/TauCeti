/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.PinnedAction
public import TauCeti.RepresentationTheory.Langlands.LGroup.ChangeOfPinning

/-!
# The L-group after extension of the ground field

Let `G` be a reductive group over a field `k` with an absolute root datum `D`, and let `K / k` be a
field extension. Let `φ` be an embedding over `k` of the algebraic closure of `k` in that of `K`,
for example for a number field `k` and a completion `K`. The absolute root datum `D.baseChange φ`
of `G_K` has the same root datum as `D`, so `G` and `G_K` have the same dual group. Let it be a
pinned group over a domain `R` of characteristic zero.

Let `W` and `W'` be groups with homomorphisms `f : W → Γ_k` and `f' : W' → Γ_K` to the absolute
Galois groups, and let `g : W' → W` be a homomorphism over the restriction `Γ_K → Γ_k` along `φ`.
For the Galois form of the L-group, `f` and `f'` are the identities and `g` is the restriction. For
the Weil form, `W` and `W'` are the Weil groups. Let `L` and `L'` be lifts to the dual group of the
actions of `W` and of `W'` on the dual based root data of `G` and of `G_K`. Then `W'` acts through
`g` (`TauCeti.AbsoluteRootData.pinnedAction_baseChange_coordinate`). This file shows that the
L-group of `G_K` is the pullback of the L-group of `G` along `g`.

Another embedding is `φ ∘ f γ` with `γ` in `W`. The two L-groups of `G_K` are isomorphic through the
action of `γ` on the dual group. This isomorphism is the change of pinning for the canonical
equivalence `TauCeti.AbsoluteRootData.comparison_baseChange_comp_toAlgEquiv` of root data, and it
becomes conjugation by `γ` in the L-group of `G`.

## Main definitions

* `TauCeti.Langlands.LGroup.ofFieldExtension`: the homomorphism from the L-group of `G_K` to that
  of `G`.
* `TauCeti.Langlands.LGroup.changeOfEmbedding`: the isomorphism between the L-groups of `G_K` for
  two embeddings.

## Main results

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
  {W W' : Type*} [Group W] [Group W'] {f : W →* Field.absoluteGaloisGroup k}
  {f' : W' →* Field.absoluteGaloisGroup K} {g : W' →* W}
  (hg : ∀ w, f (g w) = toAlgEquiv.symm (φ.restrictAbsoluteGaloisGroup (f' w)))

variable {R : Type w} [CommRing R] [IsDomain R] [CharZero R] {H : _root_.CommHopfAlgCat.{w} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {p : TauCeti.Pinning R H r}
  {N : p.torus.RootModel p.borel D.base.flip}
  (L : N.PinnedAction (D.base.dualGaloisAction (D.basedGaloisAction.comp f)))
  (L' : N.PinnedAction
    ((D.baseChange φ).base.dualGaloisAction ((D.baseChange φ).basedGaloisAction.comp f')))

namespace TauCeti.Langlands.LGroup

variable (A : Type*) [CommRing A] [Algebra R A]

/-- **The homomorphism from the L-group of `G_K` to the L-group of `G`** given by an embedding `φ`
of the algebraic closures and a homomorphism `g : W' → W` over the restriction `Γ_K → Γ_k` along
`φ`: the identity of the dual group and `g`. -/
def ofFieldExtension : LGroup L'.coordinate A →* LGroup L.coordinate A :=
  map (𝟙 H) g (fun w ↦ by simp [D.pinnedAction_baseChange_coordinate L hg L']) A

/-- The definition of `ofFieldExtension`, in terms of the functoriality of the L-group. -/
theorem ofFieldExtension_def : ofFieldExtension hg L L' A =
    map (𝟙 H) g (fun w ↦ by simp [D.pinnedAction_baseChange_coordinate L hg L']) A :=
  (rfl)

@[simp]
theorem ofFieldExtension_left (x : LGroup L'.coordinate A) :
    (ofFieldExtension hg L L' A x).left = x.left := by
  simp [ofFieldExtension]

@[simp]
theorem ofFieldExtension_right (x : LGroup L'.coordinate A) :
    (ofFieldExtension hg L L' A x).right = g x.right :=
  map_right ..

@[simp]
theorem ofFieldExtension_inl (y : WithConv (H →ₐ[R] A)) :
    ofFieldExtension hg L L' A (inl y) = inl y := by
  simp [ofFieldExtension]

@[simp]
theorem ofFieldExtension_inr (w : W') : ofFieldExtension hg L L' A (inr w) = inr (g w) :=
  map_inr ..

/-- **The L-group of `G_K` is the pullback of the L-group of `G`** along `g : W' → W`. -/
theorem existsUnique_ofFieldExtension_eq {x : LGroup L.coordinate A} {w : W'} (h : x.right = g w) :
    ∃! y : LGroup L'.coordinate A, ofFieldExtension hg L L' A y = x ∧ y.right = w :=
  existsUnique_map_eq _ _ _ A (by simp [Function.bijective_id]) h

/-- The homomorphism from the L-group of `G_K` to that of `G` is natural in the coefficients. -/
theorem mapValue_ofFieldExtension {B : Type*} [CommRing B] [Algebra R B] (j : A →ₐ[R] B)
    (x : LGroup L'.coordinate A) :
    mapValue _ j (ofFieldExtension hg L L' A x) = ofFieldExtension hg L L' B (mapValue _ j x) :=
  mapValue_map ..

/-- The homomorphism from the L-group of `G_K` to that of `G` is continuous if `g` is. -/
theorem continuous_ofFieldExtension [TopologicalSpace A] [TopologicalSpace W] [TopologicalSpace W']
    (hc : Continuous g) : Continuous (ofFieldExtension hg L L' A) :=
  continuous_map _ _ _ A hc

section Embedding

variable (γ : W) (L'' : N.PinnedAction
  ((D.baseChange (φ.comp (toAlgEquiv (f γ)).toAlgHom)).base.dualGaloisAction
    ((D.baseChange (φ.comp (toAlgEquiv (f γ)).toAlgHom)).basedGaloisAction.comp f')))

/-- **The L-group of `G_K` for another embedding of the algebraic closures.** The L-group for
`φ ∘ f γ` is isomorphic to that for `φ`, through the action of `γ` on the dual group and the
identity of `W'`. -/
def changeOfEmbedding : LGroup L''.coordinate A ≃* LGroup L'.coordinate A :=
  changeOfPinning A (L.isPinnedIso_coordinate γ) L'' L'
    fun w ↦ by simpa only [RootPairing.Base.dualGaloisAction_comp, MonoidHom.comp_apply] using
      D.dualGaloisAction_baseChange_eq_autCongr φ (f γ) (f' w)

/-- **The change of embedding is a change of pinning**, for the dual action of `γ` on the root datum
and its lift to the dual group. -/
theorem changeOfEmbedding_def : changeOfEmbedding L L' A γ L'' =
    changeOfPinning A (L.isPinnedIso_coordinate γ) L'' L'
      fun w ↦ by simpa only [RootPairing.Base.dualGaloisAction_comp, MonoidHom.comp_apply] using
        D.dualGaloisAction_baseChange_eq_autCongr φ (f γ) (f' w) :=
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
theorem changeOfEmbedding_inl (y : WithConv (H →ₐ[R] A)) :
    changeOfEmbedding L L' A γ L'' (inl y) =
      inl (CommHopfAlgCat.pointsAction L.coordinate A γ y) :=
  SemidirectProduct.ext (by simp) (by simp)

@[simp]
theorem changeOfEmbedding_inr (w : W') : changeOfEmbedding L L' A γ L'' (inr w) = inr w :=
  changeOfPinning_inr ..

/-- The change of embedding is natural in the coefficients. -/
theorem mapValue_changeOfEmbedding {B : Type*} [CommRing B] [Algebra R B] (j : A →ₐ[R] B)
    (x : LGroup L''.coordinate A) :
    mapValue _ j (changeOfEmbedding L L' A γ L'' x) =
      changeOfEmbedding L L' B γ L'' (mapValue _ j x) :=
  mapValue_changeOfPinning ..

/-- The change of embedding is continuous. -/
theorem continuous_changeOfEmbedding [TopologicalSpace A] [TopologicalSpace W'] :
    Continuous (changeOfEmbedding L L' A γ L'') :=
  continuous_changeOfPinning ..

/-- **The change of embedding is conjugation by `γ` in the L-group of `G`.** For the embedding
`φ ∘ f γ` the group `W'` maps to `W` through the conjugate `g' = γ⁻¹ g γ` of `g`. -/
theorem ofFieldExtension_changeOfEmbedding {g' : W' →* W} (h : ∀ w, g' w = γ⁻¹ * g w * γ)
    (x : LGroup L''.coordinate A) :
    ofFieldExtension hg L L' A (changeOfEmbedding L L' A γ L'' x) =
      inr γ * ofFieldExtension (g := g') (fun w ↦ by
        rw [h, map_mul, map_mul, map_inv, hg, φ.restrictAbsoluteGaloisGroup_comp, map_mul, map_mul,
          map_inv, MulEquiv.symm_apply_apply]) L L'' A x * (inr γ)⁻¹ := by
  rw [ofFieldExtension, ofFieldExtension, ← map_congr_eq_conj A _ _ h]
  exact congrArg _ (SemidirectProduct.ext (by
    rw [changeOfEmbedding_left, congr_left, CommHopfAlgCat.pointsAction_apply, Aut.inv_asIso,
      Iso.symm_hom]) (by simp))

end Embedding

end TauCeti.Langlands.LGroup
