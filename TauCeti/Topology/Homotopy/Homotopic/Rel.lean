/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic

/-!
# Shrinking the fixed set of a relative homotopy, and pointed homotopy

A homotopy relative to a set `S` fixes every point of `S` at all times, so it is also a homotopy
relative to every subset of `S`. This lets relative homotopies obtained relative to different sets
be composed relative to a common subset. Precomposed with a map `e`, it is a homotopy relative to
the preimage `e ⁻¹' S`, with a converse when `e` is a homeomorphism, and composites of relative
homotopies are again relative homotopies.

Homotopy relative to a single point is pointed homotopy: it is an equivalence relation on the
pointed maps `(Y, y₀) → (X, x)`, whose classes are the pointed homotopy classes of maps.

## Main declarations

* `ContinuousMap.HomotopyRel.mono`: a homotopy relative to `S` as a homotopy relative to `T ⊆ S`.
* `ContinuousMap.HomotopicRel.mono`: maps homotopic relative to `S` are homotopic relative to
  every `T ⊆ S`.
* `ContinuousMap.HomotopyRel.precomp`, `ContinuousMap.HomotopicRel.precomp`: precomposing a
  homotopy relative to `S` with `e` gives a homotopy relative to `e ⁻¹' S`.
* `ContinuousMap.homotopicRel_comp_homeomorph_iff`, `ContinuousMap.homotopic_comp_homeomorph_iff`:
  precomposing with a homeomorphism `e` identifies homotopy relative to `e ⁻¹' S` with homotopy
  relative to `S`, and free homotopy of precomposed maps with free homotopy.
* `Homeomorph.homotopicQuotientCongr`: post-composition with a homeomorphism is a bijection of
  free homotopy classes.
* `Homeomorph.homotopicRelQuotCongr`: precomposition with a homeomorphism is a bijection of
  relative homotopy classes of maps satisfying transported predicates.
* `ContinuousMap.HomotopicRel.comp`: relative homotopies compose.
* `ContinuousMap.HomotopicRel.comp_id`: self-maps homotopic to the identity relative to `S` are
  closed under composition.
* `ContinuousMap.HomotopicRel.mapsTo_self`: a self-map homotopic to the identity relative to `S`
  maps `S` into itself.
* `TauCeti.homotopicSetoid` and `TauCeti.pointedHomotopySetoid`: free homotopy on `C(X, Y)` and
  pointed homotopy on pointed maps, packaged as setoids.
-/

public section

open unitInterval

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ : C(X, Y)} {S T : Set X}

/-- A homotopy relative to `S` is a homotopy relative to every subset of `S`. -/
def HomotopyRel.mono (F : HomotopyRel f₀ f₁ S) (hTS : T ⊆ S) : HomotopyRel f₀ f₁ T where
  toFun := F
  continuous_toFun := F.continuous
  map_zero_left := F.apply_zero
  map_one_left := F.apply_one
  prop' t _ hx := F.prop t _ (hTS hx)

/-- Shrinking the fixed set does not change the homotopy. -/
@[simp]
lemma HomotopyRel.mono_apply (F : HomotopyRel f₀ f₁ S) (hTS : T ⊆ S) (x : I × X) :
    F.mono hTS x = F x :=
  (rfl)

/-- Maps homotopic relative to `S` are homotopic relative to every subset of `S`. -/
theorem HomotopicRel.mono (h : HomotopicRel f₀ f₁ S) (hTS : T ⊆ S) : HomotopicRel f₀ f₁ T :=
  h.map (·.mono hTS)

variable {x : X} {y : Y}

/-- Every time slice of a pointed homotopy preserves the basepoint. -/
theorem HomotopyRel.curry_apply_eq (F : HomotopyRel f₀ f₁ {x}) (hf : f₀ x = y) (t : I) :
    F.toHomotopy.curry t x = y :=
  (F.prop t x (Set.mem_singleton x)).trans hf

/-- If the first endpoint of a pointed homotopy is based, so is the second. -/
theorem HomotopicRel.snd_apply_eq (h : HomotopicRel f₀ f₁ {x}) (hf : f₀ x = y) : f₁ x = y :=
  (h.fst_eq_snd (Set.mem_singleton x)).symm.trans hf

/-- A pointed homotopy left inverse of a based map sends the basepoint back. -/
theorem HomotopicRel.apply_eq_of_comp {f : C(X, Y)} {g : C(Y, X)}
    (h : HomotopicRel (g.comp f) (ContinuousMap.id X) {x}) (hf : f x = y) : g y = x := by
  rw [← hf]
  exact h.fst_eq_snd (Set.mem_singleton x)

variable {W : Type*} [TopologicalSpace W]

/-- Precomposing a homotopy relative to `S` with `e : C(W, X)` gives a homotopy relative to the
preimage `e ⁻¹' S`. -/
def HomotopyRel.precomp (F : HomotopyRel f₀ f₁ S) (e : C(W, X)) :
    HomotopyRel (f₀.comp e) (f₁.comp e) (e ⁻¹' S) where
  toHomotopy := F.toHomotopy.compContinuousMap e
  prop' t _ hx := F.prop t _ hx

/-- The precomposed homotopy is the original homotopy evaluated at the image point. -/
@[simp]
lemma HomotopyRel.precomp_apply (F : HomotopyRel f₀ f₁ S) (e : C(W, X)) (x : I × W) :
    F.precomp e x = F (x.1, e x.2) :=
  (rfl)

/-- If `f₀` and `f₁` are homotopic relative to `S`, then `f₀ ∘ e` and `f₁ ∘ e` are homotopic
relative to `e ⁻¹' S`. -/
theorem HomotopicRel.precomp (h : HomotopicRel f₀ f₁ S) (e : C(W, X)) :
    HomotopicRel (f₀.comp e) (f₁.comp e) (e ⁻¹' S) :=
  h.map (·.precomp e)

/-- Precomposition with a homeomorphism `e : W ≃ₜ X` identifies homotopy relative to `e ⁻¹' S`
with homotopy relative to `S`. -/
theorem homotopicRel_comp_homeomorph_iff (e : W ≃ₜ X) :
    HomotopicRel (f₀.comp e.toContinuousMap) (f₁.comp e.toContinuousMap) (e ⁻¹' S) ↔
      HomotopicRel f₀ f₁ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.precomp e.toContinuousMap⟩
  simpa [comp_assoc, Set.preimage_preimage] using h.precomp e.symm.toContinuousMap

/-- Precomposition with a homeomorphism `e : W ≃ₜ X` identifies free homotopy of precomposed maps
with free homotopy. -/
theorem homotopic_comp_homeomorph_iff (e : W ≃ₜ X) :
    Homotopic (f₀.comp e.toContinuousMap) (f₁.comp e.toContinuousMap) ↔ Homotopic f₀ f₁ := by
  simpa using homotopicRel_comp_homeomorph_iff (f₀ := f₀) (f₁ := f₁) (S := ∅) e

/-- A self-map homotopic to the identity relative to `S` fixes `S` pointwise, so it maps `S` into
itself. -/
theorem HomotopicRel.mapsTo_self {f : C(X, X)} (h : HomotopicRel f (ContinuousMap.id X) S) :
    Set.MapsTo f S S :=
  (Set.mapsTo_id S).congr fun _ hx ↦ (h.fst_eq_snd hx).symm

/-- Homotopies relative to `T` and to `S` compose to a homotopy relative to `S` when the inner
map carries `S` into `T`, the relative form of `ContinuousMap.Homotopic.comp`. -/
theorem HomotopicRel.comp {Z : Type*} [TopologicalSpace Z] {g₀ g₁ : C(Y, Z)} {T : Set Y}
    (hg : HomotopicRel g₀ g₁ T) (hf : HomotopicRel f₀ f₁ S) (hST : Set.MapsTo f₀ S T) :
    HomotopicRel (g₀.comp f₀) (g₁.comp f₁) S :=
  ((hg.precomp f₀).mono hST.subset_preimage).trans (hf.comp_continuousMap g₁)

/-- Self-maps homotopic to the identity relative to `S` are closed under composition. -/
theorem HomotopicRel.comp_id {f g : C(X, X)} (hg : HomotopicRel g (ContinuousMap.id X) S)
    (hf : HomotopicRel f (ContinuousMap.id X) S) :
    HomotopicRel (g.comp f) (ContinuousMap.id X) S :=
  hg.comp hf hf.mapsTo_self

end ContinuousMap

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Free homotopy as an equivalence relation on continuous maps `C(X, Y)`. Its classes are the
free homotopy classes `[X, Y]`. -/
def homotopicSetoid (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Setoid C(X, Y) where
  r := ContinuousMap.Homotopic
  iseqv := ContinuousMap.Homotopic.equivalence

/-- Two continuous maps are related by `TauCeti.homotopicSetoid` exactly when they are freely
homotopic. -/
lemma homotopicSetoid_iff {f g : C(X, Y)} :
    homotopicSetoid X Y f g ↔ f.Homotopic g :=
  Iff.rfl

variable (X) in
/-- Post-composition with a homeomorphism `e : Y ≃ₜ Y'` is a bijection of free homotopy classes
`[X, Y] ≃ [X, Y']`. -/
def _root_.Homeomorph.homotopicQuotientCongr {Y' : Type*} [TopologicalSpace Y'] (e : Y ≃ₜ Y') :
    Quotient (homotopicSetoid X Y) ≃ Quotient (homotopicSetoid X Y') where
  toFun := Quotient.map (fun f ↦ e.toContinuousMap.comp f) fun _ _ h ↦
    homotopicSetoid_iff.2 ((ContinuousMap.Homotopic.refl _).comp (homotopicSetoid_iff.1 h))
  invFun := Quotient.map (fun f ↦ e.symm.toContinuousMap.comp f) fun _ _ h ↦
    homotopicSetoid_iff.2 ((ContinuousMap.Homotopic.refl _).comp (homotopicSetoid_iff.1 h))
  left_inv := Quotient.ind fun f ↦ congrArg (Quotient.mk _) <| by
    dsimp only
    rw [← ContinuousMap.comp_assoc, Homeomorph.symm_comp_toContinuousMap,
      ContinuousMap.id_comp]
  right_inv := Quotient.ind fun f ↦ congrArg (Quotient.mk _) <| by
    dsimp only
    rw [← ContinuousMap.comp_assoc, Homeomorph.toContinuousMap_comp_symm,
      ContinuousMap.id_comp]

@[simp]
theorem _root_.Homeomorph.homotopicQuotientCongr_mk {Y' : Type*} [TopologicalSpace Y']
    (e : Y ≃ₜ Y') (f : C(X, Y)) :
    e.homotopicQuotientCongr X (Quotient.mk _ f) = Quotient.mk _ (e.toContinuousMap.comp f) :=
  (rfl)

@[simp]
theorem _root_.Homeomorph.homotopicQuotientCongr_symm_mk {Y' : Type*} [TopologicalSpace Y']
    (e : Y ≃ₜ Y') (f : C(X, Y')) :
    (e.homotopicQuotientCongr X).symm (Quotient.mk _ f) =
      Quotient.mk _ (e.symm.toContinuousMap.comp f) :=
  (rfl)

section

variable {W : Type*} [TopologicalSpace W] {S : Set X} {T : Set W}
  {P : C(X, Y) → Prop} {Q : C(W, Y) → Prop}

/-- Precomposition with a homeomorphism gives a bijection on relative homotopy classes
when the fixed sets and the predicates on representatives correspond under precomposition. -/
def _root_.Homeomorph.homotopicRelQuotCongr (e : W ≃ₜ X) (hST : e ⁻¹' S = T)
    (hPQ : ∀ f, P f ↔ Q (f.comp e.toContinuousMap)) :
    Quot (fun f g : Subtype P ↦ f.val.HomotopicRel g.val S) ≃
      Quot (fun f g : Subtype Q ↦ f.val.HomotopicRel g.val T) :=
  Quot.congr
    (Equiv.subtypeEquiv
      { toFun f := f.comp e.toContinuousMap
        invFun f := f.comp e.symm.toContinuousMap
        left_inv f := by
          dsimp only
          rw [ContinuousMap.comp_assoc, e.toContinuousMap_comp_symm, ContinuousMap.comp_id]
        right_inv f := by
          dsimp only
          rw [ContinuousMap.comp_assoc, e.symm_comp_toContinuousMap, ContinuousMap.comp_id] }
      hPQ)
    fun f g ↦ by
      simp only [Equiv.subtypeEquiv_apply, Equiv.coe_fn_mk]
      rw [← hST, ContinuousMap.homotopicRel_comp_homeomorph_iff]

/-- On representatives, the relative class bijection precomposes with the homeomorphism. -/
@[simp]
theorem _root_.Homeomorph.homotopicRelQuotCongr_mk (e : W ≃ₜ X) (hST : e ⁻¹' S = T)
    (hPQ : ∀ f, P f ↔ Q (f.comp e.toContinuousMap)) (f : Subtype P) :
    e.homotopicRelQuotCongr hST hPQ (Quot.mk _ f) =
      Quot.mk _ ⟨f.val.comp e.toContinuousMap, (hPQ f.val).mp f.property⟩ :=
  Quot.congr_mk _ _ f

/-- On representatives, the inverse relative class bijection precomposes with the
inverse homeomorphism. -/
@[simp]
theorem _root_.Homeomorph.homotopicRelQuotCongr_symm_mk (e : W ≃ₜ X) (hST : e ⁻¹' S = T)
    (hPQ : ∀ f, P f ↔ Q (f.comp e.toContinuousMap)) (f : Subtype Q) :
    (e.homotopicRelQuotCongr hST hPQ).symm (Quot.mk _ f) =
      Quot.mk _ ⟨f.val.comp e.symm.toContinuousMap, (hPQ _).mpr (by
        simpa only [ContinuousMap.comp_assoc, e.symm_comp_toContinuousMap, ContinuousMap.comp_id]
          using f.property)⟩ := by
  rw [Equiv.symm_apply_eq, Homeomorph.homotopicRelQuotCongr_mk]
  apply congrArg (Quot.mk _) (Subtype.ext ?_)
  simp only [ContinuousMap.comp_assoc, e.symm_comp_toContinuousMap, ContinuousMap.comp_id]

end

/-- Pointed homotopy, homotopy relative to the base point, as an equivalence relation on the
pointed maps `(Y, y₀) → (X, x)`.  Its classes are the pointed homotopy classes of maps. -/
def pointedHomotopySetoid (y₀ : Y) (x : X) : Setoid {f : C(Y, X) // f y₀ = x} where
  r f g := f.val.HomotopicRel g.val {y₀}
  iseqv := ⟨fun f ↦ .refl f.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma pointedHomotopySetoid_iff {y₀ : Y} {x : X} {f g : {f : C(Y, X) // f y₀ = x}} :
    pointedHomotopySetoid y₀ x f g ↔ f.val.HomotopicRel g.val {y₀} :=
  Iff.rfl

end TauCeti
