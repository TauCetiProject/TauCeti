/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.LocalAtTarget

/-!
# Restricting maps over a base to preimages

For continuous maps `p : E → B` and `q : E' → B`, a map `f : E → E'` over `B` (`q ∘ f = p`) carries
the preimage `p⁻¹(S)` of a subset `S` of `B` into `q⁻¹(S)`. This file records the restriction
`TauCeti.restrictPreimageMap S hf : C(p ⁻¹' S, q ⁻¹' S)` and its functoriality, and the
restriction `TauCeti.restrictPreimageHomotopy` of a homotopy through maps over `B`. Restricting a
closed embedding over `B` to the parts over `S` gives a closed embedding
(`Topology.IsClosedEmbedding.restrictPreimageMap`).

For a continuous map `p : E → B` and a subset `S` of `B`, the restriction `p⁻¹(S) → S` is
`ContinuousMap.restrictPreimage`. It is the restriction of `p` along the two inclusions
(`ContinuousMap.comp_subtypeVal_eq_subtypeVal_comp_restrictPreimage`), and its fibre over a point of
`S` is the fibre of `p` (`ContinuousMap.preimageSingletonHomeomorphFiber`). For subsets `A ⊆ A'` the
restrictions over `A` and `A'` commute with the inclusions
(`ContinuousMap.restrictPreimage_comp_inclusion`). A local section over `S` gives a section
of the restricted projection (`ContinuousMap.restrictSection`).

A map `f` which restricts to maps `p⁻¹(b) → p₁⁻¹(r b)` of fibres forms a commutative square with
`r`, that is, `p₁ ∘ f = r ∘ p` (`ContinuousMap.comp_eq_comp_of_fiber`).
-/

public section

universe u u' u'' v

namespace TauCeti

variable {E : Type u} {E' : Type u'} {E'' : Type u''} {B : Type v} [TopologicalSpace E]
  [TopologicalSpace E'] [TopologicalSpace E''] [TopologicalSpace B]

/-- A map `f` over `B` restricts to a map between the preimages of a subset `S` of `B`. -/
def restrictPreimageMap {p : C(E, B)} {q : C(E', B)} (S : Set B) {f : C(E, E')}
    (hf : q.comp f = p) : C(p ⁻¹' S, q ⁻¹' S) :=
  ⟨fun e : p ⁻¹' S ↦ ⟨f e.val, by
    rw [Set.mem_preimage, ← ContinuousMap.comp_apply, hf]
    exact e.property⟩, by fun_prop⟩

@[simp]
theorem coe_restrictPreimageMap {p : C(E, B)} {q : C(E', B)} (S : Set B) {f : C(E, E')}
    (hf : q.comp f = p) (e : p ⁻¹' S) : (restrictPreimageMap S hf e : E') = f e :=
  (rfl)

@[simp]
theorem restrictPreimageMap_comp {p : C(E, B)} {q : C(E', B)} {r : C(E'', B)} (S : Set B)
    {f : C(E, E')} {g : C(E', E'')} (hf : q.comp f = p) (hg : r.comp g = q) :
    (restrictPreimageMap S hg).comp (restrictPreimageMap S hf) =
      restrictPreimageMap (f := g.comp f) S (by rw [← ContinuousMap.comp_assoc, hg, hf]) :=
  (rfl)

@[simp]
theorem restrictPreimageMap_id {p : C(E, B)} (S : Set B) :
    restrictPreimageMap (f := .id E) S (ContinuousMap.comp_id p) = .id _ :=
  (rfl)

/-- A homotopy between maps `f` and `g` over `B`, through maps over `B`, restricts to a homotopy
between the restrictions of `f` and `g` to the preimages of a subset `S` of `B`. -/
def restrictPreimageHomotopy {p : C(E, B)} {q : C(E', B)} (S : Set B) {f g : C(E, E')}
    (H : f.Homotopy g) (hH : ∀ t e, q (H (t, e)) = p e) (hf : q.comp f = p)
    (hg : q.comp g = p) : (restrictPreimageMap S hf).Homotopy (restrictPreimageMap S hg) where
  toFun x := ⟨H (x.1, x.2.val), by
    rw [Set.mem_preimage, hH]
    exact x.2.property⟩
  continuous_toFun := by fun_prop
  map_zero_left e := Subtype.ext ((H.apply_zero e).trans (coe_restrictPreimageMap S hf e).symm)
  map_one_left e := Subtype.ext ((H.apply_one e).trans (coe_restrictPreimageMap S hg e).symm)

@[simp]
theorem coe_restrictPreimageHomotopy_apply {p : C(E, B)} {q : C(E', B)} (S : Set B)
    {f g : C(E, E')} (H : f.Homotopy g) (hH : ∀ t e, q (H (t, e)) = p e) (hf : q.comp f = p)
    (hg : q.comp g = p) (x : unitInterval × p ⁻¹' S) :
    (restrictPreimageHomotopy S H hH hf hg x : E') = H (x.1, x.2.val) :=
  (rfl)

end TauCeti

namespace ContinuousMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {S : Set B} {b : B}

/-- A section of `p` over a subset `S`, viewed as a section of `p⁻¹(S) → S`. The section need
not be continuous. -/
def restrictSection (p : C(E, B)) {s : B → E} (hs : ∀ b ∈ S, p (s b) = b) (b : S) :
    p ⁻¹' S :=
  ⟨s b, by rw [Set.mem_preimage, hs b b.property]; exact b.property⟩

@[simp]
theorem coe_restrictSection (p : C(E, B)) {s : B → E} (hs : ∀ b ∈ S, p (s b) = b) (b : S) :
    (p.restrictSection hs b : E) = s b :=
  (rfl)

@[simp]
theorem restrictPreimage_restrictSection (p : C(E, B)) {s : B → E}
    (hs : ∀ b ∈ S, p (s b) = b) (b : S) :
    S.restrictPreimage p (p.restrictSection hs b) = b :=
  Subtype.ext (hs b b.property)

/-- The square comparing the restriction `p⁻¹(S) → S` of `p : E → B` with `p` commutes. -/
theorem comp_subtypeVal_eq_subtypeVal_comp_restrictPreimage (p : C(E, B)) (S : Set B) :
    p.comp (.subtypeVal (p ⁻¹' S)) = (subtypeVal S).comp (p.restrictPreimage S) :=
  rfl

/-- For `A ⊆ A'`, the square of the restrictions `p⁻¹(A) → A` and `p⁻¹(A') → A'` of `p : E → B`,
with the inclusions as horizontal maps, commutes. -/
theorem restrictPreimage_comp_inclusion (p : C(E, B)) {A A' : Set B} (h : A ⊆ A') :
    (p.restrictPreimage A').comp (.inclusion (Set.preimage_mono h)) =
      (inclusion h).comp (p.restrictPreimage A) :=
  rfl

/-- **Squares from maps of fibres.** If `f : E → E₁` restricts to maps `φ b : p⁻¹(b) → p₁⁻¹(r b)` of
fibres, for every `b`, then `p₁ ∘ f = r ∘ p`. -/
theorem comp_eq_comp_of_fiber {E₁ B₁ : Type*} [TopologicalSpace E₁] [TopologicalSpace B₁]
    {p : C(E, B)} {p₁ : C(E₁, B₁)} {f : C(E, E₁)} {r : C(B, B₁)}
    {φ : ∀ b, C(p ⁻¹' {b}, p₁ ⁻¹' {r b})} (hφ : ∀ b x, (φ b x : E₁) = f x) :
    p₁.comp f = r.comp p := by
  ext e
  have h : p₁ (φ (p e) ⟨e, rfl⟩) = r (p e) := (φ (p e) ⟨e, rfl⟩).property
  rwa [hφ] at h

/-- The fibre `p⁻¹(b)` is the fibre over `b` of the restriction `p⁻¹(S) → S`. -/
def preimageSingletonHomeomorphFiber (p : C(E, B)) (hb : b ∈ S) :
    (p ⁻¹' {b}) ≃ₜ (p.restrictPreimage S ⁻¹' {⟨b, hb⟩}) where
  toFun e := ⟨⟨e.val, Set.mem_preimage.2 ((Set.mem_singleton_iff.1 e.property).symm ▸ hb)⟩,
    Subtype.ext e.property⟩
  invFun e := ⟨e.val.val, congrArg Subtype.val e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem coe_coe_preimageSingletonHomeomorphFiber_apply (p : C(E, B)) (hb : b ∈ S)
    (e : p ⁻¹' {b}) : ((p.preimageSingletonHomeomorphFiber hb e).val : E) = e :=
  (rfl)

@[simp]
theorem coe_preimageSingletonHomeomorphFiber_symm_apply (p : C(E, B)) (hb : b ∈ S)
    (e : p.restrictPreimage S ⁻¹' {⟨b, hb⟩}) :
    ((p.preimageSingletonHomeomorphFiber hb).symm e : E) = e.val.val :=
  (rfl)

end ContinuousMap

/-- The restriction of a closed embedding `f` over `B` to the preimages of a subset `S` of `B`
(`TauCeti.restrictPreimageMap`) is a closed embedding. -/
theorem Topology.IsClosedEmbedding.restrictPreimageMap {E : Type u} {E' : Type u'} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B] {f : C(E, E')}
    (hf : IsClosedEmbedding f) {p : C(E, B)} {q : C(E', B)} (S : Set B) (hqf : q.comp f = p) :
    IsClosedEmbedding (TauCeti.restrictPreimageMap S hqf) := by
  -- With `p = q ∘ f`, the restriction is Mathlib's `(q⁻¹(S)).restrictPreimage f`, since
  -- `(q ∘ f)⁻¹(S)` is `f⁻¹(q⁻¹(S))` by definition.
  subst hqf
  exact Set.restrictPreimage_isClosedEmbedding (q ⁻¹' S) hf
