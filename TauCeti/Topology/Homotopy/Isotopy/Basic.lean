/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.Basic
import TauCeti.Data.Set.Function
import TauCeti.Topology.Homeomorph.Prod

/-!
# Isotopy and ambient isotopy

An *isotopy* between two continuous maps is a homotopy whose every time slice is a topological
embedding, and an *ambient isotopy* of a space `Y` is a
homotopy from the identity of `Y` whose level-preserving total map `I × Y → I × Y` is a
homeomorphism. Both notions are defined here for arbitrary topological spaces. `Isotopy`
deliberately uses the slice-wise, homotopy-through-embeddings convention.
Burde--Zieschang, *Knots*, Chapter 1, Definition 1.1 instead requires the associated
level-preserving map `I × X → I × Y` to be an embedding. The two conditions agree when `X` is
compact and `Y` is Hausdorff, but the slice-wise condition is weaker for the arbitrary spaces
allowed here. `AmbientIsotopy` follows their Definition 1.2, generalized to this continuous
topological setting. The non-ambient relation is a general point-set notion of isotopy; knot
equivalence should use ambient isotopy instead (see the warning below).

## A warning: non-ambient isotopy is degenerate for knots

The non-ambient relation `Isotopy`/`Isotopic` is *not* the right equivalence for classical knot
theory. It records a moving embedded image, but it need not extend to a motion of the ambient
space and therefore need not preserve knot complements. *Ambient* isotopy is the relation with
knot-theoretic content: an ambient isotopy induces a homeomorphism of complements, so knot
invariants must be built on `AmbientIsotopy` and the `AmbientIsotopic` equivalence from
`TauCeti.Topology.Homotopy.AmbientIsotopic.Basic`, not on `Isotopy`/`Isotopic`. See
Burde--Zieschang, *Knots*, Chapter 1 §A, where ambient isotopy (Definition 1.2) is introduced
after their stronger level-preserving notion of non-ambient isotopy (Definition 1.1).

## Main definitions

* `TauCeti.Isotopy f₀ f₁`: a homotopy from `f₀` to `f₁` through topological embeddings.
* `TauCeti.Isotopic f₀ f₁`: the proposition that such an isotopy exists. This is the reusable
  general non-ambient relation; knot equivalence should instead use `AmbientIsotopic` from
  `TauCeti.Topology.Homotopy.AmbientIsotopic.Basic`.
* `TauCeti.AmbientIsotopy Y`: a homotopy of `Y` from the identity whose total
  level-preserving map is a homeomorphism.
* `TauCeti.AmbientIsotopy.totalHomeomorph`: the bundled level-preserving homeomorphism of
  `I × Y` associated with an ambient isotopy.
* `Homeomorph.toAmbientIsotopy`: the ambient isotopy given by the spatial projection of a
  homeomorphism of `I × Y` that preserves time and fixes the time-zero slice.
* `TauCeti.AmbientIsotopy.ofContinuousFamily`: the ambient isotopy built from a family of
  homeomorphisms `F : I → Y ≃ₜ Y` whose forward and inverse evaluations are jointly continuous
  and whose time-zero slice is the identity.
* `TauCeti.AmbientIsotopy.toHomotopy`: an ambient isotopy as a homotopy from the identity to
  its final map.
* `TauCeti.AmbientIsotopy.homotopicRel_id_final` gives a homotopy from the identity to the final
  map relative to a set fixed throughout the isotopy.
* `TauCeti.AmbientIsotopy.reparamHomeomorph`: the level-preserving self-homeomorphism
  `(y, s) ↦ (Φ (ρ s, y), s)` of `Y × T` obtained by reparametrising an ambient isotopy along a
  continuous map `ρ : T → I`.
* `TauCeti.AmbientIsotopy.trans` / `TauCeti.AmbientIsotopy.symm`: the composition and inverse of
  ambient isotopies, the closure operations that make ambient isotopy an equivalence relation.
* `TauCeti.Isotopy.totalMap`: the level-preserving total map `(t, y) ↦ (t, F (t, f₀⁻¹ y))` of an
  isotopy `F` starting at a homeomorphism `f₀`.
* `TauCeti.AmbientIsotopy.ofIsotopy`: the ambient isotopy induced by an isotopy starting at a
  homeomorphism whose total map is a homeomorphism.

## Main results

* `TauCeti.Isotopy.isEmbedding_left` / `isEmbedding_right`: the endpoints of an isotopy are
  embeddings.
* `TauCeti.Isotopic.refl` / `TauCeti.Isotopic.symm` / `TauCeti.Isotopic.trans`: isotopy is
  reflexive on embeddings, symmetric, and transitive.
* `TauCeti.Isotopic.homotopic`: isotopic maps are homotopic.
* `Homeomorph.totalHomeomorph_toAmbientIsotopy`: bundling the total map of the ambient isotopy
  constructed from a homeomorphism recovers that homeomorphism.
* `TauCeti.AmbientIsotopy.isotopy` / `TauCeti.AmbientIsotopy.isotopic`: an ambient isotopy
  carries any embedding `f` to the isotopic embedding `Φ.final ∘ f`. This is the "ambient
  isotopy implies isotopy" direction.
* `TauCeti.AmbientIsotopy.final_trans` / `TauCeti.AmbientIsotopy.symm_final_final` /
  `TauCeti.AmbientIsotopy.final_symm_final`: the final maps of the composite and inverse ambient
  isotopies, and that the inverse final map undoes the original on both sides.
* `TauCeti.AmbientIsotopy.symm_final_of_final`: if `Φ_1 ∘ φ = ψ`, then `Φ⁻¹_1 ∘ ψ = φ`.
* `TauCeti.AmbientIsotopy.eqOn_id_symm_final_comp`: postcomposition with the inverse final map
  preserves pointwise fixation on sets fixed by the final map.
* `TauCeti.AmbientIsotopy.symm_apply_apply_slice` /
  `TauCeti.AmbientIsotopy.apply_symm_apply_slice`: at every time `t`, the slices of an ambient
  isotopy and of its inverse undo each other on both sides.
* `TauCeti.AmbientIsotopy.symm_apply_eq_self_iff`: the inverse ambient isotopy fixes exactly
  the points the original fixes at the same time.
* `TauCeti.AmbientIsotopy.eqOn_id_trans` / `TauCeti.AmbientIsotopy.eqOn_id_symm`: support bounds
  are preserved by composition and inversion.
* `TauCeti.AmbientIsotopy.mapsTo_final_of_forall_notMem`: an ambient isotopy whose final map
  fixes everything outside `K ⊆ W` maps `W` into itself at the final time.
* `TauCeti.Isotopy.isHomeomorph_totalMap_of_compactSpace`: the level-preserving total map of an
  isotopy starting at a homeomorphism onto a compact Hausdorff space, with onto slices, is a
  homeomorphism.
-/

public section

namespace TauCeti

open unitInterval ContinuousMap Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An **isotopy** between `f₀ f₁ : C(X, Y)` is a homotopy for which every time slice
`x ↦ F(t, x)` is a topological embedding.

As an equivalence this non-ambient relation is too coarse for classical knot theory: it need not
extend to a motion of the ambient space and therefore need not preserve knot complements. Use
`AmbientIsotopy`/`AmbientIsotopic` for knot equivalence; see the module docstring and the
comparison with the Burde--Zieschang definition there. -/
abbrev Isotopy (f₀ f₁ : C(X, Y)) : Type _ :=
  HomotopyWith f₀ f₁ fun g : C(X, Y) => IsEmbedding g

namespace Isotopy

variable {f₀ f₁ : C(X, Y)}

/-- Every time-slice of an isotopy is a topological embedding. -/
theorem isEmbedding_apply (F : Isotopy f₀ f₁) (t : I) :
    IsEmbedding fun x => F (t, x) :=
  F.prop' t

/-- The map an isotopy starts at is a topological embedding. -/
theorem isEmbedding_left (F : Isotopy f₀ f₁) : IsEmbedding f₀ := by
  simpa using F.isEmbedding_apply 0

/-- The map an isotopy ends at is a topological embedding. -/
theorem isEmbedding_right (F : Isotopy f₀ f₁) : IsEmbedding f₁ := by
  simpa using F.isEmbedding_apply 1

end Isotopy

/-- Two maps `f₀ f₁ : C(X, Y)` are **isotopic** if there is an isotopy between them.

Warning: for classical knot theory this non-ambient relation is too coarse: it need not preserve
knot complements, so knot invariants must be built on `AmbientIsotopic`, not on `Isotopic`. -/
def Isotopic (f₀ f₁ : C(X, Y)) : Prop :=
  Nonempty (Isotopy f₀ f₁)

/-- Two maps are isotopic exactly when there is an isotopy between them. -/
theorem isotopic_def {f₀ f₁ : C(X, Y)} : Isotopic f₀ f₁ ↔ Nonempty (Isotopy f₀ f₁) := Iff.rfl

namespace Isotopic

variable {f₀ f₁ : C(X, Y)}

/-- An isotopy witnesses that its endpoints are isotopic. -/
theorem of_isotopy (F : Isotopy f₀ f₁) : Isotopic f₀ f₁ := ⟨F⟩

/-- Isotopy is reflexive on embeddings. -/
theorem refl (f : C(X, Y)) (hf : IsEmbedding f) : Isotopic f f :=
  ⟨HomotopyWith.refl f hf⟩

/-- Isotopy is symmetric. -/
@[symm]
theorem symm (h : Isotopic f₀ f₁) : Isotopic f₁ f₀ :=
  ⟨h.some.symm⟩

/-- Isotopy is transitive. -/
@[trans]
theorem trans {f₂ : C(X, Y)} (h₀₁ : Isotopic f₀ f₁) (h₁₂ : Isotopic f₁ f₂) : Isotopic f₀ f₂ :=
  ⟨h₀₁.some.trans h₁₂.some⟩

/-- The left endpoint of an isotopy relation is an embedding. -/
theorem isEmbedding_left (h : Isotopic f₀ f₁) : IsEmbedding f₀ :=
  Isotopy.isEmbedding_left h.some

/-- The right endpoint of an isotopy relation is an embedding. -/
theorem isEmbedding_right (h : Isotopic f₀ f₁) : IsEmbedding f₁ :=
  Isotopy.isEmbedding_right h.some

/-- Isotopic maps are homotopic. -/
theorem homotopic (h : Isotopic f₀ f₁) : Homotopic f₀ f₁ :=
  ⟨h.some.toHomotopy⟩

/-- Isotopic maps are homotopic through embeddings in Mathlib's generic API. -/
theorem homotopicWith (h : Isotopic f₀ f₁) :
    HomotopicWith f₀ f₁ fun g : C(X, Y) => IsEmbedding g :=
  h

end Isotopic

/-- An **ambient isotopy** of `Y` is a homotopy from the identity map of `Y` whose
level-preserving total map is a homeomorphism. The time-`1` map `Φ.final` is the resulting
homeomorphism. -/
structure AmbientIsotopy (Y : Type*) [TopologicalSpace Y] extends C(I × Y, Y) where
  /-- the level-preserving total map of the ambient isotopy is a homeomorphism -/
  isHomeomorph_total' : IsHomeomorph fun p : I × Y => (p.1, toFun p)
  /-- the ambient isotopy starts at the identity of `Y` -/
  map_zero_left' : ∀ y, toFun (0, y) = y

namespace AmbientIsotopy

variable (Φ : AmbientIsotopy Y)

/-- Two ambient isotopies are equal when their underlying continuous maps agree pointwise. -/
@[ext]
theorem ext {Φ Ψ : AmbientIsotopy Y}
    (h : ∀ p, Φ.toContinuousMap p = Ψ.toContinuousMap p) : Φ = Ψ := by
  cases Φ
  cases Ψ
  congr
  exact ContinuousMap.ext h

/-- The level-preserving total map of an ambient isotopy. -/
def totalMap : C(I × Y, I × Y) :=
  ⟨fun p => (p.1, Φ.toContinuousMap p), by fun_prop⟩

@[simp]
theorem totalMap_apply (p : I × Y) : Φ.totalMap p = (p.1, Φ.toContinuousMap p) := (rfl)

/-- The level-preserving total map of an ambient isotopy is a homeomorphism. -/
theorem isHomeomorph_total : IsHomeomorph Φ.totalMap :=
  Φ.isHomeomorph_total'

/-- Every time-slice of an ambient isotopy is a self-homeomorphism of `Y`. -/
theorem isHomeomorph_apply (t : I) : IsHomeomorph fun y => Φ.toContinuousMap (t, y) := by
  -- the slice followed by `y ↦ (t, y)` is the total map restricted to the time-`t` fiber
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨IsEmbedding.of_comp (by fun_prop)
    (by fun_prop : Continuous fun y : Y => (t, y))
    (Φ.isHomeomorph_total.isEmbedding.comp (isEmbedding_prodMkRight t)), fun y => ?_⟩
  obtain ⟨⟨s, z⟩, hp⟩ := Φ.isHomeomorph_total.surjective (t, y)
  simp only [totalMap_apply, Prod.mk.injEq] at hp
  exact ⟨z, hp.1 ▸ hp.2⟩

/-- The ambient isotopy starts at the identity of `Y`. -/
@[simp]
theorem map_zero_left (y : Y) : Φ.toContinuousMap (0, y) = y :=
  Φ.map_zero_left' y

/-- The time-`1` homeomorphism produced by an ambient isotopy, as a continuous map. -/
def final : C(Y, Y) := ⟨fun y => Φ.toContinuousMap (1, y), by fun_prop⟩

@[simp]
theorem final_apply (y : Y) : Φ.final y = Φ.toContinuousMap (1, y) := (rfl)

/-- The final map produced by an ambient isotopy is a homeomorphism. -/
theorem isHomeomorph_final : IsHomeomorph Φ.final :=
  Φ.isHomeomorph_apply 1

/-- The time-`t` self-homeomorphism bundled as a `Homeomorph`. -/
noncomputable def homeomorph (t : I) : Y ≃ₜ Y :=
  IsHomeomorph.homeomorph (fun y => Φ.toContinuousMap (t, y)) (Φ.isHomeomorph_apply t)

@[simp]
theorem homeomorph_apply (t : I) (y : Y) : Φ.homeomorph t y = Φ.toContinuousMap (t, y) :=
  (rfl)

/-- The time-`1` homeomorphism produced by an ambient isotopy. -/
noncomputable def finalHomeomorph : Y ≃ₜ Y :=
  Φ.homeomorph 1

@[simp]
theorem finalHomeomorph_apply (y : Y) : Φ.finalHomeomorph y = Φ.final y :=
  (rfl)

/-- The time-one slice is the final homeomorphism. -/
@[simp]
theorem homeomorph_one : Φ.homeomorph 1 = Φ.finalHomeomorph := (rfl)

/-- The continuous map underlying the final homeomorphism is the final map. -/
@[simp]
theorem ofClass_finalHomeomorph : Φ.finalHomeomorph.toContinuousMap = Φ.final :=
  ContinuousMap.ext Φ.finalHomeomorph_apply

/-- An ambient isotopy is a homotopy from the identity of `Y` to its final map. -/
def toHomotopy : (ContinuousMap.id Y).Homotopy Φ.final where
  toContinuousMap := Φ.toContinuousMap
  map_zero_left := Φ.map_zero_left
  map_one_left _ := rfl

@[simp]
theorem toHomotopy_apply (p : I × Y) : Φ.toHomotopy p = Φ.toContinuousMap p :=
  (rfl)

/-- The identity and the final map of an ambient isotopy are homotopic relative to any set
that the isotopy fixes at every time. -/
theorem homotopicRel_id_final {S : Set Y}
    (hΦ : ∀ t : I, Set.EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id S) :
    (ContinuousMap.id Y).HomotopicRel Φ.final S :=
  ⟨{ toHomotopy := Φ.toHomotopy
     prop' := fun t x hx ↦ (Φ.toHomotopy_apply (t, x)).trans (hΦ t hx) }⟩

/-- The constant ambient isotopy at the identity. -/
def refl (Y : Type*) [TopologicalSpace Y] : AmbientIsotopy Y where
  toContinuousMap := ⟨fun p => p.2, by fun_prop⟩
  isHomeomorph_total' := .id
  map_zero_left' _ := rfl

@[simp]
theorem refl_apply (p : I × Y) : (refl Y).toContinuousMap p = p.2 := (rfl)

/-- The final map of the constant ambient isotopy is the identity. -/
@[simp 1100]
theorem final_refl (y : Y) : (refl Y).final y = y := (rfl)

/-- Every time slice of the constant ambient isotopy is the identity homeomorphism. -/
@[simp]
theorem homeomorph_refl (t : I) : (refl Y).homeomorph t = Homeomorph.refl Y := by
  ext y
  simp

/-- The final homeomorphism of the constant ambient isotopy is the identity. -/
@[simp]
theorem finalHomeomorph_refl : (refl Y).finalHomeomorph = Homeomorph.refl Y := by
  rw [finalHomeomorph, homeomorph_refl]

instance : Inhabited (AmbientIsotopy Y) := ⟨refl Y⟩

/-- An ambient isotopy carries any embedding `f` to the embedding `Φ.final ∘ f` through an
explicit isotopy: at time `t` the embedding is `f` followed by the homeomorphism `Φ t`. -/
def isotopy {f : C(X, Y)} (hf : IsEmbedding f) : Isotopy f (Φ.final.comp f) where
  toFun := fun p => Φ.toContinuousMap (p.1, f p.2)
  continuous_toFun := by fun_prop
  map_zero_left := fun x => Φ.map_zero_left (f x)
  map_one_left := fun _ => rfl
  prop' := fun t => (Φ.isHomeomorph_apply t).isEmbedding.comp hf

@[simp]
theorem isotopy_apply {f : C(X, Y)} (hf : IsEmbedding f) (t : I) (x : X) :
    Φ.isotopy hf (t, x) = Φ.toContinuousMap (t, f x) :=
  (rfl)

/-- **Ambient isotopy implies isotopy**: an ambient isotopy of `Y` carries any embedding `f`
into `Y` to the isotopic embedding `Φ.final ∘ f`. -/
theorem isotopic {f : C(X, Y)} (hf : IsEmbedding f) : Isotopic f (Φ.final.comp f) :=
  ⟨Φ.isotopy hf⟩

/-- The level-preserving total map of an ambient isotopy, bundled as a self-homeomorphism of
`I × Y`. -/
noncomputable def totalHomeomorph : (I × Y) ≃ₜ (I × Y) :=
  IsHomeomorph.homeomorph Φ.totalMap Φ.isHomeomorph_total

@[simp]
theorem totalHomeomorph_apply (p : I × Y) :
    Φ.totalHomeomorph p = (p.1, Φ.toContinuousMap p) := (rfl)

/-- The inverse total homeomorphism preserves the time coordinate. -/
@[simp]
theorem totalHomeomorph_symm_fst (p : I × Y) : (Φ.totalHomeomorph.symm p).1 = p.1 := by
  simpa only [totalHomeomorph_apply] using congrArg Prod.fst (Φ.totalHomeomorph.apply_symm_apply p)

/-- A homeomorphism of `I × Y` that preserves time and fixes the time-zero slice pointwise
induces an ambient isotopy of `Y`. -/
def _root_.Homeomorph.toAmbientIsotopy (H : I × Y ≃ₜ I × Y) (ht : ∀ p, (H p).1 = p.1)
    (hzero : ∀ y, (H (0, y)).2 = y) : AmbientIsotopy Y where
  toContinuousMap := ⟨fun p ↦ (H p).2, continuous_snd.comp H.continuous⟩
  isHomeomorph_total' := by
    have htotal : (fun p : I × Y ↦ (p.1, (H p).2)) = H :=
      funext fun p ↦ Prod.ext (ht p).symm rfl
    rw [htotal]
    exact H.isHomeomorph
  map_zero_left' := hzero

/-- The motion of the induced ambient isotopy is the spatial projection of `H`. -/
@[simp]
theorem _root_.Homeomorph.toAmbientIsotopy_apply (H : I × Y ≃ₜ I × Y)
    (ht : ∀ p, (H p).1 = p.1) (hzero : ∀ y, (H (0, y)).2 = y) (p : I × Y) :
    (H.toAmbientIsotopy ht hzero).toContinuousMap p = (H p).2 :=
  (rfl)

/-- The total homeomorphism of the induced ambient isotopy recovers the original homeomorphism. -/
@[simp]
theorem _root_.Homeomorph.totalHomeomorph_toAmbientIsotopy (H : I × Y ≃ₜ I × Y)
    (ht : ∀ p, (H p).1 = p.1) (hzero : ∀ y, (H (0, y)).2 = y) :
    (H.toAmbientIsotopy ht hzero).totalHomeomorph = H := by
  apply Homeomorph.ext
  intro p
  rw [totalHomeomorph_apply, Homeomorph.toAmbientIsotopy_apply]
  exact Prod.ext (ht p).symm rfl

/-- **Composition of ambient isotopies**: follow `Φ_t` then `Ψ_t` at each time `t`. -/
def trans (Ψ : AmbientIsotopy Y) : AmbientIsotopy Y where
  toContinuousMap := ⟨fun p => Ψ.toContinuousMap (p.1, Φ.toContinuousMap p), by fun_prop⟩
  isHomeomorph_total' := by
    convert Ψ.isHomeomorph_total.comp Φ.isHomeomorph_total using 1
    ext p <;> simp
  map_zero_left' y := by
    -- the composite's `toFun` at time `0` is `Ψ (0, Φ (0, y))`, which both factors fix.
    simp

@[simp]
theorem trans_apply (Ψ : AmbientIsotopy Y) (p : I × Y) :
    (Φ.trans Ψ).toContinuousMap p = Ψ.toContinuousMap (p.1, Φ.toContinuousMap p) := (rfl)

/-- If two ambient isotopies are the identity outside `K` and outside `L` at every time,
their pointwise composite is the identity outside `K ∪ L` at every time. -/
theorem eqOn_id_trans {Φ Ψ : AmbientIsotopy Y} {K L : Set Y}
    (hΦ : ∀ t, Set.EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id Kᶜ)
    (hΨ : ∀ t, Set.EqOn (fun x ↦ Ψ.toContinuousMap (t, x)) id Lᶜ) (t : I) :
    Set.EqOn (fun x ↦ (Φ.trans Ψ).toContinuousMap (t, x)) id (K ∪ L)ᶜ := by
  intro x hx
  rw [Set.compl_union] at hx
  simp only [trans_apply, hΦ t hx.1, id_eq]
  exact hΨ t hx.2

/-- The final map of the composite ambient isotopy `Φ.trans Ψ` is the composition of the final
maps of `Φ` and `Ψ`: at the endpoint it is `Ψ.final ∘ Φ.final`. -/
@[simp 1100]
theorem final_trans (Ψ : AmbientIsotopy Y) (y : Y) :
    (Φ.trans Ψ).final y = Ψ.final (Φ.final y) := by
  simp only [final_apply, trans_apply]

/-- Every time slice of a composite ambient isotopy is the composite of the corresponding
time slices. -/
@[simp]
theorem homeomorph_trans (Ψ : AmbientIsotopy Y) (t : I) :
    (Φ.trans Ψ).homeomorph t = (Φ.homeomorph t).trans (Ψ.homeomorph t) := by
  ext y
  simp

/-- The final homeomorphism of a composite ambient isotopy is the composite of the final
homeomorphisms. -/
@[simp]
theorem finalHomeomorph_trans (Ψ : AmbientIsotopy Y) :
    (Φ.trans Ψ).finalHomeomorph = Φ.finalHomeomorph.trans Ψ.finalHomeomorph := by
  rw [finalHomeomorph, finalHomeomorph, finalHomeomorph, homeomorph_trans]

/-- **Inverse of an ambient isotopy**: undo `Φ_t` at each time `t`. -/
noncomputable def symm : AmbientIsotopy Y where
  toContinuousMap := ⟨fun p => (Φ.totalHomeomorph.symm p).2, by fun_prop⟩
  isHomeomorph_total' := by
    convert Φ.totalHomeomorph.symm.isHomeomorph using 1
    ext p <;> simp
  map_zero_left' y := congrArg Prod.snd <|
    Φ.totalHomeomorph.symm_apply_eq.2 (by simp : ((0 : I), y) = Φ.totalHomeomorph (0, y))

@[simp]
theorem symm_apply (p : I × Y) :
    Φ.symm.toContinuousMap p = (Φ.totalHomeomorph.symm p).2 := (rfl)

/-- The inverse ambient isotopy undoes the original at every time `t`. -/
@[simp↓ 1100]
theorem symm_apply_apply_slice (t : I) (y : Y) :
    Φ.symm.toContinuousMap (t, Φ.toContinuousMap (t, y)) = y := by
  rw [symm_apply, Φ.totalHomeomorph.symm_apply_eq.2 (Φ.totalHomeomorph_apply (t, y)).symm]

/-- The original ambient isotopy undoes its inverse at every time `t`. -/
@[simp↓ 1100]
theorem apply_symm_apply_slice (t : I) (y : Y) :
    Φ.toContinuousMap (t, Φ.symm.toContinuousMap (t, y)) = y := by
  obtain ⟨z, rfl⟩ := (Φ.isHomeomorph_apply t).surjective y
  simp only [symm_apply_apply_slice]

/-- A point is fixed by the inverse ambient isotopy at time `t` exactly when it is fixed by the
original ambient isotopy at time `t`. -/
theorem symm_apply_eq_self_iff {t : I} {y : Y} :
    Φ.symm.toContinuousMap (t, y) = y ↔ Φ.toContinuousMap (t, y) = y := by
  constructor
  · intro h
    conv_lhs => rw [← h]
    exact Φ.apply_symm_apply_slice t y
  · intro h
    conv_lhs => rw [← h]
    exact Φ.symm_apply_apply_slice t y

/-- If an ambient isotopy is the identity outside `K` at every time, so is its inverse. -/
theorem eqOn_id_symm {Φ : AmbientIsotopy Y} {K : Set Y}
    (hΦ : ∀ t, Set.EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id Kᶜ) (t : I) :
    Set.EqOn (fun x ↦ Φ.symm.toContinuousMap (t, x)) id Kᶜ :=
  fun _ hx ↦ Φ.symm_apply_eq_self_iff.2 (hΦ t hx)

/-- The inverse ambient isotopy undoes the original: its final map is a left inverse of the
original final map. -/
@[simp↓ 1100]
theorem symm_final_final (y : Y) : Φ.symm.final (Φ.final y) = y := by
  simp only [final_apply, symm_apply_apply_slice]

/-- The original ambient isotopy undoes its inverse: the original final map is a left inverse of
the inverse final map. -/
@[simp↓ 1100]
theorem final_symm_final (y : Y) : Φ.final (Φ.symm.final y) = y := by
  simp only [final_apply, apply_symm_apply_slice]

/-- If the final map of `Φ` carries `φ` to `ψ`, `Φ_1 ∘ φ = ψ`, then the final map of the inverse
ambient isotopy carries `ψ` back to `φ`. -/
theorem symm_final_of_final {φ ψ : Y → Y} (h : ∀ x, Φ.final (φ x) = ψ x) (y : Y) :
    Φ.symm.final (ψ y) = φ y := by
  rw [← h, symm_final_final]

/-- If `f` and the final map of `Φ` fix `S` pointwise, so does their correction
`Φ.symm.final.comp f`. -/
theorem eqOn_id_symm_final_comp {f : C(Y, Y)} {S : Set Y}
    (hf : Set.EqOn f id S) (hFinal : Set.EqOn Φ.final id S) :
    Set.EqOn (Φ.symm.final.comp f) id S := by
  intro x hx
  rw [ContinuousMap.comp_apply, (hf hx).trans (hFinal hx).symm, symm_final_final, id_eq]

/-- An ambient isotopy whose final map fixes every point outside `K ⊆ W` maps `W` into itself
at the final time. -/
theorem mapsTo_final_of_forall_notMem {Φ : AmbientIsotopy Y} {K W : Set Y} (hKW : K ⊆ W)
    (hΦK : ∀ x, x ∉ K → Φ.final x = x) : Set.MapsTo Φ.final W W := by
  intro x hx
  exact (Φ.isHomeomorph_final.injective.apply_mem_iff_of_eq_self hΦK hKW x).2 hx

/-- Every time slice of the inverse ambient isotopy is the inverse of the corresponding
time slice. -/
@[simp]
theorem homeomorph_symm (t : I) : Φ.symm.homeomorph t = (Φ.homeomorph t).symm := by
  ext y
  rw [eq_comm, Homeomorph.symm_apply_eq, homeomorph_apply, homeomorph_apply,
    apply_symm_apply_slice]

/-- Reparametrising the ambient isotopy `Φ` by a continuous map `ρ : T → I` gives the
level-preserving self-homeomorphism `(y, s) ↦ (Φ (ρ s, y), s)` of `Y × T`. With `T = ℝ` and `ρ` a
clamp which is `0` near `-∞` and `1` near `+∞`, composing it with `f × id` for an embedding `f`
gives the trace of `Φ` along `f`, a concordance from `f` to `Φ.final ∘ f`. -/
noncomputable def reparamHomeomorph {T : Type*} [TopologicalSpace T] (ρ : C(T, I)) :
    Y × T ≃ₜ Y × T where
  toFun p := (Φ.toContinuousMap (ρ p.2, p.1), p.2)
  invFun p := (Φ.symm.toContinuousMap (ρ p.2, p.1), p.2)
  left_inv p := Prod.ext (Φ.symm_apply_apply_slice _ _) rfl
  right_inv p := Prod.ext (Φ.apply_symm_apply_slice _ _) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem reparamHomeomorph_apply {T : Type*} [TopologicalSpace T] (ρ : C(T, I)) (p : Y × T) :
    Φ.reparamHomeomorph ρ p = (Φ.toContinuousMap (ρ p.2, p.1), p.2) :=
  (rfl)

@[simp]
theorem reparamHomeomorph_symm_apply {T : Type*} [TopologicalSpace T] (ρ : C(T, I))
    (p : Y × T) :
    (Φ.reparamHomeomorph ρ).symm p = (Φ.symm.toContinuousMap (ρ p.2, p.1), p.2) :=
  (rfl)

/-- The final homeomorphism of the inverse ambient isotopy is the inverse final homeomorphism. -/
@[simp]
theorem finalHomeomorph_symm : Φ.symm.finalHomeomorph = Φ.finalHomeomorph.symm := by
  rw [finalHomeomorph, finalHomeomorph, homeomorph_symm]

/-- A jointly continuous family of homeomorphisms, whose inverse family is jointly continuous
and whose time-zero slice is the identity, determines an ambient isotopy. -/
def ofContinuousFamily
    (F : I → Y ≃ₜ Y)
    (hF : Continuous fun p : I × Y => F p.1 p.2)
    (hFs : Continuous fun p : I × Y => (F p.1).symm p.2)
    (h0 : F 0 = Homeomorph.refl Y) : AmbientIsotopy Y where
  toContinuousMap := ⟨fun p => F p.1 p.2, hF⟩
  isHomeomorph_total' :=
    -- By prodShear_apply, refl/toEquiv reduce this to (t, y) ↦ (t, F t y).
    (Homeomorph.prodShear (Homeomorph.refl I) (fun t ↦ (F t).toEquiv) hF hFs).isHomeomorph
  map_zero_left' y := by
    simpa using congrArg (fun f : Y ≃ₜ Y => f y) h0

@[simp]
theorem ofContinuousFamily_apply
    (F : I → Y ≃ₜ Y)
    (hF : Continuous fun p : I × Y => F p.1 p.2)
    (hFs : Continuous fun p : I × Y => (F p.1).symm p.2)
    (h0 : F 0 = Homeomorph.refl Y) (t : I) (y : Y) :
    (ofContinuousFamily F hF hFs h0).toContinuousMap (t, y) = F t y :=
  (rfl)

/-- Each time slice of `ofContinuousFamily F` is `F t`. -/
@[simp]
theorem homeomorph_ofContinuousFamily
    (F : I → Y ≃ₜ Y)
    (hF : Continuous fun p : I × Y => F p.1 p.2)
    (hFs : Continuous fun p : I × Y => (F p.1).symm p.2)
    (h0 : F 0 = Homeomorph.refl Y) (t : I) :
    (ofContinuousFamily F hF hFs h0).homeomorph t = F t := by
  ext y
  rw [homeomorph_apply, ofContinuousFamily_apply]

/-- The final homeomorphism of a continuous family is its time-one slice. -/
@[simp]
theorem finalHomeomorph_ofContinuousFamily
    (F : I → Y ≃ₜ Y)
    (hF : Continuous fun p : I × Y => F p.1 p.2)
    (hFs : Continuous fun p : I × Y => (F p.1).symm p.2)
    (h0 : F 0 = Homeomorph.refl Y) :
    (ofContinuousFamily F hF hFs h0).finalHomeomorph = F 1 := by
  rw [finalHomeomorph, homeomorph_ofContinuousFamily]

/-- Inverting the ambient isotopy of a continuous family inverts each homeomorphism. -/
@[simp]
theorem symm_ofContinuousFamily
    (F : I → Y ≃ₜ Y)
    (hF : Continuous fun p : I × Y => F p.1 p.2)
    (hFs : Continuous fun p : I × Y => (F p.1).symm p.2)
    (h0 : F 0 = Homeomorph.refl Y) :
    (ofContinuousFamily F hF hFs h0).symm =
      ofContinuousFamily (fun t ↦ (F t).symm) hFs (by simpa using hF) (by simp [h0]) := by
  ext ⟨t, y⟩
  simp only [← homeomorph_apply, homeomorph_symm, homeomorph_ofContinuousFamily]

end AmbientIsotopy

/-! ### Isotopies starting at a homeomorphism -/

section OfHomeomorph

open Function

variable (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)} (F : Isotopy f₀.toContinuousMap f₁)

namespace Isotopy

/-- The level-preserving total map `(t, y) ↦ (t, F (t, f₀⁻¹ y))` of an isotopy starting at a
homeomorphism `f₀`. -/
def totalMap : C(I × Y, I × Y) where
  toFun p := (p.1, F (p.1, f₀.symm p.2))
  continuous_toFun := continuous_fst.prodMk (F.continuous.comp (by fun_prop))

@[simp]
theorem totalMap_apply (p : I × Y) : F.totalMap f₀ p = (p.1, F (p.1, f₀.symm p.2)) := (rfl)

/-- The level-preserving total map is injective, since every time slice is. -/
theorem injective_totalMap : Injective (F.totalMap f₀) := by
  rintro ⟨t, y⟩ ⟨t', y'⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  exact Prod.ext rfl (f₀.symm.injective ((F.isEmbedding_apply t).injective h))

/-- Onto time slices give a surjective level-preserving total map. -/
theorem surjective_totalMap (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    Surjective (F.totalMap f₀) := by
  rintro ⟨t, y⟩
  obtain ⟨x, hx⟩ := hF t y
  exact ⟨(t, f₀ x), by simpa using hx⟩

/-- If the target is compact Hausdorff and the slices are onto, the level-preserving
total map is a homeomorphism by compactness. -/
theorem isHomeomorph_totalMap_of_compactSpace [CompactSpace Y] [T2Space Y]
    (hF : ∀ t, Surjective fun x ↦ F (t, x)) :
    IsHomeomorph (F.totalMap f₀) :=
  isHomeomorph_iff_continuous_bijective.2
    ⟨(F.totalMap f₀).continuous, F.injective_totalMap f₀, F.surjective_totalMap f₀ hF⟩

end Isotopy

namespace AmbientIsotopy

variable (htotal : IsHomeomorph (F.totalMap f₀))

/-- An isotopy starting at a homeomorphism induces an ambient isotopy if its
level-preserving total map is a homeomorphism. -/
def ofIsotopy : AmbientIsotopy Y where
  toFun p := F (p.1, f₀.symm p.2)
  continuous_toFun := F.continuous.comp (by fun_prop)
  isHomeomorph_total' := htotal
  map_zero_left' := fun y ↦ by simp

@[simp]
theorem ofIsotopy_apply (p : I × Y) :
    (ofIsotopy f₀ F htotal).toContinuousMap p = F (p.1, f₀.symm p.2) := by
  rfl

/-- The total map of the induced ambient isotopy is the total map of the isotopy. -/
@[simp]
theorem totalMap_ofIsotopy : (ofIsotopy f₀ F htotal).totalMap = F.totalMap f₀ :=
  ContinuousMap.ext fun p ↦ by simp

/-- The ambient isotopy traced by an isotopy carries its starting map to its endpoint. -/
theorem final_ofIsotopy_apply (x : X) : (ofIsotopy f₀ F htotal).final (f₀ x) = f₁ x := by
  simp

end AmbientIsotopy

end OfHomeomorph

end TauCeti
