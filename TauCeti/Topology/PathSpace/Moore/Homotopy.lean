/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.FreeLoop
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Homotopy invariance of Moore loop maps

A based map `f : (X, x) → (Y, y)` induces the continuous monoid homomorphism
`TauCeti.MooreLoopSpace.map f : Ω_x X → Ω_y Y` of Moore loop spaces, by postcomposition. This file
shows that the induced map only depends on `f` up to based homotopy: a homotopy `F` from `f` to
`g` relative to the base point gives the homotopy `(t, γ) ↦ F_t ∘ γ` from `Ω f` to `Ω g`, which
does not move the constant loop of length zero (`TauCeti.MooreLoopSpace.homotopicRel_map`).
Since the conclusion is again a based homotopy, the statement iterates to the double loop space
`Ω²`. In particular `Ω` preserves pointed left homotopy inverses: if `r ∘ s ≃ id` relative to the
base point, then `Ω r ∘ Ω s ≃ id` relative to the constant loop
(`TauCeti.MooreLoopSpace.homotopicRel_comp_map_id`).

Applied to a contraction of `Y` onto `y` that fixes `y`, homotopy invariance contracts every Moore
loop pointwise to a constant loop of the same length; shrinking that length to zero then contracts
the Moore loop space onto the unit, again relative to the unit
(`TauCeti.MooreLoopSpace.homotopicRel_id_const_one`). The constant loops of positive length are
not the unit, so the second stage cannot be dropped. Since the conclusion is of the same form as
the hypothesis, it iterates to the double Moore loop space.

The same homotopy `(t, γ) ↦ F_t ∘ γ` shows that the free loop map `𝓛f : 𝓛X → 𝓛Y`
(`TauCeti.MooreFreeLoopSpace.map`) only depends on `f` up to homotopy
(`TauCeti.MooreFreeLoopSpace.homotopic_map`), so a homotopy equivalence `X ≃ₕ Y` induces a homotopy
equivalence `𝓛X ≃ₕ 𝓛Y` (`ContinuousMap.HomotopyEquiv.mooreFreeLoopSpaceCongr`). For instance the
bundle projection of a vector bundle, a homotopy equivalence, induces one of free loop spaces.

## Main results

* `TauCeti.MooreLoopSpace.homotopicRel_map`: based maps homotopic relative to the base point
  induce Moore loop maps homotopic relative to the constant loop.
* `TauCeti.MooreLoopSpace.homotopicRel_comp_map_id`: the Moore loop functor preserves pointed
  left homotopy inverses.
* `TauCeti.MooreLoopSpace.homotopicRel_id_const_one`,
  `TauCeti.MooreLoopSpace.contractibleSpace_of_homotopicRel`: a contraction of `Y` relative to
  `y` contracts `Ω_y Y` relative to the unit; in particular `Ω_y Y` is contractible.
* `TauCeti.MooreLoopSpace.contractibleSpace_of_subsingleton`: the Moore loop space of a point is
  contractible.
* `TauCeti.MooreFreeLoopSpace.homotopic_map`: homotopic maps induce homotopic free loop maps.
* `ContinuousMap.HomotopyEquiv.mooreFreeLoopSpaceCongr`: the homotopy equivalence `𝓛X ≃ₕ 𝓛Y` of a
  homotopy equivalence `X ≃ₕ Y`.
-/

public section

open scoped unitInterval

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Images of Moore paths along a homotopy** depend continuously on the time and the path: for a
homotopy `F` from `f` to `g`, the map `(t, γ) ↦ F_t ∘ γ` is continuous. -/
theorem MoorePath.continuous_map_homotopy {f g : C(X, Y)} (F : f.Homotopy g) :
    Continuous fun p : I × MoorePath X ↦ p.2.map (F.curry p.1) :=
  MoorePath.continuous_map_of_continuous_uncurry
    (F.continuous.congr fun p ↦ (F.curry_apply p.1 p.2).symm)

namespace MooreLoopSpace

variable {x : X} {y : Y}

/-- **Homotopy invariance of the Moore loop functor.** If `f` and `g` are homotopic relative to
the base point `x`, then the induced maps of Moore loop spaces are homotopic relative to the
constant loop `1`, through the loops `F_t ∘ γ` for a homotopy `F` from `f` to `g`. -/
theorem homotopicRel_map {f g : C(X, Y)} (h : f.HomotopicRel g {x}) (hf : f x = y)
    (hg : g x = y) :
    (map f hf : C(MooreLoopSpace X x, MooreLoopSpace Y y)).HomotopicRel (map g hg) {1} := by
  obtain ⟨F⟩ := h
  have hF (t : I) : F.curry t x = y := (F.eq_fst t rfl).trans hf
  refine ⟨⟨⟨⟨fun p ↦ map (F.curry p.1) (hF p.1) p.2, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · exact isEmbedding_toMoorePath.continuous_iff.2 <|
      ((MoorePath.continuous_map_homotopy F.toHomotopy).comp
        (continuous_fst.prodMk (continuous_toMoorePath.comp continuous_snd))).congr fun p ↦ by
        simp
  · intro γ
    ext1
    simp
  · intro γ
    ext1
    simp
  · rintro t _ rfl
    ext1
    simp

/-- **The Moore loop functor preserves pointed left homotopy inverses.** If `r ∘ s` is homotopic
to the identity relative to the base point `x`, then `Ω r ∘ Ω s` is homotopic to the identity
relative to the constant loop `1`. -/
theorem homotopicRel_comp_map_id {Z : Type*} [TopologicalSpace Z] {z : Z} {s : C(X, Z)}
    {r : C(Z, X)} (h : (r.comp s).HomotopicRel (ContinuousMap.id X) {x}) (hs : s x = z)
    (hr : r z = x) :
    ((map r hr : C(MooreLoopSpace Z z, MooreLoopSpace X x)).comp (map s hs)).HomotopicRel
      (ContinuousMap.id _) {1} := by
  have hrs : r.comp s x = x := by rw [ContinuousMap.comp_apply, hs, hr]
  -- `Ω r ∘ Ω s = Ω (r ∘ s)` and `Ω id = id`, as continuous maps: after `map_comp` and `map_id`,
  -- `rfl` closes the goals since coercing to continuous maps commutes with `comp` and `id`
  -- by definition.
  have hcomp : (map r hr : C(MooreLoopSpace Z z, MooreLoopSpace X x)).comp (map s hs) =
      (map (r.comp s) hrs : C(MooreLoopSpace X x, MooreLoopSpace X x)) := by
    rw [map_comp r s hr hs]
    rfl
  have hid : (map (ContinuousMap.id X) (ContinuousMap.id_apply x) :
      C(MooreLoopSpace X x, MooreLoopSpace X x)) = ContinuousMap.id _ := by
    rw [map_id]
    rfl
  simpa only [hcomp, hid] using homotopicRel_map h hrs (ContinuousMap.id_apply x)

/-- **The constant loops shrink to the unit.** Sending a Moore loop to the constant loop at the
base point of the same length is homotopic, relative to the unit, to the constant map at the unit:
the length shrinks linearly to zero. -/
private theorem homotopicRel_constOfLength_const_one :
    (⟨fun γ ↦ constOfLength x γ.length, by fun_prop⟩ :
      C(MooreLoopSpace X x, MooreLoopSpace X x)).HomotopicRel (ContinuousMap.const _ 1) {1} :=
  ⟨{ toFun p := constOfLength x (unitInterval.toNNReal (unitInterval.symm p.1) * p.2.length)
     continuous_toFun := by fun_prop
     map_zero_left γ := by simp
     map_one_left γ := by simp
     prop' t γ hγ := by
       rw [Set.mem_singleton_iff] at hγ
       subst hγ
       simp }⟩

/-- **A contraction relative to the base point contracts the Moore loop space.** If the identity of
`X` is homotopic to the constant map at `x` relative to `{x}`, then the identity of the Moore loop
space `Ω_x X` is homotopic to the constant map at the unit relative to the unit. The homotopy first
contracts every loop pointwise, which leaves the constant loop of the same length, and then shrinks
that length to zero. -/
theorem homotopicRel_id_const_one
    (h : (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x) {x}) :
    (ContinuousMap.id (MooreLoopSpace X x)).HomotopicRel (ContinuousMap.const _ 1) {1} := by
  have hid : (map (ContinuousMap.id X) (ContinuousMap.id_apply x) :
      C(MooreLoopSpace X x, MooreLoopSpace X x)) = ContinuousMap.id _ := by
    rw [map_id]
    rfl
  have hconst : (map (ContinuousMap.const X x) (ContinuousMap.const_apply x x) :
      C(MooreLoopSpace X x, MooreLoopSpace X x)) =
      ⟨fun γ ↦ constOfLength x γ.length, by fun_prop⟩ :=
    ContinuousMap.ext (map_const_apply _)
  have h₁ := homotopicRel_map h (ContinuousMap.id_apply x) (ContinuousMap.const_apply x x)
  rw [hid, hconst] at h₁
  exact h₁.trans homotopicRel_constOfLength_const_one

/-- **The Moore loop space of a space contracting onto its base point is contractible**, when the
contraction fixes the base point. -/
theorem contractibleSpace_of_homotopicRel
    (h : (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x) {x}) :
    ContractibleSpace (MooreLoopSpace X x) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨1, (homotopicRel_id_const_one h).homotopic⟩

/-- **The Moore loop space of a point is contractible**, although it is not a point: it is the
half-line `[0, ∞)` of durations (`TauCeti.MooreLoopSpace.lengthHomeomorph`). -/
instance contractibleSpace_of_subsingleton [Subsingleton X] :
    ContractibleSpace (MooreLoopSpace X x) :=
  contractibleSpace_of_homotopicRel <| by
    rw [show ContinuousMap.id X = ContinuousMap.const X x from
      ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _]
    exact ContinuousMap.HomotopicRel.refl _

end MooreLoopSpace

namespace MooreFreeLoopSpace

/-- **Homotopy invariance of the free loop map.** Homotopic maps induce homotopic free loop maps,
through the loops `F_t ∘ γ` for a homotopy `F`. -/
theorem homotopic_map {f g : C(X, Y)} (h : f.Homotopic g) : (map f).Homotopic (map g) := by
  obtain ⟨F⟩ := h
  refine ⟨⟨⟨fun p ↦ map (F.curry p.1) p.2, ?_⟩, fun γ ↦ ?_, fun γ ↦ ?_⟩⟩
  · exact isEmbedding_toMoorePath.continuous_iff.2 <|
      ((MoorePath.continuous_map_homotopy F).comp
        (continuous_fst.prodMk (continuous_toMoorePath.comp continuous_snd))).congr fun p ↦ by
        simp
  · ext1
    simp
  · ext1
    simp

end MooreFreeLoopSpace

/-- **Free loop spaces of homotopy equivalent spaces are homotopy equivalent**, through the free
loop maps of a homotopy equivalence and of its inverse. -/
def _root_.ContinuousMap.HomotopyEquiv.mooreFreeLoopSpaceCongr
    (e : ContinuousMap.HomotopyEquiv X Y) :
    ContinuousMap.HomotopyEquiv (MooreFreeLoopSpace X) (MooreFreeLoopSpace Y) where
  toFun := MooreFreeLoopSpace.map e.toFun
  invFun := MooreFreeLoopSpace.map e.invFun
  left_inv := by
    rw [← MooreFreeLoopSpace.map_comp, ← MooreFreeLoopSpace.map_id]
    exact MooreFreeLoopSpace.homotopic_map e.left_inv
  right_inv := by
    rw [← MooreFreeLoopSpace.map_comp, ← MooreFreeLoopSpace.map_id]
    exact MooreFreeLoopSpace.homotopic_map e.right_inv

@[simp]
theorem _root_.ContinuousMap.HomotopyEquiv.mooreFreeLoopSpaceCongr_apply
    (e : ContinuousMap.HomotopyEquiv X Y) (γ : MooreFreeLoopSpace X) :
    e.mooreFreeLoopSpaceCongr γ = MooreFreeLoopSpace.map e.toFun γ :=
  (rfl)

@[simp]
theorem _root_.ContinuousMap.HomotopyEquiv.mooreFreeLoopSpaceCongr_symm_apply
    (e : ContinuousMap.HomotopyEquiv X Y) (γ : MooreFreeLoopSpace Y) :
    e.mooreFreeLoopSpaceCongr.symm γ = MooreFreeLoopSpace.map e.invFun γ :=
  (rfl)

end TauCeti
