/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Logic.Function.Fiber

/-!
# Functoriality of covering-space monodromy

A continuous map between two covering spaces over the same base carries lifts of a path to
lifts of that path. Consequently it intertwines transport between fibres and induces a natural
transformation between the two monodromy functors. An isomorphism of covers induces a natural
isomorphism. The underlying set-level operations on fibres — the restriction `Function.fiberMap`
of a map over the base to a fibre and the relabelling `Equiv.compFiberEquiv` of fibres under a
bijection of bases — come from `TauCeti.Logic.Function.Fiber`; this file adds their
compatibility with monodromy.

A continuous section of a cover is a map to it from the trivial cover, so monodromy along a path
carries the value of the section at the start to its value at the end.

More generally, a map of covering spaces lying over a continuous map of bases carries the lift of
a path to the lift of its image, so it carries monodromy along a path to monodromy along the image
path, and likewise for loop classes under the induced map of fundamental groups.

Mathlib supplies the object-level functor `IsCoveringMap.monodromyFunctor` from the fundamental
groupoid of the base to types, sending a point to its fibre; this file packages its
functoriality in the covering map.

## Main declarations

* `IsCoveringMap.fiberMap_monodromy`: a map of covers intertwines monodromy transport
  on their fibres.
* `IsCoveringMap.monodromy_section`: monodromy follows a continuous section of a cover.
* `IsCoveringMap.permutationRepresentation_eq_of_fiberMap`: a map of covers respecting
  numberings identifies the numbered monodromy representations.
* `IsCoveringMap.monodromyNatTrans`: a map of covers induces a natural transformation
  between their monodromy functors.
* `IsCoveringMap.monodromyNatIso`: an isomorphism of covers induces a natural
  isomorphism between their monodromy functors.
* `IsCoveringMap.monodromyHomeomorphCompNatIso`: changing the base by a homeomorphism
  transports the monodromy functor by the inverse homeomorphism.
* `IsCoveringMap.coe_monodromy_map`, `IsCoveringMap.coe_monodromy_mapOfEq`: a map of covers
  lying over a map of bases carries monodromy along a path, or a loop class, to monodromy along
  its image.

## References

The proof uses Junyan Xu's path-lifting and monodromy API in
`Mathlib/Topology/Homotopy/Lifting.lean`. No Mathlib code is vendored.
-/

public section

open CategoryTheory
open unitInterval

namespace IsCoveringMap

section

variable {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  {p : E → X} {q : F → X}

/-- A map between covering spaces over the same base intertwines monodromy along every path. -/
@[simp]
theorem fiberMap_monodromy (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) (f : C(E, F)) (hf : q ∘ f = p)
    {x y : X} (a : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    Function.fiberMap f hf y (hp.monodromy a e) =
      hq.monodromy a (Function.fiberMap f hf x e) := by
  symm
  -- `Function.fiberMap` is not exposed, so its values do not reduce here. Put both fibre points
  -- in constructor form via `fiberMap_apply_coe` first, so the lifted path's endpoints match
  -- `monodromy_eq_of_map_eq` by projection alone.
  have h₁ : Function.fiberMap f hf x e = ⟨f e, Function.mapsTo_fiber f hf x e.property⟩ :=
    Subtype.ext (Function.fiberMap_apply_coe f hf x e)
  have h₂ : Function.fiberMap f hf y (hp.monodromy a e) =
      ⟨f (hp.monodromy a e), Function.mapsTo_fiber f hf y (hp.monodromy a e).property⟩ :=
    Subtype.ext (Function.fiberMap_apply_coe f hf y (hp.monodromy a e))
  rw [h₁, h₂]
  let Γ := hp.liftPathQuotient a e
  let q' : C(F, X) := ⟨q, hq.continuous⟩
  let p' : C(E, X) := ⟨p, hp.continuous⟩
  have hcomp : q'.comp f = p' := by
    ext z
    exact congrFun hf z
  apply hq.monodromy_eq_of_map_eq (Γ.map f)
  -- Expose the mapped lifted path so the commuting triangle can rewrite its composite map.
  change (Γ.map f).map q' = _
  rw [← Path.Homotopic.Quotient.map_comp]
  -- The goal and `map_liftPathQuotient` differ only in whether the projection is spelled
  -- `q'.comp f` or `p'`, which is `hcomp` — but in a position whose *type* depends on it. Neither
  -- `convert` nor `congr!` descends through that (both stop at an `Iff` between the two
  -- equations), and `rw` cannot build the motive, so transport along `hcomp` directly.
  -- `q'.comp f` and `p'` differ by `hcomp`, but in a *type index*: `Γ.map u` has type
  -- `Path.Homotopic.Quotient (u ↑e) (u ↑(hp.monodromy a e))`.  No `Eq`-rewrite can abstract that,
  -- which is why `rw`, `simp` and `convert` all stall here.  `HEq` is heterogeneous, so its motive
  -- stays type-correct across the change; take the step there and return to `Eq` at the end, once
  -- both sides have the same type again.
  refine eq_of_heq (HEq.trans (show HEq (Γ.map (q'.comp f)) (Γ.map p') by rw [hcomp]) ?_)
  rw [hp.map_liftPathQuotient a e]
  exact (Path.Homotopic.Quotient.cast_heq _ _).trans (Path.Homotopic.Quotient.cast_heq _ _).symm

/-- Monodromy along the image of a path under a map `g` carries the value at the start of the path
of a continuous lift `s` of `g` through the covering to its value at the end: the lift lifts the
image path. For `g` the identity this is `IsCoveringMap.monodromy_section`. -/
theorem monodromy_map_of_lift (hp : _root_.IsCoveringMap p) {Y : Type*} [TopologicalSpace Y]
    {g : C(Y, X)} {s : Y → E} (hs : Continuous s) (hps : ∀ y, s y ∈ p ⁻¹' {g y}) {y y' : Y}
    (a : Path.Homotopic.Quotient y y') :
    hp.monodromy (a.map g) ⟨s y, hps y⟩ = ⟨s y', hps y'⟩ := by
  induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rw [← Path.Homotopic.Quotient.mk_map]
  refine Subtype.ext ((hp.monodromy_eq_apply_one (γ := γ.map g.continuous)
    (Γ := ⟨s ∘ γ, hs.comp γ.continuous⟩)
    (funext fun t ↦ Set.mem_singleton_iff.1 (hps (γ t))) ?_).trans ?_) <;> simp

/-- Monodromy along a path carries the value of a continuous section of the covering at the start
of the path to its value at the end: the section lifts the path. -/
theorem monodromy_section (hp : _root_.IsCoveringMap p) {s : X → E}
    (hs : Continuous s) (hps : ∀ x, s x ∈ p ⁻¹' {x}) {x y : X} (a : Path.Homotopic.Quotient x y) :
    hp.monodromy a ⟨s x, hps x⟩ = ⟨s y, hps y⟩ := by
  have h := hp.monodromy_map_of_lift (g := ContinuousMap.id X) hs hps a
  induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rw [← Path.Homotopic.Quotient.mk_map] at h
  -- `γ.map (ContinuousMap.id X).continuous` is `γ` up to eta for the structure `Path`.
  exact h

/-- A map of covers that preserves the numberings of two fibres identifies their numbered
monodromy representations. -/
theorem permutationRepresentation_eq_of_fiberMap
    {n : ℕ} (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q)
    (x : X) (ν : p ⁻¹' {x} ≃ Fin n) (ν' : q ⁻¹' {x} ≃ Fin n)
    (f : C(E, F)) (hf : q ∘ f = p)
    (hν : ∀ e, ν' (Function.fiberMap f hf x e) = ν e) :
    ν'.permCongrHom.toMonoidHom.comp (hq.monodromyPerm x) =
      ν.permCongrHom.toMonoidHom.comp (hp.monodromyPerm x) := by
  ext γ i
  obtain ⟨e, rfl⟩ := ν.surjective i
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]
  rw [Equiv.permCongr_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, ← hν e, Equiv.symm_apply_apply,
    IsCoveringMap.coe_monodromyPerm, IsCoveringMap.coe_monodromyPerm,
    ← hp.fiberMap_monodromy hq f hf γ.asHom e, hν]

end

section

universe u v

variable {E F G : Type u} {X : Type v}
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace X]
  {p : E → X} {q : F → X} {r : G → X}

/-- A continuous map of covering spaces over `X` induces a natural transformation between
their monodromy functors. Its component over `x` is the restriction of `f` to the fibre over
`x`. -/
def monodromyNatTrans
    (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q)
    (f : C(E, F)) (hf : q ∘ f = p) : hp.monodromyFunctor ⟶ hq.monodromyFunctor where
  app x := ↾(Function.fiberMap f hf x.as)
  naturality {x y} a := by
    ext e
    -- The naturality square in `Type` unfolds pointwise to monodromy equivariance.
    change Function.fiberMap f hf y.as (hp.monodromy a e) =
      hq.monodromy a (Function.fiberMap f hf x.as e)
    exact IsCoveringMap.fiberMap_monodromy hp hq f hf a e

/-- On a fibre, the natural transformation induced by a map of covers applies that map to the
underlying point. -/
@[simp]
theorem monodromyNatTrans_app (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) (f : C(E, F)) (hf : q ∘ f = p)
    (x : X) :
    (IsCoveringMap.monodromyNatTrans hp hq f hf).app (FundamentalGroupoid.mk x) =
      ↾(Function.fiberMap f hf x) :=
  (rfl)

/-- The natural transformation induced by a map over the base depends only on that map, not on
the proof that it lies over the base. -/
theorem monodromyNatTrans_congr (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) {f g : C(E, F)} (hf : q ∘ f = p) (hg : q ∘ g = p)
    (h : f = g) : IsCoveringMap.monodromyNatTrans hp hq f hf = IsCoveringMap.monodromyNatTrans hp
        hq g hg := by
  subst g
  rfl

/-- The identity map of a cover induces the identity natural transformation. -/
@[simp]
theorem monodromyNatTrans_id (hp : _root_.IsCoveringMap p) :
    IsCoveringMap.monodromyNatTrans hp hp (ContinuousMap.id E) rfl = 𝟙 hp.monodromyFunctor := by
  ext x e
  exact Function.fiberMap_id_apply x.as e

/-- Composition of maps of covers induces vertical composition of their monodromy natural
transformations. -/
theorem monodromyNatTrans_comp (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) (hr : _root_.IsCoveringMap r)
    (f : C(E, F)) (g : C(F, G)) (hf : q ∘ f = p) (hg : r ∘ g = q) :
    IsCoveringMap.monodromyNatTrans hp hr (g.comp f) (by
      funext z
      exact (congrFun hg (f z)).trans (congrFun hf z)) =
      IsCoveringMap.monodromyNatTrans hp hq f hf ≫ IsCoveringMap.monodromyNatTrans hq hr g hg := by
  ext x e
  exact Function.fiberMap_comp_apply f g hf hg x.as e

/-- An isomorphism of covering spaces over `X` induces a natural isomorphism between their
monodromy functors. Its forward and inverse transformations are the ones induced by the
homeomorphism and its inverse, so its component over `x` is the restriction of the
homeomorphism to the fibre over `x`. -/
noncomputable def monodromyNatIso
    (hp : _root_.IsCoveringMap p) (hq : _root_.IsCoveringMap q)
    (h : E ≃ₜ F) (hh : q ∘ h = p) : hp.monodromyFunctor ≅ hq.monodromyFunctor where
  hom := IsCoveringMap.monodromyNatTrans hp hq h.toContinuousMap hh
  inv := IsCoveringMap.monodromyNatTrans hq hp h.symm.toContinuousMap
    ((Equiv.comp_symm_eq h.toEquiv q p).2 hh.symm)
  hom_inv_id := by
    ext x e
    have hs : p ∘ ⇑h.symm = q := (Equiv.comp_symm_eq h.toEquiv q p).2 hh.symm
    exact Subtype.ext <| (Function.fiberMap_apply_coe _ hs _ _).trans <|
      (congrArg h.symm (Function.fiberMap_apply_coe _ hh _ _)).trans (h.symm_apply_apply _)
  inv_hom_id := by
    ext x f
    have hs : p ∘ ⇑h.symm = q := (Equiv.comp_symm_eq h.toEquiv q p).2 hh.symm
    exact Subtype.ext <| (Function.fiberMap_apply_coe _ hh _ _).trans <|
      (congrArg h (Function.fiberMap_apply_coe _ hs _ _)).trans (h.apply_symm_apply _)

/-- The forward natural transformation of the monodromy isomorphism is the canonical
transformation induced by the homeomorphism. -/
@[simp]
theorem monodromyNatIso_hom (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) (h : E ≃ₜ F) (hh : q ∘ h = p) :
    (IsCoveringMap.monodromyNatIso hp hq h hh).hom =
      IsCoveringMap.monodromyNatTrans hp hq h.toContinuousMap hh :=
  (rfl)

/-- The inverse natural transformation of the monodromy isomorphism is induced by the inverse
homeomorphism. -/
@[simp]
theorem monodromyNatIso_inv (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) (h : E ≃ₜ F) (hh : q ∘ h = p) :
    (IsCoveringMap.monodromyNatIso hp hq h hh).inv =
      IsCoveringMap.monodromyNatTrans hq hp h.symm.toContinuousMap
        ((Equiv.comp_symm_eq h.toEquiv q p).2 hh.symm) :=
  (rfl)

section BaseHomeomorph

variable {Y : Type v} [TopologicalSpace Y]

/-- Fibre transport after changing the base by a homeomorphism agrees with transport along the
inverse image of the path. -/
-- Not a `simp` lemma: `simp` normalises the coercion `⇑h.toEquiv` inside the type of the fibre
-- equivalence to `⇑h`, so the left-hand side is not in simp normal form.
theorem compFiberEquiv_monodromy
    (hp : _root_.IsCoveringMap p)
    (h : X ≃ₜ Y) {x y : Y} (a : Path.Homotopic.Quotient x y)
    (e : (h ∘ p) ⁻¹' {x}) :
    Equiv.compFiberEquiv (p := p) h.toEquiv y ((hp.homeomorph_comp h).monodromy a e) =
      hp.monodromy (a.map h.symm.toContinuousMap)
        (Equiv.compFiberEquiv (p := p) h.toEquiv x e) := by
  obtain ⟨γ⟩ := a
  apply Subtype.ext
  rw [Equiv.compFiberEquiv_apply_coe]
  set ex := Equiv.compFiberEquiv (p := p) h.toEquiv x e
  have hex : (ex : E) = e := Equiv.compFiberEquiv_apply_coe h.toEquiv x e
  let Γ : C(I, E) := hp.liftPath (γ.map h.symm.continuous).toContinuousMap ex
    (by simpa using ex.property.symm)
  have hΓ : Γ = (hp.homeomorph_comp h).liftPath γ.toContinuousMap e (by
      simpa using e.property.symm) := by
    refine ((hp.homeomorph_comp h).eq_liftPath_iff' (γ_0 := by
      simpa using e.property.symm)).2 ⟨?_, ?_⟩
    · funext t
      -- Expose the composite projection so the lift equation for `Γ` can be applied pointwise.
      change h (p (Γ t)) = γ t
      have hΓt : p (Γ t) = h.symm (γ t) :=
        congrFun (hp.liftPath_lifts (γ.map h.symm.continuous).toContinuousMap ex _) t
      rw [hΓt, h.apply_symm_apply]
    · exact (hp.liftPath_zero (γ.map h.symm.continuous).toContinuousMap ex _).trans hex
  exact congrArg (fun q : C(I, E) ↦ q 1) hΓ.symm

/-- **Changing the base of a covering map by a homeomorphism transports monodromy along the
inverse homeomorphism.** -/
noncomputable def monodromyHomeomorphCompNatIso
    (hp : _root_.IsCoveringMap p)
    (h : X ≃ₜ Y) :
    (hp.homeomorph_comp h).monodromyFunctor ≅
      FundamentalGroupoid.map h.symm.toContinuousMap ⋙ hp.monodromyFunctor :=
  NatIso.ofComponents
    (fun y ↦ (Equiv.compFiberEquiv (p := p) h.toEquiv y.as).toIso)
    (by
      intro x y a
      ext e
      exact hp.compFiberEquiv_monodromy h a e)

/-- The forward component of the monodromy isomorphism for a homeomorphic base is the canonical
equivalence of fibres. -/
@[simp]
theorem monodromyHomeomorphCompNatIso_hom_app
    (hp : _root_.IsCoveringMap p)
    (h : X ≃ₜ Y) (y : Y) :
    (hp.monodromyHomeomorphCompNatIso h).hom.app (FundamentalGroupoid.mk y) =
      (Equiv.compFiberEquiv (p := p) h.toEquiv y).toIso.hom :=
  (rfl)

end BaseHomeomorph

end

section BaseMap

variable {E F X Y : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  [TopologicalSpace Y] {p : E → X} {q : F → Y}

/-- A map of covering spaces lying over a continuous map of bases carries monodromy along a path
to monodromy along its image: if `q ∘ g = f ∘ p`, the lift of `f ∘ γ` starting at `g e` ends at
`g` applied to the end of the lift of `γ` starting at `e`. -/
theorem coe_monodromy_map (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) {g : C(E, F)} {f : C(X, Y)} (hgf : q ∘ g = f ∘ p)
    {x y : X} (a : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) (e' : q ⁻¹' {f x})
    (he : g e = e') :
    (hq.monodromy (a.map f) e' : F) = g (hp.monodromy a e) := by
  induction a using Path.Homotopic.Quotient.ind with | mk γ => ?_
  have hΓ := hp.liftPath_lifts γ.toContinuousMap e (γ.source.trans e.property.symm)
  rw [← Path.Homotopic.Quotient.mk_map,
    hq.monodromy_eq_apply_one
      (Γ := g.comp (hp.liftPath γ.toContinuousMap e (γ.source.trans e.property.symm))) ?_
      (by simpa [hp.liftPath_zero] using he),
    hp.monodromy_eq_apply_one hΓ (hp.liftPath_zero ..), ContinuousMap.comp_apply]
  funext t
  simpa using (congrFun hgf _).trans (congrArg f (congrFun hΓ t))

/-- A map of covering spaces lying over a based continuous map of bases intertwines the
monodromy actions of the fundamental groups: if `q ∘ g = f ∘ p`, the monodromy of the image of a
loop class `γ` at `g e` is `g` applied to the monodromy of `γ` at `e`. -/
theorem coe_monodromy_mapOfEq (hp : _root_.IsCoveringMap p)
    (hq : _root_.IsCoveringMap q) {g : C(E, F)} {f : C(X, Y)} (hgf : q ∘ g = f ∘ p)
    {x : X} {y : Y} (h : f x = y) (γ : FundamentalGroup X x) (e : p ⁻¹' {x})
    (e' : q ⁻¹' {y}) (he : g e = e') :
    (hq.monodromy (FundamentalGroup.mapOfEq f h γ).asHom e' : F) =
      g (hp.monodromy γ.asHom e) := by
  subst h
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact hp.coe_monodromy_map hq hgf γ.asHom e e' he

end BaseMap

end IsCoveringMap
