/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.MappingSpace
public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.MappingSpace.Evaluation

/-!
# Spaces of lifts along a continuous map

Let `p : E ⟶ B` be a continuous map and `K` a space. Postcomposition with `p` is a map
`C(K, E) ⟶ C(K, B)` of mapping spaces with the compact-open topology, whose fibre over `g` is the
space of lifts of `g` along `p`, that is, of sections of the base change of `p` along `g`. This file
records the maps out of the space of lifts given by evaluation and by restriction. Nothing is
assumed about `p` or about `K`.

Evaluation at a point `v` of `K` maps the space of lifts of `g` to the fibre of `p` over `g v`
(`TopCat.Hom.liftEval`). It is the map on fibres of the map from postcomposition with `p` to `p`
given by evaluation `C(K, E) ⟶ E` over evaluation `C(K, B) ⟶ B`
(`TopCat.Hom.commSq_mappingSpaceEval`, `TopCat.Hom.fiberMap_mappingSpaceEval`). The evaluations at
two different points are compared in the base change `{(k, e) | g k = p e}` of `p` along `g`, where
they are homotopic through the evaluations at the points of a path in `K`
(`TopCat.Hom.liftEvalHomotopy`). Lifts can also be restricted along a map into `K`
(`TopCat.Hom.liftPrecomp`), functorially (`TopCat.Hom.liftPrecomp_id`,
`TopCat.Hom.liftPrecomp_comp_liftPrecomp`). A commutative square from `p` to `p'` sends lifts along
`p` to lifts along `p'` (`CategoryTheory.CommSq.liftPostcomp`), functorially
(`CategoryTheory.CommSq.liftPostcomp_id`, `CategoryTheory.CommSq.liftPostcomp_comp_liftPostcomp`).
This commutes with restriction (`CategoryTheory.CommSq.liftPrecomp_comp_liftPostcomp`), and
evaluation carries it to the map of fibres (`CategoryTheory.CommSq.liftPostcomp_comp_liftEval`).

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178, which uses the
  lifts of singular simplices of the base to construct the Serre spectral sequence.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TopCat.Hom

open TauCeti

variable {E B K : TopCat.{u}} (p : E ⟶ B)

/-- A point of the fibre over `g` of postcomposition with `p`, on mapping spaces out of `K`, is a
lift of `g` along `p`. -/
@[simp]
lemma hom_comp_coe_mappingSpace_fiber {g : C(K, B)} (w : ((mappingSpace K).map p).fiber g) :
    p.hom.comp (w.val : C(K, E)) = g :=
  (mappingSpace_map_hom_apply K p w.val).symm.trans (apply_coe_fiber ((mappingSpace K).map p) g w)

/-- Evaluation at a point `v` of `K` is a map from postcomposition with `p`, on mapping spaces out
of `K`, to `p`. -/
lemma commSq_mappingSpaceEval (v : K) :
    CommSq (TopCat.ofHom (mappingSpaceEval (X := E) v)) ((mappingSpace K).map p) p
      (TopCat.ofHom (mappingSpaceEval (X := B) v)) :=
  ⟨TopCat.ext fun w ↦ (congrArg p (mappingSpaceEval_apply v (w : C(K, E)))).trans
    (mappingSpaceEval_apply v (p.hom.comp w)).symm⟩

/-- **Evaluation of lifts.** The map sending a lift `w : K → E` of `g : K → B` along `p` to its
value at `v`, a point of the fibre of `p` over `g v`. The space of lifts of `g` is the fibre over
`g` of postcomposition with `p`. The equation `g v = b` lets the fibre be named by its point of
`B`. -/
def liftEval (g : C(K, B)) {v : K} {b : B} (h : g v = b) :
    ((mappingSpace K).map p).fiber g ⟶ p.fiber b :=
  TopCat.ofHom ⟨fun w ↦ ⟨DFunLike.coe (F := C(K, E)) w.val v,
    (DFunLike.congr_fun (p.hom_comp_coe_mappingSpace_fiber w) v).trans h⟩,
    ((continuous_eval_const (F := C(K, E)) v).comp continuous_subtypeVal).subtype_mk _⟩

@[simp]
lemma coe_liftEval_apply (g : C(K, B)) {v : K} {b : B} (h : g v = b)
    (w : ((mappingSpace K).map p).fiber g) :
    (p.liftEval g h w : E) = DFunLike.coe (F := C(K, E)) w.val v :=
  (rfl)

/-- Evaluation of lifts is the map on fibres of the evaluation of mapping spaces. -/
lemma fiberMap_mappingSpaceEval (g : C(K, B)) (v : K) :
    (p.commSq_mappingSpaceEval v).fiberMap g = p.liftEval g (mappingSpaceEval_apply v g).symm := by
  ext w
  exact ((p.commSq_mappingSpaceEval v).fiberMap_apply_coe g w).trans
    (mappingSpaceEval_apply v (w.val : C(K, E)))

/-- **Restriction of lifts.** The map sending a lift `w : K → E` of `g : K → B` along `p` to the
lift `w ∘ φ` of `g ∘ φ`, for a map `φ : K' ⟶ K`. The equation `g ∘ φ = g'` lets the space of lifts
be named by its map to `B`. -/
def liftPrecomp {K' : TopCat.{u}} (φ : K' ⟶ K) (g : C(K, B)) {g' : C(K', B)}
    (h : g.comp φ.hom = g') :
    ((mappingSpace K).map p).fiber g ⟶ ((mappingSpace K').map p).fiber g' :=
  TopCat.ofHom ⟨fun w ↦ ⟨ContinuousMap.comp (w.val : C(K, E)) φ.hom,
    (congrArg (fun f : C(K, B) ↦ f.comp φ.hom)
      (p.hom_comp_coe_mappingSpace_fiber w)).trans h⟩,
    ((ContinuousMap.continuous_precomp (Z := E) φ.hom).comp continuous_subtypeVal).subtype_mk _⟩

@[simp]
lemma coe_liftPrecomp_apply {K' : TopCat.{u}} (φ : K' ⟶ K) (g : C(K, B)) {g' : C(K', B)}
    (h : g.comp φ.hom = g') (w : ((mappingSpace K).map p).fiber g) :
    (p.liftPrecomp φ g h w).val = ContinuousMap.comp (w.val : C(K, E)) φ.hom :=
  (rfl)

/-- Restriction of lifts along the identity is the identity. -/
@[simp]
lemma liftPrecomp_id (g : C(K, B)) (h : g.comp (𝟙 K : K ⟶ K).hom = g) :
    p.liftPrecomp (𝟙 K) g h = 𝟙 _ :=
  (rfl)

/-- Restricting lifts along `φ` and then along `ψ` is restricting them along `ψ ≫ φ`. -/
@[reassoc (attr := simp)]
lemma liftPrecomp_comp_liftPrecomp {K' K'' : TopCat.{u}} (φ : K' ⟶ K) (ψ : K'' ⟶ K')
    (g : C(K, B)) {g' : C(K', B)} {g'' : C(K'', B)} (h : g.comp φ.hom = g')
    (h' : g'.comp ψ.hom = g'') :
    p.liftPrecomp φ g h ≫ p.liftPrecomp ψ g' h' =
      p.liftPrecomp (ψ ≫ φ) g (by rw [TopCat.hom_comp, ← ContinuousMap.comp_assoc, h, h']) :=
  (rfl)

/-- Evaluating the restriction of a lift along `φ` at a point is evaluating the lift at the image
of the point under `φ`. -/
@[reassoc (attr := simp)]
lemma liftPrecomp_comp_liftEval {K' : TopCat.{u}} (φ : K' ⟶ K) (g : C(K, B)) {g' : C(K', B)}
    (h : g.comp φ.hom = g') {v : K'} {b : B} (h' : g' v = b) :
    p.liftPrecomp φ g h ≫ p.liftEval g' h' =
      p.liftEval g ((DFunLike.congr_fun h v).trans h' : g (φ v) = b) :=
  (rfl)

/-- **Evaluations at joined points are homotopic.** For a path `γ` in `K` from `v₀` to `v₁`, the
evaluations of the lifts of `g` at `v₀` and at `v₁`, seen in the base change `{(k, e) | g k = p e}`
of `p` along `g`, are homotopic through the evaluations at the points of `γ`. -/
def liftEvalHomotopy (g : C(K, B)) {v₀ v₁ : K} (γ : Path v₀ v₁)
    {b₀ b₁ : B} (h₀ : g v₀ = b₀) (h₁ : g v₁ = b₁) :
    TopCat.Homotopy (p.liftEval g h₀ ≫ p.pullbackFiberι (TopCat.ofHom g) h₀)
      (p.liftEval g h₁ ≫ p.pullbackFiberι (TopCat.ofHom g) h₁) where
  toFun x := ⟨(γ x.1, DFunLike.coe (F := C(K, E)) x.2.val (γ x.1)),
    (DFunLike.congr_fun (p.hom_comp_coe_mappingSpace_fiber x.2) (γ x.1)).symm⟩
  continuous_toFun := by
    have hval : Continuous fun w : ((mappingSpace K).map p).fiber g ↦ w.val :=
      continuous_subtypeVal
    -- The second coordinate evaluates the path `w ∘ γ`. Evaluation is jointly continuous on
    -- `C(unitInterval, E)`, since the interval is locally compact.
    have hγ : Continuous fun x : unitInterval × ((mappingSpace K).map p).fiber g ↦
        ContinuousMap.comp (x.2.val : C(K, E)) γ.toContinuousMap :=
      (ContinuousMap.continuous_precomp (Z := E) γ.toContinuousMap).comp (hval.comp continuous_snd)
    exact ((γ.continuous.comp continuous_fst).prodMk (hγ.eval continuous_fst)).subtype_mk _
  map_zero_left x := Subtype.ext <|
    (congrArg (fun k ↦ (k, DFunLike.coe (F := C(K, E)) x.val k)) γ.source).trans
      (p.coe_pullbackFiberι_apply (TopCat.ofHom g) h₀ (p.liftEval g h₀ x)).symm
  map_one_left x := Subtype.ext <|
    (congrArg (fun k ↦ (k, DFunLike.coe (F := C(K, E)) x.val k)) γ.target).trans
      (p.coe_pullbackFiberι_apply (TopCat.ofHom g) h₁ (p.liftEval g h₁ x)).symm

/-- At time `t`, the homotopy `liftEvalHomotopy` evaluates a lift at the point `γ t`. This is a
rewrite lemma, not a simp lemma: the type of its left-hand side contains `TopCat.ofHom g`, which
simp normalises, so simp does not match it. -/
lemma coe_liftEvalHomotopy_apply (g : C(K, B)) {v₀ v₁ : K} (γ : Path v₀ v₁) {b₀ b₁ : B}
    (h₀ : g v₀ = b₀) (h₁ : g v₁ = b₁) (t : unitInterval) (w : ((mappingSpace K).map p).fiber g) :
    (p.liftEvalHomotopy g γ h₀ h₁ (t, w)).val = (γ t, DFunLike.coe (F := C(K, E)) w.val (γ t)) :=
  (rfl)

end TopCat.Hom

namespace CategoryTheory.CommSq

variable {E B E' B' E'' B'' K : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B'} {p'' : E'' ⟶ B''}
  {f : E ⟶ E'} {g : B ⟶ B'} {f' : E' ⟶ E''} {g' : B' ⟶ B''}

/-- **Composition of lifts with a map of fibrations.** For a commutative square from `p` to `p'`
with top map `f` and bottom map `g`, the map sending a lift `w : K → E` of `h : K → B` along `p` to
the lift `f ∘ w` of `g ∘ h` along `p'`. The equation `g ∘ h = h'` lets the space of lifts be named
by its map to `B'`. -/
def liftPostcomp (sq : CommSq f p p' g) (h : C(K, B)) {h' : C(K, B')} (hh' : g.hom.comp h = h') :
    ((TopCat.mappingSpace K).map p).fiber h ⟶ ((TopCat.mappingSpace K).map p').fiber h' :=
  TopCat.ofHom ⟨fun w ↦ ⟨f.hom.comp (w.val : C(K, E)),
    ((congrArg (fun φ : C(E, B') ↦ φ.comp (w.val : C(K, E))) sq.hom_comp_eq).trans
      (congrArg g.hom.comp (p.hom_comp_coe_mappingSpace_fiber w))).trans hh'⟩,
    ((ContinuousMap.continuous_postcomp f.hom).comp continuous_subtypeVal).subtype_mk _⟩

@[simp]
lemma coe_liftPostcomp_apply (sq : CommSq f p p' g) (h : C(K, B)) {h' : C(K, B')}
    (hh' : g.hom.comp h = h') (w : ((TopCat.mappingSpace K).map p).fiber h) :
    (sq.liftPostcomp h hh' w).val = ContinuousMap.comp f.hom (w.val : C(K, E)) :=
  (rfl)

/-- Composing lifts with the identity square is the identity. -/
@[simp]
lemma liftPostcomp_id (sq : CommSq (𝟙 E) p p (𝟙 B)) (h : C(K, B))
    (hh' : (𝟙 B : B ⟶ B).hom.comp h = h) :
    sq.liftPostcomp h hh' = 𝟙 _ :=
  (rfl)

/-- Composing lifts with two maps of fibrations in turn is composing them with the horizontal
composite of the two squares. -/
@[reassoc (attr := simp)]
lemma liftPostcomp_comp_liftPostcomp (sq : CommSq f p p' g) (sq' : CommSq f' p' p'' g')
    (h : C(K, B)) {h' : C(K, B')} {h'' : C(K, B'')} (hh' : g.hom.comp h = h')
    (hh'' : g'.hom.comp h' = h'') :
    sq.liftPostcomp h hh' ≫ sq'.liftPostcomp h' hh'' =
      (sq.horiz_comp sq').liftPostcomp h
        (by rw [TopCat.hom_comp, ContinuousMap.comp_assoc, hh', hh'']) :=
  (rfl)

/-- Restricting lifts along a map `φ` and then composing them with a map of fibrations is composing
them with the map of fibrations and then restricting them along `φ`. -/
@[reassoc]
lemma liftPrecomp_comp_liftPostcomp (sq : CommSq f p p' g) {K' : TopCat.{u}} (φ : K' ⟶ K)
    (h : C(K, B)) {h₁ : C(K', B)} {h' : C(K, B')} {h₁' : C(K', B')} (hφ : h.comp φ.hom = h₁)
    (hh₁ : g.hom.comp h₁ = h₁') (hh' : g.hom.comp h = h') (hφ' : h'.comp φ.hom = h₁') :
    p.liftPrecomp φ h hφ ≫ sq.liftPostcomp h₁ hh₁ =
      sq.liftPostcomp h hh' ≫ p'.liftPrecomp φ h' hφ' :=
  (rfl)

/-- Evaluating the composite of a lift with a map of fibrations at a point is applying the map of
fibres to the value of the lift. -/
@[reassoc (attr := simp)]
lemma liftPostcomp_comp_liftEval (sq : CommSq f p p' g) (h : C(K, B)) {h' : C(K, B')}
    (hh' : g.hom.comp h = h') {v : K} {b : B} (hv : h v = b) (hv' : h' v = g b) :
    sq.liftPostcomp h hh' ≫ p'.liftEval h' hv' = p.liftEval h hv ≫ sq.fiberMap b :=
  TopCat.ext fun w ↦ Subtype.ext <|
    (sq.fiberMap_apply_coe b (p.liftEval h hv w)).symm

end CategoryTheory.CommSq
