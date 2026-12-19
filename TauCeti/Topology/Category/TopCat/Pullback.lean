/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.TopCat.Basic
public import Mathlib.Topology.Path
public import TauCeti.Topology.Category.TopCat.Fiber

/-!
# Pullbacks in `TopCat`

A commutative square of topological spaces whose top horizontal map is an embedding and whose
bottom horizontal map is injective is a pullback when the range of the top map is the preimage of
the range of the bottom one. This range criterion is useful for geometric constructions presented
as embedded open subspaces.

The base change `TopCat.pullbackFst g p` of a morphism `p : E ⟶ B` along `g : B' ⟶ B` has the
same fibres as `p`: its fibre over `b'` is the fibre of `p` over `g b'`
(`TopCat.Hom.fiberPullbackFstIso`, identified with the square's induced fibre map by
`CategoryTheory.CommSq.fiberMap_pullbackSnd`). A map `f` over `B` induces a map of base changes
(`TopCat.pullbackMapOfCompEq`), which is `f` on these fibres
(`TopCat.Hom.fiberPullbackFstIso_hom_naturality`). The square underlying the pullback commutes as a
square of continuous maps (`TopCat.comp_pullbackSnd_eq_comp_pullbackFst`) and is a pullback square
(`TopCat.isPullback_pullbackSnd_pullbackFst`).
The inclusion `e ↦ (k, e)` of a fibre of `p` into the base change along `g` at a point `k` over
it is `TopCat.Hom.pullbackFiberι`; along a path in `K` on which `g` is constant, the fibre
inclusions at its end points are homotopic (`TopCat.Hom.pullbackFiberιHomotopy`). A map of
fibrations over a map of bases, with a compatible map of parameter spaces, induces a map of base
changes (`CategoryTheory.CommSq.pullbackMapOfCompEq`), which is the map of fibres on these fibre
inclusions (`CategoryTheory.CommSq.pullbackFiberι_comp_pullbackMapOfCompEq`); for the identity of
the parameter space and of the base it is `TopCat.pullbackMapOfCompEq`
(`CategoryTheory.CommSq.pullbackMapOfCompEq_id_eq_topCatPullbackMapOfCompEq`).

The maps of a diagram of spaces `F` are maps over the apex of any cocone `c` over it. So for a map
`p : E ⟶ c.pt` the base changes `F j ×_{c.pt} E` of `p` along the legs form a diagram
(`CategoryTheory.Limits.Cocone.pullbackFunctor`), and their projections to `E` form a cocone with
apex `E` (`CategoryTheory.Limits.Cocone.pullback`), the base change of `c` along `p`. For a
sequence `F` with points `bₙ` of the stages compatible with its maps, these maps restrict to the
parts of the base changes over the path components of the `bₙ`
(`CategoryTheory.Limits.Cocone.pathComponentPullbackFunctor`), whose projections to `E` again form
a cocone (`CategoryTheory.Limits.Cocone.pathComponentPullbackCocone`).
-/

public section

open CategoryTheory CategoryTheory.Limits Set Topology

namespace TauCeti.TopCat

universe u

/-- A commutative square whose top horizontal map is an embedding and whose bottom horizontal map
is injective is a pullback when the range of the top map is the preimage of the range of the bottom
map. -/
theorem isPullback_of_isEmbedding_of_range_eq_preimage
    {P X Y Z : TopCat.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hfst : IsEmbedding fst) (hg : Function.Injective g) (hcomm : fst ≫ f = snd ≫ g)
    (hrange : range fst = f ⁻¹' range g) : IsPullback fst snd f g := by
  have mem_range_fst (s : PullbackCone f g) (x : s.pt) : s.fst x ∈ range fst := by
    rw [hrange]
    exact ⟨s.snd x, (CategoryTheory.congr_fun s.condition x).symm⟩
  let lift (s : PullbackCone f g) : s.pt ⟶ P := TopCat.ofHom
    { toFun := fun x ↦ Classical.choose (mem_range_fst s x)
      continuous_toFun := hfst.isInducing.continuous_iff.mpr (by
        convert s.fst.hom.continuous using 1
        funext x
        exact Classical.choose_spec (mem_range_fst s x)) }
  have lift_fst (s : PullbackCone f g) : lift s ≫ fst = s.fst := by
    ext x
    exact Classical.choose_spec (mem_range_fst s x)
  have lift_snd (s : PullbackCone f g) : lift s ≫ snd = s.snd := by
    ext x
    apply hg
    have h : lift s ≫ snd ≫ g = s.snd ≫ g := by
      rw [← hcomm, ← Category.assoc, lift_fst, s.condition]
    exact CategoryTheory.congr_fun h x
  refine IsPullback.of_isLimit' ⟨hcomm⟩
    (PullbackCone.IsLimit.mk hcomm lift lift_fst lift_snd ?_)
  intro s m hm _
  ext x
  apply hfst.injective
  exact CategoryTheory.congr_fun (hm.trans (lift_fst s).symm) x

end TauCeti.TopCat

namespace TopCat

universe u

variable {E E' B B' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}

/-- The square of continuous maps underlying the concrete pullback `X ×_Z Y` of `f` and `g`
commutes: `g ∘ snd = f ∘ fst`. -/
lemma comp_pullbackSnd_eq_comp_pullbackFst {X Y Z : TopCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    g.hom.comp (pullbackSnd f g).hom = f.hom.comp (pullbackFst f g).hom :=
  congrArg Hom.hom (pullbackCone f g).condition.symm

/-- The base change `TopCat.pullbackFst g p : B' ×_B E ⟶ B'` of `p : E ⟶ B` along `g : B' ⟶ B` is a
pullback of `p` along `g`, with top map the projection `TopCat.pullbackSnd g p` to `E`. -/
lemma isPullback_pullbackSnd_pullbackFst (g : B' ⟶ B) (p : E ⟶ B) :
    IsPullback (pullbackSnd g p) (pullbackFst g p) p g :=
  (IsPullback.of_isLimit (pullbackConeIsLimit g p)).flip

/-- The map `B' ×_B E ⟶ B' ×_B E'` of the base changes along `g : B' ⟶ B` induced by a map `f`
over `B`, that is with `f ≫ p' = p`. -/
def pullbackMapOfCompEq (g : B' ⟶ B) (hf : f ≫ p' = p) :
    TopCat.of { x : B' × E // g x.1 = p x.2 } ⟶ TopCat.of { x : B' × E' // g x.1 = p' x.2 } :=
  TopCat.ofHom ⟨fun x ↦ ⟨(x.val.1, f x.val.2), x.property.trans (ConcreteCategory.congr_hom hf
      x.val.2).symm⟩,
    (by fun_prop : Continuous fun x : { x : B' × E // g x.1 = p x.2 } ↦ (x.val.1, f x.val.2)
      ).subtype_mk _⟩

@[simp]
lemma coe_pullbackMapOfCompEq_apply (g : B' ⟶ B) (hf : f ≫ p' = p)
    (x : TopCat.of { x : B' × E // g x.1 = p x.2 }) :
    (pullbackMapOfCompEq g hf x : B' × E') = (x.val.1, f x.val.2) :=
  (rfl)

@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackFst (g : B' ⟶ B) (hf : f ≫ p' = p) :
    pullbackMapOfCompEq g hf ≫ pullbackFst g p' = pullbackFst g p :=
  (rfl)

@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackSnd (g : B' ⟶ B) (hf : f ≫ p' = p) :
    pullbackMapOfCompEq g hf ≫ pullbackSnd g p' = pullbackSnd g p ≫ f :=
  (rfl)

@[simp]
lemma pullbackMapOfCompEq_id (g : B' ⟶ B) (hf : 𝟙 E ≫ p = p) :
    pullbackMapOfCompEq (f := 𝟙 E) g hf = 𝟙 _ :=
  (rfl)

/-- The maps of base changes induced by maps over `B` compose. It is stated in this direction so
that `simp` can use it: the middle map `p'` cannot be recovered from the composite. -/
@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackMapOfCompEq {E'' : TopCat.{u}} {p'' : E'' ⟶ B}
    {f' : E' ⟶ E''} (g : B' ⟶ B) (hf : f ≫ p' = p) (hf' : f' ≫ p'' = p') :
    pullbackMapOfCompEq g hf ≫ pullbackMapOfCompEq g hf' =
      pullbackMapOfCompEq (f := f ≫ f') g (by rw [Category.assoc, hf', hf]) :=
  (rfl)

end TopCat

namespace TopCat.Hom

universe u

variable {E B B' : TopCat.{u}}

/-- The fibre of the base change of `p` along `g : B' ⟶ B` over `b'` is the fibre of `p` over
`g b'`. -/
def fiberPullbackFstIso (p : E ⟶ B) (g : B' ⟶ B) (b' : B') :
    (TopCat.pullbackFst g p).fiber b' ≅ p.fiber (g b') :=
  TopCat.isoOfHomeo
    { toFun x := ⟨x.val.val.2, by
        rw [Set.mem_preimage, Set.mem_singleton_iff, ← x.val.property]
        exact congrArg g x.property⟩
      invFun e := ⟨⟨(b', e.val), e.property.symm⟩, rfl⟩
      left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

@[reassoc (attr := simp)]
lemma fiberPullbackFstIso_hom_comp_fiberι (p : E ⟶ B) (g : B' ⟶ B) (b' : B') :
    (p.fiberPullbackFstIso g b').hom ≫ p.fiberι (g b') =
      (TopCat.pullbackFst g p).fiberι b' ≫ TopCat.pullbackSnd g p := by
  ext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, fiberι_apply, fiberι_apply]
  rfl

-- Not `@[simp]`: the reducible `TopCat.pullbackFst` in the fibre's type is unfolded when
-- indexing, so `simp` never matches the left-hand sides of these two lemmas; use `rw` instead.
lemma fiberPullbackFstIso_hom_apply_coe (p : E ⟶ B) (g : B' ⟶ B) (b' : B')
    (x : (TopCat.pullbackFst g p).fiber b') :
    ((p.fiberPullbackFstIso g b').hom x : E) = x.val.val.2 := (rfl)

lemma fiberPullbackFstIso_inv_apply_coe (p : E ⟶ B) (g : B' ⟶ B) (b' : B') (x : p.fiber (g b')) :
    ((p.fiberPullbackFstIso g b').inv x : ↑(TopCat.of { q : B' × E // g q.1 = p q.2 })) =
      ⟨(b', x.val), x.property.symm⟩ := (rfl)

/-- The inclusion `e ↦ (k, e)` of the fibre of `p` over `b` into the base change
`{(k, e) | g k = p e}` of `p` along `g : K ⟶ B`, at a point `k` of `K` over `b`. For `b = g k` it
is the inclusion of the fibre of the base change over `k`, read through
`TopCat.Hom.fiberPullbackFstIso`; the equation `g k = b` lets the fibre be named by its point of
`B`, as for the end points of a path. -/
def pullbackFiberι {K : TopCat.{u}} (p : E ⟶ B) (g : K ⟶ B) {k : K} {b : B}
    (h : g k = b) : p.fiber b ⟶ TopCat.of {x : K × E // g x.1 = p x.2} :=
  TopCat.ofHom ⟨fun e ↦ ⟨(k, e.val), h.trans (e.property : p e.val = b).symm⟩, by fun_prop⟩

/-- The inclusion of a fibre into a base change sends `e` to `(k, e)`. -/
@[simp]
lemma coe_pullbackFiberι_apply {K : TopCat.{u}} (p : E ⟶ B) (g : K ⟶ B) {k : K} {b : B}
    (h : g k = b) (e : p.fiber b) : (p.pullbackFiberι g h e : K × E) = (k, e.val) :=
  (rfl)

/-- The inclusion of a fibre into a base change at `k`, followed by the projection to the parameter
space, is constant at `k`. -/
@[reassoc (attr := simp)]
lemma pullbackFiberι_comp_pullbackFst {K : TopCat.{u}} (p : E ⟶ B) (g : K ⟶ B) {k : K} {b : B}
    (h : g k = b) : p.pullbackFiberι g h ≫ TopCat.pullbackFst g p = TopCat.const k :=
  (rfl)

/-- The inclusion of a fibre into a base change, followed by the projection to the total space, is
the inclusion of the fibre. -/
@[reassoc (attr := simp)]
lemma pullbackFiberι_comp_pullbackSnd {K : TopCat.{u}} (p : E ⟶ B) (g : K ⟶ B) {k : K} {b : B}
    (h : g k = b) : p.pullbackFiberι g h ≫ TopCat.pullbackSnd g p = p.fiberι b := by
  ext e
  rw [ConcreteCategory.comp_apply, fiberι_apply, TopCat.pullbackSnd_apply,
    coe_pullbackFiberι_apply]

/-- If `γ` is a path from `k₀` to `k₁` in `K` which `g` maps to the point `b`, the inclusions of the
fibre over `b` into the base change of `p` along `g`, at `k₀` and at `k₁`, are homotopic through the
fibre inclusions at the points of `γ`. -/
def pullbackFiberιHomotopy {K : TopCat.{u}} (p : E ⟶ B) (g : K ⟶ B) {k₀ k₁ : K} {b : B}
    (γ : Path k₀ k₁) (hγ : ∀ t, g (γ t) = b) (h₀ : g k₀ = b) (h₁ : g k₁ = b) :
    TopCat.Homotopy (p.pullbackFiberι g h₀) (p.pullbackFiberι g h₁) where
  toFun x := ⟨(γ x.1, x.2.val), (hγ _).trans (x.2.property : p x.2.val = b).symm⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext (by rw [coe_pullbackFiberι_apply]; simp)
  map_one_left x := Subtype.ext (by rw [coe_pullbackFiberι_apply]; simp)

/-- The inclusion of the fibre of `p` over `g k` into the base change of `p` along `g`, at `k`, is
the inclusion of the fibre of the base change over `k`, read through
`TopCat.Hom.fiberPullbackFstIso`. -/
lemma pullbackFiberι_eq_fiberPullbackFstIso_inv_comp_fiberι {K : TopCat.{u}} (p : E ⟶ B)
    (g : K ⟶ B) (k : K) :
    p.pullbackFiberι g (rfl : g k = g k) =
      (p.fiberPullbackFstIso g k).inv ≫ (TopCat.pullbackFst g p).fiberι k := by
  ext e <;>
  · rw [ConcreteCategory.comp_apply, fiberι_apply, fiberPullbackFstIso_inv_apply_coe]
    rfl

/-- The identifications `TopCat.Hom.fiberPullbackFstIso` of the fibres of base changes are natural
in maps over the base: on fibres, the map of base changes induced by `f` is the map of fibres
induced by `f`. -/
@[reassoc]
lemma fiberPullbackFstIso_hom_naturality {E' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B}
    {f : E ⟶ E'} (g : B' ⟶ B) (sq : CommSq f p p' (𝟙 B))
    (sq' : CommSq (TopCat.pullbackMapOfCompEq g (sq.w.trans (Category.comp_id p)))
      (TopCat.pullbackFst g p) (TopCat.pullbackFst g p') (𝟙 B')) (b' : B') :
    sq'.fiberMap b' ≫ (p'.fiberPullbackFstIso g b').hom =
      (p.fiberPullbackFstIso g b').hom ≫ sq.fiberMap (g b') := by
  -- `rw` cannot see through the base point `(𝟙 B') b'` of the fibre map, so compare the points of
  -- `E'` directly: both sides send `x` to `f x.1.1.2`.
  ext x
  exact (congrArg (fun y : TopCat.of { x : B' × E' // g x.1 = p' x.2 } ↦ y.val.2)
    (sq'.fiberMap_apply_coe b' x)).trans
    (sq.fiberMap_apply_coe (g b') ((p.fiberPullbackFstIso g b').hom x)).symm

/-- The identifications `TopCat.Hom.fiberPullbackFstIso` of the fibres of base changes are natural
in maps over the base, in the form of restrictions to preimages: on the fibre over `b'`, the map of
base changes induced by `f` is the restriction of `f` to the fibre over `g b'`. -/
@[reassoc]
lemma preimageMap_pullbackMapOfCompEq_comp_fiberPullbackFstIso_hom {E' : TopCat.{u}}
    {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'} (g : B' ⟶ B) (hf : f ≫ p' = p) (b' : B') :
    (TopCat.pullbackMapOfCompEq g hf).preimageMap
        (TopCat.pullbackMapOfCompEq_comp_pullbackFst g hf) {b'} ≫
        (p'.fiberPullbackFstIso g b').hom =
      (p.fiberPullbackFstIso g b').hom ≫ f.preimageMap hf {g b'} := by
  -- Both sides send `x` to `f x.1.1.2`.
  ext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, fiberPullbackFstIso_hom_apply_coe,
    coe_preimageMap_apply, coe_preimageMap_apply, fiberPullbackFstIso_hom_apply_coe]
  exact congrArg Prod.snd (TopCat.coe_pullbackMapOfCompEq_apply g hf _)

/-- On the fibre over `b'`, the map of base changes induced by a map `f` over the base is the
restriction of `f` to the fibre over `g b'`, conjugated by the identifications
`TopCat.Hom.fiberPullbackFstIso`. -/
lemma preimageMap_pullbackMapOfCompEq {E' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B}
    {f : E ⟶ E'} (g : B' ⟶ B) (hf : f ≫ p' = p) (b' : B') :
    (TopCat.pullbackMapOfCompEq g hf).preimageMap
        (TopCat.pullbackMapOfCompEq_comp_pullbackFst g hf) {b'} =
      (p.fiberPullbackFstIso g b').hom ≫ f.preimageMap hf {g b'} ≫
        (p'.fiberPullbackFstIso g b').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv,
    preimageMap_pullbackMapOfCompEq_comp_fiberPullbackFstIso_hom]

end TopCat.Hom

namespace CategoryTheory.CommSq

universe u

variable {E E' B B' K K' : TopCat.{u}} {f : E ⟶ E'} {p : E ⟶ B} {p' : E' ⟶ B'} {g : B ⟶ B'}

/-- The map `(k, e) ↦ (φ k, f e)` from the base change of `p` along `h : K ⟶ B` to the base change
of `p'` along `h' : K' ⟶ B'`, induced by a map of fibrations, that is, a commutative square from
`p` to `p'` over `g`, and a map `φ : K ⟶ K'` of parameter spaces compatible with `g`. For
`φ = 𝟙` and `g = 𝟙` it is `TopCat.pullbackMapOfCompEq`. -/
def pullbackMapOfCompEq (sq : CommSq f p p' g) {h : K ⟶ B} {h' : K' ⟶ B'} (φ : K ⟶ K')
    (hφ : φ ≫ h' = h ≫ g) :
    TopCat.of {x : K × E // h x.1 = p x.2} ⟶ TopCat.of {x : K' × E' // h' x.1 = p' x.2} :=
  TopCat.ofHom ⟨fun x ↦ ⟨(φ x.val.1, f x.val.2), (ConcreteCategory.congr_hom hφ x.val.1).trans
      ((congrArg g x.property).trans (ConcreteCategory.congr_hom sq.w x.val.2).symm)⟩,
    (by fun_prop : Continuous fun x : {x : K × E // h x.1 = p x.2} ↦ (φ x.val.1, f x.val.2)
      ).subtype_mk _⟩

@[simp]
lemma coe_pullbackMapOfCompEq_apply (sq : CommSq f p p' g) {h : K ⟶ B} {h' : K' ⟶ B'}
    (φ : K ⟶ K') (hφ : φ ≫ h' = h ≫ g) (x : TopCat.of {x : K × E // h x.1 = p x.2}) :
    (sq.pullbackMapOfCompEq φ hφ x : K' × E') = (φ x.val.1, f x.val.2) :=
  (rfl)

@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackFst (sq : CommSq f p p' g) {h : K ⟶ B} {h' : K' ⟶ B'}
    (φ : K ⟶ K') (hφ : φ ≫ h' = h ≫ g) :
    sq.pullbackMapOfCompEq φ hφ ≫ TopCat.pullbackFst h' p' = TopCat.pullbackFst h p ≫ φ :=
  (rfl)

@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackSnd (sq : CommSq f p p' g) {h : K ⟶ B} {h' : K' ⟶ B'}
    (φ : K ⟶ K') (hφ : φ ≫ h' = h ≫ g) :
    sq.pullbackMapOfCompEq φ hφ ≫ TopCat.pullbackSnd h' p' = TopCat.pullbackSnd h p ≫ f :=
  (rfl)

/-- For a map `f` over `B` and the identity of the parameter space, the map of base changes is
`TopCat.pullbackMapOfCompEq`. -/
@[simp]
lemma pullbackMapOfCompEq_id_eq_topCatPullbackMapOfCompEq {p' : E' ⟶ B}
    (sq : CommSq f p p' (𝟙 B)) (h : K ⟶ B) (hφ : 𝟙 K ≫ h = h ≫ 𝟙 B) :
    sq.pullbackMapOfCompEq (𝟙 K) hφ =
      TopCat.pullbackMapOfCompEq h (sq.w.trans (Category.comp_id p)) :=
  (rfl)

/-- The maps of base changes induced by maps of fibrations compose along horizontal composites of
squares. It is stated in this direction so that `simp` can use it: the middle square and parameter
space cannot be recovered from the composite. -/
@[reassoc (attr := simp)]
lemma pullbackMapOfCompEq_comp_pullbackMapOfCompEq {E'' B'' K'' : TopCat.{u}} {f' : E' ⟶ E''}
    {p'' : E'' ⟶ B''} {g' : B' ⟶ B''} (sq : CommSq f p p' g) (sq' : CommSq f' p' p'' g')
    {h : K ⟶ B} {h' : K' ⟶ B'} {h'' : K'' ⟶ B''} (φ : K ⟶ K') (φ' : K' ⟶ K'')
    (hφ : φ ≫ h' = h ≫ g) (hφ' : φ' ≫ h'' = h' ≫ g') :
    sq.pullbackMapOfCompEq φ hφ ≫ sq'.pullbackMapOfCompEq φ' hφ' =
      (sq.horiz_comp sq').pullbackMapOfCompEq (φ ≫ φ')
        (by rw [Category.assoc, hφ', reassoc_of% hφ]) :=
  (rfl)

/-- On fibres, the map of base changes induced by a map of fibrations is the map of fibres: the
inclusion of the fibre over `b` at `k`, followed by the map of base changes, is the map of fibres
followed by the inclusion of the fibre over `g b` at `φ k`. -/
@[reassoc]
lemma pullbackFiberι_comp_pullbackMapOfCompEq (sq : CommSq f p p' g) {h : K ⟶ B}
    {h' : K' ⟶ B'} (φ : K ⟶ K') (hφ : φ ≫ h' = h ≫ g) {k : K} {b : B} (hk : h k = b)
    (hk' : h' (φ k) = g b) :
    p.pullbackFiberι h hk ≫ sq.pullbackMapOfCompEq φ hφ =
      sq.fiberMap b ≫ p'.pullbackFiberι h' hk' := by
  ext x
  · rfl
  · exact (sq.fiberMap_apply_coe b x).symm

/-- The map on fibres over `b'` induced by the canonical pullback square of `p : E ⟶ B` along
`g : B' ⟶ B` is the canonical isomorphism `p.fiberPullbackFstIso g b'`. -/
lemma fiberMap_pullbackSnd {E B B' : TopCat.{u}} {p : E ⟶ B} {g : B' ⟶ B}
    (sq : CommSq (TopCat.pullbackSnd g p) (TopCat.pullbackFst g p) p g) (b' : B') :
    sq.fiberMap b' = (p.fiberPullbackFstIso g b').hom := by
  ext x
  exact (sq.fiberMap_apply_coe b' x).trans
    ((TopCat.pullbackSnd_apply g p x.val).trans (p.fiberPullbackFstIso_hom_apply_coe g b' x).symm)

end CategoryTheory.CommSq

namespace CategoryTheory.Limits.Cocone

universe u

variable {J : Type*} [Category J] {F : J ⥤ TopCat.{u}} (c : Cocone F) {E : TopCat.{u}}
  (p : E ⟶ c.pt)

/-- **The base change of a diagram of spaces along a map to the apex of a cocone.** For a cocone
`c` over `F` and a map `p : E ⟶ c.pt`, the base change `F j ×_{c.pt} E` of `p` along each leg
`c.ι.app j`, with the maps `(x, e) ↦ (F.map f x, e)`, which are maps over `E`. For the inclusion
of a subset `S` of the apex this is the part of the diagram over `S`
(`CategoryTheory.Limits.Cocone.preimageFunctor`), up to the identification of each base change
with a preimage. -/
@[expose, simps obj]
def pullbackFunctor : J ⥤ TopCat.{u} where
  obj j := TopCat.of {x : F.obj j × E // c.ι.app j x.1 = p x.2}
  map {j j'} f := (⟨by simp⟩ : CommSq (𝟙 E) p p (𝟙 c.pt)).pullbackMapOfCompEq
    (h := c.ι.app j) (h' := c.ι.app j') (F.map f) (by simp)
  map_id j := by
    ext x
    · simp
    · rfl
  map_comp f g := by
    ext x
    · simp
    · rfl

@[simp]
lemma coe_pullbackFunctor_map_apply {j j' : J} (f : j ⟶ j')
    (x : {x : F.obj j × E // c.ι.app j x.1 = p x.2}) :
    ((c.pullbackFunctor p).map f x).val = (F.map f x.val.1, x.val.2) :=
  (rfl)

/-- **The base change of a cocone of spaces along a map to its apex.** The second projections
`F j ×_{c.pt} E → E` of the base changes of `p : E ⟶ c.pt` along the legs of `c` form a cocone with
apex `E` over the base change of the diagram (`CategoryTheory.Limits.Cocone.pullbackFunctor`). For
a fibration `p` over the free loop space and the closed broken geodesics `geoⁿ : 𝓛ⁿM → 𝓛M`, its
legs are the restrictions of the fibration to the broken geodesics. -/
@[expose, simps pt]
def pullback : Cocone (c.pullbackFunctor p) where
  pt := E
  ι :=
    { app j := TopCat.pullbackSnd (c.ι.app j) p
      naturality _ _ _ := CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _ }

@[simp]
lemma pullback_ι_app (j : J) : (c.pullback p).ι.app j = TopCat.pullbackSnd (c.ι.app j) p :=
  (rfl)

end CategoryTheory.Limits.Cocone

namespace CategoryTheory.Limits.Cocone

universe u

variable {F : ℕ ⥤ TopCat.{u}} (d : Cocone F) {E : TopCat.{u}} (p : E ⟶ d.pt) {b : ∀ k, F.obj k}
  (hb : ∀ k, F.map (homOfLE (k.le_add_right 1)) (b k) = b (k + 1))

include hb in
/-- The maps of the base changes `Fₖ ×_X E` send the part over the path component of `bₖ` to the
part over the path component of `bₖ₊₁`. -/
lemma mapsTo_pullbackFunctor_map_preimage_pathComponent (k : ℕ) :
    Set.MapsTo ((d.pullbackFunctor p).map (homOfLE (k.le_add_right 1)))
      ((TopCat.pullbackFst (d.ι.app k) p).hom ⁻¹' pathComponent (b k))
      ((TopCat.pullbackFst (d.ι.app (k + 1)) p).hom ⁻¹' pathComponent (b (k + 1))) := by
  intro z hz
  have key : (TopCat.pullbackFst (d.ι.app (k + 1)) p).hom
      ((d.pullbackFunctor p).map (homOfLE (k.le_add_right 1)) z) =
        F.map (homOfLE (k.le_add_right 1)) ((TopCat.pullbackFst (d.ι.app k) p).hom z) :=
    congrArg _root_.Prod.fst (coe_pullbackFunctor_map_apply d p _ z)
  refine Set.mem_preimage.2 ?_
  rw [key, mem_pathComponent_iff, ← hb k]
  exact (mem_pathComponent_iff.1 hz).map (F.map (homOfLE (k.le_add_right 1))).hom.continuous

/-- **The parts of the base changes over the path components of the base points.** For a cocone
`d` over a sequence `F` of spaces with apex `X`, base points `bₖ ∈ Fₖ` compatible with the maps of
the sequence and a map `p : E ⟶ X`, the part of the base change `Fₖ ×_X E` of `p` along the leg
`dₖ` lying over the path component of `bₖ`. The maps of the base changes
(`CategoryTheory.Limits.Cocone.pullbackFunctor`) restrict to these parts. -/
@[expose] def pathComponentPullbackFunctor : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun k ↦
      TopCat.of ((TopCat.pullbackFst (d.ι.app k) p).hom ⁻¹' pathComponent (b k)))
    fun k ↦ TopCat.ofHom
      ⟨(mapsTo_pullbackFunctor_map_preimage_pathComponent d p hb k).restrict _ _ _,
        ((d.pullbackFunctor p).map _).hom.continuous.restrict
          (mapsTo_pullbackFunctor_map_preimage_pathComponent d p hb k)⟩

/-- The objects of `CategoryTheory.Limits.Cocone.pathComponentPullbackFunctor` are the parts of the
base changes over the path components of the base points. -/
@[simp]
lemma pathComponentPullbackFunctor_obj (k : ℕ) :
    (d.pathComponentPullbackFunctor p hb).obj k =
      TopCat.of ((TopCat.pullbackFst (d.ι.app k) p).hom ⁻¹' pathComponent (b k)) :=
  (rfl)

/-- The successor maps of `CategoryTheory.Limits.Cocone.pathComponentPullbackFunctor` are the
restrictions of the maps of the base changes. -/
lemma coe_pathComponentPullbackFunctor_map_homOfLE_succ_apply (k : ℕ)
    (z : (d.pathComponentPullbackFunctor p hb).obj k) :
    ((d.pathComponentPullbackFunctor p hb).map (homOfLE (k.le_add_right 1)) z).val =
      (d.pullbackFunctor p).map (homOfLE (k.le_add_right 1)) z.val := by
  unfold pathComponentPullbackFunctor
  rw [Functor.ofSequence_map_homOfLE_succ]
  exact Set.MapsTo.val_restrict_apply (mapsTo_pullbackFunctor_map_preimage_pathComponent d p hb k) z

/-- The successor maps of `CategoryTheory.Limits.Cocone.pathComponentPullbackFunctor` act on the
points of the stages by the maps of the sequence. -/
lemma pathComponentPullbackFunctor_map_homOfLE_succ_apply_fst (k : ℕ)
    (z : (d.pathComponentPullbackFunctor p hb).obj k) :
    ((d.pathComponentPullbackFunctor p hb).map (homOfLE (k.le_add_right 1)) z).val.val.fst =
      F.map (homOfLE (k.le_add_right 1)) z.val.val.fst := by
  rw [coe_pathComponentPullbackFunctor_map_homOfLE_succ_apply, coe_pullbackFunctor_map_apply]

/-- The successor maps of `CategoryTheory.Limits.Cocone.pathComponentPullbackFunctor` fix the
points of the total space. -/
lemma pathComponentPullbackFunctor_map_homOfLE_succ_apply_snd (k : ℕ)
    (z : (d.pathComponentPullbackFunctor p hb).obj k) :
    ((d.pathComponentPullbackFunctor p hb).map (homOfLE (k.le_add_right 1)) z).val.val.snd =
      z.val.val.snd := by
  rw [coe_pathComponentPullbackFunctor_map_homOfLE_succ_apply, coe_pullbackFunctor_map_apply]

/-- **The restriction of `p` to the parts over the path components of the base points.** The
projections `(y, e) ↦ e` of the parts of the base changes `Fₖ ×_X E` over the path components of
the base points form a cocone with apex `E` over
`CategoryTheory.Limits.Cocone.pathComponentPullbackFunctor`. Its legs are read off by
`CategoryTheory.Limits.Cocone.pathComponentPullbackCocone_ι_app`. -/
@[expose] def pathComponentPullbackCocone : Cocone (d.pathComponentPullbackFunctor p hb) where
  pt := E
  ι := NatTrans.ofSequence (fun k ↦ TopCat.ofHom ⟨fun z ↦ z.val.val.snd, by fun_prop⟩) fun k ↦ by
    ext z
    exact pathComponentPullbackFunctor_map_homOfLE_succ_apply_snd d p hb k z

/-- The apex of `CategoryTheory.Limits.Cocone.pathComponentPullbackCocone` is the total space
`E`. -/
@[simp]
lemma pathComponentPullbackCocone_pt : (d.pathComponentPullbackCocone p hb).pt = E :=
  (rfl)

/-- The legs of `CategoryTheory.Limits.Cocone.pathComponentPullbackCocone` are the projections
`(y, e) ↦ e` to `E`. -/
lemma pathComponentPullbackCocone_ι_app (k : ℕ) :
    (d.pathComponentPullbackCocone p hb).ι.app k =
      TopCat.ofHom ⟨fun z : (d.pathComponentPullbackFunctor p hb).obj k ↦ z.val.val.snd,
        by fun_prop⟩ :=
  (rfl)

/-- The legs of `CategoryTheory.Limits.Cocone.pathComponentPullbackCocone` send a point to its
component in `E`. Not `@[simp]`: the type of the leg's codomain is rewritten by
`CategoryTheory.Functor.const_obj_obj` first. -/
lemma pathComponentPullbackCocone_ι_app_apply (k : ℕ)
    (z : (d.pathComponentPullbackFunctor p hb).obj k) :
    (d.pathComponentPullbackCocone p hb).ι.app k z = z.val.val.snd :=
  (rfl)

end CategoryTheory.Limits.Cocone
