/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import TauCeti.Topology.Category.TopCat.ULift
import Mathlib.Topology.LocallyFinite
import TauCeti.Topology.Category.TopCat.ClosedEmbedding
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Topology.Maps.Proper.Basic
import TauCeti.Topology.Maps.Proper.SecondCountable

/-!
# Maps and homotopies out of pushouts in `TopCat`

Let `P = Z ∪_a Y` be a pushout square in `TopCat`, with maps `i : B → Y`, `a : B → Z`,
`j : Y → P` and `k : Z → P`. Continuous maps out of `P` are determined by their restrictions to
`Y` and to `Z`. Since the unit interval `I` is locally compact, the cylinder `I × P` is again a
pushout: a map out of `I × P` is glued from maps out of `I × Y` and `I × Z` which agree along `a`,
as the uncurried form of the map `P → C(I, W)` glued from the curried ones. In particular,
homotopies between maps out of `P` are glued from homotopies on `Y` and on `Z`.

Conversely, a space covered by a closed subspace `A` and finitely many closed pieces `B k`, any two
of which meet only inside `A`, is the pushout of `A` and the coproduct of the `B k` along the parts
`S k` where they meet `A`. This recognizes a space built by attaching finitely many closed pieces,
such as cells or handles, without passing through a quotient. Without the covering hypothesis, a
map out of such a pushout which restricts to closed embeddings on `A` and on finitely many pieces
`B k`, any two of which meet only inside `A`, and meeting `A` only along the `S k`, is still a
closed embedding.

Pushout squares in `TopCat` are local on the corner: over an open subspace of `P` the parts of
the square lying over it form a pushout square, and a square which is a pushout over each member
of an open cover of its corner is a pushout. Geometric pushouts of schemes are local on the target
for this reason.

## Main declarations

* `CategoryTheory.IsPushout.continuousMapDesc`: a continuous map into an arbitrary universe
  obtained by gluing two continuous maps which agree on the attaching space.
* `CategoryTheory.IsPushout.continuousMap_ext`: continuous maps out of a pushout agree when they
  agree on both legs.
* `CategoryTheory.IsPushout.exists_forall_eq_of_heq`: dependent functions out of a pushout are
  glued from dependent functions on the legs that agree on the attaching space.
* `CategoryTheory.IsPushout.cylinderDesc`: the map out of the cylinder `I × P` glued from
  compatible maps out of `I × Y` and `I × Z`.
* `CategoryTheory.IsPushout.homotopyDesc`: the homotopy between maps out of `P` glued from
  compatible homotopies of their restrictions to `Y` and to `Z`.
* `TopCat.sigmaCylinderDesc`: the map out of the cylinder `I × ∐ⱼ F j` glued from maps out of the
  cylinders `I × F j`.
* `TopCat.exists_glue_of_isClosedEmbedding`: maps out of the pieces of a finite closed cover which
  agree on the overlaps glue to a map out of the whole space.
* `CategoryTheory.IsPushout.of_isClosedEmbedding`: a cover by a closed subspace and finitely many
  closed pieces meeting it along prescribed subspaces is a pushout square.
* `CategoryTheory.IsPushout.of_isClosedEmbedding_of_range_union_range`: a cover by two closed
  subspaces meeting along a prescribed subspace is a pushout square.
* `CategoryTheory.IsPushout.of_isPushout_forget`: a square whose underlying square of sets is a
  pushout, and whose corner carries the final topology of the two maps into it, is a pushout.
* `CategoryTheory.IsPushout.of_exists_desc`: a commutative square whose corner is covered by the
  images of its two sides is a pushout once compatible maps out of the sides glue.
* `CategoryTheory.IsPushout.of_isOpenEmbedding`: a pushout square restricts to a pushout square
  over an open subspace of its corner.
* `CategoryTheory.IsPushout.of_isOpenEmbedding_cover`: a square which restricts to pushout squares
  over the members of an open cover of its corner is a pushout.
* `TauCeti.TopCat.range_union_range_of_isPushout`: the two maps into the corner of a pushout
  jointly cover it, so the corner is compact when both sides are
  (`TauCeti.TopCat.compactSpace_of_isPushout`) and connected when both sides are and the source
  is nonempty (`TauCeti.TopCat.connectedSpace_of_isPushout`).
* `TauCeti.TopCat.isQuotientMap_sumElim_of_isPushout`: the two maps into the corner of a pushout are
  jointly a quotient map.
* `TauCeti.TopCat.secondCountableTopology_of_isPushout`: when both legs are closed embeddings, the
  corner is second countable when both sides are, as the proper image of their disjoint union.
* `TauCeti.TopCat.range_union_iUnion_range_of_isPushout_sigma`,
  `TauCeti.TopCat.exists_eq_inl_or_exists_eq_inr_of_isPushout_sigma`: every point of a pushout of
  `L` and `⨆ᵢ D i` comes from `L` or from one of the `D i`.
* `TauCeti.TopCat.injective_of_isPushout_sigma_of_comp`,
  `TauCeti.TopCat.isClosedEmbedding_of_isPushout_sigma_of_comp`: a map out of the pushout of `L` and
  `⨆ᵢ D i` along `⨆ᵢ A i` restricting to injective maps (resp. closed embeddings) on `L` and on
  the `D i`, with the images of any two `D i` meeting only inside the image of `L` and each
  meeting it only along `A i`, is injective (resp. a closed embedding).
-/

public section

noncomputable section

open unitInterval ContinuousMap

namespace CategoryTheory.IsPushout

universe u

variable {B Y Z P : TopCat.{u}} {i : B ⟶ Y} {a : B ⟶ Z} {j : Y ⟶ P} {k : Z ⟶ P}
  {W : Type u} [TopologicalSpace W]

/-- The pointwise form of the commutativity of a pushout square in `TopCat`. -/
theorem w_apply (h : IsPushout i a j k) (b : B) : j (i b) = k (a b) := by
  simpa using ConcreteCategory.congr_hom h.w b

section ContinuousMap

universe v

variable {T : Type v} [TopologicalSpace T]

variable (h : IsPushout i a j k) (f : C(Y, T)) (g : C(Z, T))
  (hfg : ∀ b, f (i b) = g (a b))

/-- Continuous maps on the two legs that agree on the attaching space descend to a continuous
map on the pushout. The target space may live in a different universe. -/
def continuousMapDesc : C(P, T) :=
  (Homeomorph.ulift : ULift.{u} T ≃ₜ T).toContinuousMap.comp
    (((h.map TopCat.uliftFunctor.{v, u}).desc f.uliftContinuousMap g.uliftContinuousMap
      (f.uliftContinuousMap_comp_eq g hfg)).hom.comp P.uliftFunctorObjHomeo.toContinuousMap)

/-- The descended map agrees with the prescribed map on the left leg. -/
@[simp]
theorem continuousMapDesc_inl (y : Y) : h.continuousMapDesc f g hfg (j y) = f y := by
  have he := ConcreteCategory.congr_hom
    ((h.map TopCat.uliftFunctor.{v, u}).inl_desc f.uliftContinuousMap g.uliftContinuousMap
      (f.uliftContinuousMap_comp_eq g hfg)) (Y.uliftFunctorObjHomeo y)
  rw [TopCat.comp_app, TopCat.uliftFunctorObjHomeo_naturality_apply, uliftContinuousMap_apply] at he
  exact congrArg ULift.down he

/-- The descended map agrees with the prescribed map on the right leg. -/
@[simp]
theorem continuousMapDesc_inr (z : Z) : h.continuousMapDesc f g hfg (k z) = g z := by
  have he := ConcreteCategory.congr_hom
    ((h.map TopCat.uliftFunctor.{v, u}).inr_desc f.uliftContinuousMap g.uliftContinuousMap
      (f.uliftContinuousMap_comp_eq g hfg)) (Z.uliftFunctorObjHomeo z)
  rw [TopCat.comp_app, TopCat.uliftFunctorObjHomeo_naturality_apply, uliftContinuousMap_apply] at he
  exact congrArg ULift.down he

/-- Two continuous maps out of a pushout in `TopCat` agree as soon as they agree on both legs. -/
theorem continuousMap_ext (h : IsPushout i a j k) {f g : C(P, T)}
    (hj : ∀ y, f (j y) = g (j y)) (hk : ∀ z, f (k z) = g (k z)) : f = g := by
  ext p
  obtain ⟨y, rfl⟩ | ⟨z, rfl, -⟩ :=
    Limits.Types.eq_or_eq_of_isPushout' ((forget TopCat).map_isPushout h) p
  exacts [hj y, hk z]

/-- **Dependent functions out of a pushout.** Let `T` be a family of types over the corner of a
pushout square in `TopCat`. Sections of `T` over the two legs that agree on the attaching space
come from a section over the corner. Values over equal points are compared by heterogeneous
equality. -/
theorem exists_forall_eq_of_heq (h : IsPushout i a j k) {T : P → Type v} (f : ∀ y, T (j y))
    (g : ∀ z, T (k z)) (hfg : ∀ b, f (i b) ≍ g (a b)) :
    ∃ t : ∀ p, T p, (∀ y, t (j y) = f y) ∧ ∀ z, t (k z) = g z := by
  -- With the indiscrete topology on `Σ p, T p`, all maps into it are continuous.
  let : TopologicalSpace (Σ p, T p) := ⊤
  let d := h.continuousMapDesc (⟨fun y ↦ ⟨j y, f y⟩, continuous_top⟩ : C(Y, Σ p, T p))
    ⟨fun z ↦ ⟨k z, g z⟩, continuous_top⟩ fun b ↦ Sigma.ext (h.w_apply b) (hfg b)
  have hj (y : Y) : d (j y) = ⟨j y, f y⟩ := h.continuousMapDesc_inl ..
  have hk (z : Z) : d (k z) = ⟨k z, g z⟩ := h.continuousMapDesc_inr ..
  have hd (p : P) : (d p).1 = p := by
    obtain ⟨y, rfl⟩ | ⟨z, rfl, -⟩ :=
      Limits.Types.eq_or_eq_of_isPushout' ((forget TopCat).map_isPushout h) p
    exacts [congrArg Sigma.fst (hj y), congrArg Sigma.fst (hk z)]
  exact ⟨fun p ↦ hd p ▸ (d p).2,
    fun y ↦ eq_of_heq ((eqRec_heq _ _).trans (Sigma.ext_iff.1 (hj y)).2),
    fun z ↦ eq_of_heq ((eqRec_heq _ _).trans (Sigma.ext_iff.1 (hk z)).2)⟩

end ContinuousMap

/-- The map `P → C(I, W)` glued from the curried maps `F` and `G`. -/
private def cylinderCurry (h : IsPushout i a j k) (F : C(I × Y, W)) (G : C(I × Z, W))
    (hFG : ∀ t b, F (t, i b) = G (t, a b)) : P ⟶ TopCat.of C(I, W) :=
  h.desc (TopCat.ofHom (F.comp ContinuousMap.prodSwap).curry)
    (TopCat.ofHom (G.comp ContinuousMap.prodSwap).curry) (by ext b t; exact hFG t b)

/-- The map out of the cylinder `I × P` on a pushout `P = Z ∪_a Y` glued from maps
`F : I × Y → W` and `G : I × Z → W` which agree along the attaching map. Since `I` is locally
compact, it is the uncurried map out of `P` glued from the curried maps into `C(I, W)`; this is the
form in which homotopies are glued on `P`. -/
def cylinderDesc (h : IsPushout i a j k) (F : C(I × Y, W)) (G : C(I × Z, W))
    (hFG : ∀ t b, F (t, i b) = G (t, a b)) : C(I × P, W) :=
  (h.cylinderCurry F G hFG).hom.uncurry.comp ContinuousMap.prodSwap

variable (h : IsPushout i a j k) (F : C(I × Y, W)) (G : C(I × Z, W))
  (hFG : ∀ t b, F (t, i b) = G (t, a b))

/-- On the cylinder over `Y`, the glued map `CategoryTheory.IsPushout.cylinderDesc` is `F`. -/
@[simp]
theorem cylinderDesc_inl (t : I) (y : Y) : h.cylinderDesc F G hFG (t, j y) = F (t, y) := by
  have hy : h.cylinderCurry F G hFG (j y) = (F.comp ContinuousMap.prodSwap).curry y :=
    ConcreteCategory.congr_hom (h.inl_desc _ _ _) y
  exact congrArg (fun g : C(I, W) ↦ g t) hy

/-- On the cylinder over `Z`, the glued map `CategoryTheory.IsPushout.cylinderDesc` is `G`. -/
@[simp]
theorem cylinderDesc_inr (t : I) (z : Z) : h.cylinderDesc F G hFG (t, k z) = G (t, z) := by
  have hz : h.cylinderCurry F G hFG (k z) = (G.comp ContinuousMap.prodSwap).curry z :=
    ConcreteCategory.congr_hom (h.inr_desc _ _ _) z
  exact congrArg (fun g : C(I, W) ↦ g t) hz

/-- A slice of the glued map `CategoryTheory.IsPushout.cylinderDesc` is the map out of `P` which
agrees with the corresponding slices of `F` and `G` on both legs. -/
theorem cylinderDesc_apply_eq (t : I) {w : C(P, W)} (hY : ∀ y, F (t, y) = w (j y))
    (hZ : ∀ z, G (t, z) = w (k z)) (p : P) : h.cylinderDesc F G hFG (t, p) = w p :=
  congrArg (fun g : C(P, W) ↦ g p)
    (h.continuousMap_ext (f := ⟨fun p ↦ h.cylinderDesc F G hFG (t, p), by fun_prop⟩)
      (fun y ↦ by simpa using hY y) (fun z ↦ by simpa using hZ z))

omit hFG in
/-- The homotopy between two maps out of a pushout `P = Z ∪_a Y` glued from homotopies of their
restrictions to `Y` and to `Z` which agree along the attaching map. -/
def homotopyDesc {f g : C(P, W)} (HY : (f.comp j.hom).Homotopy (g.comp j.hom))
    (HZ : (f.comp k.hom).Homotopy (g.comp k.hom)) (hYZ : ∀ t b, HY (t, i b) = HZ (t, a b)) :
    f.Homotopy g where
  toContinuousMap := h.cylinderDesc HY.toContinuousMap HZ.toContinuousMap hYZ
  map_zero_left := h.cylinderDesc_apply_eq _ _ hYZ 0 (by simp) (by simp)
  map_one_left := h.cylinderDesc_apply_eq _ _ hYZ 1 (by simp) (by simp)

omit hFG in
/-- On `Y`, the glued homotopy `CategoryTheory.IsPushout.homotopyDesc` is `HY`. -/
@[simp]
theorem homotopyDesc_apply_inl {f g : C(P, W)} (HY : (f.comp j.hom).Homotopy (g.comp j.hom))
    (HZ : (f.comp k.hom).Homotopy (g.comp k.hom)) (hYZ : ∀ t b, HY (t, i b) = HZ (t, a b))
    (t : I) (y : Y) : h.homotopyDesc HY HZ hYZ (t, j y) = HY (t, y) :=
  h.cylinderDesc_inl _ _ hYZ t y

omit hFG in
/-- On `Z`, the glued homotopy `CategoryTheory.IsPushout.homotopyDesc` is `HZ`. -/
@[simp]
theorem homotopyDesc_apply_inr {f g : C(P, W)} (HY : (f.comp j.hom).Homotopy (g.comp j.hom))
    (HZ : (f.comp k.hom).Homotopy (g.comp k.hom)) (hYZ : ∀ t b, HY (t, i b) = HZ (t, a b))
    (t : I) (z : Z) : h.homotopyDesc HY HZ hYZ (t, k z) = HZ (t, z) :=
  h.cylinderDesc_inr _ _ hYZ t z

end CategoryTheory.IsPushout

namespace TopCat

open CategoryTheory Set Topology

universe u

section Sigma

open Limits

variable {J : Type u} (F : J → TopCat.{u})

/-- Every point of a coproduct in `TopCat` lies in the image of one of the coprojections. -/
theorem exists_sigma_ι_eq (z : (∐ F : TopCat.{u})) : ∃ j x, Sigma.ι F j x = z :=
  let ⟨⟨j⟩, x, hx⟩ := Concrete.colimit_exists_rep _ z; ⟨j, x, hx⟩

variable {W : Type u} [TopologicalSpace W] {F}

/-- The map `I × ∐ⱼ F j → W` which is `C j` on the cylinder `I × F j`: the uncurried form of the
map `∐ⱼ F j → C(I, W)` glued from the curried maps. -/
def sigmaCylinderDesc (C : ∀ j, C(I × F j, W)) : C(I × (∐ F : TopCat.{u}), W) :=
  (Sigma.desc fun j ↦ TopCat.ofHom ((C j).comp ContinuousMap.prodSwap).curry :
    (∐ F) ⟶ TopCat.of C(I, W)).hom.uncurry.comp ContinuousMap.prodSwap

@[simp]
theorem sigmaCylinderDesc_ι (C : ∀ j, C(I × F j, W)) (t : I) (j : J) (x : F j) :
    sigmaCylinderDesc C (t, Sigma.ι F j x) = C j (t, x) := by
  have hx := ConcreteCategory.congr_hom
    (Sigma.ι_comp_desc (fun j ↦ TopCat.ofHom ((C j).comp ContinuousMap.prodSwap).curry :
      ∀ j, F j ⟶ TopCat.of C(I, W)) j) x
  exact congrArg (fun g : C(I, W) ↦ g t) hx

end Sigma

/-- **Gluing along a finite closed cover.** Let `X` be covered by the ranges of a closed embedding
`i : A ⟶ X` and of finitely many closed embeddings `j k : B k ⟶ X`, any two of which meet only
inside the range of `i`. Maps `a : A ⟶ Y` and `b k : B k ⟶ Y` which agree wherever `i` meets
`j k` glue to a map `X ⟶ Y` restricting to `a` along `i` and to `b k` along `j k`. -/
theorem exists_glue_of_isClosedEmbedding {ι : Type*} [Finite ι] {A X Y : TopCat.{u}}
    {B : ι → TopCat.{u}} {i : A ⟶ X} {j : ∀ k, B k ⟶ X} (hi : IsClosedEmbedding i)
    (hj : ∀ k, IsClosedEmbedding (j k)) (hcover : range i ∪ ⋃ k, range (j k) = univ)
    (hjj : Pairwise fun k l ↦ range (j k) ∩ range (j l) ⊆ range i) (a : A ⟶ Y)
    (b : ∀ k, B k ⟶ Y) (hab : ∀ k x y, i x = j k y → a x = b k y) :
    ∃ d : X ⟶ Y, i ≫ d = a ∧ ∀ k, j k ≫ d = b k := by
  classical
  have hc (x : X) (hx : x ∉ range i) : ∃ p : Σ k, B k, j p.1 p.2 = x := by
    obtain hx' | hx' := hcover.symm ▸ mem_univ x
    · exact absurd hx' hx
    · obtain ⟨k, b, rfl⟩ := mem_iUnion.1 hx'
      exact ⟨⟨k, b⟩, rfl⟩
  -- Read a point on the range of `i` when it lies there, and on the range of some `j k` otherwise.
  let F : X → Y := fun x ↦
    if h : x ∈ range i then a h.choose else b (hc x h).choose.1 (hc x h).choose.2
  have hFi (x : A) : F (i x) = a x := by
    have h : i x ∈ range i := mem_range_self x
    simp only [F, h, ↓reduceDIte]
    exact congrArg a (hi.injective h.choose_spec)
  have hFj (k : ι) (y : B k) : F (j k y) = b k y := by
    by_cases h : j k y ∈ range i
    · simp only [F, h, ↓reduceDIte]
      exact hab k _ y h.choose_spec
    · simp only [F, h, ↓reduceDIte]
      have hspec := (hc _ h).choose_spec
      generalize (hc _ h).choose = p at hspec ⊢
      obtain ⟨l, z⟩ := p
      obtain rfl : l = k := by
        by_contra hlk
        exact h (hjj hlk ⟨⟨z, hspec⟩, ⟨y, rfl⟩⟩)
      rw [(hj l).injective hspec]
  have hF : Continuous F := by
    have h₁ : ContinuousOn F (range i) := by
      rw [← image_univ, hi.isInducing.continuousOn_image_iff]
      exact ((continuous_congr hFi).2 a.hom.continuous).continuousOn
    have h₂ : ContinuousOn F (⋃ k, range (j k)) :=
      (locallyFinite_of_finite _).continuousOn_iUnion (fun k ↦ (hj k).isClosed_range) fun k ↦ by
        rw [← image_univ, (hj k).isInducing.continuousOn_image_iff]
        exact ((continuous_congr (hFj k)).2 (b k).hom.continuous).continuousOn
    rw [← continuousOn_univ, ← hcover]
    exact h₁.union_of_isClosed h₂ hi.isClosed_range
      (isClosed_iUnion_of_finite fun k ↦ (hj k).isClosed_range)
  exact ⟨TopCat.ofHom ⟨F, hF⟩, by ext x; exact hFi x, fun k ↦ by ext y; exact hFj k y⟩

end TopCat

namespace CategoryTheory.IsPushout

section ClosedCover

open Set Topology Limits

universe u

variable {ι : Type u} [Finite ι] {S B : ι → TopCat.{u}} {A X : TopCat.{u}} {g : ∀ k, S k ⟶ A}
  {m : ∀ k, S k ⟶ B k} {i : A ⟶ X} {j : ∀ k, B k ⟶ X}

/-- **A finite closed cover is a pushout.** Let `X` be covered by the ranges of a closed embedding
`i : A ⟶ X` and of finitely many closed embeddings `j k : B k ⟶ X`, any two of which meet only
inside the range of `i`. Suppose that `i` meets each `j k` exactly along `S k`: the squares
`g k ≫ i = m k ≫ j k` commute, and every point `i a = j k b` comes from a point `s` of `S k` with
`g k s = a` and `m k s = b`. Then `X` is the pushout of `A` and `∐ₖ B k` along `∐ₖ S k`.

For instance, a space which is the union of a closed subspace and finitely many disjoint closed
handles, each meeting the subspace in its attaching region, is obtained by attaching the
handles. -/
theorem of_isClosedEmbedding (w : ∀ k, g k ≫ i = m k ≫ j k) (hi : IsClosedEmbedding i)
    (hj : ∀ k, IsClosedEmbedding (j k)) (hcover : range i ∪ ⋃ k, range (j k) = univ)
    (hjj : Pairwise fun k l ↦ range (j k) ∩ range (j l) ⊆ range i)
    (hij : ∀ k a b, i a = j k b → ∃ s, g k s = a ∧ m k s = b) :
    IsPushout (Sigma.desc g) (Limits.Sigma.map m) i (Sigma.desc j) := by
  have w' : Sigma.desc g ≫ i = Limits.Sigma.map m ≫ Sigma.desc j :=
    Sigma.hom_ext _ _ fun k ↦ by simp [w k]
  -- A pushout cocone restricts to compatible maps on `A` and on the pieces `B k`.
  have hs (s : PushoutCocone (Sigma.desc g) (Limits.Sigma.map m)) (k : ι) :
      g k ≫ s.inl = m k ≫ Sigma.ι B k ≫ s.inr := by
    simpa using Sigma.ι S k ≫= s.condition
  let desc (s : PushoutCocone (Sigma.desc g) (Limits.Sigma.map m)) :=
    TopCat.exists_glue_of_isClosedEmbedding hi hj hcover hjj s.inl (fun k ↦ Sigma.ι B k ≫ s.inr)
      fun k x y h ↦ by
        obtain ⟨t, rfl, rfl⟩ := hij k x y h
        exact ConcreteCategory.congr_hom (hs s k) t
  refine IsPushout.of_isColimit' ⟨w'⟩ (PushoutCocone.IsColimit.mk w' (fun s ↦ (desc s).choose)
    (fun s ↦ (desc s).choose_spec.1) (fun s ↦ Sigma.hom_ext _ _ fun k ↦ ?_) fun s d h₁ h₂ ↦ ?_)
  · rw [Sigma.ι_comp_desc_assoc]
    exact (desc s).choose_spec.2 k
  · ext x
    obtain ⟨a, rfl⟩ | hx := hcover.symm ▸ mem_univ x
    · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h₁,
        (desc s).choose_spec.1]
    · obtain ⟨k, y, rfl⟩ := mem_iUnion.1 hx
      have hk := Sigma.ι B k ≫= h₂
      rw [Sigma.ι_comp_desc_assoc] at hk
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hk,
        (desc s).choose_spec.2 k]

/-- **A cover by two closed subspaces is a pushout.** Let `X` be covered by the ranges of two
closed embeddings `i : A ⟶ X` and `j : B ⟶ X` which meet exactly along `S`: the square
`g ≫ i = m ≫ j` commutes, and every point `i a = j b` comes from a point `s` of `S` with `g s = a`
and `m s = b`. Then `X` is the pushout of `A` and `B` along `S`. This is the one-piece case of
`CategoryTheory.IsPushout.of_isClosedEmbedding`, without the coproducts. -/
theorem of_isClosedEmbedding_of_range_union_range {S A B X : TopCat.{u}} {g : S ⟶ A}
    {m : S ⟶ B} {i : A ⟶ X} {j : B ⟶ X} (w : g ≫ i = m ≫ j) (hi : IsClosedEmbedding i)
    (hj : IsClosedEmbedding j) (hcover : range i ∪ range j = univ)
    (hij : ∀ a b, i a = j b → ∃ s, g s = a ∧ m s = b) :
    IsPushout g m i j := by
  let desc (s : PushoutCocone g m) : X ⟶ s.pt :=
    TopCat.ofHom (ContinuousMap.glueClosedEmbeddings s.inl.hom s.inr.hom hi hj hcover
      fun a b h ↦ by
        obtain ⟨t, rfl, rfl⟩ := hij a b h
        exact ConcreteCategory.congr_hom s.condition t)
  refine IsPushout.of_isColimit' ⟨w⟩ (PushoutCocone.IsColimit.mk w desc
    (fun s ↦ by ext; simp [desc]) (fun s ↦ by ext; simp [desc]) fun s d h₁ h₂ ↦
      TopCat.hom_ext (ContinuousMap.eq_glueClosedEmbeddings (ConcreteCategory.congr_hom h₁)
        (ConcreteCategory.congr_hom h₂)))

end ClosedCover

section Forget

open Limits

/-- **Pushouts in `TopCat` from pushouts of sets.** A commutative square in `TopCat` is a pushout
when its underlying square of sets is a pushout and the corner `P` carries the final topology of
the two maps into it: a set is open as soon as its preimages under `i` and `j` are open. -/
theorem of_isPushout_forget {S A B P : TopCat.{u}} {f : S ⟶ A} {g : S ⟶ B} {i : A ⟶ P}
    {j : B ⟶ P}
    (h : IsPushout ((forget TopCat).map f) ((forget TopCat).map g) ((forget TopCat).map i)
      ((forget TopCat).map j))
    (hP : ∀ s : Set P, IsOpen (i ⁻¹' s) → IsOpen (j ⁻¹' s) → IsOpen s) : IsPushout f g i j := by
  have w : f ≫ i = g ≫ j :=
    (forget TopCat).map_injective (by rw [Functor.map_comp, Functor.map_comp]; exact h.w)
  refine ⟨⟨w⟩, ⟨Classical.choice <| (TopCat.nonempty_isColimit_iff_eq_coinduced _
    ((isColimitMapCoconePushoutCoconeEquiv _ w).symm h.isColimit)).2 ?_⟩⟩
  refine le_antisymm (TopologicalSpace.le_def.2 fun s hs ↦ ?_)
    (iSup_le fun k ↦ (PushoutCocone.mk i j w).ι.app k |>.hom.continuous.coinduced_le)
  rw [isOpen_iSup_iff] at hs
  exact hP s (hs WalkingSpan.left) (hs WalkingSpan.right)

end Forget

end CategoryTheory.IsPushout

namespace TauCeti.TopCat

section PushoutCover

open CategoryTheory Limits Topology

universe u

variable {A B C P : TopCat.{u}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P}

/-- The two maps into the corner of a pushout square in `TopCat` jointly cover it. -/
theorem range_union_range_of_isPushout (sq : IsPushout f g i j) :
    Set.range i ∪ Set.range j = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  obtain ⟨b, rfl⟩ | ⟨c, rfl, -⟩ :=
    Types.eq_or_eq_of_isPushout' ((forget TopCat).map_isPushout sq) p
  exacts [Or.inl ⟨b, rfl⟩, Or.inr ⟨c, rfl⟩]

/-- The two maps into the corner of a pushout square in `TopCat` are jointly a quotient map. -/
theorem isQuotientMap_sumElim_of_isPushout (sq : IsPushout f g i j) :
    Topology.IsQuotientMap (Sum.elim i j) := by
  refine Topology.isQuotientMap_iff_isClosed.2 ⟨fun p ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨b, rfl⟩ | ⟨c, rfl⟩ := (range_union_range_of_isPushout sq).symm ▸ Set.mem_univ p
    exacts [⟨.inl b, rfl⟩, ⟨.inr c, rfl⟩]
  · rw [isClosed_sum_iff, ← Set.preimage_comp, ← Set.preimage_comp, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    exact isClosed_iff_of_isPushout sq s

/-- The corner of a pushout square in `TopCat` of two compact spaces is compact. -/
theorem compactSpace_of_isPushout (sq : IsPushout f g i j) [CompactSpace B] [CompactSpace C] :
    CompactSpace P :=
  ⟨range_union_range_of_isPushout sq ▸
    (isCompact_range i.hom.continuous).union (isCompact_range j.hom.continuous)⟩

/-- The corner of a pushout square in `TopCat` of two preconnected spaces along a nonempty space
is connected. Without a point of `A` the corner would be the disjoint union of `B` and `C`. -/
theorem connectedSpace_of_isPushout (sq : IsPushout f g i j) [Nonempty A] [PreconnectedSpace B]
    [PreconnectedSpace C] : ConnectedSpace P := by
  obtain ⟨a⟩ := ‹Nonempty A›
  refine connectedSpace_iff_univ.2 ⟨⟨i (f a), trivial⟩, ?_⟩
  rw [← range_union_range_of_isPushout sq]
  exact (isPreconnected_range i.hom.continuous).union (i (f a)) ⟨f a, rfl⟩
    ⟨g a, (sq.w_apply a).symm⟩ (isPreconnected_range j.hom.continuous)

/-- The corner of a pushout square in `TopCat` of two second-countable spaces along two closed
embeddings is second countable. -/
theorem secondCountableTopology_of_isPushout (sq : IsPushout f g i j) (hf : IsClosedEmbedding f)
    (hg : IsClosedEmbedding g) [SecondCountableTopology B] [SecondCountableTopology C] :
    SecondCountableTopology P := by
  -- The map from the disjoint union of the two sides is proper, since both legs into the corner are
  -- closed embeddings, and it is surjective.
  refine ((isClosedEmbedding_of_isPushout sq hg).isProperMap.sumElim
    (isClosedEmbedding_of_isPushout sq.flip hf).isProperMap).secondCountableTopology fun p ↦ ?_
  obtain ⟨b, rfl⟩ | ⟨c, rfl⟩ := (range_union_range_of_isPushout sq).symm ▸ Set.mem_univ p
  exacts [⟨.inl b, rfl⟩, ⟨.inr c, rfl⟩]

end PushoutCover

section PushoutSigma

open CategoryTheory Limits Topology

universe u

variable {ι : Type u} {A D : ι → TopCat.{u}} {L X P : TopCat.{u}} {α : ∀ i, A i ⟶ L}
  {j : ∀ i, A i ⟶ D i} {g : L ⟶ X} {χ : ∀ i, D i ⟶ X} {inl : L ⟶ P} {inr : (∐ D) ⟶ P}
  {φ : P ⟶ X}

/-- Every point of a pushout of `L` and `⨆ᵢ D i` comes from `L` or from one of the `D i`. -/
theorem range_union_iUnion_range_of_isPushout_sigma {W : TopCat.{u}} {f : W ⟶ L} {h : W ⟶ ∐ D}
    (sq : IsPushout f h inl inr) :
    Set.range inl ∪ ⋃ i, Set.range (Sigma.ι D i ≫ inr) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  obtain ⟨x, hx⟩ | ⟨z, rfl⟩ := Types.eq_or_eq_of_isPushout ((forget TopCat).map_isPushout sq) y
  · exact Or.inl ⟨x, hx⟩
  · obtain ⟨⟨i⟩, d, rfl⟩ := Concrete.colimit_exists_rep (Discrete.functor D) z
    exact Or.inr (Set.mem_iUnion.2 ⟨i, d, rfl⟩)

/-- Every point of a pushout of `L` and `⨆ᵢ D i` is the image of a point of `L` or of one of the
`D i`. This is the pointwise form of
`TauCeti.TopCat.range_union_iUnion_range_of_isPushout_sigma`. -/
theorem exists_eq_inl_or_exists_eq_inr_of_isPushout_sigma {W : TopCat.{u}} {f : W ⟶ L}
    {h : W ⟶ ∐ D} (sq : IsPushout f h inl inr) (y : P) :
    (∃ x, inl x = y) ∨ ∃ i d, inr (Sigma.ι D i d) = y := by
  rcases (range_union_iUnion_range_of_isPushout_sigma sq).symm ▸ Set.mem_univ y with hy | hy
  · exact Or.inl hy
  · obtain ⟨i, d, rfl⟩ := Set.mem_iUnion.1 hy
    exact Or.inr ⟨i, d, rfl⟩

/-- Let `P` be the pushout of `L` and `⨆ᵢ D i` along `⨆ᵢ A i`, and let `φ : P ⟶ X` restrict to
injective maps `g` on `L` and `χ i` on the `D i`, with the ranges of any two `χ i` meeting only
inside the range of `g`. If every point of `D i` carried by `χ i` into the range of `g` lies in the
range of `j i`, then `φ` is injective. -/
theorem injective_of_isPushout_sigma_of_comp (hg : Function.Injective g)
    (hχ : ∀ i, Function.Injective (χ i))
    (hχχ : Pairwise fun i i' ↦ Set.range (χ i) ∩ Set.range (χ i') ⊆ Set.range g)
    (hmeet : ∀ i d, χ i d ∈ Set.range g → d ∈ Set.range (j i))
    (sq : IsPushout (Sigma.desc α) (Limits.Sigma.map j) inl inr) (hinl : inl ≫ φ = g)
    (hinr : ∀ i, Sigma.ι D i ≫ inr ≫ φ = χ i) : Function.Injective φ := by
  have hinl' (x : L) : φ (inl x) = g x := by rw [← hinl, ConcreteCategory.comp_apply]
  have hinr' (i : ι) (d : D i) : φ (inr (Sigma.ι D i d)) = χ i d := by
    rw [← hinr, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  -- A point of `L` and a point of `D i` with the same image in `X` are identified in the pushout.
  have hglue (x : L) (i : ι) (d : D i) (h : g x = χ i d) : inl x = inr (Sigma.ι D i d) := by
    obtain ⟨a, rfl⟩ := hmeet i d ⟨x, h⟩
    have hsq : inl (α i a) = inr (Sigma.ι D i (j i a)) := by
      simpa [Sigma.ι_map_apply] using ConcreteCategory.congr_hom sq.w (Sigma.ι A i a)
    have ha : g (α i a) = g x := by rw [← hinl', hsq, hinr', h]
    rwa [← hg ha]
  intro a b hab
  rcases exists_eq_inl_or_exists_eq_inr_of_isPushout_sigma sq a with ⟨x, rfl⟩ | ⟨i, d, rfl⟩ <;>
    rcases exists_eq_inl_or_exists_eq_inr_of_isPushout_sigma sq b with
      ⟨x', rfl⟩ | ⟨i', d', rfl⟩
  · rw [hinl', hinl'] at hab
    rw [hg hab]
  · rw [hinl', hinr'] at hab
    exact hglue x i' d' hab
  · rw [hinl', hinr'] at hab
    exact (hglue x' i d hab.symm).symm
  · rw [hinr', hinr'] at hab
    rcases eq_or_ne i i' with rfl | hii'
    · rw [hχ i hab]
    -- Points of two different cells with the same image lie over a common point of `L`.
    obtain ⟨x, hx⟩ := hχχ hii' ⟨⟨d, rfl⟩, d', hab.symm⟩
    exact (hglue x i d hx).symm.trans (hglue x i' d' (hx.trans hab))

/-- Let `P` be the pushout of `L` and `⨆ᵢ D i` along `⨆ᵢ A i`, for finitely many `i`, and let
`φ : P ⟶ X` restrict to closed embeddings `g` on `L` and `χ i` on the `D i`, with the ranges of
any two `χ i` meeting only inside the range of `g`. If every point of `D i` carried by `χ i` into
the range of `g` lies in the range of `j i`, then `φ` is a closed embedding. -/
theorem isClosedEmbedding_of_isPushout_sigma_of_comp [Finite ι] (hg : IsClosedEmbedding g)
    (hχ : ∀ i, IsClosedEmbedding (χ i))
    (hχχ : Pairwise fun i i' ↦ Set.range (χ i) ∩ Set.range (χ i') ⊆ Set.range g)
    (hmeet : ∀ i d, χ i d ∈ Set.range g → d ∈ Set.range (j i))
    (sq : IsPushout (Sigma.desc α) (Limits.Sigma.map j) inl inr) (hinl : inl ≫ φ = g)
    (hinr : ∀ i, Sigma.ι D i ≫ inr ≫ φ = χ i) : IsClosedEmbedding φ := by
  have hinl' (x : L) : φ (inl x) = g x := by rw [← hinl, ConcreteCategory.comp_apply]
  have hinr' (i : ι) (d : D i) : φ (inr (Sigma.ι D i d)) = χ i d := by
    rw [← hinr, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  refine .of_continuous_injective_isClosedMap φ.hom.continuous
    (injective_of_isPushout_sigma_of_comp hg.injective (fun i ↦ (hχ i).injective) hχχ hmeet sq
      hinl hinr)
    fun C hC ↦ ?_
  -- A closed set of the pushout is carried onto the union of the images of its finitely many
  -- pieces in `L` and in the `D i`, each closed in `X`.
  have hC' : φ '' C = g '' (inl ⁻¹' C) ∪ ⋃ i, χ i '' ((inr ∘ Sigma.ι D i) ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases exists_eq_inl_or_exists_eq_inr_of_isPushout_sigma sq z with
        ⟨x, rfl⟩ | ⟨i, d, rfl⟩
      · exact Or.inl ⟨x, hz, (hinl' x).symm⟩
      · exact Or.inr (Set.mem_iUnion.2 ⟨i, d, hz, (hinr' i d).symm⟩)
    · rintro (⟨x, hx, rfl⟩ | hy)
      · exact ⟨inl x, hx, hinl' x⟩
      · obtain ⟨i, d, hd, rfl⟩ := Set.mem_iUnion.1 hy
        exact ⟨inr (Sigma.ι D i d), hd, hinr' i d⟩
  rw [hC']
  exact (hg.isClosedMap _ (hC.preimage inl.hom.continuous)).union
    (isClosed_iUnion_of_finite fun i ↦ (hχ i).isClosedMap _
      (hC.preimage (inr.hom.continuous.comp (Sigma.ι D i).hom.continuous)))

end PushoutSigma

end TauCeti.TopCat

namespace CategoryTheory.IsPushout

open Limits Topology

universe u

section OpenRestriction

variable {W X Y Z : TopCat.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The topology on `Option T` whose open sets are the images of open sets of `T` and the whole
space. A map into it which is `none` off an open set and continuous on that open set is
continuous. -/
private abbrev optionTopology (T : Type u) [TopologicalSpace T] : TopologicalSpace (Option T) :=
  .generateFrom ((Set.image some) '' {O | IsOpen O})

attribute [local instance] optionTopology

/-- Extending a continuous map on an open embedding by `none` gives a continuous map to
`Option T` with the topology `optionTopology`. -/
private theorem continuous_extend_none {A A' T : Type u} [TopologicalSpace A]
    [TopologicalSpace A'] [TopologicalSpace T] {e : A' → A} (he : IsOpenEmbedding e)
    {a : A' → T} (ha : Continuous a) :
    Continuous (Function.extend e (some ∘ a) fun _ ↦ none) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨O, hO, rfl⟩
  convert he.isOpenMap _ (hO.preimage ha) using 1
  ext x
  by_cases hx : ∃ x', e x' = x
  · obtain ⟨x', rfl⟩ := hx
    simp [he.injective.extend_apply, he.injective.eq_iff]
  · rw [Set.mem_preimage, Function.extend_apply' _ _ _ hx]
    simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, false_iff, not_exists,
      not_and]
    exact fun x' _ hx' ↦ hx ⟨x', hx'⟩

/-- The extension by `none` of a continuous map `a` out of an open subspace `e : A' ⟶ A`. -/
private def extendNone {A A' T : TopCat.{u}} {e : A' ⟶ A} (he : IsOpenEmbedding e)
    (a : A' ⟶ T) : A ⟶ TopCat.of (Option T) :=
  TopCat.ofHom
    ⟨Function.extend e (some ∘ a) fun _ ↦ none, continuous_extend_none he a.hom.continuous⟩

private theorem extendNone_apply {A A' T : TopCat.{u}} {e : A' ⟶ A} (he : IsOpenEmbedding e)
    (a : A' ⟶ T) (x' : A') : extendNone he a (e x') = some (a x') := by
  simpa [extendNone] using he.injective.extend_apply (some ∘ a) (fun _ ↦ none) x'

private theorem extendNone_apply_of_notMem {A A' T : TopCat.{u}} {e : A' ⟶ A}
    (he : IsOpenEmbedding e) (a : A' ⟶ T) {x : A} (hx : x ∉ Set.range e) :
    extendNone he a x = none := by
  simpa [extendNone] using Function.extend_apply' (some ∘ a) (fun _ ↦ none) x hx

/-- A continuous map to `Option T` with the topology `optionTopology` taking no value `none`
comes from a continuous map to `T`. -/
private theorem exists_comp_some {A T : TopCat.{u}}
    (φ : A ⟶ TopCat.of (Option T)) (hφ : ∀ x, ∃ t, φ x = some t) :
    ∃ ψ : A ⟶ T, ∀ x, some (ψ x) = φ x := by
  choose ψ hψ using hφ
  refine ⟨TopCat.ofHom ⟨ψ, continuous_def.mpr fun O hO ↦ ?_⟩, fun x ↦ (hψ x).symm⟩
  have hO' : IsOpen (Set.image some O) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨O, hO, rfl⟩
  convert hO'.preimage φ.hom.continuous using 1
  ext x
  simp [hψ]

/-- **A pushout criterion in `TopCat`.** A commutative square in `TopCat` whose corner `Z` is
covered by the images of `X` and `Y` is a pushout as soon as compatible maps out of `X` and `Y`
glue to a map out of `Z`: the covering makes the glued map unique. -/
theorem of_exists_desc (w : i ≫ f = j ≫ g)
    (hsurj : ∀ z, (∃ x, f x = z) ∨ ∃ y, g y = z)
    (hdesc : ∀ (T : TopCat.{u}) (a : X ⟶ T) (b : Y ⟶ T), i ≫ a = j ≫ b →
      ∃ φ : Z ⟶ T, f ≫ φ = a ∧ g ≫ φ = b) :
    IsPushout i j f g := by
  have hext {T : TopCat.{u}} {φ ψ : Z ⟶ T} (hφf : f ≫ φ = f ≫ ψ) (hφg : g ≫ φ = g ≫ ψ) :
      φ = ψ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := hsurj z
    exacts [ConcreteCategory.congr_hom hφf x, ConcreteCategory.congr_hom hφg y]
  choose φ hφf hφg using hdesc
  exact .of_isColimit' ⟨w⟩ (PushoutCocone.IsColimit.mk _ (fun s ↦ φ _ s.inl s.inr s.condition)
    (fun s ↦ hφf _ _ _ _) (fun s ↦ hφg _ _ _ _)
    fun s m hm₁ hm₂ ↦ hext (hm₁.trans (hφf _ _ _ _).symm) (hm₂.trans (hφg _ _ _ _).symm))

section Restriction

variable {W' X' Y' Z' : TopCat.{u}} {i' : W' ⟶ X'} {j' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
  {ιW : W' ⟶ W} {ιX : X' ⟶ X} {ιY : Y' ⟶ Y} {ιZ : Z' ⟶ Z}

/-- In the situation of `CategoryTheory.IsPushout.of_isOpenEmbedding`, the image in `Z` of every
point of `Z'` is the image of a point of `X'` or of `Y'`. -/
private theorem exists_eq_or_exists_eq_of_isPushout (h : IsPushout i j f g)
    (hf : f' ≫ ιZ = ιX ≫ f) (hg : g' ≫ ιZ = ιY ≫ g)
    (hX : ∀ x, f x ∈ Set.range ιZ → x ∈ Set.range ιX)
    (hY : ∀ y, g y ∈ Set.range ιZ → y ∈ Set.range ιY) (z' : Z') :
    (∃ x', ιZ (f' x') = ιZ z') ∨ ∃ y', ιZ (g' y') = ιZ z' := by
  obtain ⟨x, hx⟩ | ⟨y, hy⟩ :=
    (Set.ext_iff.mp (TauCeti.TopCat.range_union_range_of_isPushout h) (ιZ z')).mpr trivial
  · obtain ⟨x', rfl⟩ := hX x (hx ▸ ⟨z', rfl⟩)
    exact Or.inl ⟨x', by rw [← hx]; exact ConcreteCategory.congr_hom hf x'⟩
  · obtain ⟨y', rfl⟩ := hY y (hy ▸ ⟨z', rfl⟩)
    exact Or.inr ⟨y', by rw [← hy]; exact ConcreteCategory.congr_hom hg y'⟩

/-- The existence half of `CategoryTheory.IsPushout.of_isOpenEmbedding`: compatible maps out of
`X'` and `Y'` glue to a map out of `Z'`. They are extended by `none` to `X` and `Y`, glued on the
pushout `Z`, and the glued map takes values in `T` over the image of `Z'`. -/
private theorem exists_desc_of_isOpenEmbedding (h : IsPushout i j f g)
    (hi : i' ≫ ιX = ιW ≫ i) (hj : j' ≫ ιY = ιW ≫ j) (hf : f' ≫ ιZ = ιX ≫ f)
    (hg : g' ≫ ιZ = ιY ≫ g) (hιX : IsOpenEmbedding ιX) (hιY : IsOpenEmbedding ιY)
    (hW : ∀ w, f (i w) ∈ Set.range ιZ → w ∈ Set.range ιW)
    (hX : ∀ x, f x ∈ Set.range ιZ → x ∈ Set.range ιX)
    (hY : ∀ y, g y ∈ Set.range ιZ → y ∈ Set.range ιY)
    {T : TopCat.{u}} (a : X' ⟶ T) (b : Y' ⟶ T) (hab : i' ≫ a = j' ≫ b) :
    ∃ φ : Z' ⟶ T, f' ≫ φ = a ∧ g' ≫ φ = b := by
  have hfZ (x' : X') : ιZ (f' x') = f (ιX x') := ConcreteCategory.congr_hom hf x'
  have hgZ (y' : Y') : ιZ (g' y') = g (ιY y') := ConcreteCategory.congr_hom hg y'
  have hab' : i ≫ extendNone hιX a = j ≫ extendNone hιY b := by
    refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    by_cases hw : f (i w) ∈ Set.range ιZ
    · obtain ⟨w', rfl⟩ := hW w hw
      rw [← ConcreteCategory.comp_apply ιW i, ← ConcreteCategory.comp_apply ιW j, ← hi, ← hj,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, extendNone_apply,
        extendNone_apply]
      exact congrArg some (ConcreteCategory.congr_hom hab w')
    · -- Off the image of `Z'` both extensions are `none`.
      have hw' : g (j w) ∉ Set.range ιZ := by rwa [← h.w_apply]
      rw [extendNone_apply_of_notMem _ _ fun ⟨x', hx'⟩ ↦ hw ⟨f' x', by rw [hfZ, hx']⟩,
        extendNone_apply_of_notMem _ _ fun ⟨y', hy'⟩ ↦ hw' ⟨g' y', by rw [hgZ, hy']⟩]
  let φ := h.desc _ _ hab'
  have hφf (x' : X') : φ (ιZ (f' x')) = some (a x') := by
    rw [hfZ, ← ConcreteCategory.comp_apply f φ, h.inl_desc, extendNone_apply]
  have hφg (y' : Y') : φ (ιZ (g' y')) = some (b y') := by
    rw [hgZ, ← ConcreteCategory.comp_apply g φ, h.inr_desc, extendNone_apply]
  -- Over the image of `Z'` the glued map takes values in `T`.
  obtain ⟨ψ, hψ⟩ := exists_comp_some (ιZ ≫ φ) fun z' ↦ by
    obtain ⟨x', hx'⟩ | ⟨y', hy'⟩ := exists_eq_or_exists_eq_of_isPushout h hf hg hX hY z'
    · exact ⟨a x', by rw [ConcreteCategory.comp_apply, ← hx', hφf]⟩
    · exact ⟨b y', by rw [ConcreteCategory.comp_apply, ← hy', hφg]⟩
  refine ⟨ψ, ConcreteCategory.hom_ext _ _ fun x' ↦ ?_, ConcreteCategory.hom_ext _ _ fun y' ↦ ?_⟩
  · apply Option.some_injective
    rw [ConcreteCategory.comp_apply, hψ, ConcreteCategory.comp_apply, hφf]
  · apply Option.some_injective
    rw [ConcreteCategory.comp_apply, hψ, ConcreteCategory.comp_apply, hφg]

/-- **Pushouts in `TopCat` restrict to open subspaces of the corner.** Let `W → X`, `W → Y`,
`X → Z`, `Y → Z` be a pushout square, and let a second square `W' → X'`, `W' → Y'`, `X' → Z'`,
`Y' → Z'` map to it by open embeddings `X' → X` and `Y' → Y`, an injective map `Z' → Z` and a map
`W' → W`, such that `X'`, `Y'` and `W'` cover the parts of `X`, `Y` and `W` lying over the image of
`Z'`. Then the second square is a pushout as well. -/
theorem of_isOpenEmbedding (h : IsPushout i j f g)
    (hi : i' ≫ ιX = ιW ≫ i) (hj : j' ≫ ιY = ιW ≫ j) (hf : f' ≫ ιZ = ιX ≫ f)
    (hg : g' ≫ ιZ = ιY ≫ g) (hιX : IsOpenEmbedding ιX) (hιY : IsOpenEmbedding ιY)
    (hιZ : Function.Injective ιZ) (hW : ∀ w, f (i w) ∈ Set.range ιZ → w ∈ Set.range ιW)
    (hX : ∀ x, f x ∈ Set.range ιZ → x ∈ Set.range ιX)
    (hY : ∀ y, g y ∈ Set.range ιZ → y ∈ Set.range ιY) :
    IsPushout i' j' f' g' := by
  have : Mono ιZ := (TopCat.mono_iff_injective ιZ).mpr hιZ
  have w : i' ≫ f' = j' ≫ g' := by
    rw [← cancel_mono ιZ, Category.assoc, Category.assoc, hf, hg, reassoc_of% hi,
      reassoc_of% hj, h.w]
  -- Every point of `Z'` comes from `X'` or from `Y'`, as `Z' → Z` is injective.
  refine of_exists_desc w (fun z' ↦ ?_) fun T a b hab ↦
    exists_desc_of_isOpenEmbedding h hi hj hf hg hιX hιY hW hX hY a b hab
  exact (exists_eq_or_exists_eq_of_isPushout h hf hg hX hY z').imp
    (fun ⟨x', hx'⟩ ↦ ⟨x', hιZ hx'⟩) fun ⟨y', hy'⟩ ↦ ⟨y', hιZ hy'⟩

end Restriction

section Cover

variable {κ : Type*} {W' X' Y' Z' : κ → TopCat.{u}} {i' : ∀ k, W' k ⟶ X' k}
  {j' : ∀ k, W' k ⟶ Y' k} {f' : ∀ k, X' k ⟶ Z' k} {g' : ∀ k, Y' k ⟶ Z' k}
  {ιW : ∀ k, W' k ⟶ W} {ιX : ∀ k, X' k ⟶ X} {ιY : ∀ k, Y' k ⟶ Y} {ιZ : ∀ k, Z' k ⟶ Z}

/-- In the situation of `CategoryTheory.IsPushout.of_isOpenEmbedding_cover`, every point of `Z`
comes from `X` or from `Y`, since it does so in one of the squares `k`. -/
private theorem exists_eq_or_exists_eq_of_cover (hk : ∀ k, IsPushout (i' k) (j' k) (f' k) (g' k))
    (hf : ∀ k, f' k ≫ ιZ k = ιX k ≫ f) (hg : ∀ k, g' k ≫ ιZ k = ιY k ≫ g)
    (hcover : ∀ z, ∃ k, z ∈ Set.range (ιZ k)) (z : Z) : (∃ x, f x = z) ∨ ∃ y, g y = z := by
  obtain ⟨k, z', rfl⟩ := hcover z
  obtain ⟨x', hx'⟩ | ⟨y', hy'⟩ :=
    (Set.ext_iff.mp (TauCeti.TopCat.range_union_range_of_isPushout (hk k)) z').mpr trivial
  · exact Or.inl ⟨ιX k x', by rw [← hx']; exact (ConcreteCategory.congr_hom (hf k) x').symm⟩
  · exact Or.inr ⟨ιY k y', by rw [← hy']; exact (ConcreteCategory.congr_hom (hg k) y').symm⟩

/-- The existence half of `CategoryTheory.IsPushout.of_isOpenEmbedding_cover`: compatible maps out
of `X` and `Y` glue on each square `k`, and these glued maps patch to a map out of `Z`. -/
private theorem exists_desc_of_isOpenEmbedding_cover
    (hk : ∀ k, IsPushout (i' k) (j' k) (f' k) (g' k))
    (hi : ∀ k, i' k ≫ ιX k = ιW k ≫ i) (hj : ∀ k, j' k ≫ ιY k = ιW k ≫ j)
    (hf : ∀ k, f' k ≫ ιZ k = ιX k ≫ f) (hg : ∀ k, g' k ≫ ιZ k = ιY k ≫ g)
    (hιZ : ∀ k, IsOpenEmbedding (ιZ k)) (hX : ∀ k x, f x ∈ Set.range (ιZ k) → x ∈ Set.range (ιX k))
    (hY : ∀ k y, g y ∈ Set.range (ιZ k) → y ∈ Set.range (ιY k))
    (hcover : ∀ z, ∃ k, z ∈ Set.range (ιZ k)) {T : TopCat.{u}} (a : X ⟶ T) (b : Y ⟶ T)
    (hab : i ≫ a = j ≫ b) :
    ∃ φ : Z ⟶ T, f ≫ φ = a ∧ g ≫ φ = b := by
  have hab' (k : κ) : i' k ≫ ιX k ≫ a = j' k ≫ ιY k ≫ b := by
    rw [reassoc_of% (hi k), reassoc_of% (hj k), hab]
  let d (k : κ) := (hk k).desc (ιX k ≫ a) (ιY k ≫ b) (hab' k)
  -- The map glued on the square `k` takes the values of `a` and `b`.
  have hdf (k : κ) (x : X) (z' : Z' k) (hz : ιZ k z' = f x) : d k z' = a x := by
    obtain ⟨x', rfl⟩ := hX k x ⟨z', hz⟩
    obtain rfl : f' k x' = z' := (hιZ k).injective
      (by rw [hz]; exact ConcreteCategory.congr_hom (hf k) x')
    exact ConcreteCategory.congr_hom ((hk k).inl_desc _ _ (hab' k)) x'
  have hdg (k : κ) (y : Y) (z' : Z' k) (hz : ιZ k z' = g y) : d k z' = b y := by
    obtain ⟨y', rfl⟩ := hY k y ⟨z', hz⟩
    obtain rfl : g' k y' = z' := (hιZ k).injective
      (by rw [hz]; exact ConcreteCategory.congr_hom (hg k) y')
    exact ConcreteCategory.congr_hom ((hk k).inr_desc _ _ (hab' k)) y'
  choose kz z' hz' using hcover
  let φ (z : Z) : T := d (kz z) (z' z)
  have hφf (x : X) : φ (f x) = a x := hdf _ x _ (hz' (f x))
  have hφg (y : Y) : φ (g y) = b y := hdg _ y _ (hz' (g y))
  -- On the image of `Z' k` the map `φ` is the map glued on the square `k`.
  have hφd (k : κ) : φ ∘ ιZ k = d k := by
    funext z
    obtain ⟨x, hx⟩ | ⟨y, hy⟩ :=
      exists_eq_or_exists_eq_of_cover hk hf hg (fun z ↦ ⟨kz z, z' z, hz' z⟩) (ιZ k z)
    · rw [Function.comp_apply, ← hx, hφf, hdf k x z hx.symm]
    · rw [Function.comp_apply, ← hy, hφg, hdg k y z hy.symm]
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun z ↦ by
    rw [← hz' z, ← (hιZ (kz z)).continuousAt_iff, hφd]
    exact (d (kz z)).hom.continuous.continuousAt
  exact ⟨TopCat.ofHom ⟨φ, hφc⟩, ConcreteCategory.hom_ext _ _ hφf,
    ConcreteCategory.hom_ext _ _ hφg⟩

/-- **Pushouts in `TopCat` are local on the corner.** Let `W → X`, `W → Y`, `X → Z`, `Y → Z` be a
commutative square, and let squares `W' k → X' k`, `W' k → Y' k`, `X' k → Z' k`, `Y' k → Z' k` map
to it, with `Z' k → Z` open embeddings whose images cover `Z` and `X' k`, `Y' k` covering the
parts of `X` and `Y` over the image of `Z' k`. If every square `k` is a pushout, then so is the
original square. -/
theorem of_isOpenEmbedding_cover (w : i ≫ f = j ≫ g)
    (hk : ∀ k, IsPushout (i' k) (j' k) (f' k) (g' k))
    (hi : ∀ k, i' k ≫ ιX k = ιW k ≫ i) (hj : ∀ k, j' k ≫ ιY k = ιW k ≫ j)
    (hf : ∀ k, f' k ≫ ιZ k = ιX k ≫ f) (hg : ∀ k, g' k ≫ ιZ k = ιY k ≫ g)
    (hιZ : ∀ k, IsOpenEmbedding (ιZ k)) (hX : ∀ k x, f x ∈ Set.range (ιZ k) → x ∈ Set.range (ιX k))
    (hY : ∀ k y, g y ∈ Set.range (ιZ k) → y ∈ Set.range (ιY k))
    (hcover : ∀ z, ∃ k, z ∈ Set.range (ιZ k)) :
    IsPushout i j f g :=
  of_exists_desc w (exists_eq_or_exists_eq_of_cover hk hf hg hcover) fun _ a b hab ↦
    exists_desc_of_isOpenEmbedding_cover hk hi hj hf hg hιZ hX hY hcover a b hab

end Cover

end OpenRestriction

end CategoryTheory.IsPushout
