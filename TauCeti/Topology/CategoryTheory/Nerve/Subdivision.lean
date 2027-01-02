/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.CategoryTheory.IndexedCopies
public import TauCeti.Geometry.Convex.ConvexSpace.CompProd
public import TauCeti.Topology.CategoryTheory.Functor.Continuous
public import TauCeti.Topology.CategoryTheory.InducedCategory
public import TauCeti.Topology.CategoryTheory.Nerve.Weights
public import TauCeti.Topology.PartitionOfUnity.StdSimplex
import TauCeti.Topology.CategoryTheory.ComposableArrows

/-!
# Subdividing simplices of fat classifying spaces by a partition of unity

Let `C` be a category with topologies on its objects and total arrows, `V` an open cover of its
objects indexed by a linear order `A`, and `ρ` a partition of unity subordinate to `V`. A point of
the fat classifying space of `C` is a string `x₀ ⟶ ⋯ ⟶ xₙ` with weights `t₀, …, tₙ`. Replace each
object `xᵢ` by its copies `(a, xᵢ)`, one for each `a` with `ρₐ(xᵢ) ≠ 0`, joined by identity arrows
of `xᵢ` in the order of `A`, and share the weight `tᵢ` among them as `tᵢ ρₐ(xᵢ)`. The result is a
weighted string in the category `TauCeti.IndexedCopies A C`, whose objects are pairs `(a, x)` and
whose arrows are those of `C`. This follows Segal's comparison of a space with the classifying space
of the category of a numerable cover.

A functor `G : IndexedCopies A C ⥤ E` turns this string into a point of the fat classifying space of
`E`, and so defines a map `TauCeti.fatClassifyingSpace.subdivide G ρ` from the fat classifying space
of `C` to that of `E`. Only the pairs `(a, x)` with `x ∈ V a` contribute, so the map is continuous
when `G` is continuous on the arrows between such pairs, which is the predicate
`TauCeti.IsContinuousOver G V`. Values of `G` at other pairs are irrelevant; allowing them keeps
the indexing set of the subdivided string independent of the string. The functor `G` is thus a
family of functors defined locally on `C` and compared by arrows of `E` on overlaps, and
`subdivide G ρ` is a map of classifying spaces although no functor `C ⥤ E` need exist.

If `G` is isomorphic to a functor `P : C ⥤ E` defined on all of `C`, continuously over each `V a`,
then `subdivide G ρ` is homotopic to the map induced by `P`
(`TauCeti.fatClassifyingSpace.fatClassifyingSpaceMap_homotopic_subdivide`): add to `A` a least index
`⊥` at which `G` is `P`, and move the weight of each object continuously from `⊥` to the indices in
`A`. For a single index this says that continuously isomorphic functors induce homotopic maps of fat
classifying spaces (`TauCeti.fatClassifyingSpaceMap_homotopic_of_iso`).

## Main declarations

* `TauCeti.IsContinuousOver G V`: continuity of a functor on `IndexedCopies A C` over the pairs
  `(a, x)` with `x ∈ V a`.
* `TauCeti.isContinuousOver_of_iso`: continuity of a functor isomorphic to one defined on `C`.
* `TauCeti.fatClassifyingSpace.subdivide G ρ`: the map of fat classifying spaces defined by `G` and
  a family of weights `ρ`.
* `TauCeti.fatClassifyingSpace.continuous_uncurry_subdivide`: its continuity, jointly in a
  parameter of the weights.
* `TauCeti.fatClassifyingSpace.fatClassifyingSpaceMap_homotopic_subdivide`: its homotopy with the
  map induced by a functor.
* `TauCeti.fatClassifyingSpaceMap_homotopic_of_iso`: isomorphic functors induce homotopic maps.

## References

* G. Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHÉS **34** (1968), 105–112.
-/

public noncomputable section

open CategoryTheory Convexity Topology

open scoped Simplicial

universe v u w

namespace TauCeti

/-- A functor `G` on `IndexedCopies A C` is *continuous over* a family `V` of sets of objects of `C`
when, for all indices `a` and `b`, the image under `G` of an arrow `(a, x) ⟶ (b, y)` depends
continuously on the underlying arrow `x ⟶ y` of `C` as long as `x ∈ V a` and `y ∈ V b`. -/
def IsContinuousOver {A C E : Type*} [Category C] [Category E]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total E)]
    (G : IndexedCopies A C ⥤ E) (V : A → Set C) : Prop :=
  ∀ a b, ContinuousOn (fun h : Quiver.Total C ↦ G.toPrefunctor.mapTotal
    ⟨_, _, IndexedCopies.homMk a b h.hom⟩) {h | h.left ∈ V a ∧ h.right ∈ V b}

section IsContinuousOver

variable {A C E D : Type*} [Category C] [Category E] [Category D]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total E)]
  [TopologicalSpace (Quiver.Total D)]
  {G : IndexedCopies A C ⥤ E} {V : A → Set C}

/-- The defining property of `IsContinuousOver`. -/
theorem isContinuousOver_iff : IsContinuousOver G V ↔ ∀ a b, ContinuousOn
    (fun h : Quiver.Total C ↦ G.toPrefunctor.mapTotal ⟨_, _, IndexedCopies.homMk a b h.hom⟩)
      {h | h.left ∈ V a ∧ h.right ∈ V b} :=
  Iff.rfl

/-- Continuity over a family of sets is preserved by composition with a continuous functor. -/
theorem IsContinuousOver.comp (hG : IsContinuousOver G V) {Φ : E ⥤ D}
    (hΦ : Continuous Φ.toPrefunctor.mapTotal) : IsContinuousOver (G ⋙ Φ) V :=
  fun a b ↦ hΦ.comp_continuousOn (hG a b)

end IsContinuousOver

namespace IndexedCopies

variable {A : Type*} {C : Type*} [Category C]

/-- Continuity over `V` pulls back along a continuous functor `Φ` to continuity over the preimages
of the sets `V a`. -/
theorem _root_.TauCeti.IsContinuousOver.map_comp {A C D E : Type*} [Category C] [Category D]
    [Category E] [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]
    [TopologicalSpace (Quiver.Total E)] {G : IndexedCopies A C ⥤ E} {V : A → Set C}
    (hG : IsContinuousOver G V) {Φ : D ⥤ C} (hΦ : Continuous Φ.toPrefunctor.mapTotal) :
    IsContinuousOver (map A Φ ⋙ G) fun a ↦ Φ.obj ⁻¹' V a :=
  fun a b ↦ (hG a b).comp hΦ.continuousOn fun _ h ↦ h

/-- A functor on indexed copies is continuous over `V` if it is isomorphic to `(a, x) ↦ P x` for a
continuous functor `P` into a topological groupoid, by an isomorphism which depends continuously on
`x ∈ V a` for each `a`. -/
theorem _root_.TauCeti.isContinuousOver_of_iso {A C E : Type*} [Category C] [Category E]
    [TopologicalSpace C] [TopologicalSpace E] [TopologicalSpace (Quiver.Total C)]
    [TopologicalSpace (Quiver.Total E)] [IsGroupoid E] [IsTopologicalGroupoid E]
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) {P : C ⥤ E}
    (hP : Continuous P.toPrefunctor.mapTotal) {G : IndexedCopies A C ⥤ E} {V : A → Set C}
    (β : inducedFunctor _ ⋙ P ≅ G)
    (hβ : ∀ a, ContinuousOn (fun x ↦ NatTrans.totalApp β.hom (mk a x)) (V a)) :
    IsContinuousOver G V := by
  refine isContinuousOver_iff.2 fun a b ↦ ?_
  have hs' := hs.continuousOn (s := {h | h.left ∈ V a ∧ h.right ∈ V b})
  have ht' := ht.continuousOn (s := {h | h.left ∈ V a ∧ h.right ∈ V b})
  -- On arrows, `G` is `P` conjugated by the components of `β`, since
  -- `(inducedFunctor _ ⋙ P).map (homMk a b h)` is `P.map h` by definition.
  refine (ContinuousOn.totalMk_iso_inv (e := fun h : Quiver.Total C ↦ β.app (mk a h.left))
    ((hβ a).comp hs' fun _ h ↦ h.1) |>.totalMk_comp
      (hP.continuousOn.totalMk_comp ((hβ b).comp ht' fun _ h ↦ h.2))).congr fun h _ ↦ ?_
  exact congrArg (fun g ↦ (⟨_, _, g⟩ : Quiver.Total E))
    (NatIso.naturality_1 β (homMk a b h.hom)).symm

section ExtendBot

variable {E : Type*} [Category E] {P : C ⥤ E} {G : IndexedCopies A C ⥤ E}

/-- The object of `E` assigned to the copy `(a, x)` is `P x` for the extra index `a = ⊥` and
`G (a, x)` otherwise; this is its isomorphism with `P x`. -/
private def extendBotIso (β : inducedFunctor _ ⋙ P ≅ G) (m : IndexedCopies (WithBot A) C) :
    P.obj m.2 ≅ (WithBot.recBotCoe (P.obj m.2) (fun a ↦ G.obj (a, m.2)) m.1 : E) :=
  match m with
  | (⊥, _) => Iso.refl _
  | ((a : A), x) => β.app (a, x)

-- The next two lemmas are the two cases of the match defining `extendBotIso`.
private theorem extendBotIso_bot (β : inducedFunctor _ ⋙ P ≅ G) (x : C) :
    extendBotIso β (mk ⊥ x) = Iso.refl (P.obj x) := rfl

private theorem extendBotIso_coe (β : inducedFunctor _ ⋙ P ≅ G) (a : A) (x : C) :
    extendBotIso β (mk (a : WithBot A) x) = β.app (mk a x) := rfl

/-- The extension of `G` to copies with an extra index `⊥`, at which it is the functor `P`
isomorphic to `G`. -/
private def extendBot (β : inducedFunctor _ ⋙ P ≅ G) : IndexedCopies (WithBot A) C ⥤ E :=
  (inducedFunctor _ ⋙ P).copyObj _ (extendBotIso β)

private theorem extendBot_obj_coe (β : inducedFunctor _ ⋙ P ≅ G) (a : A) (x : C) :
    (extendBot β).obj (mk (a : WithBot A) x) = G.obj (mk a x) :=
  -- The object map of `copyObj` is the given one, here `WithBot.recBotCoe _ fun a ↦ G.obj (a, x)`.
  rfl

private theorem extendBot_map_bot (β : inducedFunctor _ ⋙ P ≅ G) {x y : C} (h : x ⟶ y) :
    (extendBot β).map (homMk ⊥ ⊥ h) = P.map h :=
  -- `copyObj` maps `h` to `e.inv ≫ P.map h ≫ e.hom` for `e = extendBotIso β _`, and `extendBotIso`
  -- is `Iso.refl` at `⊥`; `(inducedFunctor _ ⋙ P).map (homMk ⊥ ⊥ h)` is `P.map h` by definition.
  (Category.id_comp _).trans (Category.comp_id _)

private theorem extendBot_map_coe (β : inducedFunctor _ ⋙ P ≅ G) (a b : A) {x y : C} (h : x ⟶ y) :
    (extendBot β).map (homMk (a : WithBot A) b h) = G.map (homMk a b h) :=
  -- `copyObj` conjugates the arrow map of `inducedFunctor _ ⋙ P` by `extendBotIso β`, which is
  -- `β.app` at a copy `(↑a, x)`; so the left side is `β.inv.app _ ≫ P.map h ≫ β.hom.app _`.
  NatIso.naturality_1 β (homMk a b h)

/-- On the copies with index `⊥`, the extension of `G` is the functor `P`. -/
private theorem inclusion_bot_comp_extendBot (β : inducedFunctor _ ⋙ P ≅ G) :
    inclusion ⊥ ⋙ extendBot β = P :=
  -- Both functors are `P` on objects, by definition of `extendBotIso` at `⊥`.
  Functor.hext (fun _ ↦ rfl) fun _ _ h ↦ heq_of_eq (extendBot_map_bot β h)

end ExtendBot

end IndexedCopies

open IndexedCopies

namespace fatClassifyingSpace

variable {C E : Type u} [Category.{v} C] [Category.{v} E] [TopologicalSpace (Quiver.Total C)]
  [TopologicalSpace (Quiver.Total E)] {A : Type w} [LinearOrder A]

omit [TopologicalSpace (Quiver.Total C)] in
/-- Subdividing is compatible with reindexing along a strictly monotone map `f`: both sides use the
copies `(f i, a)`. For a face inclusion `f` this is the compatibility with face identifications. -/
private theorem ofWeights_lexDiagram_map {I J : Type*} [LinearOrder I] [LinearOrder J]
    (G : IndexedCopies A C ⥤ E) {f : I → J} (hf : StrictMono f) (F : J ⥤ C)
    (t : StdSimplex ℝ I) (r : J → StdSimplex ℝ A) :
    ofWeights (lexDiagram A F ⋙ G) ((t.map f).lexWeights r) =
      ofWeights (lexDiagram A (hf.monotone.functor ⋙ F) ⋙ G) (t.lexWeights (r ∘ f)) := by
  have hg : StrictMono fun p : Lex (I × A) ↦ toLex (f (ofLex p).1, (ofLex p).2) := by
    intro p q h
    rw [Prod.Lex.lt_iff] at h ⊢
    exact h.imp (fun h ↦ hf h) fun h ↦ ⟨congrArg f h.1, h.2⟩
  rw [StdSimplex.map_lexWeights, ofWeights_map _ hg, ← Functor.assoc,
    functor_comp_lexDiagram hf.monotone hg.monotone]

/-- The map of fat classifying spaces defined by a functor `G` on indexed copies of the objects of
`C` and a family `ρ` of weights on the indices. It sends the string `F` with weights `t` to the
image under `G` of the string of copies `(a, F i)` with weights `tᵢ ρₐ(F i)`. -/
def subdivide (G : IndexedCopies A C ⥤ E) (ρ : C → StdSimplex ℝ A) :
    fatClassifyingSpace C → fatClassifyingSpace E :=
  fatRealization.lift (X := SemiSimplexCategory.toSimplexCategory.op ⋙ topologicalNerve C)
    (fun _ p ↦ ofWeights (lexDiagram A (p.1 : ComposableArrows C _) ⋙ G)
      (p.2.down.lexWeights ((ρ ∘ (p.1 : ComposableArrows C _).obj :)))) <| by
    intro m n f F t
    have h := (ofWeights_lexDiagram_map G (SemiSimplexCategory.homEquiv f).strictMono F t.down
      (ρ ∘ (F : ComposableArrows C _).obj)).symm
    rw [← SemiSimplexCategory.toTop_map_down] at h
    -- The operator of the nerve given by `f` restricts the string `F` along `f`.
    exact (congrArg (fun F' : ComposableArrows C m.len ↦
      ofWeights (lexDiagram A F' ⋙ G) (t.down.lexWeights (ρ ∘ F'.obj)))
        (toSimplexCategory_op_comp_topologicalNerve_map_apply f F)).trans h

/-- The value of `subdivide G ρ` at the point given by a diagram on any linear order. -/
@[simp]
theorem subdivide_ofWeights {I : Type*} [LinearOrder I] (G : IndexedCopies A C ⥤ E)
    (ρ : C → StdSimplex ℝ A) (F : I ⥤ C) (t : StdSimplex ℝ I) :
    subdivide G ρ (ofWeights F t) =
      ofWeights (lexDiagram A F ⋙ G) (t.lexWeights (ρ ∘ F.obj)) := by
  obtain ⟨k, f, t, hf, -, rfl⟩ := t.exists_strictMono_map_eq
  rw [ofWeights_map _ hf, ofWeights_eq_ι (hf.monotone.functor ⋙ F), ofWeights_lexDiagram_map _ hf]
  exact fatRealization.lift_ι ..

/-- If all the weight of each object is at one index `a`, the subdivision map applies the functor
`x ↦ G (a, x)` to the diagram. -/
theorem subdivide_const_single_ofWeights {I : Type*} [LinearOrder I] (G : IndexedCopies A C ⥤ E)
    (a : A) (F : I ⥤ C) (t : StdSimplex ℝ I) :
    subdivide G (fun _ ↦ .single a) (ofWeights F t) = ofWeights (F ⋙ inclusion a ⋙ G) t := by
  have ha : StrictMono fun i : I ↦ toLex (i, a) := fun _ _ h ↦ Prod.Lex.lt_iff.2 (.inl h)
  rw [subdivide_ofWeights, Function.comp_def, StdSimplex.lexWeights_single, ofWeights_map _ ha,
    ← Functor.assoc, functor_comp_lexDiagram_eq_comp_inclusion ha.monotone, Functor.assoc]

section Continuity

variable [TopologicalSpace C]

variable {T : Type*} [TopologicalSpace T] {G : IndexedCopies A C ⥤ E} {ρ : T → C → StdSimplex ℝ A}
  {V : A → Set C}

/-- Continuity of `subdivide` on the simplices of a fixed dimension. Near a given string only
finitely many copies `(i, a)` have nonzero weight, all with the `i`-th object in `V a`. -/
private theorem continuous_ofWeights_lexDiagram
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C)) (hV : ∀ a, IsOpen (V a))
    (hG : IsContinuousOver G V)
    (hρ : IsSubordinateWeights (fun p : T × C ↦ ρ p.1 p.2) fun a ↦ Prod.snd ⁻¹' V a) (n : ℕ) :
    Continuous fun q : T × ComposableArrows C n × StdSimplex ℝ (Fin (n + 1)) ↦
      ofWeights (lexDiagram A q.2.1 ⋙ G) (q.2.2.lexWeights (ρ q.1 ∘ q.2.1.obj)) := by
  classical
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  have hp (i : Fin (n + 1)) :
      Continuous fun q : T × ComposableArrows C n × StdSimplex ℝ (Fin (n + 1)) ↦
        (q.1, q.2.1.obj i) :=
    continuous_fst.prodMk ((ComposableArrows.continuous_obj hs i).comp
      (continuous_fst.comp continuous_snd))
  choose K hKV hK using fun i ↦ hρ.exists_finset (q₀.1, q₀.2.1.obj i)
  let L : Finset (Lex (Fin (n + 1) × A)) := (Finset.univ.sigma K).image fun p ↦ toLex (p.1, p.2)
  have hL (p : Lex (Fin (n + 1) × A)) : p ∈ L ↔ (ofLex p).2 ∈ K (ofLex p).1 := by
    simp only [L, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨⟨_, _⟩, h, rfl⟩⟩
  refine continuousAt_ofWeights L ?_ (fun p _ ↦ ?_) fun p hp' q hq' hpq ↦ ?_
  · filter_upwards [Filter.eventually_all.2 fun i ↦ (hp i).continuousAt.eventually (hK i)]
      with q hq p hpq
    rw [Finsupp.mem_support_iff, StdSimplex.weights_lexWeights_apply] at hpq
    exact (hL p).2 (hq _ (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hpq)))
  · simp only [StdSimplex.weights_lexWeights_apply]
    have ht := (StdSimplex.continuous_weights_apply ℝ (ofLex p).1).comp
      (continuous_snd.comp (continuous_snd (X := T) (Y := ComposableArrows C n × _)))
    exact (ht.mul ((hρ.continuous_weights _).comp (hp _))).continuousAt
  · have hij := Prod.Lex.monotone_fst _ _ hpq
    have hc : Continuous fun q : T × ComposableArrows C n × StdSimplex ℝ (Fin (n + 1)) ↦
        q.2.1.totalArrow _ _ hij :=
      (ComposableArrows.continuous_totalArrow _ _ hij).comp (continuous_fst.comp continuous_snd)
    simp only [ComposableArrows.totalArrow_def] at hc
    have ht (i : Fin (n + 1)) (a : A) (ha : a ∈ K i) : ∀ᶠ r in 𝓝 q₀, r.2.1.obj i ∈ V a :=
      (continuous_snd.comp (hp i)).continuousAt.eventually ((hV a).mem_nhds (hKV i a ha))
    exact (hG (ofLex p).2 (ofLex q).2 ⟨_, _, q₀.2.1.map (homOfLE hij)⟩
      ⟨hKV _ _ ((hL p).1 hp'), hKV _ _ ((hL q).1 hq')⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hc.continuousAt, by
          filter_upwards [ht _ _ ((hL p).1 hp'), ht _ _ ((hL q).1 hq')] with r h₁ h₂
          exact ⟨h₁, h₂⟩⟩)

/-- **Continuity of the subdivision map**, jointly in the point and a parameter `s : T` of the
weights, for a locally compact space `T`: it suffices that `G` is continuous over an open family `V`
to which the weights are subordinate. -/
theorem continuous_uncurry_subdivide [LocallyCompactSpace T]
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C)) (hV : ∀ a, IsOpen (V a))
    (hG : IsContinuousOver G V)
    (hρ : IsSubordinateWeights (fun p : T × C ↦ ρ p.1 p.2) fun a ↦ Prod.snd ⁻¹' V a) :
    Continuous fun p : T × fatClassifyingSpace C ↦ subdivide G (ρ p.1) p.2 := by
  refine (fatRealization.isQuotientMap_sigma _).continuous_lift_prod_right ?_
  have : Continuous fun q : Σ n : SemiSimplexCategory,
      (ComposableArrows C n.len × SemiSimplexCategory.toTop.{max u v}.obj n) × T ↦
        ofWeights (lexDiagram A q.2.1.1 ⋙ G) (q.2.1.2.down.lexWeights (ρ q.2.2 ∘ q.2.1.1.obj)) :=
    continuous_sigma fun n ↦ (continuous_ofWeights_lexDiagram hs hV hG hρ n.len).comp <|
      continuous_snd.prodMk <| (continuous_fst.comp continuous_fst).prodMk
        (continuous_uliftDown.comp (continuous_snd.comp continuous_fst))
  exact (this.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)).congr
    fun ⟨_, n, F, t⟩ ↦ (subdivide_ofWeights G _ F t.down).symm.trans
      (congrArg _ (ofWeights_eq_ι F t.down))

end Continuity

/-- The subdivision map is continuous when `G` is continuous over an open family to which the
weights are subordinate. -/
theorem continuous_subdivide [TopologicalSpace C] {G : IndexedCopies A C ⥤ E}
    {ρ : C → StdSimplex ℝ A} {V : A → Set C}
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C)) (hV : ∀ a, IsOpen (V a))
    (hG : IsContinuousOver G V) (hρ : IsSubordinateWeights ρ V) : Continuous (subdivide G ρ) :=
  (continuous_uncurry_subdivide (T := PUnit.{1}) (ρ := fun _ ↦ ρ) hs hV hG
    (hρ.comp continuous_snd)).comp (.prodMk_right PUnit.unit)

section Functoriality

variable {D : Type u} [Category.{v} D] [TopologicalSpace (Quiver.Total D)]

/-- Subdivision is natural in the target category. -/
theorem fatClassifyingSpaceMap_subdivide (G : IndexedCopies A C ⥤ E) (ρ : C → StdSimplex ℝ A)
    (Φ : E ⥤ D) (hΦ : Continuous Φ.toPrefunctor.mapTotal) (p : fatClassifyingSpace C) :
    fatClassifyingSpaceMap Φ hΦ (subdivide G ρ p) = subdivide (G ⋙ Φ) ρ p := by
  obtain ⟨n, F, t, rfl⟩ := exists_ofWeights_eq p
  rw [subdivide_ofWeights, subdivide_ofWeights, fatClassifyingSpaceMap_ofWeights, Functor.assoc]

/-- Subdivision is natural in the source category: the weights and the indexed copies pull back. -/
theorem subdivide_fatClassifyingSpaceMap (G : IndexedCopies A C ⥤ E) (ρ : C → StdSimplex ℝ A)
    (Φ : D ⥤ C) (hΦ : Continuous Φ.toPrefunctor.mapTotal) (p : fatClassifyingSpace D) :
    subdivide G ρ (fatClassifyingSpaceMap Φ hΦ p) =
      subdivide (IndexedCopies.map A Φ ⋙ G) (ρ ∘ Φ.obj) p := by
  obtain ⟨n, F, t, rfl⟩ := exists_ofWeights_eq p
  rw [fatClassifyingSpaceMap_ofWeights, subdivide_ofWeights, subdivide_ofWeights, lexDiagram_comp,
    Functor.assoc]
  simp only [Function.comp_def, Functor.comp_obj]

end Functoriality

section Homotopy

variable {P : C ⥤ E} {G : IndexedCopies A C ⥤ E}

/-- The weights `(1 - s) ⊥ + s r` on `WithBot A`, moving from the extra index `⊥` to the weights `r`
on `A`. -/
private def coneWeights (r : StdSimplex ℝ A) (s : unitInterval) : StdSimplex ℝ (WithBot A) :=
  convexCombPair (1 - s : ℝ) s (sub_nonneg.2 s.property.2) s.property.1 (sub_add_cancel _ _)
    (.single ⊥) (r.map (↑))

omit [LinearOrder A] in
private theorem weights_coneWeights_bot (r : StdSimplex ℝ A) (s : unitInterval) :
    (coneWeights r s).weights ⊥ = 1 - s := by
  have : (r.map ((↑) : A → WithBot A)).weights ⊥ = 0 := by
    rw [StdSimplex.weights_map]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  simp [coneWeights, -StdSimplex.weights_map, this]

omit [LinearOrder A] in
private theorem weights_coneWeights_coe (r : StdSimplex ℝ A) (s : unitInterval) (a : A) :
    (coneWeights r s).weights a = s * r.weights a := by
  simp [coneWeights, -StdSimplex.weights_map,
    StdSimplex.weights_map_apply_of_injective WithBot.coe_injective]

private theorem subdivide_extendBot_zero (β : inducedFunctor _ ⋙ P ≅ G) (ρ : C → StdSimplex ℝ A)
    (hP : Continuous P.toPrefunctor.mapTotal) (p : fatClassifyingSpace C) :
    subdivide (extendBot β) (fun x ↦ coneWeights (ρ x) 0) p = fatClassifyingSpaceMap P hP p := by
  obtain ⟨n, F, t, rfl⟩ := exists_ofWeights_eq p
  have h (r : StdSimplex ℝ A) : coneWeights r 0 = .single ⊥ := by
    ext; simp [coneWeights]
  simp only [h]
  rw [subdivide_const_single_ofWeights, inclusion_bot_comp_extendBot,
    fatClassifyingSpaceMap_ofWeights]

private theorem subdivide_extendBot_one (β : inducedFunctor _ ⋙ P ≅ G) (ρ : C → StdSimplex ℝ A)
    (p : fatClassifyingSpace C) :
    subdivide (extendBot β) (fun x ↦ coneWeights (ρ x) 1) p = subdivide G ρ p := by
  obtain ⟨n, F, t, rfl⟩ := exists_ofWeights_eq p
  have h (r : StdSimplex ℝ A) : coneWeights r 1 = r.map (↑) := by
    ext; simp [coneWeights]
  have hw : t.lexWeights ((fun x ↦ coneWeights (ρ x) 1) ∘ F.obj) =
      (t.lexWeights (ρ ∘ F.obj)).map
        fun p ↦ toLex ((ofLex p).1, ((ofLex p).2 : WithBot A)) := by
    simp only [h, Function.comp_def, StdSimplex.lexWeights_map]
  have hf : StrictMono fun p : Lex (Fin (n + 1) × A) ↦
      toLex ((ofLex p).1, ((ofLex p).2 : WithBot A)) := fun p q h ↦ by
    rw [Prod.Lex.lt_iff] at h ⊢
    exact h.imp_right fun h ↦ ⟨h.1, WithBot.coe_lt_coe.2 h.2⟩
  have hF : hf.monotone.functor ⋙ lexDiagram (WithBot A) F ⋙ extendBot β = lexDiagram A F ⋙ G :=
    Functor.hext (fun _ ↦ extendBot_obj_coe β _ _) fun _ _ _ ↦
      heq_of_eq (extendBot_map_coe β _ _ _)
  rw [subdivide_ofWeights, subdivide_ofWeights, hw, ofWeights_map _ hf, hF]

/-- The family `V` with the whole space added at the extra index `⊥`. -/
private def coneCover {X : Type*} (V : A → Set X) : WithBot A → Set X :=
  WithBot.recBotCoe Set.univ V

private theorem isSubordinateWeights_coneWeights {X : Type*} [TopologicalSpace X]
    {ρ : X → StdSimplex ℝ A} {V : A → Set X} (hρ : IsSubordinateWeights ρ V) :
    IsSubordinateWeights (fun p : unitInterval × X ↦ coneWeights (ρ p.2) p.1)
      fun a ↦ Prod.snd ⁻¹' coneCover V a where
  continuous_weights a := by
    induction a using WithBot.recBotCoe with
    | bot => simp only [weights_coneWeights_bot]; fun_prop
    | coe a =>
      simp only [weights_coneWeights_coe]
      exact (continuous_subtypeVal.comp continuous_fst).mul
        ((hρ.continuous_weights a).comp continuous_snd)
  exists_finset p := by
    classical
    obtain ⟨K, hK, h⟩ := hρ.exists_finset p.2
    refine ⟨insert ⊥ (K.map .some), ?_, ?_⟩
    · intro a ha
      induction a using WithBot.recBotCoe with
      | bot => exact Set.mem_univ _
      | coe a =>
        obtain h | h := Finset.mem_insert.1 ha
        · exact absurd h WithBot.coe_ne_bot
        · obtain ⟨b, hb, hba⟩ := Finset.mem_map.1 h
          exact hK a (WithBot.coe_injective hba ▸ hb)
    · filter_upwards [continuous_snd.continuousAt.eventually h] with q hq a ha
      induction a using WithBot.recBotCoe with
      | bot => simp
      | coe a =>
        refine Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (hq ?_))
        rw [Finsupp.mem_support_iff, weights_coneWeights_coe] at ha
        exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul ha)

variable [TopologicalSpace C] [TopologicalSpace E] [IsGroupoid E] [IsTopologicalGroupoid E]

omit [LinearOrder A] in
private theorem isContinuousOver_extendBot
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
    (hP : P.IsTopologicallyContinuous) {V : A → Set C} (β : inducedFunctor _ ⋙ P ≅ G)
    (hβ : ∀ a, ContinuousOn (fun x ↦ NatTrans.totalApp β.hom (IndexedCopies.mk a x)) (V a)) :
    IsContinuousOver (extendBot β) (coneCover V) := by
  -- By construction, `extendBot β` is isomorphic to `(a, x) ↦ P x` through `extendBotIso β`.
  refine isContinuousOver_of_iso hs ht hP.continuous_mapTotal
    ((inducedFunctor _ ⋙ P).isoCopyObj _ (extendBotIso β)) fun a ↦ ?_
  simp only [NatTrans.totalApp_def, Functor.isoCopyObj_hom_app]
  induction a using WithBot.recBotCoe with
  | bot =>
    -- At `⊥` the isomorphism is the identity of `P x`.
    simp only [extendBotIso_bot, Iso.refl_hom]
    exact (IsTopologicalGroupoid.continuous_unit.comp hP.continuous_obj).continuousOn
  | coe a =>
    -- At `↑a` the isomorphism is that of `β`, and `coneCover V ↑a` is `V a` by definition.
    simp only [extendBotIso_coe]
    exact hβ a

/-- **The subdivision map of a functor isomorphic to one defined on `C`.** Let the weights `ρ`
be subordinate to an open family `V`. If `G` is isomorphic to the functor `(a, x) ↦ P x` for a
continuous functor `P : C ⥤ E` into a topological groupoid, by an isomorphism which depends
continuously on `x ∈ V a` for each `a`, then `subdivide G ρ` is homotopic to the map of fat
classifying spaces induced by `P`. Such a `G` is continuous over `V`, by
`TauCeti.isContinuousOver_of_iso`. -/
theorem fatClassifyingSpaceMap_homotopic_subdivide
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C))
    (hP : P.IsTopologicallyContinuous) {V : A → Set C} (hV : ∀ a, IsOpen (V a))
    {ρ : C → StdSimplex ℝ A} (hρ : IsSubordinateWeights ρ V)
    (β : inducedFunctor _ ⋙ P ≅ G)
    (hβ : ∀ a, ContinuousOn (fun x ↦ NatTrans.totalApp β.hom (IndexedCopies.mk a x)) (V a)) :
    (fatClassifyingSpaceMap P hP.continuous_mapTotal).hom.Homotopic
      ⟨subdivide G ρ, continuous_subdivide hs hV
        (isContinuousOver_of_iso hs ht hP.continuous_mapTotal β hβ) hρ⟩ :=
  ⟨{  toFun := fun p ↦ subdivide (extendBot β) (fun x ↦ coneWeights (ρ x) p.1) p.2
      continuous_toFun := continuous_uncurry_subdivide (V := coneCover V)
        (ρ := fun s x ↦ coneWeights (ρ x) s) hs
        (WithBot.forall.2 ⟨isOpen_univ, hV⟩) (isContinuousOver_extendBot hs ht hP β hβ)
        (isSubordinateWeights_coneWeights hρ)
      map_zero_left := subdivide_extendBot_zero β ρ hP.continuous_mapTotal
      map_one_left := subdivide_extendBot_one β ρ }⟩

end Homotopy

end fatClassifyingSpace

section NatIso

variable {C E : Type u} [Category.{v} C] [Category.{v} E] [TopologicalSpace C]
  [TopologicalSpace E] [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total E)]
  [IsGroupoid E] [IsTopologicalGroupoid E]

open fatClassifyingSpace

/-- **Isomorphic functors induce homotopic maps.** If two continuous functors into a topological
groupoid are isomorphic, by an isomorphism whose components depend continuously on the object, then
they induce homotopic maps of fat classifying spaces. -/
theorem fatClassifyingSpaceMap_homotopic_of_iso
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) {P Q : C ⥤ E}
    (hP : P.IsTopologicallyContinuous) (hQ : Continuous Q.toPrefunctor.mapTotal) (β : P ≅ Q)
    (hβ : Continuous (NatTrans.totalApp β.hom)) :
    (fatClassifyingSpaceMap P hP.continuous_mapTotal).hom.Homotopic
      (fatClassifyingSpaceMap Q hQ).hom := by
  -- Subdivide with a single index, at which the functor is `Q`.
  have hρ : IsSubordinateWeights (fun _ : C ↦ StdSimplex.single (R := ℝ) PUnit.unit.{1})
      fun _ ↦ Set.univ :=
    ⟨fun _ ↦ continuous_const, fun _ ↦ ⟨Finset.univ, fun _ _ ↦ Set.mem_univ _,
      .of_forall fun _ ↦ Finset.subset_univ _⟩⟩
  have h := fatClassifyingSpaceMap_homotopic_subdivide hs ht hP (fun _ ↦ isOpen_univ) hρ
    (G := inducedFunctor _ ⋙ Q) (Functor.isoWhiskerLeft (inducedFunctor _) β)
    fun _ ↦ hβ.continuousOn
  convert h using 1
  ext p
  obtain ⟨n, F, t, rfl⟩ := exists_ofWeights_eq p
  have hF : F ⋙ inclusion PUnit.unit.{1} ⋙ inducedFunctor _ ⋙ Q = F ⋙ Q := by
    rw [← Functor.assoc (inclusion _), inclusion_comp_inducedFunctor, Functor.id_comp]
  exact (fatClassifyingSpaceMap_ofWeights Q hQ F t).trans <| .symm <|
    (subdivide_const_single_ofWeights _ _ F t).trans (by rw [hF])

end NatIso

end TauCeti
