/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.Topology.CategoryTheory.Nerve
import TauCeti.Data.Set.Function

/-!
# Points of the fat classifying space from weighted diagrams on a linear order

A point of the fat classifying space of a category `C` is given by a string of composable arrows,
that is a functor `Fin (n + 1) ⥤ C`, and a point of the standard simplex on `Fin (n + 1)`. The face
identifications say that objects of weight zero can be dropped from the string. So a functor
`G : I ⥤ C` on an arbitrary linear order `I`, with a point `w` of the standard simplex on `I`, also
defines a point `TauCeti.fatClassifyingSpace.ofWeights G w`: restrict `G` to the finitely many
indices with nonzero weight. This avoids enumerating index sets when constructing maps into a fat
classifying space.

The construction is compatible with strictly monotone reindexing
(`TauCeti.fatClassifyingSpace.ofWeights_map`) and with the maps induced by functors
(`TauCeti.fatClassifyingSpaceMap_ofWeights`), and agrees with the characteristic maps of the fat
realization for `I = Fin (n + 1)` (`TauCeti.fatClassifyingSpace.ofWeights_eq_ι`). When `G` and `w`
vary, the point varies continuously if locally the weights are supported on one finite set of
indices, on which the weights and the arrows of `G` vary continuously
(`TauCeti.fatClassifyingSpace.continuousAt_ofWeights`).

## References

* G. Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHÉS **34** (1968), 105–112.
-/

public noncomputable section

open CategoryTheory Convexity Topology

open scoped Simplicial

universe v u

namespace TauCeti.fatClassifyingSpace

variable {C : Type u} [Category.{v} C] [TopologicalSpace (Quiver.Total C)]

section OfWeights

variable {I J : Type*} [LinearOrder I] [LinearOrder J]

/-- The point of the fat classifying space of `C` given by a diagram `G : I ⥤ C` on a linear order
and a point `w` of the standard simplex on `I`: the string of the objects of `G` at the indices of
nonzero weight, in increasing order, with their weights. -/
def ofWeights (G : I ⥤ C) (w : StdSimplex ℝ I) : fatClassifyingSpace C :=
  fatRealization.ι _ ⦋w.exists_strictMono_map_eq.choose⦌ₛ
    (w.exists_strictMono_map_eq.choose_spec.choose_spec.choose_spec.1.monotone.functor ⋙ G,
      ⟨w.exists_strictMono_map_eq.choose_spec.choose_spec.choose⟩)

/-- The point given by a diagram can be computed from any enumeration of the indices of nonzero
weight. -/
private theorem ofWeights_map_of_ne_zero (G : I ⥤ C) {n : ℕ} {f : Fin (n + 1) → I}
    (hf : StrictMono f) {w : StdSimplex ℝ (Fin (n + 1))} (hw : ∀ i, w.weights i ≠ 0) :
    ofWeights G (w.map f) = fatRealization.ι _ ⦋n⦌ₛ (hf.monotone.functor ⋙ G, ⟨w⟩) := by
  have key : ∀ (k : ℕ) (g : Fin (k + 1) → I) (w' : StdSimplex ℝ (Fin (k + 1)))
      (hg : StrictMono g) (_ : ∀ i, w'.weights i ≠ 0) (_ : w.map f = w'.map g),
      (fatRealization.ι (SemiSimplexCategory.toSimplexCategory.op ⋙ topologicalNerve C) ⦋k⦌ₛ
          (hg.monotone.functor ⋙ G, ⟨w'⟩) : fatClassifyingSpace C) =
        fatRealization.ι _ ⦋n⦌ₛ (hf.monotone.functor ⋙ G, ⟨w⟩) := by
    intro k g w' hg hw' h
    obtain rfl := StdSimplex.eq_of_injective_map_eq_fin hf.injective hw hg.injective hw' h
    obtain ⟨rfl, rfl⟩ := StdSimplex.eq_of_strictMono_map_eq hf hg hw hw' h
    rfl
  have h := (w.map f).exists_strictMono_map_eq.choose_spec.choose_spec.choose_spec
  exact key _ _ _ h.1 h.2.1 h.2.2

/-- **Reindexing.** Pushing the weights forward along a strictly monotone map is the same as
restricting the diagram along it. In particular indices of weight zero can be added or dropped. -/
theorem ofWeights_map (G : J ⥤ C) {g : I → J} (hg : StrictMono g) (w : StdSimplex ℝ I) :
    ofWeights G (w.map g) = ofWeights (hg.monotone.functor ⋙ G) w := by
  obtain ⟨k, f, w₀, hf, hw₀, rfl⟩ := w.exists_strictMono_map_eq
  rw [ofWeights_map_of_ne_zero _ hf hw₀, StdSimplex.map_map]
  exact ofWeights_map_of_ne_zero G (hg.comp hf) hw₀

/-- The operator of the topological nerve given by a strictly monotone map `f` restricts strings of
composable arrows along `f`. -/
private theorem topologicalNerve_map_ofStrictMono {k n : ℕ} {f : Fin (k + 1) → Fin (n + 1)}
    (hf : StrictMono f) (F : ComposableArrows C n) :
    (SemiSimplexCategory.toSimplexCategory.op ⋙ topologicalNerve C).map
        (SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono f hf) : ⦋k⦌ₛ ⟶ ⦋n⦌ₛ).op F =
      hf.monotone.functor ⋙ F :=
  -- The simplicial operators of the nerve are defined by whiskering with the functor of `f`.
  rfl

/-- For a string of composable arrows, `ofWeights` is the characteristic map of the fat realization,
also when some weights vanish. -/
theorem ofWeights_eq_ι {n : ℕ} (F : ComposableArrows C n) (w : StdSimplex ℝ (Fin (n + 1))) :
    ofWeights F w = fatRealization.ι _ ⦋n⦌ₛ (F, ⟨w⟩) := by
  obtain ⟨k, f, w₀, hf, hw₀, rfl⟩ := w.exists_strictMono_map_eq
  have hw : SemiSimplexCategory.toTop.map (SemiSimplexCategory.homEquiv.symm
      (OrderEmbedding.ofStrictMono f hf) : ⦋k⦌ₛ ⟶ ⦋n⦌ₛ) ⟨w₀⟩ = ⟨w₀.map f⟩ :=
    ULift.ext <| (SemiSimplexCategory.toTop_map_down _ _).trans <|
      congrArg (fun g ↦ w₀.map g) (by simp)
  rw [ofWeights_map_of_ne_zero _ hf hw₀]
  exact (congrArg (fun G ↦ fatRealization.ι _ ⦋k⦌ₛ (G, ⟨w₀⟩))
    (topologicalNerve_map_ofStrictMono hf F).symm).trans <|
      (fatRealization.ι_map ..).trans (congrArg _ (congrArg (Prod.mk _) hw))

/-- Every point of the fat classifying space is given by a string of composable arrows with
weights. -/
theorem exists_ofWeights_eq (p : fatClassifyingSpace C) :
    ∃ (n : ℕ) (F : ComposableArrows C n) (w : StdSimplex ℝ (Fin (n + 1))), ofWeights F w = p := by
  obtain ⟨n, F, t, rfl⟩ := fatRealization.ι_jointly_surjective _ p
  exact ⟨n.len, F, t.down, ofWeights_eq_ι F t.down⟩

/-- The map of fat classifying spaces induced by a functor applies the functor to the diagram. -/
@[simp]
theorem _root_.TauCeti.fatClassifyingSpaceMap_ofWeights {D : Type u} [Category.{v} D]
    [TopologicalSpace (Quiver.Total D)] (Φ : C ⥤ D) (hΦ : Continuous Φ.toPrefunctor.mapTotal)
    (G : I ⥤ C) (w : StdSimplex ℝ I) :
    fatClassifyingSpaceMap Φ hΦ (ofWeights G w) = ofWeights (G ⋙ Φ) w := by
  obtain ⟨k, f, w₀, hf, hw₀, rfl⟩ := w.exists_strictMono_map_eq
  rw [ofWeights_map_of_ne_zero _ hf hw₀, ofWeights_map_of_ne_zero _ hf hw₀]
  exact fatClassifyingSpaceMap_ι ..

end OfWeights

section Continuity

variable {I : Type*} [LinearOrder I]

/-- **Continuity of the point given by a varying weighted diagram.** It suffices that near `y₀` the
weights are supported on a fixed finite set `K` of indices, and that the weights at the indices in
`K` and the arrows of the diagrams between them are continuous at `y₀`. -/
theorem continuousAt_ofWeights {Y : Type*} [TopologicalSpace Y] {y₀ : Y} {G : Y → I ⥤ C}
    {w : Y → StdSimplex ℝ I} (K : Finset I) (hK : ∀ᶠ y in 𝓝 y₀, (w y).weights.support ⊆ K)
    (hw : ∀ i ∈ K, ContinuousAt (fun y ↦ (w y).weights i) y₀)
    (hG : ∀ i ∈ K, ∀ j ∈ K, ∀ hij : i ≤ j, ContinuousAt
      (fun y ↦ (⟨(G y).obj i, (G y).obj j, (G y).map (homOfLE hij)⟩ : Quiver.Total C)) y₀) :
    ContinuousAt (fun y ↦ ofWeights (G y) (w y)) y₀ := by
  obtain ⟨n, hn⟩ : ∃ n, K.card = n + 1 := Nat.exists_eq_add_one.2 <| Finset.card_pos.2 <|
    (w y₀).support_weights_nonempty.mono hK.self_of_nhds
  let e := K.orderEmbOfFin hn
  -- Near `y₀` the weights come from the simplex on an enumeration `e` of `K`.
  let w' (y : Y) : StdSimplex ℝ (Fin (n + 1)) := Function.invFun (StdSimplex.map e) (w y)
  have hw' : ∀ᶠ y in 𝓝 y₀, (w' y).map e = w y := by
    filter_upwards [hK] with y hy
    have hsupp : Set.BijOn e (e ⁻¹' ↑(w y).weights.support) ↑(w y).weights.support :=
      Set.bijOn_preimage_iff.2 ⟨e.injective.injOn, by
        rw [Finset.range_orderEmbOfFin]; exact Finset.coe_subset.2 hy⟩
    exact Function.invFun_eq ⟨StdSimplex.comap (w y) hsupp, StdSimplex.map_comap _ _⟩
  have hlift : ContinuousAt (fun y ↦ (fatRealization.ι
      (SemiSimplexCategory.toSimplexCategory.op ⋙ topologicalNerve C) ⦋n⦌ₛ
        (e.monotone.functor ⋙ G y, ⟨w' y⟩) : fatClassifyingSpace C)) y₀ := by
    refine ((fatRealization.ι (SemiSimplexCategory.toSimplexCategory.op ⋙ topologicalNerve C)
      ⦋n⦌ₛ).continuous.continuousAt).comp (ContinuousAt.prodMk ?_ ?_)
    · refine ComposableArrows.isEmbedding_totalArrowTuple.isInducing.continuousAt_iff.2
        (continuousAt_pi.2 fun p ↦ ?_)
      simp only [Function.comp_def, ComposableArrows.totalArrow_def]
      exact hG _ (K.orderEmbOfFin_mem hn p.1) _ (K.orderEmbOfFin_mem hn p.2.1)
        (e.monotone p.2.2.down)
    · refine continuous_uliftUp.continuousAt.comp ?_
      refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).isInducing.continuousAt_iff.2
        (continuousAt_pi.2 fun i ↦ ?_)
      refine (hw _ (K.orderEmbOfFin_mem hn i)).congr ?_
      filter_upwards [hw'] with y hy
      rw [← hy]
      exact StdSimplex.weights_map_apply_of_injective e.injective _ _
  refine hlift.congr ?_
  filter_upwards [hw'] with y hy
  rw [← hy, ofWeights_map _ e.strictMono]
  exact (ofWeights_eq_ι (e.monotone.functor ⋙ G y) (w' y)).symm

end Continuity

end TauCeti.fatClassifyingSpace
