/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.MappingSpace.Lifts
import TauCeti.Topology.Homotopy.SerreFibration.Simplex
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
import TauCeti.Topology.MappingSpace.Contractible

/-!
# Mapping spaces of a Serre fibration out of a simplex

Let `p : E ⟶ B` be a continuous map and `K` a space. Postcomposition with `p` is a map
`C(K, E) ⟶ C(K, B)` of mapping spaces with the compact-open topology, whose fibre over `g` is the
space of lifts of `g` along `p`, that is, of sections of the base change of `p` along `g`.

When `K` is locally compact, currying shows that postcomposition with `p` has the homotopy lifting
property with respect to `A` as soon as `p` has it with respect to `A × K`
(`TauCeti.HasHomotopyLiftingProperty.postcomp`). A Serre fibration has the homotopy lifting
property with respect to the product of a cube with a simplex
(`TauCeti.TopCat.hasHomotopyLiftingProperty_cube_prod_stdSimplex`), so if `p` is a Serre
fibration, postcomposition with `p` is a Serre fibration on the mapping spaces out of every
topological simplex (`TauCeti.TopCat.mem_serreFibrations_mappingSpace_map`).

Evaluation at a point `v` of `K` maps the space of lifts of `g` to the fibre of `p` over `g v`
(`TopCat.Hom.liftEval`). It is the map on fibres of a map of fibrations, evaluation
`C(K, E) ⟶ E` over evaluation `C(K, B) ⟶ B` (`TopCat.Hom.commSq_mappingSpaceEval`). When `K` is
contractible, both evaluations are homotopy equivalences
(`TauCeti.mappingSpaceEvalHomotopyEquiv`). So for a singular simplex `g` of the base of
a Serre fibration, the space of lifts of `g` is weakly equivalent, by evaluation at any point of the
simplex, to the fibre over the image of that point
(`TauCeti.TopCat.isWeakHomotopyEquivalence_liftEval`).

## References

* A. Hatcher, *Algebraic Topology*, Section 4.2 (the homotopy lifting property) and the Appendix,
  Proposition A.14 (the exponential law).
* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178, which uses the
  lifts of singular simplices of the base to construct the Serre spectral sequence.
-/

public section

noncomputable section

open CategoryTheory

universe u

/-! ### Mapping spaces of a Serre fibration out of a simplex -/

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B}

/-- Postcomposition preserves Serre fibrations on mapping spaces out of any space
homeomorphic to a finite simplex. -/
theorem mem_serreFibrations_mappingSpace_map_of_homeomorph (hp : serreFibrations p)
    {K : _root_.TopCat.{u}} {ι : Type*} [Finite ι]
    (e : K ≃ₜ Convexity.StdSimplex ℝ ι) :
    serreFibrations ((_root_.TopCat.mappingSpace K).map p) := by
  have : LocallyCompactSpace K := e.isOpenEmbedding.locallyCompactSpace
  refine mem_serreFibrations_iff_cube.2 fun m ↦ ?_
  have hmap : ⇑((_root_.TopCat.mappingSpace K).map p) =
      p.hom.comp :=
    funext (_root_.TopCat.mappingSpace_map_hom_apply _ p)
  rw [hmap]
  exact ((hasHomotopyLiftingProperty_cube_prod_stdSimplex hp m ι).of_homeomorph
    ((Homeomorph.refl _).prodCongr e)).postcomp

/-- **Mapping spaces out of a simplex preserve Serre fibrations.** For a Serre fibration `p : E ⟶ B`
and a topological simplex `Δⁿ`, postcomposition with `p` is a Serre fibration
`C(Δⁿ, E) ⟶ C(Δⁿ, B)`. -/
theorem mem_serreFibrations_mappingSpace_map (hp : serreFibrations p) (n : SimplexCategory) :
    serreFibrations ((_root_.TopCat.mappingSpace (SimplexCategory.toTop.{u}.obj n)).map p) := by
  -- By definition `toTop.obj n` is `uliftFunctor.obj (toTop₀.obj n)`, and the carrier of
  -- `toTop₀.obj n` is `StdSimplex ℝ (Fin (n.len + 1))`.
  let e : SimplexCategory.toTop.{u}.obj n ≃ₜ Convexity.StdSimplex ℝ (Fin (n.len + 1)) :=
    (SimplexCategory.toTop₀.obj n).uliftFunctorObjHomeo.symm
  exact mem_serreFibrations_mappingSpace_map_of_homeomorph hp e

/-! ### Evaluation of the lifts of a simplex -/

private lemma const_naturality (K : _root_.TopCat.{u}) (p : E ⟶ B) :
    TopCat.ofHom ContinuousMap.const' ≫ (_root_.TopCat.mappingSpace K).map p =
      p ≫ TopCat.ofHom ContinuousMap.const' := by
  apply TopCat.ext
  intro x
  -- The object of mappingSpace is the space of continuous maps, and const' sends x to const K x.
  exact (_root_.TopCat.mappingSpace_map_hom_apply K p (ContinuousMap.const K x)).trans
    (ContinuousMap.comp_const p.hom x)

/-- If postcomposition by `p` on maps out of a contractible space is a Serre fibration,
evaluation identifies the two fibres up to weak equivalence. -/
theorem isWeakHomotopyEquivalence_liftEval_of_serreFibrations
    {K : _root_.TopCat.{u}} [ContractibleSpace K]
    (hmap : serreFibrations ((_root_.TopCat.mappingSpace K).map p))
    (g : C(K, B)) {v : K} {b : B} (h : g v = b) :
    (p.liftEval g h).hom.IsWeakHomotopyEquivalence := by
  -- Constant maps split evaluation at v, so p is a retract of postcomposition by p.
  have hp : serreFibrations p := by
    refine MorphismProperty.of_retract ?_ hmap
    refine ⟨Arrow.homMk (TopCat.ofHom ContinuousMap.const') (TopCat.ofHom ContinuousMap.const')
      (const_naturality K p), Arrow.homMk _ _ (p.commSq_mappingSpaceEval v).w, ?_⟩
    exact Arrow.hom_ext _ _ (TopCat.hom_ext (mappingSpaceEval_comp_const' (X := E) v))
      (TopCat.hom_ext (mappingSpaceEval_comp_const' (X := B) v))
  obtain rfl : mappingSpaceEval v g = b := (mappingSpaceEval_apply v g).trans h
  have := isWeakHomotopyEquivalence_fiberMap hmap hp
    (p.commSq_mappingSpaceEval v)
    (isWeakHomotopyEquivalence_mappingSpaceEval v) (isWeakHomotopyEquivalence_mappingSpaceEval v) g
  exact p.fiberMap_mappingSpaceEval g v ▸ this

/-- **The lifts of a simplex along a Serre fibration.** For a Serre fibration `p` and a map
`g : Δⁿ → B`, evaluation at a point `v` of `Δⁿ` is a weak homotopy equivalence from the space of
lifts of `g` along `p` to the fibre of `p` over `g v`. -/
theorem isWeakHomotopyEquivalence_liftEval (hp : serreFibrations p) {n : SimplexCategory}
    (g : C(SimplexCategory.toTop.{u}.obj n, B)) {v : SimplexCategory.toTop.{u}.obj n} {b : B}
    (h : g v = b) : (p.liftEval g h).hom.IsWeakHomotopyEquivalence :=
  isWeakHomotopyEquivalence_liftEval_of_serreFibrations
    (mem_serreFibrations_mappingSpace_map hp n) g h

end TauCeti.TopCat
