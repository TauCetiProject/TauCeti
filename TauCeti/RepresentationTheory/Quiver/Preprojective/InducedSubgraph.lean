/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Finite
public import TauCeti.RepresentationTheory.Quiver.Preprojective.Isomorphism
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Signless
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Signless preprojective algebras of induced subgraphs

If `H` is the subgraph of a finite simple graph `G` induced on a set of vertices, killing the
vertices outside `H` and every arrow incident to them defines a surjective algebra homomorphism

```text
Π⁺(G) ⟶ Π⁺(H).
```

Here `Π⁺` denotes the signless preprojective algebra.  At a retained vertex, the signless
relation of `G` maps to the relation of `H`; at a deleted vertex it maps to zero.  Composing with
the graph-isomorphism equivalence `TauCeti.signlessPreprojectiveAlgebraEquiv` extends this
quotient map to any induced-subgraph embedding `f : G ↪g H`.  Consequently finite-dimensionality
descends from a graph to each of its induced subgraphs.  In particular, this reduction lets a
finite-dimensionality calculation for the exceptional diagram `E₈` supply the corresponding
results for `E₇` and `E₆` after deleting end vertices.

## Main definitions

* `TauCeti.signlessPreprojectiveInducedSubgraphHom`: the quotient map from the signless
  preprojective algebra of a graph to that of an induced subgraph.
* `TauCeti.signlessPreprojectiveEmbeddingHom`: the quotient map `Π⁺(H) →ₐ[k] Π⁺(G)` attached to an
  induced-subgraph embedding `f : G ↪g H`.

## Main results

* `TauCeti.signlessPreprojectiveInducedSubgraphHom_surjective` and
  `TauCeti.signlessPreprojectiveEmbeddingHom_surjective`: both restriction maps are surjective.
* `TauCeti.signlessPreprojectiveInducedSubgraphHom_mem_signlessPreprojectiveGrade`,
  `TauCeti.signlessPreprojectiveEmbeddingHom_mem_signlessPreprojectiveGrade`,
  `TauCeti.exists_mem_signlessPreprojectiveGrade_signlessPreprojectiveEmbeddingHom_eq`, and
  `TauCeti.map_signlessPreprojectiveGrade_signlessPreprojectiveEmbeddingHom`: the restriction maps
  preserve the path-length grading, and along `f : G ↪g H` the degree-`d` piece of `Π⁺(H)` maps
  onto the degree-`d` piece of `Π⁺(G)`.
* `TauCeti.signlessPreprojectiveEmbeddingHom_ofPath_toPath`,
  `TauCeti.signlessPreprojectiveEmbeddingHom_ofPath_toPath_eq_zero_of_notMem_range_left`,
  `TauCeti.signlessPreprojectiveEmbeddingHom_ofArrow_eq_zero_of_notMem_range_left`,
  `TauCeti.signlessPreprojectiveEmbeddingHom_ofPath_toPath_eq_zero_of_notMem_range_right`, and
  `TauCeti.signlessPreprojectiveEmbeddingHom_ofArrow_eq_zero_of_notMem_range_right`: evaluation of
  the embedding quotient on arrows inside and outside `Set.range f`.
* `TauCeti.moduleFinite_signlessPreprojectiveAlgebra_induce` and
  `TauCeti.moduleFinite_signlessPreprojectiveAlgebra_of_embedding`: finite generation over the
  coefficient ring descends along induced subgraphs and graph embeddings.

## References

See W. Crawley-Boevey, *Quiver algebras, weighted projective lines, and the Deligne--Simpson
problem*, Section 1, for the local presentation of preprojective algebras used here.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra DoubledQuiver

universe u v w

attribute [local instance] SimpleGraph.neighborSetFintypeOfFinite

section PathAlgebra

variable (k : Type w) [CommRing k] {V : Type u} [Finite V]
  (G : SimpleGraph V) (S : Set V)

private abbrev InducedAlgebra :=
  signlessPreprojectiveAlgebra k (DoubledQuiver (G.induce S))

omit [Finite V] in
private theorem inducedAdj {i j : V} (hi : i ∈ S) (hj : j ∈ S) (h : G.Adj i j) :
    (G.induce S).Adj ⟨i, hi⟩ ⟨j, hj⟩ :=
  SimpleGraph.induce_adj.mpr h

/-- The image of a vertex idempotent under restriction to an induced subgraph. -/
private noncomputable def inducedSubgraphVertex
    (v : DoubledQuiver G) : InducedAlgebra k G S :=
  by
    classical
    exact if hv : (vertexEquiv G).symm v ∈ S then
      signlessPreprojectiveMk k _
        (vertexIdempotent k (vertex (G.induce S) ⟨(vertexEquiv G).symm v, hv⟩))
    else 0

/-- The image of an arrow under restriction to an induced subgraph. -/
private noncomputable def inducedSubgraphArrow {a b : DoubledQuiver G}
    (e : a ⟶ b) : InducedAlgebra k G S :=
  by
    classical
    exact if ha : (vertexEquiv G).symm a ∈ S then
      if hb : (vertexEquiv G).symm b ∈ S then
        signlessPreprojectiveMk k _
          (ofArrow (arrow (G.induce S) (inducedAdj G S ha hb e.down)))
      else 0
    else 0

/-- The image of a path under restriction to an induced subgraph. -/
private noncomputable def inducedSubgraphPath :
    {a b : DoubledQuiver G} → Path a b → InducedAlgebra k G S
  | a, _, .nil => inducedSubgraphVertex k G S a
  | _, _, .cons p e => inducedSubgraphArrow k G S e * inducedSubgraphPath p

private theorem inducedSubgraphVertex_mul_inducedSubgraphArrow
    {a b : DoubledQuiver G} (e : a ⟶ b) :
    inducedSubgraphVertex k G S b * inducedSubgraphArrow k G S e =
      inducedSubgraphArrow k G S e := by
  classical
  simp only [inducedSubgraphVertex, inducedSubgraphArrow]
  split_ifs with ha hb hb'
  · rw [← map_mul, vertexIdempotent_mul_ofArrow_self]
  all_goals simp

private theorem inducedSubgraphArrow_mul_inducedSubgraphVertex
    {a b : DoubledQuiver G} (e : a ⟶ b) :
    inducedSubgraphArrow k G S e * inducedSubgraphVertex k G S a =
      inducedSubgraphArrow k G S e := by
  classical
  simp only [inducedSubgraphVertex, inducedSubgraphArrow]
  split_ifs
  · rw [← map_mul, ofArrow_mul_vertexIdempotent_self]
  all_goals simp

/-- The image of a path lies in the corner of its target vertex. -/
private theorem inducedSubgraphVertex_mul_inducedSubgraphPath
    {a b : DoubledQuiver G} (p : Path a b) :
    inducedSubgraphVertex k G S b * inducedSubgraphPath k G S p =
      inducedSubgraphPath k G S p := by
  cases p with
  | nil =>
      classical
      simp only [inducedSubgraphPath, inducedSubgraphVertex]
      split_ifs
      · rw [← map_mul, vertexIdempotent_mul_self]
      · simp
  | cons p e =>
      rw [inducedSubgraphPath, ← mul_assoc,
        inducedSubgraphVertex_mul_inducedSubgraphArrow]

/-- The image of a path lies in the corner of its source vertex. -/
private theorem inducedSubgraphPath_mul_inducedSubgraphVertex
    {a b : DoubledQuiver G} (p : Path a b) :
    inducedSubgraphPath k G S p * inducedSubgraphVertex k G S a =
      inducedSubgraphPath k G S p := by
  induction p with
  | nil =>
      classical
      simp only [inducedSubgraphPath, inducedSubgraphVertex]
      split_ifs
      · rw [← map_mul, vertexIdempotent_mul_self]
      · simp
  | cons p e ih => rw [inducedSubgraphPath, mul_assoc, ih]

/-- Concatenation of paths becomes multiplication, in later-factor-first order. -/
private theorem inducedSubgraphPath_comp {a b c : DoubledQuiver G}
    (p : Path a b) (q : Path c a) :
    inducedSubgraphPath k G S p * inducedSubgraphPath k G S q =
      inducedSubgraphPath k G S (q.comp p) := by
  induction p with
  | nil => rw [Path.comp_nil, inducedSubgraphPath,
      inducedSubgraphVertex_mul_inducedSubgraphPath]
  | cons p e ih =>
      rw [Path.comp_cons, inducedSubgraphPath, inducedSubgraphPath, mul_assoc, ih]

private theorem inducedSubgraphPath_zero {x y : Quiver.TotalPath (DoubledQuiver G)}
    (h : y.2.1 ≠ x.1) :
    inducedSubgraphPath k G S x.2.2 * inducedSubgraphPath k G S y.2.2 = 0 := by
  rw [← inducedSubgraphPath_mul_inducedSubgraphVertex k G S x.2.2,
    ← inducedSubgraphVertex_mul_inducedSubgraphPath k G S y.2.2, mul_assoc,
    ← mul_assoc (inducedSubgraphVertex k G S x.1)]
  classical
  simp only [inducedSubgraphVertex]
  split_ifs with hx hy
  · rw [← map_mul, vertexIdempotent_mul_vertexIdempotent_of_ne, map_zero, zero_mul, mul_zero]
    intro hxy
    have hsub := vertex_injective (G.induce S) hxy
    exact h ((vertexEquiv G).symm.injective (congrArg Subtype.val hsub).symm)
  all_goals simp

private theorem inducedSubgraphPath_one :
    letI := Fintype.ofFinite (DoubledQuiver G)
    ∑ v : DoubledQuiver G, inducedSubgraphPath k G S (Path.nil : Path v v) = 1 := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (DoubledQuiver G)
  simp only [inducedSubgraphPath]
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun v : V => v ∈ S)
    (fun v => inducedSubgraphVertex k G S (vertex G v))
  have hcompl : ∑ v : {v : V // ¬v ∈ S},
      inducedSubgraphVertex k G S (vertex G v) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    simp [inducedSubgraphVertex, v.property]
  rw [hcompl, add_zero] at hsum
  calc
    ∑ x : DoubledQuiver G, inducedSubgraphVertex k G S x =
        ∑ v : V, inducedSubgraphVertex k G S (vertex G v) :=
      by simpa only [vertexEquiv_apply] using
        ((vertexEquiv G).sum_comp (inducedSubgraphVertex k G S)).symm
    _ = ∑ v : S, inducedSubgraphVertex k G S (vertex G v) := hsum.symm
    _ = ∑ v : S, signlessPreprojectiveMk k _
          (vertexIdempotent k (vertex (G.induce S) v)) := by
      apply Finset.sum_congr rfl
      intro v _
      simp [inducedSubgraphVertex, v.property]
    _ = signlessPreprojectiveMk k _
          (∑ x : DoubledQuiver (G.induce S), vertexIdempotent k x) := by
      rw [← map_sum]
      congr 1
      simpa only [vertexEquiv_apply] using
        (vertexEquiv (G.induce S)).sum_comp (fun x => vertexIdempotent k x)
    _ = 1 := by rw [← one_def, map_one]

/-- The path-algebra map which kills vertices outside an induced subgraph and retains every path
entirely contained in it. -/
private noncomputable def inducedSubgraphPathAlgebraHom :
    pathAlgebra k (DoubledQuiver G) →ₐ[k] InducedAlgebra k G S :=
  liftAlgHom k (fun x => inducedSubgraphPath k G S x.2.2)
    (inducedSubgraphPath_comp k G S) (inducedSubgraphPath_zero k G S)
    (inducedSubgraphPath_one k G S)

open scoped Classical in
/-- Restriction sends an arrow with both endpoints retained to the corresponding arrow of the
induced graph. -/
private theorem inducedSubgraphPathAlgebraHom_ofArrow {i j : V} (h : G.Adj i j) :
    inducedSubgraphPathAlgebraHom k G S (ofArrow (arrow G h)) =
      if hi : i ∈ S then
        if hj : j ∈ S then
          signlessPreprojectiveMk k _
            (ofArrow (arrow (G.induce S) (inducedAdj G S hi hj h)))
        else 0
      else 0 := by
  classical
  rw [ofArrow_eq_ofPath, inducedSubgraphPathAlgebraHom, liftAlgHom_ofPath]
  rw [Hom.toPath, inducedSubgraphPath, inducedSubgraphPath,
    inducedSubgraphArrow_mul_inducedSubgraphVertex]
  simp only [inducedSubgraphArrow, vertexEquiv_symm_vertex]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp only [dite_eq_left hi, dite_eq_left hj]
      have hi' : (⟨(vertexEquiv G).symm (vertex G i), by simpa using hi⟩ : S) =
          ⟨i, hi⟩ := Subtype.ext (vertexEquiv_symm_vertex G i)
      have hj' : (⟨(vertexEquiv G).symm (vertex G j), by simpa using hj⟩ : S) =
          ⟨j, hj⟩ := Subtype.ext (vertexEquiv_symm_vertex G j)
      have hvi := congrArg (vertex (G.induce S)) hi'
      have hvj := congrArg (vertex (G.induce S)) hj'
      congr 3
      apply proof_irrel_heq
    · simp [hj]
  · simp [hi]

open scoped Classical in
/-- Restriction sends a retained backtrack to the corresponding backtrack and kills a backtrack
incident to a deleted vertex. -/
private theorem inducedSubgraphPathAlgebraHom_backtrackElem {i j : V} (h : G.Adj i j) :
    inducedSubgraphPathAlgebraHom k G S (backtrackElem G k h) =
      if hi : i ∈ S then
        if hj : j ∈ S then
          signlessPreprojectiveMk k _
            (backtrackElem (G.induce S) k
              (inducedAdj G S hi hj h))
        else 0
      else 0 := by
  classical
  rw [← ofArrow_symm_mul_ofArrow G k h, map_mul,
    inducedSubgraphPathAlgebraHom_ofArrow, inducedSubgraphPathAlgebraHom_ofArrow]
  split_ifs with hi hj
  · rw [← map_mul, ofArrow_symm_mul_ofArrow]
  all_goals simp

/-- The restricted backtrack elements at a vertex of `S` sum to zero. -/
private theorem sum_inducedSubgraphPathAlgebraHom_backtrackElem_eq_zero {v : V} (hv : v ∈ S)
    [Fintype (G.neighborSet v)] :
    ∑ w : G.neighborSet v,
      inducedSubgraphPathAlgebraHom k G S (backtrackElem G k w.property) = 0 := by
  classical
  let f : G.neighborSet v → InducedAlgebra k G S := fun w =>
    inducedSubgraphPathAlgebraHom k G S (backtrackElem G k w.property)
  have hsum := Fintype.sum_subtype_add_sum_subtype
    (fun w : G.neighborSet v => (w : V) ∈ S) f
  have hcompl : ∑ w : {w : G.neighborSet v // (w : V) ∉ S}, f w = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    simp only [f]
    rw [inducedSubgraphPathAlgebraHom_backtrackElem
      (k := k) (G := G) (S := S) w.val.property]
    simp [w.property]
  rw [hcompl, add_zero] at hsum
  rw [← hsum]
  calc
    ∑ w : {w : G.neighborSet v // (w : V) ∈ S}, f w =
        ∑ w : {w : G.neighborSet v // (w : V) ∈ S},
          signlessPreprojectiveMk k _
            (backtrackElem (G.induce S) k
              (inducedAdj G S hv w.property w.val.property)) := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [f]
      rw [inducedSubgraphPathAlgebraHom_backtrackElem
        (k := k) (G := G) (S := S) w.val.property]
      simp [hv, w.property]
    _ = ∑ w : (G.induce S).neighborSet ⟨v, hv⟩,
          signlessPreprojectiveMk k _ (backtrackElem (G.induce S) k w.property) := by
      let e : {w : G.neighborSet v // (w : V) ∈ S} ≃ (G.induce S).neighborSet ⟨v, hv⟩ :=
        (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ G.neighborSet v) (· ∈ S)).trans
          ((Equiv.subtypeEquivRight fun _ ↦ and_comm).trans
            (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) (G.Adj v ·)).symm)
      apply Fintype.sum_equiv e
      intro w
      rfl
    _ = 0 := by
      rw [← map_sum, ← signlessPreprojectiveRelator_vertex]
      rw [signlessPreprojectiveRelator_congr k (vertex (G.induce S) ⟨v, hv⟩)
        (DoubledQuiver.instFintypeStarVertex (G.induce S) ⟨v, hv⟩)
        (DoubledQuiver.instFintypeStar (G := G.induce S)
          (vertex (G.induce S) ⟨v, hv⟩))]
      exact signlessPreprojectiveMk_signlessPreprojectiveRelator k
        (vertex (G.induce S) ⟨v, hv⟩)

/-- The path-algebra restriction kills every signless relation. -/
private theorem inducedSubgraphPathAlgebraHom_signlessPreprojectiveRelator
    (v : DoubledQuiver G) :
    inducedSubgraphPathAlgebraHom k G S (signlessPreprojectiveRelator k v) = 0 := by
  classical
  obtain ⟨v, rfl⟩ := exists_eq_vertex G v
  rw [signlessPreprojectiveRelator_congr k (vertex G v) _ inferInstance,
    signlessPreprojectiveRelator_vertex, map_sum]
  by_cases hv : v ∈ S
  · exact sum_inducedSubgraphPathAlgebraHom_backtrackElem_eq_zero k G S hv
  · apply Finset.sum_eq_zero
    intro w _
    rw [inducedSubgraphPathAlgebraHom_backtrackElem
      (k := k) (G := G) (S := S) w.property]
    simp [hv]

private theorem inducedSubgraphPath_mem_signlessPreprojectiveGrade
    {a b : DoubledQuiver G} (p : Path a b) :
    inducedSubgraphPath k G S p ∈
      signlessPreprojectiveGrade k (DoubledQuiver (G.induce S)) p.length := by
  induction p with
  | nil =>
      classical
      simp only [inducedSubgraphPath, inducedSubgraphVertex, Path.length_nil]
      split_ifs with hv
      · exact signlessPreprojectiveMk_mem_grade k _ (vertexIdempotent_mem_grade_zero _)
      · exact zero_mem _
  | cons p e ih =>
      have he : inducedSubgraphArrow k G S e ∈
          signlessPreprojectiveGrade k (DoubledQuiver (G.induce S)) 1 := by
        classical
        simp only [inducedSubgraphArrow]
        split_ifs
        · exact signlessPreprojectiveMk_mem_grade k _ (ofArrow_mem_grade_one _)
        all_goals exact zero_mem _
      simpa only [inducedSubgraphPath, Path.length_cons, add_comm 1 p.length] using
        mul_mem_signlessPreprojectiveGrade k _ he ih

private theorem inducedSubgraphPathAlgebraHom_surjective_ofPath
    {a b : DoubledQuiver (G.induce S)} (p : Path a b) :
    ∃ x ∈ grade k (DoubledQuiver G) p.length, inducedSubgraphPathAlgebraHom k G S x =
      signlessPreprojectiveMk k _ (ofPath ⟨a, b, p⟩) := by
  induction p with
  | nil =>
      obtain ⟨v, rfl⟩ := exists_eq_vertex (G.induce S) a
      refine ⟨vertexIdempotent k (vertex G v.val), vertexIdempotent_mem_grade_zero _, ?_⟩
      rw [vertexIdempotent_eq_ofPath, inducedSubgraphPathAlgebraHom, liftAlgHom_ofPath]
      simp only [inducedSubgraphPath, inducedSubgraphVertex, vertexEquiv_symm_vertex]
      split_ifs with hv
      · rw [vertexIdempotent_eq_ofPath]
      · rw [vertexEquiv_symm_vertex] at hv
        exact (hv v.property).elim
  | @cons b c p e ih =>
      obtain ⟨i, rfl⟩ := exists_eq_vertex (G.induce S) b
      obtain ⟨j, rfl⟩ := exists_eq_vertex (G.induce S) c
      obtain ⟨x, hxgrade, hx⟩ := ih
      let h : G.Adj i.val j.val := by
        have he := e.down
        rw [vertexEquiv_symm_vertex, vertexEquiv_symm_vertex] at he
        exact SimpleGraph.induce_adj.mp he
      have hgrade : ofArrow (arrow G h) * x ∈ grade k (DoubledQuiver G) (p.cons e).length := by
        simpa only [Path.length_cons, add_comm 1 p.length] using
          grade_mul_grade_le 1 p.length (Submodule.mul_mem_mul (ofArrow_mem_grade_one _) hxgrade)
      refine ⟨ofArrow (arrow G h) * x, hgrade, ?_⟩
      rw [map_mul, inducedSubgraphPathAlgebraHom_ofArrow, dite_eq_left i.property,
        dite_eq_left j.property, hx]
      have he : arrow (G.induce S) (inducedAdj G S i.property j.property h) = e :=
        Subsingleton.elim _ _
      rw [he, ← map_mul, ofArrow_mul_ofPath]

/-- Every element of the induced graph's signless algebra is in the image of the path-algebra
restriction. -/
private theorem inducedSubgraphPathAlgebraHom_surjective :
    Function.Surjective (inducedSubgraphPathAlgebraHom k G S) := by
  intro y
  obtain ⟨z, rfl⟩ := signlessPreprojectiveMk_surjective k _ y
  induction z using PathAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
      obtain ⟨x, hx⟩ := hx
      obtain ⟨y, hy⟩ := hy
      exact ⟨x + y, by simp [hx, hy]⟩
  | single x c =>
      obtain ⟨a, b, p⟩ := x
      obtain ⟨x, -, hx⟩ := inducedSubgraphPathAlgebraHom_surjective_ofPath k G S p
      exact ⟨c • x, by simp only [map_smul, hx, single_eq_smul_ofPath]⟩

/-- The surjective algebra homomorphism from the signless preprojective algebra of a finite graph
to that of an induced subgraph, obtained by killing the omitted vertices and all incident
arrows. -/
noncomputable def signlessPreprojectiveInducedSubgraphHom :
    signlessPreprojectiveAlgebra k (DoubledQuiver G) →ₐ[k]
      signlessPreprojectiveAlgebra k (DoubledQuiver (G.induce S)) :=
  signlessPreprojectiveLift (inducedSubgraphPathAlgebraHom k G S)
    (inducedSubgraphPathAlgebraHom_signlessPreprojectiveRelator k G S)

open scoped Classical in
/-- The induced-subgraph homomorphism retains a vertex idempotent exactly when its vertex belongs
to the inducing set. -/
@[simp]
theorem signlessPreprojectiveInducedSubgraphHom_vertexIdempotent (i : V) :
    signlessPreprojectiveInducedSubgraphHom k G S
        (signlessPreprojectiveMk k _ (vertexIdempotent k (vertex G i))) =
      if hi : i ∈ S then
        signlessPreprojectiveMk k _
          (vertexIdempotent k (vertex (G.induce S) ⟨i, hi⟩))
      else 0 := by
  classical
  rw [signlessPreprojectiveInducedSubgraphHom,
    signlessPreprojectiveLift_signlessPreprojectiveMk, vertexIdempotent_eq_ofPath,
    inducedSubgraphPathAlgebraHom, liftAlgHom_ofPath]
  simp only [inducedSubgraphPath, inducedSubgraphVertex, vertexEquiv_symm_vertex]

open scoped Classical in
/-- The induced-subgraph homomorphism retains an arrow exactly when both endpoints belong to the
inducing set. -/
theorem signlessPreprojectiveInducedSubgraphHom_ofArrow {i j : V} (h : G.Adj i j) :
    signlessPreprojectiveInducedSubgraphHom k G S
        (signlessPreprojectiveMk k _ (ofArrow (arrow G h))) =
      if hi : i ∈ S then
        if hj : j ∈ S then
          signlessPreprojectiveMk k _
            (ofArrow (arrow (G.induce S) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
              (SimpleGraph.induce_adj.mpr h)))
        else 0
      else 0 := by
  rw [signlessPreprojectiveInducedSubgraphHom,
    signlessPreprojectiveLift_signlessPreprojectiveMk,
    inducedSubgraphPathAlgebraHom_ofArrow]

/-- The induced-subgraph homomorphism preserves each path-length graded piece. -/
theorem signlessPreprojectiveInducedSubgraphHom_mem_signlessPreprojectiveGrade
    {d : ℕ} {x : signlessPreprojectiveAlgebra k (DoubledQuiver G)}
    (hx : x ∈ signlessPreprojectiveGrade k (DoubledQuiver G) d) :
    signlessPreprojectiveInducedSubgraphHom k G S x ∈
      signlessPreprojectiveGrade k (DoubledQuiver (G.induce S)) d := by
  obtain ⟨y, hy, rfl⟩ := (mem_signlessPreprojectiveGrade_iff k _).1 hx
  rw [signlessPreprojectiveInducedSubgraphHom, signlessPreprojectiveLift_signlessPreprojectiveMk]
  rw [grade_eq_span_range] at hy
  refine (Submodule.span_le
    (p := (signlessPreprojectiveGrade k (DoubledQuiver (G.induce S)) d).comap
      (inducedSubgraphPathAlgebraHom k G S).toLinearMap)).2 ?_ hy
  rintro _ ⟨⟨⟨a, b, p⟩, rfl⟩, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply]
  rw [inducedSubgraphPathAlgebraHom, liftAlgHom_ofPath]
  exact inducedSubgraphPath_mem_signlessPreprojectiveGrade k G S p

/-- **The induced-subgraph homomorphism is graded-surjective**: the image of the degree-`d` graded
piece of `Π⁺(G)` is the degree-`d` graded piece of `Π⁺(G.induce S)`. -/
theorem signlessPreprojectiveGrade_map_signlessPreprojectiveInducedSubgraphHom (d : ℕ) :
    (signlessPreprojectiveGrade k (DoubledQuiver G) d).map
        (signlessPreprojectiveInducedSubgraphHom k G S).toLinearMap =
      signlessPreprojectiveGrade k (DoubledQuiver (G.induce S)) d := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ =>
    signlessPreprojectiveInducedSubgraphHom_mem_signlessPreprojectiveGrade k G S) ?_
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (mem_signlessPreprojectiveGrade_iff k _).1 hy
  rw [grade_eq_span_range] at hz
  refine (Submodule.span_le
    (p := ((signlessPreprojectiveGrade k (DoubledQuiver G) d).map
      (signlessPreprojectiveInducedSubgraphHom k G S).toLinearMap).comap
        (signlessPreprojectiveMk k _).toLinearMap)).2 ?_ hz
  rintro _ ⟨⟨⟨a, b, p⟩, rfl⟩, rfl⟩
  obtain ⟨x, hxgrade, hx⟩ := inducedSubgraphPathAlgebraHom_surjective_ofPath k G S p
  simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_map, AlgHom.toLinearMap_apply]
  refine ⟨signlessPreprojectiveMk k _ x, signlessPreprojectiveMk_mem_grade k _ hxgrade, ?_⟩
  rw [signlessPreprojectiveInducedSubgraphHom, signlessPreprojectiveLift_signlessPreprojectiveMk,
    hx]

/-- The homomorphism from a signless preprojective algebra onto the algebra of an induced
subgraph is surjective. -/
theorem signlessPreprojectiveInducedSubgraphHom_surjective :
    Function.Surjective (signlessPreprojectiveInducedSubgraphHom k G S) := by
  intro y
  obtain ⟨x, hx⟩ := inducedSubgraphPathAlgebraHom_surjective k G S y
  refine ⟨signlessPreprojectiveMk k _ x, ?_⟩
  rw [signlessPreprojectiveInducedSubgraphHom,
    signlessPreprojectiveLift_signlessPreprojectiveMk, hx]

/-- If the signless preprojective algebra of a finite graph is finite as a module, then so is the
signless preprojective algebra of every induced subgraph. -/
theorem moduleFinite_signlessPreprojectiveAlgebra_induce
    [Module.Finite k (signlessPreprojectiveAlgebra k (DoubledQuiver G))] :
    Module.Finite k (signlessPreprojectiveAlgebra k (DoubledQuiver (G.induce S))) :=
  Module.Finite.of_surjective
    (signlessPreprojectiveInducedSubgraphHom k G S).toLinearMap
    (signlessPreprojectiveInducedSubgraphHom_surjective k G S)

end PathAlgebra

section Embedding

variable (k : Type w) [CommRing k] {V : Type u} {W : Type v} [Finite V] [Finite W]
  {G : SimpleGraph V} {H : SimpleGraph W} [∀ i, Fintype (G.neighborSet i)]

/-- The surjective algebra homomorphism from the signless preprojective algebra of a finite graph
`H` to that of an embedded induced subgraph `G`, obtained by restricting to `Set.range f` and
identifying it with `G` along `f.isoInduceRange.symm`. -/
noncomputable def signlessPreprojectiveEmbeddingHom (f : G ↪g H) :
    signlessPreprojectiveAlgebra k (DoubledQuiver H) →ₐ[k]
      signlessPreprojectiveAlgebra k (DoubledQuiver G) :=
  (signlessPreprojectiveAlgebraEquiv k f.isoInduceRange.symm).toAlgHom.comp
    (signlessPreprojectiveInducedSubgraphHom k H (Set.range f))

/-- The induced-embedding homomorphism sends the idempotent at `f i` to the idempotent at `i`. -/
@[simp]
theorem signlessPreprojectiveEmbeddingHom_vertexIdempotent (f : G ↪g H) (i : V) :
    signlessPreprojectiveEmbeddingHom k f
        (signlessPreprojectiveMk k _ (vertexIdempotent k (vertex H (f i)))) =
      signlessPreprojectiveMk k _ (vertexIdempotent k (vertex G i)) := by
  classical
  have hi : f i ∈ Set.range f := ⟨i, rfl⟩
  apply (signlessPreprojectiveAlgebraEquiv k f.isoInduceRange).injective
  simp only [signlessPreprojectiveEmbeddingHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    ← signlessPreprojectiveAlgebraEquiv_symm, AlgEquiv.apply_symm_apply,
    signlessPreprojectiveInducedSubgraphHom_vertexIdempotent, dite_eq_left hi,
    signlessPreprojectiveAlgebraEquiv_signlessPreprojectiveMk, pathAlgebraEquiv_vertexIdempotent,
    SimpleGraph.Embedding.isoInduceRange_apply]

/-- The induced-embedding homomorphism kills every vertex idempotent outside `Set.range f`. -/
@[simp]
theorem signlessPreprojectiveEmbeddingHom_vertexIdempotent_of_notMem (f : G ↪g H) {w : W}
    (hw : w ∉ Set.range f) :
    signlessPreprojectiveEmbeddingHom k f
        (signlessPreprojectiveMk k _ (vertexIdempotent k (vertex H w))) = 0 := by
  simp [signlessPreprojectiveEmbeddingHom, hw]

/-- The induced-embedding homomorphism sends the doubled arrow along an image edge of `f` to the
corresponding doubled arrow of `G`. Deliberately not a `simp` lemma, since
`TauCeti.PathAlgebra.ofArrow_eq_ofPath` already rewrites its left-hand side. -/
theorem signlessPreprojectiveEmbeddingHom_ofArrow (f : G ↪g H) {i j : V} (h : G.Adj i j) :
    signlessPreprojectiveEmbeddingHom k f
        (signlessPreprojectiveMk k _ (ofArrow (arrow H (f.map_adj_iff.mpr h)))) =
      signlessPreprojectiveMk k _ (ofArrow (arrow G h)) := by
  classical
  have hi : f i ∈ Set.range f := ⟨i, rfl⟩
  have hj : f j ∈ Set.range f := ⟨j, rfl⟩
  apply (signlessPreprojectiveAlgebraEquiv k f.isoInduceRange).injective
  simp only [signlessPreprojectiveEmbeddingHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    ← signlessPreprojectiveAlgebraEquiv_symm, AlgEquiv.apply_symm_apply,
    signlessPreprojectiveInducedSubgraphHom_ofArrow, dite_eq_left hi, dite_eq_left hj,
    signlessPreprojectiveAlgebraEquiv_signlessPreprojectiveMk, pathAlgebraEquiv_ofArrow]
  have hui : f.isoInduceRange i = ⟨f i, hi⟩ := f.isoInduceRange_apply i
  have huj : f.isoInduceRange j = ⟨f j, hj⟩ := f.isoInduceRange_apply j
  generalize h' : f.isoInduceRange.map_adj_iff.mpr h = h''
  clear h'
  revert h''
  rw [hui, huj]
  intro _
  congr 2

/-- The embedding homomorphism sends the length-one path of an arrow `f i ⟶ f j` to the
length-one path of `i ⟶ j`. This is the simp-normal form of
`signlessPreprojectiveEmbeddingHom_ofArrow`. -/
@[simp]
theorem signlessPreprojectiveEmbeddingHom_ofPath_toPath (f : G ↪g H) {i j : V}
    (h : H.Adj (f i) (f j)) :
    signlessPreprojectiveEmbeddingHom k f
        (signlessPreprojectiveMk k _
          (ofPath ⟨vertex H (f i), vertex H (f j), (arrow H h).toPath⟩)) =
      signlessPreprojectiveMk k _
        (ofPath ⟨vertex G i, vertex G j, (arrow G (f.map_adj_iff.mp h)).toPath⟩) := by
  rw [← ofArrow_eq_ofPath, ← ofArrow_eq_ofPath]
  exact signlessPreprojectiveEmbeddingHom_ofArrow k f (f.map_adj_iff.mp h)

/-- The embedding homomorphism kills the length-one path of an arrow whose source lies outside
`Set.range f`. This is the simp-normal form of
`signlessPreprojectiveEmbeddingHom_ofArrow_eq_zero_of_notMem_range_left`. -/
@[simp]
theorem signlessPreprojectiveEmbeddingHom_ofPath_toPath_eq_zero_of_notMem_range_left
    (f : G ↪g H) {u v : W} (h : H.Adj u v) (hu : u ∉ Set.range f) :
    signlessPreprojectiveEmbeddingHom k f
        (signlessPreprojectiveMk k _
          (ofPath ⟨vertex H u, vertex H v, (arrow H h).toPath⟩)) = 0 := by
  classical
  rw [← ofArrow_eq_ofPath, signlessPreprojectiveEmbeddingHom, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, signlessPreprojectiveInducedSubgraphHom_ofArrow, dite_eq_right hu,
    map_zero]

/-- The embedding homomorphism kills an arrow whose source lies outside `Set.range f`. This is not
a simp lemma: `ofArrow` is not in simp-normal form, and
`signlessPreprojectiveEmbeddingHom_ofPath_toPath_eq_zero_of_notMem_range_left` covers its normal
form. -/
theorem signlessPreprojectiveEmbeddingHom_ofArrow_eq_zero_of_notMem_range_left
    (f : G ↪g H) {u v : W} (h : H.Adj u v) (hu : u ∉ Set.range f) :
    signlessPreprojectiveEmbeddingHom k f
        (signlessPreprojectiveMk k _ (ofArrow (arrow H h))) = 0 := by
  rw [ofArrow_eq_ofPath,
    signlessPreprojectiveEmbeddingHom_ofPath_toPath_eq_zero_of_notMem_range_left k f h hu]

/-- The embedding homomorphism kills the length-one path of an arrow whose target lies outside
`Set.range f`. This is the simp-normal form of
`signlessPreprojectiveEmbeddingHom_ofArrow_eq_zero_of_notMem_range_right`. -/
@[simp]
theorem signlessPreprojectiveEmbeddingHom_ofPath_toPath_eq_zero_of_notMem_range_right
    (f : G ↪g H) {u v : W} (h : H.Adj u v) (hv : v ∉ Set.range f) :
    signlessPreprojectiveEmbeddingHom k f
        (signlessPreprojectiveMk k _
          (ofPath ⟨vertex H u, vertex H v, (arrow H h).toPath⟩)) = 0 := by
  classical
  rw [← ofArrow_eq_ofPath, signlessPreprojectiveEmbeddingHom, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, signlessPreprojectiveInducedSubgraphHom_ofArrow]
  by_cases hu : u ∈ Set.range f
  · rw [dite_eq_left hu, dite_eq_right hv, map_zero]
  · rw [dite_eq_right hu, map_zero]

/-- The embedding homomorphism kills an arrow whose target lies outside `Set.range f`. This is not
a simp lemma: `ofArrow` is not in simp-normal form, and
`signlessPreprojectiveEmbeddingHom_ofPath_toPath_eq_zero_of_notMem_range_right` covers its normal
form. -/
theorem signlessPreprojectiveEmbeddingHom_ofArrow_eq_zero_of_notMem_range_right
    (f : G ↪g H) {u v : W} (h : H.Adj u v) (hv : v ∉ Set.range f) :
    signlessPreprojectiveEmbeddingHom k f
        (signlessPreprojectiveMk k _ (ofArrow (arrow H h))) = 0 := by
  rw [ofArrow_eq_ofPath,
    signlessPreprojectiveEmbeddingHom_ofPath_toPath_eq_zero_of_notMem_range_right k f h hv]

/-- Pushing a basis path of `DoubledQuiver G` forward along `f.toHom` and restricting along
`signlessPreprojectiveEmbeddingHom k f` recovers its class in `Π⁺(G)`. -/
@[simp]
theorem signlessPreprojectiveEmbeddingHom_ofPath_mapTotalPath (f : G ↪g H)
    (x : Quiver.TotalPath (DoubledQuiver G)) :
    signlessPreprojectiveEmbeddingHom k f
        (signlessPreprojectiveMk k _ (ofPath ((DoubledQuiver.map f.toHom).mapTotalPath x))) =
      signlessPreprojectiveMk k _ (ofPath x) := by
  obtain ⟨a, b, p⟩ := x
  induction p with
  | nil =>
    obtain ⟨i, rfl⟩ := exists_eq_vertex G a
    rw [Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_nil, map_obj,
      ← vertexIdempotent_eq_ofPath, ← vertexIdempotent_eq_ofPath]
    exact signlessPreprojectiveEmbeddingHom_vertexIdempotent k f i
  | @cons b c q e ih =>
    obtain ⟨i, rfl⟩ := exists_eq_vertex G b
    obtain ⟨j, rfl⟩ := exists_eq_vertex G c
    have h : G.Adj i j := (nonempty_hom_iff G).1 ⟨e⟩
    have he : e = arrow G h := Subsingleton.elim _ _
    subst he
    rw [Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_cons, ← ofArrow_mul_ofPath,
      map_arrow, PathAlgebra.ofArrow_homOfEq, ← Prefunctor.mapTotalPath_mk,
      map_mul, map_mul, ih, ← ofArrow_mul_ofPath, map_mul]
    congr 1
    exact signlessPreprojectiveEmbeddingHom_ofArrow k f h

/-- The restriction homomorphism attached to an induced-subgraph embedding is surjective. -/
theorem signlessPreprojectiveEmbeddingHom_surjective (f : G ↪g H) :
    Function.Surjective (signlessPreprojectiveEmbeddingHom k f) :=
  (signlessPreprojectiveAlgebraEquiv k f.isoInduceRange.symm).surjective.comp
    (signlessPreprojectiveInducedSubgraphHom_surjective k H (Set.range f))

/-- The restriction homomorphism attached to an induced-subgraph embedding `f : G ↪g H` preserves
the path-length grading of the signless preprojective algebra. -/
theorem signlessPreprojectiveEmbeddingHom_mem_signlessPreprojectiveGrade (f : G ↪g H) {d : ℕ}
    {x : signlessPreprojectiveAlgebra k (DoubledQuiver H)}
    (hx : x ∈ signlessPreprojectiveGrade k (DoubledQuiver H) d) :
    signlessPreprojectiveEmbeddingHom k f x ∈ signlessPreprojectiveGrade k (DoubledQuiver G) d := by
  rw [signlessPreprojectiveEmbeddingHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    signlessPreprojectiveAlgebraEquiv_mem_signlessPreprojectiveGrade_iff]
  exact signlessPreprojectiveInducedSubgraphHom_mem_signlessPreprojectiveGrade k H (Set.range f) hx

/-- Every homogeneous element of degree `d` in `Π⁺(G)` lifts along `f : G ↪g H` to a homogeneous
element of the same degree `d` in `Π⁺(H)`. -/
theorem exists_mem_signlessPreprojectiveGrade_signlessPreprojectiveEmbeddingHom_eq
    (f : G ↪g H) {d : ℕ} {x : signlessPreprojectiveAlgebra k (DoubledQuiver G)}
    (hx : x ∈ signlessPreprojectiveGrade k (DoubledQuiver G) d) :
    ∃ z ∈ signlessPreprojectiveGrade k (DoubledQuiver H) d,
      signlessPreprojectiveEmbeddingHom k f z = x := by
  obtain ⟨y, hy, rfl⟩ := (mem_signlessPreprojectiveGrade_iff k (DoubledQuiver G)).mp hx
  clear hx
  rw [grade_eq_span_range] at hy
  induction hy using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨p, rfl⟩ := hmem
    refine ⟨signlessPreprojectiveMk k _ (ofPath ((DoubledQuiver.map f.toHom).mapTotalPath p.val)),
      signlessPreprojectiveMk_mem_grade k _ (ofPath_mem_grade_of_length ?_),
      signlessPreprojectiveEmbeddingHom_ofPath_mapTotalPath k f p.val⟩
    rw [Prefunctor.length_mapTotalPath]
    exact p.property
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨zu, hzu, hfu⟩ := hu
    obtain ⟨zv, hzv, hfv⟩ := hv
    exact ⟨zu + zv, add_mem hzu hzv, by rw [map_add, map_add, hfu, hfv]⟩
  | smul c u _ hu =>
    obtain ⟨zu, hzu, hfu⟩ := hu
    exact ⟨c • zu, Submodule.smul_mem _ c hzu, by rw [map_smul, map_smul, hfu]⟩

/-- The restriction homomorphism attached to an induced-subgraph embedding `f : G ↪g H` maps each
degree-`d` piece of `Π⁺(H)` onto the degree-`d` piece of `Π⁺(G)`. -/
theorem map_signlessPreprojectiveGrade_signlessPreprojectiveEmbeddingHom (f : G ↪g H) (d : ℕ) :
    (signlessPreprojectiveGrade k (DoubledQuiver H) d).map
        (signlessPreprojectiveEmbeddingHom k f).toLinearMap =
      signlessPreprojectiveGrade k (DoubledQuiver G) d := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact signlessPreprojectiveEmbeddingHom_mem_signlessPreprojectiveGrade k f hz
  · obtain ⟨z, hz, rfl⟩ :=
      exists_mem_signlessPreprojectiveGrade_signlessPreprojectiveEmbeddingHom_eq k f hx
    exact ⟨z, hz, rfl⟩

/-- Finite generation over the coefficient ring descends along any induced-subgraph embedding
`f : G ↪g H`. -/
theorem moduleFinite_signlessPreprojectiveAlgebra_of_embedding (f : G ↪g H)
    [Module.Finite k (signlessPreprojectiveAlgebra k (DoubledQuiver H))] :
    Module.Finite k (signlessPreprojectiveAlgebra k (DoubledQuiver G)) :=
  Module.Finite.of_surjective
    (signlessPreprojectiveEmbeddingHom k f).toLinearMap
    (signlessPreprojectiveEmbeddingHom_surjective k f)

end Embedding

end TauCeti
