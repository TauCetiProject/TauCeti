/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Reorient
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Embedding
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Reflection
public import TauCeti.RepresentationTheory.Quiver.Reflection.Forest

/-!
# Finite representation type of a forest does not depend on the orientation

A sink reflection preserves finite representation type
(`TauCeti.isFiniteRepType_reflectList_iff`). When the underlying simple graph is a forest,
sink reflections connect any two orientations of the same finite multigraph
(`Quiver.exists_isSinkAdmissible_reflectList_equiv`). Thus the orientation does not affect
finite representation type (`Quiver.isFiniteRepType_iff_of_isAcyclic_underlyingGraph`).
In each orientation, loops are excluded and all arrows over a given edge must point the same
way. A simple forest has just one arrow per edge, so we can reverse any subset of its arrows
without changing finite representation type (`TauCeti.isFiniteRepType_reorient_iff`).

The two orientations may have arrows in different universes. The vertex spaces on both sides
lie in a common universe at least as large as the vertex universe.

A copy of a finite simple forest in the underlying graph of a quiver `Q` picks out a
subquiver by choosing one arrow over each edge. If `Q` has finite representation type,
so does this subquiver, and hence every orientation of the forest does
(`TauCeti.IsFiniteRepType.of_copy_underlyingGraph`). In particular, one orientation suffices
to test a Dynkin or extended Dynkin diagram that is a tree.

## Main results

* `Quiver.isFiniteRepType_iff_of_isAcyclic_underlyingGraph`: two orientations of the same finite
  loopless multigraph have finite representation type together when its underlying simple
  graph is a forest and neither orientation has arrows in opposite directions over an edge.
* `TauCeti.isFiniteRepType_reorient_iff`: any reorientation of a finite simple forest preserves
  finite representation type.
* `TauCeti.IsFiniteRepType.of_copy_underlyingGraph`: finite representation type passes to
  orientations of finite simple forests in the underlying graph.

## References

* I. N. Bernstein, I. M. Gelfand, V. A. Ponomarev, *Coxeter functors and Gabriel's theorem*,
  Russian Math. Surveys **28** (1973), 17--32.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Volume I, Chapter VII.
-/

public section

open TauCeti.Quiver

universe u v w x v' w'

variable {k : Type u} [Field k]

namespace Quiver

open TauCeti (IsFiniteRepType isFiniteRepType_reflectList_iff isFiniteRepType_iff_of_homEquiv)

variable {V : Type v} [Finite V] (q : Quiver.{w} V) (q' : Quiver.{w'} V)
  (hG : (@underlyingGraph V q).IsAcyclic)
  (h : ∀ a b : V, Nonempty ((q.Hom a b ⊕ q.Hom b a) ≃ (q'.Hom a b ⊕ q'.Hom b a)))

include hG h

/-- Two orientations of the same finite multigraph have finite representation type together
when the underlying simple graph is a forest. Neither orientation may contain a loop or arrows
in opposite directions. Each edge may carry any finite number of parallel arrows. The two
arrow universes are independent, and neither bounds the universe of the vertex spaces. -/
theorem isFiniteRepType_iff_of_isAcyclic_underlyingGraph
    (hfin : ∀ a b : V, Finite (q.Hom a b))
    (hrev : ∀ a b : V, q.Hom a b → IsEmpty (q.Hom b a))
    (hrev' : ∀ a b : V, q'.Hom a b → IsEmpty (q'.Hom b a)) :
    @IsFiniteRepType.{u, v, w', max v x} k V _ q' ↔
      @IsFiniteRepType.{u, v, w, max v x} k V _ q := by
  -- Use finite ordinals for the arrows during reflection so the incoming sums can be
  -- formed in the universe of the vertex spaces.
  let r : Quiver.{0} V := ⟨fun a b ↦ Fin (Nat.card (q.Hom a b))⟩
  let e (a b : V) : r.Hom a b ≃ q.Hom a b := (Finite.equivFin (q.Hom a b)).symm
  let es (a b : V) := Equiv.sumCongr (e a b) (e b a)
  have hGr : (@underlyingGraph V r).IsAcyclic := by
    rwa [underlyingGraph_congr fun a b _ ↦ (es a b).nonempty_congr]
  have hr (a b : V) (f : r.Hom a b) : IsEmpty (r.Hom b a) :=
    have := hrev a b (e a b f)
    (e b a).isEmpty
  obtain ⟨l, hl, he⟩ := r.exists_isSinkAdmissible_reflectList_equiv q' hr hrev' hGr
    fun a b ↦ ⟨(es a b).trans (h a b).some⟩
  refine Iff.trans ?_ (isFiniteRepType_iff_of_homEquiv e)
  have hfr (a b : V) : Finite (r.Hom a b) := (e a b).finite_iff.mpr (hfin a b)
  rw [← isFiniteRepType_reflectList_iff l r hfr hl]
  exact (isFiniteRepType_iff_of_homEquiv fun a b ↦ (he a b).some).symm

/-- For the simple forests used in the reorientation and copy arguments, simplicity on one
side ensures finite arrow types and excludes opposing arrows on both sides. -/
private theorem isFiniteRepType_iff_of_subsingleton_hom_sum
    (hsub : ∀ a b : V, Subsingleton (q.Hom a b ⊕ q.Hom b a)) :
    @IsFiniteRepType.{u, v, w', max v x} k V _ q' ↔
      @IsFiniteRepType.{u, v, w, max v x} k V _ q := by
  have hsub' (a b : V) : Subsingleton (q'.Hom a b ⊕ q'.Hom b a) :=
    have := hsub a b
    (h a b).some.symm.subsingleton
  have hfin (a b : V) : Finite (q.Hom a b) :=
    have := hsub a b
    Finite.of_injective (Sum.inl : q.Hom a b → q.Hom a b ⊕ q.Hom b a) Sum.inl_injective
  refine q.isFiniteRepType_iff_of_isAcyclic_underlyingGraph q' hG h hfin ?_ ?_ <;>
    exact fun a b e ↦ ⟨fun f ↦ Sum.inl_ne_inr (Subsingleton.elim (Sum.inl e) (Sum.inr f))⟩

end Quiver

namespace TauCeti

/-- **Reorienting a forest does not change whether it has finite representation type.** If a
finite quiver `Q` has at most one arrow between any two vertices, counted in both directions, and
its underlying graph is acyclic, then turning around any of its arrows gives a quiver
`TauCeti.Reorient Q σ` with finite representation type exactly when `Q` has it. -/
theorem isFiniteRepType_reorient_iff {Q : Type v} [q : Quiver.{w} Q] [Finite Q]
    (hsub : ∀ a b : Q, Subsingleton ((a ⟶ b) ⊕ (b ⟶ a)))
    (hG : (underlyingGraph Q).IsAcyclic) (σ : ∀ ⦃i j : Q⦄, (i ⟶ j) → Bool) :
    IsFiniteRepType.{u, v, w, max v x} k (Reorient Q σ) ↔
      IsFiniteRepType.{u, v, w, max v x} k Q := by
  classical
  refine q.isFiniteRepType_iff_of_subsingleton_hom_sum (reorientQuiver σ) hG
    (fun a b ↦ ⟨?_⟩) hsub
  -- split the arrows `a ⟶ b` and `b ⟶ a` according to whether `σ` turns them around
  refine (Equiv.sumCongr (Equiv.sumCompl fun f : q.Hom a b ↦ σ f = true).symm
    (Equiv.sumCompl fun f : q.Hom b a ↦ σ f = true).symm).trans ?_
  refine ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans
    (Equiv.sumSumSumComm _ _ _ _)).trans ?_
  exact (Equiv.sumCongr (reorientHomEquiv σ a b).symm
    ((Equiv.sumComm _ _).trans (reorientHomEquiv σ b a).symm))

section Copy

variable {Q : Type v} [Quiver.{w} Q] {W : Type v'} [Quiver.{w'} W] {n : ℕ}
  (f : (underlyingGraph W).Copy (underlyingGraph Q)) (σ : W ≃ Fin n)

/-- The edges of the copy `f` that the orientation `TauCeti.copyQuiver` directs from `a` to `b`:
those carrying an arrow `f a ⟶ f b` of `Q`, and, when `Q` also has an arrow back, with `a` the
`σ`-smaller end. -/
private def CopyRel (a b : W) : Prop :=
  (underlyingGraph W).Adj a b ∧ Nonempty (f a ⟶ f b) ∧ (Nonempty (f b ⟶ f a) → σ a < σ b)

/-- The orientation of a forest `W` by the arrows of `Q` along a copy `f` of its underlying graph,
with the vertex order `σ` breaking ties: one arrow over each edge of the copy, directed as in
`TauCeti.CopyRel`. -/
@[instance_reducible]
private def copyQuiver : Quiver.{0} W :=
  ⟨fun a b ↦ PLift (CopyRel f σ a b)⟩

/-- `TauCeti.CopyRel` never holds in both directions. -/
private theorem CopyRel.asymm {a b : W} (hab : CopyRel f σ a b) (hba : CopyRel f σ b a) : False :=
  (hab.2.2 hba.2.1).asymm (hba.2.2 hab.2.1)

/-- Over every edge of the copy, `TauCeti.CopyRel` holds in one direction. -/
private theorem CopyRel.of_adj {a b : W} (hab : (underlyingGraph W).Adj a b) :
    CopyRel f σ a b ∨ CopyRel f σ b a := by
  obtain ⟨-, hf⟩ := underlyingGraph_adj.mp (f.toHom.map_adj hab)
  by_cases hr : Nonempty (f a ⟶ f b) ∧ (Nonempty (f b ⟶ f a) → σ a < σ b)
  · exact .inl ⟨hab, hr⟩
  simp only [not_and, not_imp] at hr
  refine .inr ⟨hab.symm, hf.elim (fun h ↦ (hr h).1) id, fun h ↦ ?_⟩
  exact lt_of_le_of_ne (not_lt.mp (hr h).2) (σ.injective.ne hab.ne).symm

/-- The quiver `TauCeti.copyQuiver` has at most one arrow between any two vertices, counted in
both directions. -/
private theorem subsingleton_copyQuiver_hom_sum (a b : W) :
    Subsingleton ((copyQuiver f σ).Hom a b ⊕ (copyQuiver f σ).Hom b a) := by
  -- Expose the hom types of `copyQuiver` for the subsingleton instances on `PLift`.
  change Subsingleton (PLift (CopyRel f σ a b) ⊕ PLift (CopyRel f σ b a))
  refine ⟨?_⟩
  rintro (x | x) (y | y)
  · exact congrArg Sum.inl (Subsingleton.elim _ _)
  · exact (CopyRel.asymm f σ x.down y.down).elim
  · exact (CopyRel.asymm f σ y.down x.down).elim
  · exact congrArg Sum.inr (Subsingleton.elim _ _)

/-- Two vertices of the copy are joined by an arrow exactly when they are adjacent in the
forest. -/
private theorem nonempty_copyQuiver_hom_sum_iff (a b : W) :
    Nonempty ((copyQuiver f σ).Hom a b ⊕ (copyQuiver f σ).Hom b a) ↔
      (underlyingGraph W).Adj a b := by
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro ⟨x | x⟩
    · exact x.down.1
    · exact x.down.1.symm
  · rcases CopyRel.of_adj f σ hab with h | h
    · exact ⟨.inl ⟨h⟩⟩
    · exact ⟨.inr ⟨h⟩⟩

/-- The chosen arrows of `Q` embed `TauCeti.copyQuiver` in `Q`. -/
private noncomputable def copyQuiverEmbedding : @QuiverEmbedding W (copyQuiver f σ) Q _ :=
  @QuiverEmbedding.mk W (copyQuiver f σ) Q _
    (@Prefunctor.mk W (copyQuiver f σ) Q _ f fun {_ _} e ↦ e.down.2.1.some)
    f.injective fun {a b} ↦ Function.injective_of_subsingleton (α := PLift (CopyRel f σ a b)) _

end Copy

/-- **Finite representation type passes to forests in the underlying graph.** Let `W` be a finite
quiver with at most one arrow between any two vertices, counted in both directions, whose underlying
graph is acyclic. If the underlying graph of `W` has a copy in the underlying graph of a quiver `Q`
of finite representation type, then `W` has finite representation type, whatever the directions of
the arrows of `Q` along the copy.

The copy need not be induced, and `Q` may have several arrows, in either direction, over an edge of
the copy: choosing one of them over each edge orients the forest as a subquiver of `Q`, and that
orientation has finite representation type together with `W` in the common universe
`max v' x`. Restricting along the identity embedding then gives the conclusion for vertex
spaces in `x`, even when the vertices of `W` live in a larger universe `v'`. -/
theorem IsFiniteRepType.of_copy_underlyingGraph {Q : Type v} [Quiver.{w} Q] {W : Type v'}
    [Finite W] [p : Quiver.{w'} W] (h : IsFiniteRepType.{u, v, w, max v' x} k Q)
    (hsub : ∀ a b : W, Subsingleton ((a ⟶ b) ⊕ (b ⟶ a)))
    (hG : (underlyingGraph W).IsAcyclic) (f : (underlyingGraph W).Copy (underlyingGraph Q)) :
    IsFiniteRepType.{u, v', w', x} k W := by
  refine IsFiniteRepType.of_quiverEmbedding (Q := W) ?_ (.ofHomEquiv fun _ _ ↦ Equiv.refl _)
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin W
  -- Both quivers join `a` and `b` by an arrow exactly when they are adjacent in the forest.
  have hiff (a b : W) : Nonempty ((a ⟶ b) ⊕ (b ⟶ a)) ↔
      Nonempty ((copyQuiver f σ).Hom a b ⊕ (copyQuiver f σ).Hom b a) := by
    refine Iff.trans ?_ (nonempty_copyQuiver_hom_sum_iff f σ a b).symm
    rw [nonempty_sum, underlyingGraph_adj, iff_and_self]
    rintro (he | he) rfl <;> obtain ⟨e⟩ := he <;>
      exact Sum.inl_ne_inr (Subsingleton.elim (h := hsub a a) (Sum.inl e) (Sum.inr e))
  -- Both have at most one arrow between `a` and `b`, so their arrows correspond.
  have he (a b : W) : Nonempty (((a ⟶ b) ⊕ (b ⟶ a)) ≃
      ((copyQuiver f σ).Hom a b ⊕ (copyQuiver f σ).Hom b a)) :=
    ⟨@equivOfSubsingletonOfSubsingleton _ _ (hsub a b) (subsingleton_copyQuiver_hom_sum f σ a b)
      (fun x ↦ ((hiff a b).mp ⟨x⟩).some) fun y ↦ ((hiff a b).mpr ⟨y⟩).some⟩
  exact (p.isFiniteRepType_iff_of_subsingleton_hom_sum (copyQuiver f σ) hG he hsub).mp
    (@IsFiniteRepType.of_quiverEmbedding _ _ _ (copyQuiver f σ) _ _ h (copyQuiverEmbedding f σ))

end TauCeti
