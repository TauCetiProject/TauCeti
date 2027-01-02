/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Groupoid.Bar.Basic
public import TauCeti.Topology.CategoryTheory.Groupoid.Pair.Action
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The bar base is the orbit space of the bar total space

A topological group `G` acts on the total space `|N (Codiscrete G)|` of the homogeneous bar
construction by simultaneous left translation of the vertices of each simplex,
`g • [(x₀, …, xₙ), t] = [(g * x₀, …, g * xₙ), t]`. The action is free, and it is jointly
continuous when `G` is locally compact (`TauCeti.Topology.CategoryTheory.Groupoid.Pair.Action`).

This file shows that the fibres of the bar projection `|N (Codiscrete G)| → |N (SingleObj G)|` are
exactly the orbits of this action. In each simplicial degree this is the statement that two
homogeneous tuples with the same quotients `xⱼ⁻¹ * xᵢ` differ by a left translation; on
realizations, sending a simplex of the base to the orbit of its normalized homogeneous lift is a
well-defined inverse to the projection from the orbit space. So the projection is an open quotient
map, and it identifies the orbit space with the thin classifying space of `G`, in their colimit and
quotient topologies. No hypothesis on the topological group `G` is needed beyond continuity of
its group operations; in particular, no compactness or local compactness.

## Main results

* `TauCeti.TopologicalBar.realizationProjection_eq_iff`: the fibres of the bar projection are the
  orbits of left translation.
* `TauCeti.TopologicalBar.isOpenQuotientMap_realizationProjection`: the bar projection is an open
  quotient map.
* `TauCeti.TopologicalBar.orbitHomeomorph`: the orbit space of the bar total space is homeomorphic
  to the thin classifying space of `G`.
* `ContinuousMonoidHom.pairThinClassifyingSpaceMap_smul`: a continuous homomorphism `f` induces an
  `f`-equivariant map of bar total spaces.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 16, §5, and Chapter 23, §8.
* G. Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHÉS **34** (1968), 105–112,
  §3.
-/

public noncomputable section

open CategoryTheory CategoryTheory.SimplicialObject Opposite Topology
open scoped Simplicial

universe u

namespace TauCeti.TopologicalBar

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Two homogeneous strings with the same image under the bar projection give points in the same
orbit, for each choice of barycentric coordinates. -/
private theorem exists_smul_ι_eq {n : ℕ} {F H : ComposableArrows (Codiscrete G) n}
    (h : ((projection G).mapComposableArrows n).obj F =
      ((projection G).mapComposableArrows n).obj H) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    ∃ g : G, HSMul.hSMul (β := thinClassifyingSpace (Codiscrete G)) g
        (geometricRealization.ι (topologicalNerve (Codiscrete G)) n (F, t)) =
      geometricRealization.ι (topologicalNerve (Codiscrete G)) n (H, t) := by
  obtain ⟨a, ha⟩ := (projection_eq_iff G n F H).mp h
  refine ⟨a, (PairGroupoid.smul_ι a n F t).trans ?_⟩
  have hH : ((Codiscrete.functorOfFun (a • · : G → G)).mapComposableArrows n).obj F = H :=
    PairGroupoid.composableArrows_ext fun i ↦ (ha i).symm
  rw [hH]

/-- Left translation does not change the image under the bar projection. -/
@[simp]
theorem realizationProjection_smul (g : G) (p : thinClassifyingSpace (Codiscrete G)) :
    realizationProjection G (g • p) = realizationProjection G p := by
  obtain ⟨n, F, t, rfl⟩ := geometricRealization.ι_jointly_surjective _ p
  have h : ((projection G).mapComposableArrows n).obj F =
      ((projection G).mapComposableArrows n).obj
        (((Codiscrete.functorOfFun (g • · : G → G)).mapComposableArrows n).obj F) :=
    (projection_eq_iff G n _ _).mpr ⟨g, fun _ ↦ rfl⟩
  exact (congrArg (realizationProjection G) (PairGroupoid.smul_ι g n F t)).trans <|
    (realizationProjection_ι G n _ t).trans <|
      (congrArg (fun K ↦ geometricRealization.ι (topologicalNerve (SingleObj G)) n (K, t))
        h.symm).trans (realizationProjection_ι G n F t).symm

/-- The orbit of the normalized homogeneous lift of a simplex of the base. It is the inverse of
the map from the orbit space induced by the bar projection. -/
private def liftOrbit : thinClassifyingSpace (SingleObj G) →
    MulAction.orbitRel.Quotient G (thinClassifyingSpace (Codiscrete G)) :=
  geometricRealization.descFun
    (fun n q ↦ Quotient.mk (MulAction.orbitRel G (thinClassifyingSpace (Codiscrete G)))
      (geometricRealization.ι (topologicalNerve (Codiscrete G)) n (normalizedLift G n q.1, q.2)))
    fun m n f F t ↦ by
      -- The lift of a restricted string and the restriction of its lift have the same projection.
      have h : ((projection G).mapComposableArrows m).obj
            ((topologicalNerve (Codiscrete G)).map f.op (normalizedLift G n F)) =
          ((projection G).mapComposableArrows m).obj
            (normalizedLift G m ((topologicalNerve (SingleObj G)).map f.op F)) := by
        have hn : (simplicialProjection G).app (op ⦋m⦌)
              ((topologicalNerve (Codiscrete G)).map f.op (normalizedLift G n F)) =
            (topologicalNerve (SingleObj G)).map f.op
              ((simplicialProjection G).app (op ⦋n⦌) (normalizedLift G n F)) :=
          ConcreteCategory.congr_hom ((simplicialProjection G).naturality f.op) _
        have hF : (simplicialProjection G).app (op ⦋n⦌) (normalizedLift G n F) = F :=
          (simplicialProjection_app_apply G (op ⦋n⦌) _).trans (projection_normalizedLift G n F)
        exact (simplicialProjection_app_apply G (op ⦋m⦌) _).symm.trans <| hn.trans <|
          (congrArg ((topologicalNerve (SingleObj G)).map f.op) hF).trans
            (projection_normalizedLift G m _).symm
      obtain ⟨g, hg⟩ := exists_smul_ι_eq h t
      -- Both restrict the same point of the lift, up to translation by `g`.
      refine Eq.trans (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, hg⟩))
        (congrArg (Quotient.mk (MulAction.orbitRel G _)) ?_)
      exact geometricRealization.ι_map (topologicalNerve (Codiscrete G)) f (normalizedLift G n F) t

private theorem liftOrbit_realizationProjection (p : thinClassifyingSpace (Codiscrete G)) :
    liftOrbit (realizationProjection G p) = Quotient.mk (MulAction.orbitRel G _) p := by
  obtain ⟨n, F, t, rfl⟩ := geometricRealization.ι_jointly_surjective _ p
  refine (congrArg liftOrbit (realizationProjection_ι G n F t)).trans <|
    (geometricRealization.descFun_ι _ _ n _).trans ?_
  exact Quotient.sound (exists_smul_ι_eq (projection_normalizedLift G n _).symm t)

/-- **The fibres of the bar projection are the orbits of left translation.** -/
theorem realizationProjection_eq_iff {p q : thinClassifyingSpace (Codiscrete G)} :
    realizationProjection G p = realizationProjection G q ↔ ∃ g : G, g • p = q := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ (realizationProjection_smul g p).symm⟩
  have h' := congrArg liftOrbit h.symm
  rw [liftOrbit_realizationProjection, liftOrbit_realizationProjection] at h'
  exact Quotient.exact h'

private theorem realizationProjection_eq_iff_mem_orbit {p q : thinClassifyingSpace (Codiscrete G)} :
    realizationProjection G p = realizationProjection G q ↔ p ∈ MulAction.orbit G q :=
  eq_comm.trans realizationProjection_eq_iff

variable (G)

/-- The bar projection is an open quotient map. -/
theorem isOpenQuotientMap_realizationProjection : IsOpenQuotientMap (realizationProjection G) :=
  (isQuotientMap_realizationProjection G).isOpenQuotientMap_of_fibers_eq_orbits
    fun _ _ ↦ realizationProjection_eq_iff_mem_orbit

/-- **The orbit space of the bar total space.** The bar projection identifies the quotient of
`|N (Codiscrete G)|` by left translation with the thin classifying space of `G`. -/
def orbitHomeomorph : MulAction.orbitRel.Quotient G (thinClassifyingSpace (Codiscrete G)) ≃ₜ
    thinClassifyingSpace (SingleObj G) :=
  (isQuotientMap_realizationProjection G).orbitRelQuotientHomeomorph
    fun _ _ ↦ realizationProjection_eq_iff_mem_orbit

/-- The homeomorphism from the orbit space sends the orbit of `p` to its projection. -/
@[simp]
theorem orbitHomeomorph_mk (p : thinClassifyingSpace (Codiscrete G)) :
    orbitHomeomorph G (Quotient.mk _ p) = realizationProjection G p :=
  (isQuotientMap_realizationProjection G).orbitRelQuotientHomeomorph_mk _ p

/-- The inverse homeomorphism sends the projection of `p` to the orbit of `p`. -/
@[simp]
theorem orbitHomeomorph_symm_realizationProjection (p : thinClassifyingSpace (Codiscrete G)) :
    (orbitHomeomorph G).symm (realizationProjection G p) = Quotient.mk _ p :=
  (isQuotientMap_realizationProjection G).orbitRelQuotientHomeomorph_symm_apply _ p

end TauCeti.TopologicalBar

/-- A continuous homomorphism `f` induces an `f`-equivariant map of bar total spaces. -/
@[simp]
theorem ContinuousMonoidHom.pairThinClassifyingSpaceMap_smul {G H : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (f : G →ₜ* H) (g : G)
    (p : TauCeti.thinClassifyingSpace (Codiscrete G)) :
    f.toContinuousMap.pairThinClassifyingSpaceMap (g • p) =
      f g • f.toContinuousMap.pairThinClassifyingSpaceMap p :=
  f.toContinuousMap.pairThinClassifyingSpaceMap_smul (map_mul f g) p
