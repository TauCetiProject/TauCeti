/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Map
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Homotopy
import TauCeti.Topology.CWComplex.Classical.Cylinder
import TauCeti.Topology.CWComplex.Classical.Skeleton.Induction
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The cellular approximation theorem

Let `C` and `C'` be relative CW complexes with bases `D` and `E`. This file proves that every map
`f : C → C'` sending `D` into `E` is homotopic, relative to `D`, to a cellular map: one sending
the skeleton `skeletonLT C n` into `skeletonLT C' n` for every `n`
(`TauCeti.exists_isCellular_homotopicRel`). For CW complexes, with empty bases, every map is
homotopic to a cellular map (`TauCeti.exists_isCellular_homotopic`). Constructions defined only
for cellular maps, such as induced maps of cellular chain complexes, therefore apply to every map
of CW complexes up to homotopy.

The proof is Hatcher's. Suppose `f` already sends `skeletonLT C n` into `skeletonLT C' n`.
Through the characteristic map of an `n`-cell of `C`, `f` is a map of a closed `n`-ball sending
its boundary sphere into `skeletonLT C' n`. Since the ball has dimension `n`,
`TauCeti.exists_homotopicRel_skeletonLT_finrank` homotopes it, relative to its boundary,
into `skeletonLT C' (n + 1)`. These homotopies are the restrictions of a homotopy of `f` relative
to `skeletonLT C n` (`TauCeti.exists_homotopicRel_cellMap`), which gives the inductive step
`TauCeti.exists_homotopicRel_mapsTo_skeletonLT_succ`. Performing the successive homotopies one
after the other (`TauCeti.exists_homotopicRel_forall_mem_of_mem_skeletonLT`) gives a single homotopy
to a cellular map.

## Homotopies

Cellular maps `(C, D) → (C', E)` which are homotopic by a homotopy carrying `D` into `E` are
homotopic through a homotopy which carries `skeletonLT C n` into `skeletonLT C' (n + 1)` for every
`n` (`TauCeti.exists_homotopy_mapsTo_skeletonLT_succ`). For CW complexes `D` is empty, and this is
what makes cellular chains, and more generally the spectral sequences of skeletal filtrations from
their second page on, independent of the choice of cellular approximations.

The homotopy is improved one dimension at a time on the cylinder `C × I`, as a CW complex relative
to its ends (`TauCeti.relCWComplexCylinder`), whose `(n + 1)`-cells are the products of the
`n`-cells of `C` with the open interval. The boundary of such a cell is sent into the
`(n + 1)`-skeleton of the target, by the previous steps and by the hypothesis on the maps at the
ends, so the homotopy on the cell can be compressed into the `(n + 1)`-skeleton relative to the
boundary (`TauCeti.exists_homotopicRel_skeletonLT_finrank`). The improved homotopies stabilize on
each skeleton, so they converge. This is not an instance of `TauCeti.exists_isCellular_homotopicRel`
on the cylinder: the ends of the cylinder form its base, and are not sent into the base of the
target.

## Main results

* `TauCeti.exists_homotopicRel_forall_cellMap_mem_skeletonLT`: a map that sends the boundaries of
  the `n`-cells into `skeletonLT C' (n + 1)` is homotopic relative to `skeletonLT C n` to one that
  sends the closed `n`-cells there.
* `TauCeti.exists_homotopicRel_mapsTo_skeletonLT_succ`: the inductive step, a map sending
  `skeletonLT C n` into `skeletonLT C' n` is homotopic relative to `skeletonLT C n` to one that
  also sends `skeletonLT C (n + 1)` into `skeletonLT C' (n + 1)`.
* `TauCeti.exists_isCellular_homotopicRel`: **the cellular approximation theorem** for relative
  CW complexes.
* `TauCeti.exists_isCellular_homotopic`: the cellular approximation theorem for CW complexes.
* `TauCeti.exists_homotopy_mapsTo_skeletonLT_succ`: **cellular approximation of homotopies**, a
  homotopy between cellular maps which carries `D` into `E` can be replaced by one that carries
  `skeletonLT C n` into `skeletonLT C' (n + 1)` for every `n`.
* `ContinuousMap.exists_homotopicRel_mapsTo_skeletonLT_univ`: the cellular approximation of a map
  `X → Y` of CW complexes relative to a subcomplex of `X` on which it is already cellular, for
  instance relative to a `0`-cell which it carries to a `0`-cell.
* `ContinuousMap.exists_homotopic_mapsTo_skeletonLT_univ` and
  `TauCeti.exists_homotopy_mapsTo_skeletonLT_succ_univ`: the cellular approximation of maps and of
  homotopies for spaces `X` and `Y` which are CW complexes, in terms of maps `X → Y`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Theorem 4.8.
* G. W. Whitehead, *Elements of Homotopy Theory*, Chapter II, Section 4.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex

namespace TauCeti

universe u v w

section Step

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] {C' E : Set Y} [RelCWComplex C' E]

/-- **Compressing the cells of one dimension.** Let `f : C → C'` be a map of relative CW complexes
which carries the boundary sphere of every `n`-cell of `C` into `skeletonLT C' (n + 1)`. Then `f` is
homotopic, relative to `skeletonLT C n`, to a map that carries every closed `n`-cell of `C` into
`skeletonLT C' (n + 1)`. -/
theorem exists_homotopicRel_forall_cellMap_mem_skeletonLT (n : ℕ) (f : C(C, C'))
    (hf : ∀ (j : cell C n) (y : closedBall (0 : Fin n → ℝ) 1), (y : Fin n → ℝ) ∈ sphere 0 1 →
      (f (cellMap j y) : Y) ∈ skeletonLT C' ((n + 1 : ℕ) : ℕ∞)) :
    ∃ g : C(C, C'), f.HomotopicRel g {x : C | (x : X) ∈ skeletonLT C n} ∧
      ∀ (j : cell C n) y, (g (cellMap j y) : Y) ∈ skeletonLT C' ((n + 1 : ℕ) : ℕ∞) := by
  -- Compress `f` on each closed `n`-cell into `skeletonLT C' (n + 1)`, relative to the points
  -- already sent there, which include the boundary sphere.
  have hcomp (j : cell C n) := exists_homotopicRel_skeletonLT_finrank (C := C')
    (isCompact_closedBall (0 : Fin n → ℝ) 1) (n := n) (Module.finrank_fin_fun ℝ).le
    (f.comp (cellMap j))
  choose ψ hψ hψmem using hcomp
  obtain ⟨g, hfg, hg⟩ := exists_homotopicRel_cellMap n f ψ fun j ↦ (hψ j).mono fun y hy ↦ hf j y hy
  exact ⟨g, hfg, fun j y ↦ hg j y ▸ hψmem j y⟩

/-- **The inductive step of cellular approximation.** A map `f : C → C'` sending the skeleton
`skeletonLT C n` into `skeletonLT C' n` is homotopic, relative to `skeletonLT C n`, to a map that
also sends `skeletonLT C (n + 1)` into `skeletonLT C' (n + 1)`. -/
theorem exists_homotopicRel_mapsTo_skeletonLT_succ (n : ℕ) (f : C(C, C'))
    (hf : MapsTo f {x : C | (x : X) ∈ skeletonLT C n} {y : C' | (y : Y) ∈ skeletonLT C' n}) :
    ∃ g : C(C, C'), f.HomotopicRel g {x : C | (x : X) ∈ skeletonLT C n} ∧
      MapsTo g {x : C | (x : X) ∈ skeletonLT C ((n + 1 : ℕ) : ℕ∞)}
        {y : C' | (y : Y) ∈ skeletonLT C' ((n + 1 : ℕ) : ℕ∞)} := by
  have hsucc : (skeletonLT C' n : Set Y) ⊆ skeletonLT C' ((n + 1 : ℕ) : ℕ∞) :=
    skeletonLT_mono (by exact_mod_cast n.le_succ)
  obtain ⟨g, hfg, hg⟩ := exists_homotopicRel_forall_cellMap_mem_skeletonLT n f fun j y hy ↦
    hsucc (hf (by simpa using cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩))
  refine ⟨g, hfg, mapsTo_skeletonLT_succ_iff.2 ⟨fun x hx ↦ ?_, hg⟩⟩
  rw [mem_ofPred_eq, ← hfg.fst_eq_snd hx]
  exact hsucc (hf hx)

end Step

variable {X Y : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {C D : Set X} [RelCWComplex C D] {C' E : Set Y} [RelCWComplex C' E]

/-- **The cellular approximation theorem** (Hatcher, Theorem 4.8). Every map `f : C → C'` of
relative CW complexes sending the base `D` into the base `E` is homotopic, relative to `D`, to a
cellular map. -/
theorem exists_isCellular_homotopicRel (f : TopCat.of C ⟶ TopCat.of C')
    (hf : MapsTo f {x : C | (x : X) ∈ D} {y : C' | (y : Y) ∈ E}) :
    ∃ g : TopCat.of C ⟶ TopCat.of C', IsCellular C C' g ∧
      f.hom.HomotopicRel g.hom {x : C | (x : X) ∈ D} := by
  obtain ⟨g, hg, hfg⟩ := exists_homotopicRel_forall_mem_of_mem_skeletonLT
    (fun n _ ↦ {y : C' | (y : Y) ∈ skeletonLT C' n})
    (fun n g hg ↦ exists_homotopicRel_mapsTo_skeletonLT_succ n g hg) f.hom
    fun _ hx ↦ by
      simpa only [Nat.cast_zero, ← SetLike.mem_coe, skeletonLT_zero_eq_base] using hf hx
  exact ⟨TopCat.ofHom g, fun n _ hx ↦ hg n hx, hfg⟩

/-- **The cellular approximation theorem for CW complexes** (Hatcher, Theorem 4.8). Every map of
CW complexes is homotopic to a cellular map. -/
theorem exists_isCellular_homotopic {C : Set X} [CWComplex C] {C' : Set Y} [CWComplex C']
    (f : TopCat.of C ⟶ TopCat.of C') :
    ∃ g : TopCat.of C ⟶ TopCat.of C', IsCellular C C' g ∧ f.hom.Homotopic g.hom := by
  obtain ⟨g, hg, hfg⟩ := exists_isCellular_homotopicRel f fun _ hx ↦ absurd hx (notMem_empty _)
  exact ⟨g, hg, hfg.homotopic⟩

/-- One step of the cellular approximation relative to a subcomplex `A`. Let `F : X → Y` be cellular
on `A`, and let `g` agree with `F` on `A` and carry the points of `X` in `skeletonLT univ n` into
`skeletonLT univ n`. Then `g` is homotopic, relative to the union of `A` and `skeletonLT univ n`, to
a map with the same properties for `n + 1`. -/
private theorem exists_homotopicRel_eq_and_mem_skeletonLT_succ {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]
    (A : CWComplex.Subcomplex (univ : Set X)) (F : C((univ : Set X), (univ : Set Y)))
    (hF : ∀ (n : ℕ) (x : (univ : Set X)), x.val ∈ A → x.val ∈ skeletonLT (univ : Set X) n →
      (F x).val ∈ skeletonLT (univ : Set Y) n)
    (n : ℕ) (g : C((univ : Set X), (univ : Set Y)))
    (hg : ∀ ⦃x : (univ : Set X)⦄, x.val ∈ @skeletonLT X _ _ univ A A.relCWComplex n →
      (x.val ∈ A → g x = F x) ∧
        (x.val ∈ skeletonLT (univ : Set X) n → (g x).val ∈ skeletonLT (univ : Set Y) n)) :
    ∃ g' : C((univ : Set X), (univ : Set Y)),
      g.HomotopicRel g' {x | x.val ∈ @skeletonLT X _ _ univ A A.relCWComplex n} ∧
      ∀ ⦃x : (univ : Set X)⦄, x.val ∈ @skeletonLT X _ _ univ A A.relCWComplex (n + 1 : ℕ) →
        (x.val ∈ A → g' x = F x) ∧ (x.val ∈ skeletonLT (univ : Set X) (n + 1 : ℕ) →
          (g' x).val ∈ skeletonLT (univ : Set Y) (n + 1 : ℕ)) := by
  -- The skeleta of `X` relative to `A` are the unions of `A` with the skeleta of `X`.
  have hrel : (@skeletonLT X _ _ univ A A.relCWComplex n : Set X) =
      (A : Set X) ∪ skeletonLT (univ : Set X) n := A.coe_skeletonLT_relCWComplex n
  have hn : (n : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast n.le_succ
  have hsucc : (skeletonLT (univ : Set Y) n : Set Y) ⊆
      skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) := skeletonLT_mono hn
  obtain ⟨g', hgg', hg'⟩ := @exists_homotopicRel_forall_cellMap_mem_skeletonLT X _ _ univ A
    A.relCWComplex Y _ _ univ ∅ _ n g fun j y hy ↦ by
      have hx : (@cellMap X _ A univ A.relCWComplex n j y).val ∈ skeletonLT (univ : Set X) n :=
        cellFrontier_subset_skeletonLT n (A.relCWComplexCellEquiv n j : cell (univ : Set X) n)
          ((A.cellFrontier_relCWComplex n j).subset
            ⟨y, hy, (@coe_cellMap_apply X _ A univ A.relCWComplex n j y).symm⟩)
      exact hsucc ((hg (hrel.superset (.inr hx))).2 hx)
  refine ⟨g', hgg', fun x hx ↦ ?_⟩
  by_cases h : x.val ∈ @skeletonLT X _ _ univ A A.relCWComplex n
  · rw [← hgg'.fst_eq_snd h]
    refine ⟨(hg h).1, fun hx' ↦ ?_⟩
    obtain hxA | hxn := hrel.subset h
    · exact (hg h).1 hxA ▸ hF (n + 1) x hxA hx'
    · exact hsucc ((hg h).2 hxn)
  · refine ⟨fun hxA ↦ (h (hrel.superset (.inl hxA))).elim, fun _ ↦ ?_⟩
    obtain hx | ⟨j, y, hy, hyx⟩ :=
      (@mem_skeletonLT_succ_iff X _ A univ A.relCWComplex _ n _).1 hx
    · exact (h hx).elim
    · have hyx' : @cellMap X _ A univ A.relCWComplex n j
          ⟨y, mem_closedBall_zero_iff.2 hy.le⟩ = x :=
        Subtype.ext ((@coe_cellMap_apply X _ A univ A.relCWComplex n j _).trans hyx)
      exact hyx' ▸ hg' j _

/-- **The cellular approximation theorem for maps between spaces which are CW complexes, relative to
a subcomplex** (Hatcher, Theorem 4.8). Let `f : X → Y` be a map which is cellular on a subcomplex
`A` of `X`: it carries the points of `A` in each skeleton of `X` into the skeleton of `Y` of the
same dimension. Then `f` is homotopic, relative to `A`, to a map carrying each skeleton of `X` into
the skeleton of `Y` of the same dimension. -/
theorem _root_.ContinuousMap.exists_homotopicRel_mapsTo_skeletonLT_univ {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)] (f : C(X, Y))
    (A : CWComplex.Subcomplex (univ : Set X))
    (hA : ∀ n : ℕ, MapsTo f (A ∩ skeletonLT (univ : Set X) n) (skeletonLT (univ : Set Y) n)) :
    ∃ g : C(X, Y), (∀ n : ℕ, MapsTo g (skeletonLT (univ : Set X) n) (skeletonLT (univ : Set Y) n)) ∧
      f.HomotopicRel g A := by
  let e : C(X, (univ : Set X)) := ⟨fun x ↦ ⟨x, mem_univ x⟩, by fun_prop⟩
  let e' : C((univ : Set Y), Y) := ContinuousMap.subtypeVal univ
  let F : C((univ : Set X), (univ : Set Y)) := f.restrictPreimage univ
  -- Improve `f` one skeleton at a time, keeping its values on `A`.
  obtain ⟨g, hg, hfg⟩ := @exists_homotopicRel_forall_mem_of_mem_skeletonLT X _ _ univ A
    A.relCWComplex (univ : Set Y) _ (fun n x ↦ {y | (x.val ∈ A → y = F x) ∧
      (x.val ∈ skeletonLT (univ : Set X) n → y.val ∈ skeletonLT (univ : Set Y) n)})
    (exists_homotopicRel_eq_and_mem_skeletonLT_succ A F fun n _ hx hx' ↦ hA n ⟨hx, hx'⟩) F
    fun x hx ↦ ⟨fun _ ↦ rfl, fun hx' ↦ hA 0 ⟨hx, hx'⟩⟩
  exact ⟨e'.comp (g.comp e), fun n x hx ↦
    (hg n ((A.coe_skeletonLT_relCWComplex n).superset (.inr hx))).2 hx,
    (hfg.precomp e).comp_continuousMap e'⟩

/-- **The cellular approximation theorem for maps between spaces which are CW complexes.** Every
map `f : X → Y` is homotopic to a map carrying each skeleton of `X` into the skeleton of `Y` of the
same dimension. -/
theorem _root_.ContinuousMap.exists_homotopic_mapsTo_skeletonLT_univ {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set X)]
    [CWComplex (univ : Set Y)] (f : C(X, Y)) :
    ∃ g : C(X, Y), (∀ n : ℕ, MapsTo g (skeletonLT (univ : Set X) n) (skeletonLT (univ : Set Y) n)) ∧
      f.Homotopic g := by
  obtain ⟨g, hg, hfg⟩ := f.exists_homotopicRel_mapsTo_skeletonLT_univ ⊥
    fun _ _ hx ↦ by simp at hx
  exact ⟨g, hg, hfg.homotopic⟩

section Homotopies

open unitInterval

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] {C' E : Set Y} [RelCWComplex C' E]

attribute [local instance] relCWComplexCylinder

/-- One step of the cellular approximation of a homotopy `K`, as a map on the cylinder. If `K`
carries the ends over `skeletonLT C (n + 1)` into `skeletonLT C' (n + 2)`, and the cylinder on
`skeletonLT C n` into `skeletonLT C' (n + 1)`, then `K` can be changed away from the cylinder on
`skeletonLT C n` and the ends so as to satisfy the last condition for `n + 1`. -/
private lemma exists_eqOn_mapsTo_skeletonLT_succ (n : ℕ) (K : C(↥(C ×ˢ (univ : Set I)), C'))
    (hend : ∀ z : ↥(C ×ˢ (univ : Set I)), z.val.1 ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) →
      z.val.2 ∈ ({0, 1} : Set I) → (K z).val ∈ (skeletonLT C' ((n + 1 + 1 : ℕ) : ℕ∞) : Set Y))
    (hK : ∀ z : ↥(C ×ˢ (univ : Set I)), z.val.1 ∈ (skeletonLT C n : Set X) →
      (K z).val ∈ (skeletonLT C' ((n + 1 : ℕ) : ℕ∞) : Set Y)) :
    ∃ K' : C(↥(C ×ˢ (univ : Set I)), C'),
      EqOn K' K {z | z.val ∈ (skeletonLT (C ×ˢ (univ : Set I)) ((n + 1 : ℕ) : ℕ∞) :
        Set (X × I))} ∧
      ∀ z : ↥(C ×ˢ (univ : Set I)), z.val.1 ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X) →
        (K' z).val ∈ (skeletonLT C' ((n + 1 + 1 : ℕ) : ℕ∞) : Set Y) := by
  have hsucc : (skeletonLT C' ((n + 1 : ℕ) : ℕ∞) : Set Y) ⊆ skeletonLT C' ((n + 1 + 1 : ℕ) : ℕ∞) :=
    skeletonLT_mono (by exact_mod_cast (n + 1).le_succ)
  -- Compress `K` on every closed `(n + 1)`-cell of the cylinder, relative to the boundary sphere,
  -- which is already sent into `skeletonLT C' (n + 2)`.
  have hcomp (j : cell (C ×ˢ (univ : Set I)) (n + 1)) :=
    exists_homotopicRel_skeletonLT_finrank (C := C')
      (isCompact_closedBall (0 : Fin (n + 1) → ℝ) 1) (n := n + 1) (Module.finrank_fin_fun ℝ).le
      (K.comp (cellMap j))
  choose ψ hψ hψmem using hcomp
  obtain ⟨K', hKK', hK'⟩ := exists_homotopicRel_cellMap (n + 1) K ψ fun j ↦ (hψ j).mono
    fun y hy ↦ by
      have hy' : (cellMap j y).val ∈ cellFrontier (n + 1) j :=
        ⟨y, hy, (coe_cellMap_apply j y).symm⟩
      rw [cellFrontier_relCWComplexCylinder] at hy'
      obtain ⟨hy', -⟩ | ⟨hy', h01⟩ := hy'
      · exact hsucc (hK _ (cellFrontier_subset_skeletonLT n _ hy'))
      · exact hend _ (closedCell_subset_skeletonLT n _ hy') h01
  refine ⟨K', fun z hz ↦ (hKK'.fst_eq_snd hz).symm, fun z hz ↦ ?_⟩
  obtain hz | ⟨j, y, hy, hyz⟩ := mem_skeletonLT_succ_iff.1 hz
  · rw [← hKK'.fst_eq_snd (mem_skeletonLT_relCWComplexCylinder hz)]
    exact hsucc (hK z hz)
  · have hzc : z.val ∈ closedCell (n + 1) ((cellCylinderEquiv (C := C) n).symm j) := by
      rw [closedCell_relCWComplexCylinder, Equiv.apply_symm_apply]
      exact ⟨⟨y, mem_closedBall_zero_iff.2 hy.le, hyz⟩, mem_univ _⟩
    obtain ⟨w, hw, hwz⟩ := hzc
    have hwz' : cellMap ((cellCylinderEquiv (C := C) n).symm j) ⟨w, hw⟩ = z :=
      Subtype.ext ((coe_cellMap_apply _ _).trans hwz)
    rw [← hwz', hK']
    exact hψmem _ _

/-- The successive improvements of the homotopy `K`: the `n`-th one carries the cylinder on
`skeletonLT C n` into `skeletonLT C' (n + 1)`, and agrees with the previous one on
`skeletonLT (C × I) n`. -/
private lemma exists_seq_eqOn_mapsTo_skeletonLT_succ (K : C(↥(C ×ˢ (univ : Set I)), C'))
    (hend : ∀ (n : ℕ) (z : ↥(C ×ˢ (univ : Set I))), z.val.1 ∈ (skeletonLT C n : Set X) →
      z.val.2 ∈ ({0, 1} : Set I) → (K z).val ∈ (skeletonLT C' ((n + 1 : ℕ) : ℕ∞) : Set Y))
    (hD : ∀ z : ↥(C ×ˢ (univ : Set I)), z.val.1 ∈ D → (K z).val ∈ E) :
    ∃ K' : ℕ → C(↥(C ×ˢ (univ : Set I)), C'),
      (∀ z, z.val ∈ C ×ˢ {0, 1} ∪ D ×ˢ univ → K' 0 z = K z) ∧
      (∀ n, EqOn (K' (n + 1)) (K' n)
        {z | z.val ∈ (skeletonLT (C ×ˢ (univ : Set I)) ((n + 1 : ℕ) : ℕ∞) : Set (X × I))}) ∧
      ∀ (n : ℕ) (z : ↥(C ×ˢ (univ : Set I))), z.val.1 ∈ (skeletonLT C n : Set X) →
        (K' n z).val ∈ (skeletonLT C' ((n + 1 : ℕ) : ℕ∞) : Set Y) := by
  -- The data carried along: a map agreeing with `K` on the base and satisfying the condition.
  let P (n : ℕ) (L : C(↥(C ×ˢ (univ : Set I)), C')) : Prop :=
    (∀ z, z.val ∈ C ×ˢ {0, 1} ∪ D ×ˢ univ → L z = K z) ∧
      ∀ z : ↥(C ×ˢ (univ : Set I)), z.val.1 ∈ (skeletonLT C n : Set X) →
        (L z).val ∈ (skeletonLT C' ((n + 1 : ℕ) : ℕ∞) : Set Y)
  have h0 : P 0 K := ⟨fun _ _ ↦ rfl, fun z hz ↦
    (skeletonLT _ _).base_subset (hD z (by rwa [Nat.cast_zero, skeletonLT_zero_eq_base] at hz))⟩
  have hstep (n : ℕ) (L : {L // P n L}) : ∃ L' : {L // P (n + 1) L}, EqOn L'.val L.val
      {z | z.val ∈ (skeletonLT (C ×ˢ (univ : Set I)) ((n + 1 : ℕ) : ℕ∞) : Set (X × I))} := by
    obtain ⟨L', hL', hL'mem⟩ := exists_eqOn_mapsTo_skeletonLT_succ n L.val
      (fun z hz h01 ↦ L.property.1 z (Or.inl ⟨z.property.1, h01⟩) ▸ hend _ z hz h01)
      L.property.2
    exact ⟨⟨L', fun z hz ↦ (hL' ((skeletonLT _ _).base_subset hz)).trans (L.property.1 z hz),
      hL'mem⟩, hL'⟩
  choose next hnext using hstep
  let seq (n : ℕ) : {L // P n L} := Nat.rec ⟨K, h0⟩ next n
  exact ⟨fun n ↦ (seq n).val, (seq 0).property.1, fun n ↦ hnext n (seq n),
    fun n ↦ (seq n).property.2⟩

/-- **Cellular approximation of homotopies.** Let `g₀` and `g₁` be maps of relative CW complexes
`(C, D)` and `(C', E)` which carry `skeletonLT C n` into `skeletonLT C' (n + 1)` for every `n`, for
instance cellular maps, and let `H` be a homotopy from `g₀` to `g₁` which carries `D` into `E` at
every time. Then there is a homotopy from `g₀` to `g₁` which agrees with `H` on `D` and carries
`skeletonLT C n` into `skeletonLT C' (n + 1)`, that is the `(n - 1)`-skeleton into the
`n`-skeleton, for every `n`. -/
theorem exists_homotopy_mapsTo_skeletonLT_succ {g₀ g₁ : C(C, C')}
    (hg₀ : ∀ n : ℕ, MapsTo g₀ {x : C | x.val ∈ skeletonLT C n}
      {y : C' | y.val ∈ skeletonLT C' ((n + 1 : ℕ) : ℕ∞)})
    (hg₁ : ∀ n : ℕ, MapsTo g₁ {x : C | x.val ∈ skeletonLT C n}
      {y : C' | y.val ∈ skeletonLT C' ((n + 1 : ℕ) : ℕ∞)})
    (H : g₀.Homotopy g₁) (hD : ∀ t (x : C), x.val ∈ D → (H (t, x)).val ∈ E) :
    ∃ H' : g₀.Homotopy g₁, (∀ t (x : C), x.val ∈ D → H' (t, x) = H (t, x)) ∧
      ∀ (n : ℕ) t (x : C), x.val ∈ skeletonLT C n →
        (H' (t, x)).val ∈ skeletonLT C' ((n + 1 : ℕ) : ℕ∞) := by
  let K : C(↥(C ×ˢ (univ : Set I)), C') :=
    ⟨fun z ↦ H (z.val.2, ⟨z.val.1, z.property.1⟩), by fun_prop⟩
  obtain ⟨K', hK'0, hK's, hK'⟩ := exists_seq_eqOn_mapsTo_skeletonLT_succ K
    (by
      rintro n z hz (h | h)
      · have hz₀ : K z = g₀ ⟨z.val.1, z.property.1⟩ :=
          (congrArg (fun t ↦ H (t, _)) h).trans (H.apply_zero _)
        exact hz₀ ▸ hg₀ n hz
      · have hz₁ : K z = g₁ ⟨z.val.1, z.property.1⟩ :=
          (congrArg (fun t ↦ H (t, _)) h).trans (H.apply_one _)
        exact hz₁ ▸ hg₁ n hz)
    fun z hz ↦ hD _ _ hz
  -- The improvements stabilize on each skeleton of the cylinder, so they converge.
  obtain ⟨G, hG⟩ := exists_continuousMap_prod_complex_of_skeletonLT (C := C ×ˢ (univ : Set I))
    (Z := Unit) (k := 1)
    (fun j ↦ (K' j).comp ⟨fun p ↦ ⟨p.2.val, (skeletonLT _ _).subset_complex p.2.property⟩,
      by fun_prop⟩)
    fun j _ x hx ↦ hK's j (by simpa only [Nat.add_comm 1 j] using hx :)
  have hG' (n : ℕ) (z : ↥(C ×ˢ (univ : Set I)))
      (hz : z.val ∈ (skeletonLT (C ×ˢ (univ : Set I)) ((n + 1 : ℕ) : ℕ∞) : Set (X × I))) :
      G ((), z) = K' n z :=
    hG n () z.val (by simpa only [Nat.add_comm 1 n] using hz)
  have hbase (z : ↥(C ×ˢ (univ : Set I))) (hz : z.val ∈ C ×ˢ {0, 1} ∪ D ×ˢ univ) :
      G ((), z) = K z :=
    (hG' 0 z ((skeletonLT _ _).base_subset hz)).trans (hK'0 z hz)
  refine ⟨⟨⟨fun p ↦ G ((), ⟨(p.2.val, p.1), p.2.property, mem_univ _⟩), by fun_prop⟩,
    fun x ↦ ?_, fun x ↦ ?_⟩, fun t x hx ↦ ?_, fun n t x hx ↦ ?_⟩
  · exact (hbase _ (Or.inl ⟨x.property, by simp⟩)).trans (H.apply_zero x)
  · exact (hbase _ (Or.inl ⟨x.property, by simp⟩)).trans (H.apply_one x)
  · exact hbase _ (Or.inr ⟨hx, mem_univ _⟩)
  · have h := hK' n ⟨(x.val, t), x.property, mem_univ _⟩ hx
    rwa [← hG' n _ (mem_skeletonLT_relCWComplexCylinder hx)] at h

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]

/-- **Cellular approximation of homotopies between maps of spaces which are CW complexes.** If
`g₀, g₁ : X → Y` are homotopic and carry `skeletonLT univ n` into `skeletonLT univ (n + 1)` for
every `n`, for instance if they are cellular, then they are homotopic through a homotopy which does
so at every time. -/
theorem exists_homotopy_mapsTo_skeletonLT_succ_univ {g₀ g₁ : C(X, Y)}
    (hg₀ : ∀ n : ℕ, MapsTo g₀ (skeletonLT (univ : Set X) n)
      (skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞)))
    (hg₁ : ∀ n : ℕ, MapsTo g₁ (skeletonLT (univ : Set X) n)
      (skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞)))
    (h : g₀.Homotopic g₁) :
    ∃ H : g₀.Homotopy g₁, ∀ (n : ℕ) t x, x ∈ skeletonLT (univ : Set X) n →
      H (t, x) ∈ skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) := by
  let e : C(X, (univ : Set X)) := ⟨fun x ↦ ⟨x, mem_univ x⟩, by fun_prop⟩
  let i : C((univ : Set X), X) := ContinuousMap.subtypeVal univ
  let e' : C(Y, (univ : Set Y)) := ⟨fun y ↦ ⟨y, mem_univ y⟩, by fun_prop⟩
  obtain ⟨H, -, hH⟩ := exists_homotopy_mapsTo_skeletonLT_succ (C := (univ : Set X))
    (C' := (univ : Set Y)) (g₀ := e'.comp (g₀.comp i)) (g₁ := e'.comp (g₁.comp i))
    (fun n x hx ↦ hg₀ n hx) (fun n x hx ↦ hg₁ n hx)
    ((ContinuousMap.Homotopic.refl e').comp (h.comp (.refl i))).some fun _ _ hx ↦ hx.elim
  exact ⟨⟨⟨fun p ↦ (H (p.1, e p.2)).val, by fun_prop⟩,
    fun x ↦ congrArg Subtype.val (H.apply_zero (e x)),
    fun x ↦ congrArg Subtype.val (H.apply_one (e x))⟩, fun n t x hx ↦ hH n t (e x) hx⟩

end Homotopies

end TauCeti
