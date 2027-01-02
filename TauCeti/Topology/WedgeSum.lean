/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.Extension.NeighborhoodDeformation
public import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# The wedge sum of a family of pointed spaces

The wedge sum `⋁ᵢ Xᵢ` of a family of pointed spaces `(Xᵢ, xᵢ)` is the disjoint union of the
`Xᵢ` with all the base points `xᵢ` identified to a single wedge point, carrying the quotient
topology.  A wedge of circles is the basic example: its fundamental group is the free group on
the circles, computed from the Seifert--van Kampen theorem in
`TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum`.

The wedge point is added as a separate point before taking the quotient, so the wedge sum of the
empty family is a point rather than empty.  Concretely the wedge sum is the quotient of
`Unit ⊕ Σ i, X i` by the kernel of the normalization which replaces each base point by the extra
point; the quotient presentation is private, and the wedge sum is used through the wedge point
`TauCeti.WedgeSum.base`, the inclusions `TauCeti.WedgeSum.incl` of the summands, which points they
identify (`TauCeti.WedgeSum.incl_eq_incl_iff`), the induction principle `TauCeti.WedgeSum.ind` and
the universal property `TauCeti.WedgeSum.lift`.

## Main declarations

* `TauCeti.WedgeSum`: the wedge sum of a family of pointed spaces, with its wedge point
  `TauCeti.WedgeSum.base` and the inclusions `TauCeti.WedgeSum.incl` of the summands.
* `TauCeti.WedgeSum.bijOn_incl`: the inclusions map the disjoint union of the summands without their
  base points bijectively onto the complement of the wedge point.
* `TauCeti.WedgeSum.isOpen_iff`, `TauCeti.WedgeSum.isClosed_iff`,
  `TauCeti.WedgeSum.continuous_iff`: a set is open (closed) and a map is continuous exactly when
  its preimage (composition) on every summand is.
* `TauCeti.WedgeSum.mem_nhds_base_iff`, `TauCeti.WedgeSum.isClosed_singleton_base_iff`: the
  neighbourhoods of the wedge point, and when it is closed.
* `TauCeti.WedgeSum.neighborhoodDeformation`: if neighbourhoods of the base points of the summands
  deform into them, so does a neighbourhood of the wedge point.
* `TauCeti.WedgeSum.isOpen_image_incl`: an open subset of a summand avoiding its base point is
  open in the wedge sum.
* `TauCeti.WedgeSum.lift`: the universal property, with `TauCeti.WedgeSum.hom_ext`, and
  `TauCeti.WedgeSum.liftProd`, its form for maps out of `Z × ⋁ᵢ Xᵢ`, which builds homotopies out
  of a wedge sum.
* `TauCeti.WedgeSum.homotopyRelOfIncl` and `TauCeti.WedgeSum.homotopicRel_iff`: two maps out of a
  wedge sum are homotopic relative to a set containing the wedge point exactly when they agree at
  the wedge point and their restrictions to every summand are homotopic relative to its preimage.
* `TauCeti.WedgeSum.proj`: the retraction of a wedge sum onto one summand, collapsing the others
  to the base point. The retractions separate points, so a wedge sum of Hausdorff spaces is
  Hausdorff, and show every summand inclusion is a topological embedding
  (`TauCeti.WedgeSum.isEmbedding_incl`), closed exactly when every other base point is closed
  (`TauCeti.WedgeSum.isClosedEmbedding_incl_iff`).
* `TauCeti.WedgeSum.subtypeVal`, `TauCeti.WedgeSum.isEmbedding_subtypeVal`, and
  `TauCeti.WedgeSum.isOpenEmbedding_subtypeVal_iff`: the wedge sum of subsets containing the base
  points embeds into the whole wedge sum, and is an open subspace exactly when every subset is open.
* A finite wedge sum of compact spaces is compact, as a quotient of their disjoint union.
* `TauCeti.WedgeSum.locallyPathConnectedSpace`: a wedge sum of locally path-connected spaces is
  locally path-connected.
* `TauCeti.WedgeSum.homotopicRel_id_const_iff` and `TauCeti.WedgeSum.contractibleSpace`: a wedge
  sum deformation retracts onto its wedge point exactly when every summand deformation retracts
  onto its base point, and in particular is then contractible.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, the wedge sum in "Operations on spaces".
-/

public section

noncomputable section

namespace TauCeti

open Set Topology

universe u v w

variable {ι : Type u} {X : ι → Type v} [∀ i, TopologicalSpace (X i)]

/-- The normal form of a point of `Unit ⊕ Σ i, X i` for the wedge sum: the extra point and every
base point `x i` are sent to `none`, and every other point to itself.  Two points have the same
normal form exactly when the wedge sum identifies them. -/
private def wedgeNormalize (x : ∀ i, X i) (a : Unit ⊕ Σ i, X i) : Option (Σ i, X i) :=
  open Classical in a.elim (fun _ => none) fun p => if p.2 = x p.1 then none else some p

/-- The **wedge sum** of the pointed spaces `(X i, x i)`: their disjoint union with all the base
points identified to one wedge point.  It carries the quotient topology, and the wedge sum of the
empty family is a point.

The presentation as a quotient is private: points of the wedge sum come from
`TauCeti.WedgeSum.base` and `TauCeti.WedgeSum.incl`, which points they identify from
`TauCeti.WedgeSum.incl_eq_incl_iff` and `TauCeti.WedgeSum.incl_eq_base_iff`, maps out of it from
`TauCeti.WedgeSum.lift`, and statements about all of its points from `TauCeti.WedgeSum.ind`. -/
def WedgeSum (x : ∀ i, X i) : Type max u v :=
  Quotient (Setoid.ker (wedgeNormalize x))

namespace WedgeSum

variable {x : ∀ i, X i}

/-! The topology is transported from the private quotient; the instance is `@[no_expose]`, which
is what lets its body name the private constant. -/

@[no_expose] instance : TopologicalSpace (WedgeSum x) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker (wedgeNormalize x))))

/-- The wedge point of the wedge sum, to which all the base points are glued. -/
def base (x : ∀ i, X i) : WedgeSum x :=
  Quotient.mk _ (.inl ())

/-- The inclusion of the `i`-th summand into the wedge sum. -/
def incl (x : ∀ i, X i) (i : ι) : C(X i, WedgeSum x) :=
  ⟨fun y => Quotient.mk _ (.inr ⟨i, y⟩), continuous_quot_mk.comp (by fun_prop)⟩

private lemma incl_eq_incl_iff' {i j : ι} {y : X i} {z : X j} :
    incl x i y = incl x j z ↔ wedgeNormalize x (.inr ⟨i, y⟩) = wedgeNormalize x (.inr ⟨j, z⟩) :=
  Quotient.eq (r := Setoid.ker (wedgeNormalize x))

private lemma incl_eq_base_iff' {i : ι} {y : X i} :
    incl x i y = base x ↔ wedgeNormalize x (.inr ⟨i, y⟩) = wedgeNormalize x (.inl ()) :=
  Quotient.eq (r := Setoid.ker (wedgeNormalize x))

/-- A point of a summand is glued to the wedge point exactly when it is the base point. -/
@[simp]
lemma incl_eq_base_iff {i : ι} {y : X i} : incl x i y = base x ↔ y = x i := by
  rw [incl_eq_base_iff']
  simp only [wedgeNormalize, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h <;> simp [h]

/-- The base point of every summand is glued to the wedge point. -/
@[simp]
lemma incl_apply_self (i : ι) : incl x i (x i) = base x :=
  incl_eq_base_iff.2 rfl

@[simp]
lemma preimage_incl_singleton_base (i : ι) : incl x i ⁻¹' {base x} = {x i} := by
  ext y
  simp

/-- Points of two summands are identified in the wedge sum exactly when both are base points or
they are the same point of the same summand. -/
lemma incl_eq_incl_iff {i j : ι} {y : X i} {z : X j} :
    incl x i y = incl x j z ↔ (y = x i ∧ z = x j) ∨ (⟨i, y⟩ : Σ i, X i) = ⟨j, z⟩ := by
  rw [incl_eq_incl_iff']
  simp only [wedgeNormalize, Sum.elim_inr]
  split_ifs with hy hz hz <;> grind

/-- Points of two distinct summands are identified in the wedge sum exactly when both are base
points. -/
@[simp]
lemma incl_eq_incl_iff_of_ne {i j : ι} (hij : i ≠ j) {y : X i} {z : X j} :
    incl x i y = incl x j z ↔ y = x i ∧ z = x j := by
  rw [incl_eq_incl_iff]
  simp [hij]

@[simp]
lemma incl_inj {i : ι} {y z : X i} : incl x i y = incl x i z ↔ y = z := by
  rw [incl_eq_incl_iff]
  grind

lemma incl_injective (i : ι) : Function.Injective (incl x i) :=
  fun _ _ h => incl_inj.1 h

@[simp]
lemma preimage_incl_range_incl_of_ne {i j : ι} (hij : j ≠ i) :
    incl x j ⁻¹' range (incl x i) = {x j} := by
  ext z
  simp [hij.symm]

/-- Every point of the wedge sum is the wedge point or comes from a summand. -/
@[elab_as_elim]
lemma ind {p : WedgeSum x → Prop} (base : p (base x)) (incl : ∀ i (y : X i), p (incl x i y))
    (w : WedgeSum x) : p w := by
  induction w using Quotient.ind with
  | _ a => cases a with
    | inl u => exact base
    | inr q => exact incl q.1 q.2

/-- Away from the base points, the inclusions of the summands map the disjoint union of the summands
bijectively onto the complement of the wedge point. -/
theorem bijOn_incl (x : ∀ i, X i) :
    BijOn (fun p : Σ i, X i => incl x p.1 p.2) {p | p.2 ∈ ({x p.1} : Set (X p.1))}ᶜ {base x}ᶜ := by
  refine ⟨fun p hp h => hp (incl_eq_base_iff.1 h), ?_, fun w hw => ?_⟩
  · rintro ⟨i, y⟩ hy ⟨j, z⟩ - h
    exact ((incl_eq_incl_iff.1 h).resolve_left fun h => hy h.1)
  · induction w using ind with
    | base => exact absurd rfl hw
    | incl i y => exact ⟨⟨i, y⟩, fun h => hw (incl_eq_base_iff.2 h), rfl⟩

instance : Inhabited (WedgeSum x) :=
  ⟨base x⟩

omit [∀ i, TopologicalSpace (X i)] in
/-- The wedge sum of subsingletons is a point. -/
instance [∀ i, Subsingleton (X i)] : Subsingleton (WedgeSum x) := by
  have h (w : WedgeSum x) : w = base x := by
    induction w using Quotient.ind with
    | _ a =>
      cases a with
      | inl => rfl
      | inr q =>
        exact (Quotient.eq (r := Setoid.ker (wedgeNormalize x))).2 <| by
          simp [wedgeNormalize, Subsingleton.elim q.2 (x q.1)]
  exact ⟨fun v w => (h v).trans (h w).symm⟩

omit [∀ i, TopologicalSpace (X i)] in
/-- The wedge sum of the empty family is a point. -/
instance [IsEmpty ι] : Subsingleton (WedgeSum x) :=
  have : ∀ i, Subsingleton (X i) := isEmptyElim
  inferInstance

/-- **The wedge sum is a quotient of `Unit ⊕ Σ i, X i`.** -/
theorem isQuotientMap_sumElim :
    IsQuotientMap (Sum.elim (fun _ : Unit => base x) fun q : Σ i, X i => incl x q.1 q.2) := by
  have h : (Sum.elim (fun _ : Unit => base x) fun q : Σ i, X i => incl x q.1 q.2) =
      Quotient.mk (Setoid.ker (wedgeNormalize x)) := by
    funext a
    cases a <;> rfl
  rw [h]
  exact isQuotientMap_quot_mk

/-- A subset of the wedge sum is open exactly when its preimage in every summand is open. -/
theorem isOpen_iff {S : Set (WedgeSum x)} : IsOpen S ↔ ∀ i, IsOpen (incl x i ⁻¹' S) := by
  rw [← isQuotientMap_sumElim.isOpen_preimage, isOpen_sum_iff, isOpen_sigma_iff]
  exact and_iff_right (isOpen_discrete _)

/-- A subset of the wedge sum is closed exactly when its preimage in every summand is closed. -/
theorem isClosed_iff {S : Set (WedgeSum x)} : IsClosed S ↔ ∀ i, IsClosed (incl x i ⁻¹' S) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

/-- A set containing the wedge point is a neighbourhood of it exactly when its preimage in every
summand is a neighbourhood of the base point. The first condition is needed when there are no
summands. -/
theorem mem_nhds_base_iff {S : Set (WedgeSum x)} :
    S ∈ 𝓝 (base x) ↔ base x ∈ S ∧ ∀ i, incl x i ⁻¹' S ∈ 𝓝 (x i) := by
  refine ⟨fun h ↦ ⟨mem_of_mem_nhds h, fun i ↦
    (incl x i).continuous.continuousAt.preimage_mem_nhds (by simpa using h)⟩, fun ⟨hS, h⟩ ↦ ?_⟩
  -- The images of the interiors of the preimages glue to an open set.
  refine mem_nhds_iff.2 ⟨{w | w ∈ S ∧ ∀ i y, incl x i y = w → y ∈ interior (incl x i ⁻¹' S)},
    fun _ hw ↦ hw.1, isOpen_iff.2 fun i ↦ ?_, ?_⟩
  · convert isOpen_interior (s := incl x i ⁻¹' S) using 1
    ext y
    refine ⟨fun hy ↦ hy.2 i y rfl,
      fun hy ↦ ⟨(interior_subset hy : y ∈ incl x i ⁻¹' S), fun j z hz ↦ ?_⟩⟩
    obtain ⟨rfl, -⟩ | hz := incl_eq_incl_iff.1 hz
    · exact mem_interior_iff_mem_nhds.2 (h j)
    · cases hz
      exact hy
  · refine ⟨hS, fun i y hy ↦ ?_⟩
    rw [incl_eq_base_iff.1 hy]
    exact mem_interior_iff_mem_nhds.2 (h i)

/-- The wedge point is closed exactly when all the base points are. -/
@[simp]
theorem isClosed_singleton_base_iff : IsClosed ({base x} : Set (WedgeSum x)) ↔
    ∀ i, IsClosed {x i} := by
  simp [isClosed_iff]

/-- A map out of the wedge sum is continuous exactly when its composition with every summand
inclusion is continuous. -/
theorem continuous_iff {Y : Type w} [TopologicalSpace Y] {f : WedgeSum x → Y} :
    Continuous f ↔ ∀ i, Continuous (f ∘ incl x i) := by
  simp only [continuous_def, isOpen_iff, preimage_comp]
  exact ⟨fun h i s hs => h s hs i, fun h s hs i => h i s hs⟩

/-- **Open sets of a summand away from its base point are open in the wedge sum.**  The image of an
open subset of the `i`-th summand which does not contain the base point `x i` is open: it meets no
other summand, and in the `i`-th summand it is the set itself. -/
theorem isOpen_image_incl {i : ι} {S : Set (X i)} (hS : IsOpen S) (hx : x i ∉ S) :
    IsOpen (incl x i '' S) := by
  refine isOpen_iff.2 fun j => ?_
  by_cases hji : j = i
  · subst hji
    rwa [(incl_injective j).preimage_image]
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem fun z ⟨s, hs, hsz⟩ => ?_
    exact hx (((incl_eq_incl_iff_of_ne (Ne.symm hji)).1 hsz).1 ▸ hs)

section Lift

variable {Y : Type w} [TopologicalSpace Y]

/-- **The universal property of the wedge sum.**  Maps out of the summands which send every base
point to the same point assemble into a map out of the wedge sum. -/
def lift (f : ∀ i, C(X i, Y)) (y : Y) (hf : ∀ i, f i (x i) = y) : C(WedgeSum x, Y) :=
  ⟨Quotient.lift (Sum.elim (fun _ => y) fun q => f q.1 q.2) fun a b hab => by
      have hnorm (c : Unit ⊕ Σ i, X i) :
          Sum.elim (fun _ => y) (fun q => f q.1 q.2) c =
            (wedgeNormalize x c).elim y fun q => f q.1 q.2 := by
        cases c with
        | inl => rfl
        | inr q =>
          simp only [Sum.elim_inr, wedgeNormalize]
          split_ifs with h <;> simp [h, hf]
      rw [hnorm a, hnorm b, Setoid.ker_def.1 hab],
    continuous_iff.2 fun i => (f i).continuous⟩

@[simp]
lemma lift_incl (f : ∀ i, C(X i, Y)) (y : Y) (hf : ∀ i, f i (x i) = y) (i : ι) (z : X i) :
    lift f y hf (incl x i z) = f i z := (rfl)

@[simp]
lemma lift_base (f : ∀ i, C(X i, Y)) (y : Y) (hf : ∀ i, f i (x i) = y) :
    lift f y hf (base x) = y := (rfl)

@[simp]
lemma lift_comp_incl (f : ∀ i, C(X i, Y)) (y : Y) (hf : ∀ i, f i (x i) = y) (i : ι) :
    (lift f y hf).comp (incl x i) = f i :=
  ContinuousMap.ext fun _ => lift_incl f y hf i _

/-- **Extensionality for maps out of the wedge sum.**  Two maps out of the wedge sum which agree
at the wedge point and on every summand are equal. -/
@[ext]
theorem hom_ext {f g : C(WedgeSum x, Y)} (hbase : f (base x) = g (base x))
    (h : ∀ i, f.comp (incl x i) = g.comp (incl x i)) : f = g := by
  refine ContinuousMap.ext fun w => ?_
  induction w using ind with
  | base => exact hbase
  | incl i y => exact DFunLike.congr_fun (h i) y

/-- **Maps out of `Z × ⋁ᵢ Xᵢ`.**  When `(Z, Y)` is a locally compact pair (for instance when `Z`
is locally compact, or weakly locally compact with `Y` an `R₁` space), maps `Z × X i → Y` which
agree on `Z × {x i}` with a common map `Z → Y` assemble into a map out of the product of `Z` with
the wedge sum.  For `Z = I` this builds homotopies out of a wedge sum from homotopies of the
summands which keep the base points together. -/
def liftProd {Z : Type*} [TopologicalSpace Z] [LocallyCompactPair Z Y] (f : ∀ i, C(Z × X i, Y))
    (g : C(Z, Y)) (hf : ∀ i z, f i (z, x i) = g z) : C(Z × WedgeSum x, Y) :=
  let F : C(WedgeSum x, C(Z, Y)) :=
    lift (fun i => ((f i).comp ContinuousMap.prodSwap).curry) g fun i =>
      ContinuousMap.ext fun z => hf i z
  ⟨fun p => F p.2 p.1,
    continuous_eval.comp ((F.continuous.comp continuous_snd).prodMk continuous_fst)⟩

@[simp]
lemma liftProd_incl {Z : Type*} [TopologicalSpace Z] [LocallyCompactPair Z Y]
    (f : ∀ i, C(Z × X i, Y)) (g : C(Z, Y)) (hf : ∀ i z, f i (z, x i) = g z) (z : Z) (i : ι)
    (a : X i) : liftProd f g hf (z, incl x i a) = f i (z, a) := (rfl)

@[simp]
lemma liftProd_base {Z : Type*} [TopologicalSpace Z] [LocallyCompactPair Z Y]
    (f : ∀ i, C(Z × X i, Y)) (g : C(Z, Y)) (hf : ∀ i z, f i (z, x i) = g z) (z : Z) :
    liftProd f g hf (z, base x) = g z := (rfl)

open unitInterval in
/-- Deformations of neighbourhoods of the base points of the summands glue to a deformation of a
neighbourhood of the wedge point of the wedge sum. -/
def neighborhoodDeformation (N : ∀ i, NeighborhoodDeformation ({x i} : Set (X i))) :
    NeighborhoodDeformation ({base x} : Set (WedgeSum x)) :=
  have hN (i : ι) (t : I) : incl x i ((N i).deformation (t, x i)) = base x :=
    incl_eq_base_iff.2 ((N i).mapsTo_deformation t (mem_singleton _))
  let D : C(I × WedgeSum x, WedgeSum x) :=
    liftProd (fun i ↦ (incl x i).comp (N i).deformation) (.const I (base x)) hN
  have hD (t : I) (i : ι) (y : X i) : D (t, incl x i y) = incl x i ((N i).deformation (t, y)) :=
    liftProd_incl _ _ hN t i y
  have hD₀ (t : I) : D (t, base x) = base x := liftProd_base _ _ hN t
  { deformation := D
    deformation_zero := ind (hD₀ 0) fun i y ↦ by rw [hD, (N i).deformation_zero]
    mapsTo_deformation := fun t w hw ↦ by rw [mem_singleton_iff.1 hw]; exact hD₀ t
    preimage_deformation_one_mem_nhdsSet := by
      rw [nhdsSet_singleton, mem_nhds_base_iff]
      refine ⟨hD₀ 1, fun i ↦ ?_⟩
      have h := (N i).preimage_deformation_one_mem_nhdsSet
      rw [nhdsSet_singleton] at h
      refine Filter.mem_of_superset h fun y hy ↦ ?_
      rw [mem_preimage, mem_preimage, mem_singleton_iff, hD, incl_eq_base_iff]
      exact hy }

@[simp]
lemma neighborhoodDeformation_deformation_incl
    (N : ∀ i, NeighborhoodDeformation ({x i} : Set (X i))) (t : unitInterval) (i : ι) (y : X i) :
    (neighborhoodDeformation N).deformation (t, incl x i y) =
      incl x i ((N i).deformation (t, y)) := (rfl)

/-- **Gluing relative homotopies over a wedge sum.**  For a subset `S` containing the wedge point,
homotopies of the restrictions of two maps `f g : ⋁ᵢ Xᵢ → Y` to the summands, relative to the
preimages of `S`, glue to a homotopy of `f` and `g` relative to `S`.  The maps must agree at the
wedge point, which is not implied by the homotopies when the family is empty. -/
def homotopyRelOfIncl {f g : C(WedgeSum x, Y)} {S : Set (WedgeSum x)} (hS : base x ∈ S)
    (hbase : f (base x) = g (base x))
    (H : ∀ i, (f.comp (incl x i)).HomotopyRel (g.comp (incl x i)) (incl x i ⁻¹' S)) :
    f.HomotopyRel g S where
  toContinuousMap := liftProd (fun i => (H i).toContinuousMap) (.const _ (f (base x)))
    fun i t => by simpa using (H i).eq_fst t (x := x i) (by simpa using hS)
  map_zero_left w := by
    induction w using ind with
    | base => simp
    | incl i y => simp
  map_one_left w := by
    induction w using ind with
    | base => simpa using hbase
    | incl i y => simp
  prop' t w hw := by
    induction w using ind with
    | base => simp [hbase]
    | incl i y => simpa using (H i).prop' t y hw

@[simp]
lemma homotopyRelOfIncl_apply_incl {f g : C(WedgeSum x, Y)} {S : Set (WedgeSum x)}
    (hS : base x ∈ S) (hbase : f (base x) = g (base x))
    (H : ∀ i, (f.comp (incl x i)).HomotopyRel (g.comp (incl x i)) (incl x i ⁻¹' S))
    (t : unitInterval) (i : ι) (y : X i) :
    homotopyRelOfIncl hS hbase H (t, incl x i y) = H i (t, y) := (rfl)

@[simp]
lemma homotopyRelOfIncl_apply_base {f g : C(WedgeSum x, Y)} {S : Set (WedgeSum x)}
    (hS : base x ∈ S) (hbase : f (base x) = g (base x))
    (H : ∀ i, (f.comp (incl x i)).HomotopyRel (g.comp (incl x i)) (incl x i ⁻¹' S))
    (t : unitInterval) : homotopyRelOfIncl hS hbase H (t, base x) = f (base x) := (rfl)

/-- **Relative homotopy of maps out of a wedge sum is detected on the summands.**  For any subset
`S` containing the wedge point, two maps out of a wedge sum are homotopic relative to `S` exactly
when they agree at the wedge point and their restrictions to every summand are homotopic relative
to its preimage. -/
theorem homotopicRel_iff {f g : C(WedgeSum x, Y)} {S : Set (WedgeSum x)} (hS : base x ∈ S) :
    f.HomotopicRel g S ↔
      f (base x) = g (base x) ∧
        ∀ i, (f.comp (incl x i)).HomotopicRel (g.comp (incl x i)) (incl x i ⁻¹' S) :=
  ⟨fun h => ⟨h.fst_eq_snd hS, fun i => h.precomp (incl x i)⟩,
    fun ⟨hbase, h⟩ => ⟨homotopyRelOfIncl hS hbase fun i => (h i).some⟩⟩

end Lift

section Proj

/-- The retraction of the wedge sum onto its `i`-th summand, collapsing every other summand to
the base point `x i`. -/
def proj (x : ∀ i, X i) (i : ι) : C(WedgeSum x, X i) :=
  open Classical in
  lift (fun j => if h : j = i then h ▸ ContinuousMap.id (X j) else ContinuousMap.const _ (x i))
    (x i) fun j => by
      split_ifs with h
      · subst h
        rfl
      · rfl

@[simp]
lemma proj_incl_self (i : ι) (z : X i) : proj x i (incl x i z) = z := by
  simp [proj]

@[simp]
lemma proj_incl_of_ne {i j : ι} (h : j ≠ i) (z : X j) : proj x i (incl x j z) = x i := by
  simp [proj, h]

@[simp]
lemma proj_base (i : ι) : proj x i (base x) = x i := (rfl)

/-- The retraction onto a summand is a left inverse of its inclusion. -/
@[simp]
lemma proj_comp_incl (i : ι) : (proj x i).comp (incl x i) = ContinuousMap.id (X i) := by
  ext z
  simp

/-- **Every summand embeds into the wedge sum**, with `TauCeti.WedgeSum.proj` as a continuous left
inverse. -/
theorem isEmbedding_incl (i : ι) : IsEmbedding (incl x i) :=
  Function.LeftInverse.isEmbedding (proj_incl_self i) (proj x i).continuous (incl x i).continuous

/-- **When a summand is closed in the wedge sum.**  The `i`-th summand inclusion is a closed
embedding exactly when the base point of every other summand is closed. -/
theorem isClosedEmbedding_incl_iff (i : ι) :
    IsClosedEmbedding (incl x i) ↔ ∀ j ≠ i, IsClosed {x j} := by
  rw [isClosedEmbedding_iff, and_iff_right (isEmbedding_incl i), isClosed_iff]
  refine ⟨fun h j hj => by simpa [hj] using h j, fun h j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simp
  · simpa [hj] using h j hj

/-- Points of the wedge sum are determined by their retractions onto all the summands. -/
theorem proj_injective : Function.Injective fun w : WedgeSum x => fun i => proj x i w := by
  intro v w h
  have h' (i : ι) : proj x i v = proj x i w := congrFun h i
  induction v using ind with
  | base =>
    induction w using ind with
    | base => rfl
    | incl j z =>
      have hz : x j = z := by simpa using h' j
      rw [← hz, incl_apply_self]
  | incl i y =>
    induction w using ind with
    | base => simpa using h' i
    | incl j z =>
      by_cases hij : j = i
      · subst hij
        simpa using h' j
      · have hy : y = x i := by simpa [hij] using h' i
        have hz : x j = z := by simpa [Ne.symm hij] using h' j
        rw [hy, ← hz, incl_apply_self, incl_apply_self]

/-- A point of the wedge sum whose retraction onto the `i`-th summand is not the base point lies in
the `i`-th summand. -/
theorem incl_proj_of_proj_ne {i : ι} {w : WedgeSum x} (hw : proj x i w ≠ x i) :
    incl x i (proj x i w) = w := by
  induction w using ind with
  | base => exact absurd (proj_base i) hw
  | incl j z =>
    by_cases hj : j = i
    · subst hj
      rw [proj_incl_self]
    · exact absurd (proj_incl_of_ne hj z) hw

/-- **The wedge sum of Hausdorff spaces is Hausdorff**: the retractions onto the summands
separate its points. -/
instance [∀ i, T2Space (X i)] : T2Space (WedgeSum x) :=
  .of_injective_continuous proj_injective (continuous_pi fun i => (proj x i).continuous)

end Proj

section Subspace

variable {S : ∀ i, Set (X i)} (hS : ∀ i, x i ∈ S i)

/-- The map from the wedge sum of subsets `S i ∋ x i` of the summands into the wedge sum of the
summands, induced by the inclusions. -/
def subtypeVal : C(WedgeSum fun i => (⟨x i, hS i⟩ : S i), WedgeSum x) :=
  lift (fun i => (incl x i).comp (ContinuousMap.subtypeVal (S i))) (base x) fun _ =>
    incl_apply_self _

@[simp]
lemma subtypeVal_incl (i : ι) (a : S i) : subtypeVal hS (incl _ i a) = incl x i a := (rfl)

@[simp]
lemma subtypeVal_base : subtypeVal hS (base _) = base x := (rfl)

@[simp]
lemma proj_subtypeVal (i : ι) (w : WedgeSum fun i => (⟨x i, hS i⟩ : S i)) :
    proj x i (subtypeVal hS w) = proj _ i w := by
  induction w using ind with
  | base => simp
  | incl j a =>
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

/-- A point of a summand lies in the image of the wedge sum of the subsets `S i ∋ x i` exactly
when it lies in `S i`. -/
lemma incl_mem_range_subtypeVal_iff {i : ι} {z : X i} :
    incl x i z ∈ range (subtypeVal hS) ↔ z ∈ S i := by
  refine ⟨fun ⟨w, hw⟩ => ?_, fun hz => ⟨incl _ i ⟨z, hz⟩, rfl⟩⟩
  induction w using ind with
  | base =>
    rw [subtypeVal_base, eq_comm, incl_eq_base_iff] at hw
    exact hw ▸ hS i
  | incl j a =>
    by_cases hj : j = i
    · subst hj
      rw [subtypeVal_incl, incl_inj] at hw
      exact hw ▸ a.property
    · rw [subtypeVal_incl, incl_eq_incl_iff_of_ne hj] at hw
      exact hw.2 ▸ hS i

@[simp]
lemma preimage_incl_range_subtypeVal (i : ι) : incl x i ⁻¹' range (subtypeVal hS) = S i :=
  Set.ext fun _ => incl_mem_range_subtypeVal_iff hS

lemma base_mem_range_subtypeVal : base x ∈ range (subtypeVal hS) :=
  ⟨base _, rfl⟩

lemma subtypeVal_injective : Function.Injective (subtypeVal hS) := fun _ _ hvw =>
  proj_injective <| funext fun i => Subtype.ext <| by
    simpa [proj_subtypeVal] using congrArg (proj x i) hvw

/-- **The wedge sum of subspaces embeds into the wedge sum.**  For arbitrary subsets `S i ∋ x i`
of the summands, `TauCeti.WedgeSum.subtypeVal` is a topological embedding. -/
theorem isEmbedding_subtypeVal : IsEmbedding (subtypeVal hS) := by
  refine (isEmbedding_iff _).2 ⟨(isInducing_iff _).2 (TopologicalSpace.ext_iff.2 fun O => ?_),
    subtypeVal_injective hS⟩
  rw [isOpen_induced_iff]
  refine ⟨fun hO => ?_, fun ⟨V, hV, hVO⟩ => hVO ▸ hV.preimage (subtypeVal hS).continuous⟩
  have hpre (i : ι) : ∃ U : Set (X i), IsOpen U ∧ Subtype.val ⁻¹' U = incl _ i ⁻¹' O :=
    isOpen_induced_iff.1 ((isOpen_iff.1 hO) i)
  choose U hUo hU using hpre
  have hxU (i : ι) : x i ∈ U i ↔ base _ ∈ O := by
    simpa using Set.ext_iff.1 (hU i) ⟨x i, hS i⟩
  let V : Set (WedgeSum x) :=
    {w | (w = base x → base _ ∈ O) ∧ ∀ i (z : X i), w = incl x i z → z ∈ U i}
  have hVpre (i : ι) : incl x i ⁻¹' V = U i := by
    ext z
    refine ⟨fun hz => hz.2 i z rfl, fun hz => ⟨fun h => ?_, fun j y hy => ?_⟩⟩
    · rw [incl_eq_base_iff.1 h] at hz
      exact (hxU i).1 hz
    · by_cases hj : j = i
      · subst hj
        exact incl_inj.1 hy ▸ hz
      · obtain ⟨rfl, rfl⟩ := (incl_eq_incl_iff_of_ne (Ne.symm hj)).1 hy
        exact (hxU j).2 ((hxU i).1 hz)
  refine ⟨V, isOpen_iff.2 fun i => hVpre i ▸ hUo i, ?_⟩
  ext w
  induction w using ind with
  | base =>
    simp only [mem_preimage, subtypeVal_base, V, mem_ofPred_eq, true_implies]
    refine ⟨fun h => h.1, fun h => ⟨h, fun i z hz => ?_⟩⟩
    rw [incl_eq_base_iff.1 hz.symm]
    exact (hxU i).2 h
  | incl i a =>
    simpa only [mem_preimage, subtypeVal_incl] using
      (Set.ext_iff.1 (hVpre i) a).trans (Set.ext_iff.1 (hU i) a)

/-- **A wedge of open neighbourhoods is an open subspace.**  For subsets `S i ∋ x i` of the
summands, `TauCeti.WedgeSum.subtypeVal` is an open embedding exactly when every `S i` is open. -/
theorem isOpenEmbedding_subtypeVal_iff :
    IsOpenEmbedding (subtypeVal hS) ↔ ∀ i, IsOpen (S i) := by
  rw [isOpenEmbedding_iff, and_iff_right (isEmbedding_subtypeVal hS), isOpen_iff]
  simp

end Subspace

/-- **A finite wedge sum of compact spaces is compact**, as a quotient of the compact space
`Unit ⊕ Σ i, X i`. -/
instance [Finite ι] [∀ i, CompactSpace (X i)] : CompactSpace (WedgeSum x) :=
  isQuotientMap_sumElim.surjective.compactSpace isQuotientMap_sumElim.continuous

/-- **The wedge sum of path-connected spaces is path connected.** -/
instance [∀ i, PathConnectedSpace (X i)] : PathConnectedSpace (WedgeSum x) := by
  have h (w : WedgeSum x) : Joined (base x) w := by
    induction w using ind with
    | base => exact Joined.refl _
    | incl i y =>
      rw [← incl_apply_self (x := x) i]
      exact (PathConnectedSpace.joined (x i) y).map (incl x i).continuous
  exact ⟨⟨base x⟩, fun v w => (h v).symm.trans (h w)⟩

/-- **A wedge sum of locally path-connected spaces is locally path-connected**, as a quotient of
the disjoint union of a point and the summands. -/
instance locallyPathConnectedSpace [∀ i, LocallyPathConnectedSpace (X i)] :
    LocallyPathConnectedSpace (WedgeSum x) :=
  isQuotientMap_sumElim.locallyPathConnectedSpace

/-- **A wedge sum deformation retracts onto its wedge point exactly when every summand
deformation retracts onto its base point.** -/
theorem homotopicRel_id_const_iff :
    (ContinuousMap.id (WedgeSum x)).HomotopicRel (.const (WedgeSum x) (base x)) {base x} ↔
      ∀ i, (ContinuousMap.id (X i)).HomotopicRel (.const (X i) (x i)) {x i} := by
  rw [homotopicRel_iff (mem_singleton _)]
  simp only [ContinuousMap.id_apply, ContinuousMap.const_apply, true_and, ContinuousMap.id_comp,
    ContinuousMap.const_comp, preimage_incl_singleton_base]
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · simpa [ContinuousMap.comp_const] using (h i).comp_continuousMap (proj x i)
  · simpa [ContinuousMap.comp_const] using (h i).comp_continuousMap (incl x i)

/-- **A wedge sum of spaces which deformation retract onto their base points is contractible.** -/
theorem contractibleSpace
    (H : ∀ i, (ContinuousMap.id (X i)).HomotopicRel (.const (X i) (x i)) {x i}) :
    ContractibleSpace (WedgeSum x) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨base x, (homotopicRel_id_const_iff.2 H).homotopic⟩

end WedgeSum

end TauCeti
