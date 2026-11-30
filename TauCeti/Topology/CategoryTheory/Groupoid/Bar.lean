/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Groupoid.PairClassifyingSpace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The topological bar projection

The topologically enriched bar construction of a group uses the existing topological nerves:
the total simplicial space is `topologicalNerve (Codiscrete G)`, and its base is
`topologicalNerve (SingleObj G)`. The pair-groupoid coordinates are homogeneous tuples.
The functor `projection` sends the unique arrow `x → y` to `y⁻¹ * x`; its nerve divides out
simultaneous left translation, with the quotient topology in every degree.

Its thin realization `realizationProjection` is a quotient map between the canonical thin
classifying spaces `thinClassifyingSpace (Codiscrete G)` and
`thinClassifyingSpace (SingleObj G)`. The homogeneous total space is contractible by the
pair-groupoid contraction. These constructions require only a topological group;
well-pointedness enters the universal principal bundle theorem.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 16, §5, p. 128,
  and Chapter 23, §8, pp. 200–201.
-/

public noncomputable section

open CategoryTheory CategoryTheory.SimplicialObject Opposite Topology
open scoped Simplicial

universe u

namespace ContinuousMonoidHom

variable {M N P : Type u} [Monoid M] [Monoid N] [Monoid P]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The map on the topological bar bases induced by a continuous monoid homomorphism. -/
def classifyingSpaceMap (f : M →ₜ* N) : TauCeti.thinClassifyingSpace (SingleObj M) ⟶
    TauCeti.thinClassifyingSpace (SingleObj N) :=
  TauCeti.thinClassifyingSpaceMap f.toMonoidHom.toFunctor (by
    apply (TauCeti.OneObjectGroupoid.arrowHomeomorph N).isInducing.continuous_iff.mpr
    exact (f.continuous.comp (TauCeti.OneObjectGroupoid.arrowHomeomorph M).continuous).congr
      (fun _ ↦ by
        simp [TauCeti.OneObjectGroupoid.arrowHomeomorph_apply,
          Prefunctor.mapTotal]))

@[simp] theorem classifyingSpaceMap_ι (f : M →ₜ* N) (n : ℕ)
    (F : ComposableArrows (SingleObj M) n) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    f.classifyingSpaceMap
      (geometricRealization.ι (TauCeti.topologicalNerve (SingleObj M)) n (F, t)) =
      geometricRealization.ι (TauCeti.topologicalNerve (SingleObj N)) n
        ((f.toMonoidHom.toFunctor.mapComposableArrows n).obj F, t) :=
  TauCeti.thinClassifyingSpaceMap_ι _ _ n F t

@[simp] theorem classifyingSpaceMap_id :
    (ContinuousMonoidHom.id M).classifyingSpaceMap =
      𝟙 (TauCeti.thinClassifyingSpace (SingleObj M)) := by
  apply TauCeti.thinClassifyingSpace.hom_ext
  intro n F t
  rw [classifyingSpaceMap_ι]
  rfl

theorem classifyingSpaceMap_comp (f : M →ₜ* N) (g : N →ₜ* P) :
    (g.comp f).classifyingSpaceMap = f.classifyingSpaceMap ≫ g.classifyingSpaceMap := by
  apply TauCeti.thinClassifyingSpace.hom_ext
  intro n F t
  have h := (congrArg (fun x ↦ g.classifyingSpaceMap x)
    (classifyingSpaceMap_ι f n F t)).trans
      (classifyingSpaceMap_ι g n ((f.toMonoidHom.toFunctor.mapComposableArrows n).obj F) t)
  exact (classifyingSpaceMap_ι (g.comp f) n F t).trans
    (h.symm.trans (TopCat.comp_app f.classifyingSpaceMap g.classifyingSpaceMap _).symm)

end ContinuousMonoidHom

namespace TauCeti.TopologicalBar

variable (G : Type u) [Group G]

/-- The homogeneous bar projection. The inverse in the coordinate function accounts for
Mathlib's convention `h ≫ g = g * h` in `SingleObj G`. -/
def projection : Codiscrete G ⥤ SingleObj G :=
  SingleObj.differenceFunctor (fun x : Codiscrete G ↦ x.as⁻¹)

@[simp] theorem projection_obj (x : Codiscrete G) :
    (projection G).obj x = SingleObj.star G := (rfl)

@[simp] theorem projection_map {x y : Codiscrete G} (f : x ⟶ y) :
    (projection G).map f = y.as⁻¹ * x.as := by
  simp [projection]

/-- Fibres of the bar projection are precisely simultaneous left-translation orbits. -/
theorem projection_eq_iff (n : ℕ) (F H : ComposableArrows (Codiscrete G) n) :
    ((projection G).mapComposableArrows n).obj F =
      ((projection G).mapComposableArrows n).obj H ↔
        ∃ a : G, ∀ i, (H.obj i).as = a * (F.obj i).as := by
  constructor
  · intro h
    refine ⟨(H.obj 0).as * (F.obj 0).as⁻¹, fun i ↦ ?_⟩
    have hi := congrArg (fun K : ComposableArrows (SingleObj G) n ↦
      (K.map (homOfLE (Fin.zero_le i)) : G)) h
    simp only [Functor.mapComposableArrows_obj_map, projection_map] at hi
    simpa [mul_assoc] using congrArg (fun g : G ↦ (H.obj 0).as * g⁻¹) hi.symm
  · rintro ⟨a, ha⟩
    apply ComposableArrows.ext_of_totalArrow
    intro i j hij
    rw [ComposableArrows.totalArrow_def, ComposableArrows.totalArrow_def]
    apply Quiver.Total.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    exact heq_of_eq (by
      simp only [Functor.mapComposableArrows_obj_map, projection_map]
      rw [ha i, ha j]
      simp [mul_assoc])

variable {H : Type u} [Group H]

/-- The homogeneous bar projection commutes strictly with group homomorphisms. -/
theorem projection_naturality (f : G →* H) :
    projection G ⋙ f.toFunctor = Codiscrete.functorOfFun f ⋙ projection H := by
  apply CategoryTheory.Functor.ext
    (F := projection G ⋙ f.toFunctor)
    (G := Codiscrete.functorOfFun f ⋙ projection H) (fun _ ↦ rfl)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The homogeneous bar projection retains the topology of the group. -/
theorem continuous_projection : Continuous (projection G).toPrefunctor.mapTotal := by
  apply (OneObjectGroupoid.arrowHomeomorph G).isInducing.continuous_iff.mpr
  exact ((continuous_fst.comp (PairGroupoid.arrowHomeomorph G).continuous).inv.mul
    (continuous_snd.comp (PairGroupoid.arrowHomeomorph G).continuous)).congr
      (fun _ ↦ by simp [projection, Prefunctor.mapTotal])

/-- The normalized homogeneous lift of a string of group arrows. Its first vertex is `1`. -/
def normalizedLift (n : ℕ) : C(ComposableArrows (SingleObj G) n,
    ComposableArrows (Codiscrete G) n) where
  toFun F := (PairGroupoid.nerveHomeomorph G n).symm
    (fun i ↦ (F.map (homOfLE (Fin.zero_le i)))⁻¹)
  continuous_toFun := (PairGroupoid.nerveHomeomorph G n).symm.continuous.comp
    (continuous_pi fun i ↦ by
      simpa only [Function.comp_def, OneObjectGroupoid.arrowHomeomorph_apply,
        ComposableArrows.totalArrow_def, Pi.inv_def] using
        ((OneObjectGroupoid.arrowHomeomorph G).continuous.comp
          (ComposableArrows.continuous_totalArrow 0 i (Fin.zero_le _))).inv)

@[simp] theorem normalizedLift_obj (n : ℕ) (F : ComposableArrows (SingleObj G) n)
    (i : Fin (n + 1)) :
    ((normalizedLift G n F).obj i).as = (F.map (homOfLE (Fin.zero_le i)))⁻¹ :=
  PairGroupoid.nerveHomeomorph_symm_obj n _ i

@[simp↓] theorem normalizedLift_obj_zero (n : ℕ) (F : ComposableArrows (SingleObj G) n) :
    ((normalizedLift G n F).obj 0).as = 1 := by
  rw [normalizedLift_obj]
  have h : (F.map (homOfLE (Fin.zero_le 0)) : G) = 1 :=
    (F.map_id 0).trans (SingleObj.id_as_one G _)
  rw [h, inv_one]

/-- The section lifts every string of arrows, rather than only its vertices. -/
@[simp] theorem projection_normalizedLift (n : ℕ) (F : ComposableArrows (SingleObj G) n) :
    ((projection G).mapComposableArrows n).obj (normalizedLift G n F) = F := by
  apply ComposableArrows.ext_of_totalArrow
  intro i j hij
  apply (OneObjectGroupoid.arrowHomeomorph G).injective
  simp only [OneObjectGroupoid.arrowHomeomorph_apply, ComposableArrows.totalArrow_def,
    Functor.mapComposableArrows_obj_map, projection_map, normalizedLift_obj, inv_inv]
  have h : (F.map (homOfLE (Fin.zero_le j)) : G) =
      F.map (homOfLE hij) * F.map (homOfLE (Fin.zero_le i)) := by
    simpa only [SingleObj.comp_as_mul, homOfLE_comp] using
      F.map_comp (homOfLE (Fin.zero_le i)) (homOfLE hij)
  apply mul_right_cancel (b := (F.map (homOfLE (Fin.zero_le i)) : G))
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

/-- The map of nerves induced by the bar projection is a quotient map in every degree. -/
theorem isQuotientMap_projection (n : ℕ) :
    IsQuotientMap ((projection G).mapComposableArrows n).obj :=
  IsQuotientMap.of_inverse (normalizedLift G n).continuous
    (ComposableArrows.continuous_mapComposableArrows_obj (continuous_projection G))
    (projection_normalizedLift G n)

/-- The simplicial homogeneous bar projection. Both nerves lie in `TopCat` even though
the native pair and one-object categories have different morphism universes. -/
def simplicialProjection : topologicalNerve (Codiscrete G) ⟶
    topologicalNerve (SingleObj G) where
  app n := TopCat.ofHom ⟨((projection G).mapComposableArrows n.unop.len).obj,
    ComposableArrows.continuous_mapComposableArrows_obj (continuous_projection G)⟩

@[simp] theorem simplicialProjection_app_apply (n : SimplexCategoryᵒᵖ)
    (F : ComposableArrows (Codiscrete G) n.unop.len) :
    (simplicialProjection G).app n F = ((projection G).mapComposableArrows n.unop.len).obj F :=
  (rfl)

/-- The thin topological bar projection, on the canonical classifying-space carriers. -/
def realizationProjection : thinClassifyingSpace (Codiscrete G) ⟶
    thinClassifyingSpace (SingleObj G) :=
  geometricRealization.map (simplicialProjection G)

@[simp] theorem realizationProjection_ι (n : ℕ) (F : ComposableArrows (Codiscrete G) n)
    (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    realizationProjection G
      (geometricRealization.ι
        (topologicalNerve (Codiscrete G)) n (F, t)) =
      geometricRealization.ι
        (topologicalNerve (SingleObj G)) n (((projection G).mapComposableArrows n).obj F, t) :=
  (geometricRealization.map_ι
    (simplicialProjection G) n F t).trans (by rw [simplicialProjection_app_apply])

/-- The realized bar projection is a quotient map in the actual colimit topologies. -/
theorem isQuotientMap_realizationProjection :
    IsQuotientMap (realizationProjection G) := by
  let q : (Σ n : ℕ, (topologicalNerve (Codiscrete G)) _⦋n⦌ ×
      SimplexCategory.toTop.{u}.obj ⦋n⦌) →
      (Σ n : ℕ, (topologicalNerve (SingleObj G)) _⦋n⦌ × SimplexCategory.toTop.{u}.obj ⦋n⦌) :=
    fun p ↦ ⟨p.1, ((projection G).mapComposableArrows p.1).obj p.2.1, p.2.2⟩
  have hq : IsQuotientMap q := IsQuotientMap.of_inverse
    (f := fun p ↦ ⟨p.1, normalizedLift G p.1 p.2.1, p.2.2⟩)
    (continuous_sigma fun n ↦ continuous_sigmaMk.comp
      (((normalizedLift G n).continuous.comp continuous_fst).prodMk continuous_snd))
    (continuous_sigma fun n ↦ continuous_sigmaMk.comp
      (((ComposableArrows.continuous_mapComposableArrows_obj (continuous_projection G)).comp
        continuous_fst).prodMk continuous_snd))
    (by
      rintro ⟨n, F, t⟩
      exact congrArg (fun x ↦ (⟨n, x, t⟩ : Σ n : ℕ,
        (topologicalNerve (SingleObj G)) _⦋n⦌ × SimplexCategory.toTop.{u}.obj ⦋n⦌))
        (projection_normalizedLift G n F))
  have hcomp := (geometricRealization.isQuotientMap_sigma
    (topologicalNerve (SingleObj G))).comp hq
  exact IsQuotientMap.of_comp
    (geometricRealization.isQuotientMap_sigma
      (topologicalNerve (Codiscrete G))).continuous
    (realizationProjection G).hom.continuous
    (by
      have heq : (fun p : Σ n : ℕ, (topologicalNerve (Codiscrete G)) _⦋n⦌ ×
          SimplexCategory.toTop.{u}.obj ⦋n⦌ ↦
          realizationProjection G (geometricRealization.ι
            (topologicalNerve (Codiscrete G)) p.1 p.2)) =
          (fun p ↦ geometricRealization.ι
            (topologicalNerve (SingleObj G)) (q p).1 (q p).2) := by
        funext p
        exact realizationProjection_ι G p.1 p.2.1 p.2.2
      exact Eq.mpr (congrArg (fun f ↦ IsQuotientMap f) heq) hcomp)

variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- Continuous group homomorphisms commute with the actual realized bar projection. -/
@[reassoc] theorem realizationProjection_naturality (f : G →ₜ* H) :
    realizationProjection G ≫ f.classifyingSpaceMap =
      f.toContinuousMap.pairClassifyingSpaceMap ≫ realizationProjection H := by
  apply thinClassifyingSpace.hom_ext
  intro n F t
  have hleft := (TopCat.comp_app (realizationProjection G) f.classifyingSpaceMap
    (geometricRealization.ι (topologicalNerve (Codiscrete G)) n (F, t))).trans <|
      (congrArg (fun x ↦ f.classifyingSpaceMap x) (realizationProjection_ι G n F t)).trans
        (ContinuousMonoidHom.classifyingSpaceMap_ι f n
          (((projection G).mapComposableArrows n).obj F) t)
  have hright := (TopCat.comp_app f.toContinuousMap.pairClassifyingSpaceMap
    (realizationProjection H)
    (geometricRealization.ι (topologicalNerve (Codiscrete G)) n (F, t))).trans <|
      (congrArg (fun x ↦ realizationProjection H x)
        (ContinuousMap.pairClassifyingSpaceMap_ι f.toContinuousMap n F t)).trans
          (realizationProjection_ι H n
            (((Codiscrete.functorOfFun f).mapComposableArrows n).obj F) t)
  have hmiddle := congrArg
    (fun K ↦ geometricRealization.ι (topologicalNerve (SingleObj H)) n (K, t))
    (congrArg (fun Φ : Codiscrete G ⥤ SingleObj H ↦ (Φ.mapComposableArrows n).obj F)
      (projection_naturality G f.toMonoidHom))
  exact hleft.trans (hmiddle.trans hright.symm)

end TauCeti.TopologicalBar
