/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Skeleton.Basic
import TauCeti.Topology.Category.TopCat.Subspace

/-!
# Cellular maps of relative CW complexes

A cellular map preserves the skeletal filtration of a relative CW complex. This condition
ensures that the map restricts to each skeleton and to each consecutive skeletal pair, the
restrictions used to act on cellular chains, with commuting squares inducing commuting skeletal
restrictions (`TauCeti.skeletonMap_comm`, `TauCeti.skeletonMap_univ_comm`); it sends each
`p`-skeleton into the `p`-skeleton (`TauCeti.IsCellular.mapsTo_skeleton`). On `Set.univ`,
`TauCeti.isCellular_univ_iff` characterizes cellularity via `Set.MapsTo` on skeleta. A map carrying
the base into the base and the characteristic map of every cell onto the characteristic map of a
cell of the same dimension is cellular (`TauCeti.isCellular_of_map_eq`,
`TauCeti.isCellular_univ_of_map_eq`, `TauCeti.isCellular_univ_of_cwComplex_of_map_eq`).

Such a map also reflects the skeleta (`Set.MapsTo.mem_skeletonLT_iff_of_map_eq`); for this it is
enough that it carries every open cell into an open cell of the same dimension
(`Set.MapsTo.mem_skeletonLT_iff`). Its range is a subcomplex if it maps the base onto the base
(`TauCeti.rangeSubcomplex`). This applies to the
inclusion of a CW complex into a space obtained from it by gluing cells.

The mathematical source is Hatcher, *Algebraic Topology*, Section 2.2.
-/

public section

open CategoryTheory Metric Topology Topology.RelCWComplex

universe w

namespace TauCeti

variable {X Y Z : Type w} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
  {D : Set X} {E : Set Y} {F : Set Z}
  (C : Set X) [RelCWComplex C D] (C' : Set Y) [RelCWComplex C' E]

/-- A map of relative CW complexes is cellular if it preserves every stage of the skeletal
filtration. In particular, it sends the base (stage zero) into the target base. -/
abbrev IsCellular (f : TopCat.of C ⟶ TopCat.of C') : Prop :=
  ∀ n : ℕ, Set.MapsTo f
    {x : C | x.val ∈ skeletonLT C (n : ℕ∞)}
    {y : C' | y.val ∈ skeletonLT C' (n : ℕ∞)}

/-- The identity map preserves every skeleton. -/
lemma isCellular_id : IsCellular C C (𝟙 (TopCat.of C)) := fun _ _ h ↦ h

/-- The composite of cellular maps is cellular. -/
lemma IsCellular.comp {C'' : Set Z} [RelCWComplex C'' F]
    {f : TopCat.of C ⟶ TopCat.of C'} {g : TopCat.of C' ⟶ TopCat.of C''}
    (hf : IsCellular C C' f) (hg : IsCellular C' C'' g) :
    IsCellular C C'' (f ≫ g) := fun n _ hx ↦ hg n (hf n hx)

variable {C C'} in
/-- A cellular map sends the `m`-skeleton into the `m`-skeleton. -/
lemma IsCellular.mapsTo_skeleton {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
    (m : ℕ) : Set.MapsTo f {x : C | x.val ∈ skeleton C m} {y : C' | y.val ∈ skeleton C' m} :=
  fun _ hx ↦ by simpa [skeleton] using hf (m + 1) (by simpa [skeleton] using hx)

/-- A map of relative CW complexes carrying the base into the base and the characteristic map of
every cell onto the characteristic map of a cell of the same dimension, on the closed unit ball,
is cellular. -/
lemma isCellular_of_map_eq {f : TopCat.of C ⟶ TopCat.of C'}
    (hD : ∀ x : C, x.val ∈ D → (f x).val ∈ E)
    (hf : ∀ (n : ℕ) (i : cell C n), ∃ i' : cell C' n, ∀ x ∈ closedBall (0 : Fin n → ℝ) 1,
      ∀ hx : map n i x ∈ C, (f ⟨map n i x, hx⟩).val = map n i' x) :
    IsCellular C C' f := by
  rintro n ⟨x, hxC⟩ (hx : x ∈ skeletonLT C n)
  change (f ⟨x, hxC⟩).val ∈ skeletonLT C' n  -- the membership of a subtype point in a set
  rw [RelCWComplex.mem_skeletonLT_iff] at hx ⊢
  obtain hxD | ⟨m, hm, i, y, hy, rfl⟩ := hx
  · exact Or.inl (hD _ hxD)
  · obtain ⟨i', hi'⟩ := hf m i
    exact Or.inr ⟨m, hm, i', y, hy, (hi' y (ball_subset_closedBall hy) hxC).symm⟩

/-- For relative CW structures on `Set.univ`, `f : C(X, Y)` is cellular via
`f.restrictPreimage Set.univ` iff `f` maps each skeleton of `X` into that of `Y`. -/
theorem isCellular_univ_iff [RelCWComplex (Set.univ : Set X) D] [RelCWComplex (Set.univ : Set Y) E]
    {f : C(X, Y)} :
    IsCellular (Set.univ : Set X) (Set.univ : Set Y)
      (TopCat.ofHom (f.restrictPreimage Set.univ)) ↔
      ∀ n : ℕ, Set.MapsTo f (skeletonLT (Set.univ : Set X) (n : ℕ∞))
        (skeletonLT (Set.univ : Set Y) (n : ℕ∞)) := by
  rw [TopCat.ofHom_restrictPreimage_univ_eq]
  exact forall_congr' fun _ ↦ ⟨fun hf x hx ↦ @hf ⟨x, trivial⟩ hx, fun hf x hx ↦ @hf x.val hx⟩

/-- A continuous map between relative CW structures on `Set.univ` carrying the base into the base
and each characteristic map onto one of the same dimension on the closed ball is cellular. -/
theorem isCellular_univ_of_map_eq [RelCWComplex (Set.univ : Set X) D]
    [RelCWComplex (Set.univ : Set Y) E] {f : C(X, Y)} (hD : Set.MapsTo f D E)
    (hf : ∀ (n : ℕ) (i : cell (Set.univ : Set X) n), ∃ i' : cell (Set.univ : Set Y) n,
      ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, f (map n i x) = map n i' x) :
    IsCellular (Set.univ : Set X) (Set.univ : Set Y)
      (TopCat.ofHom (f.restrictPreimage Set.univ)) := by
  rw [TopCat.ofHom_restrictPreimage_univ_eq]
  refine isCellular_of_map_eq _ _ (fun _ hx ↦ hD hx) fun n i ↦ ?_
  obtain ⟨i', hi'⟩ := hf n i
  exact ⟨i', fun x hx _ ↦ by simpa [TopCat.ofHom_apply] using hi' x hx⟩

/-- A continuous map from a CW structure on `Set.univ` to a relative CW structure on `Set.univ`
sending each characteristic map onto one of the same dimension on the closed ball is cellular. -/
theorem isCellular_univ_of_cwComplex_of_map_eq [CWComplex (Set.univ : Set X)]
    [RelCWComplex (Set.univ : Set Y) E] {f : C(X, Y)}
    (hf : ∀ (n : ℕ) (i : cell (Set.univ : Set X) n), ∃ i' : cell (Set.univ : Set Y) n,
      ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, f (map n i x) = map n i' x) :
    IsCellular (Set.univ : Set X) (Set.univ : Set Y)
      (TopCat.ofHom (f.restrictPreimage Set.univ)) :=
  isCellular_univ_of_map_eq (Set.mapsTo_empty f E) hf

variable {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)

/-- The restriction of a cellular map to the `n`-th stage of the skeletal filtration. -/
def skeletonMap (n : ℕ) : skeletonObj C n ⟶ skeletonObj C' n :=
  TopCat.ofHom ⟨fun x ↦ ⟨(f ⟨x.val, (skeletonLT C (n : ℕ∞)).subset_complex x.property⟩).val,
    hf n x.property⟩, by fun_prop⟩

/-- Skeletal restrictions of equal cellular maps are equal. -/
lemma skeletonMap_congr {f₁ f₂ : TopCat.of C ⟶ TopCat.of C'} (h : f₁ = f₂)
    (hf₁ : IsCellular C C' f₁) (hf₂ : IsCellular C C' f₂) (n : ℕ) :
    skeletonMap C C' hf₁ n = skeletonMap C C' hf₂ n := by subst h; rfl

/-- On points, the restriction to a skeleton agrees with the original cellular map. -/
@[simp]
lemma skeletonMap_apply (n : ℕ) (x : skeletonObj C n) :
    (skeletonMap C C' hf n).hom.toFun x =
      ⟨(f ⟨x.val, (skeletonLT C (n : ℕ∞)).subset_complex x.property⟩).val, hf n x.property⟩ := by
  simp [skeletonMap]

/-- Restriction of a cellular map commutes with inclusions of skeleta. -/
@[reassoc]
lemma skeletonMap_comp_inclusion {n m : ℕ} (h : n ≤ m) :
    skeletonMap C C' hf n ≫
      TopCat.ofHom (ContinuousMap.inclusion (skeletonLT_mono (C := C') (mod_cast h))) =
    TopCat.ofHom (ContinuousMap.inclusion (skeletonLT_mono (C := C) (mod_cast h))) ≫
      skeletonMap C C' hf m := by
  ext x
  rfl

/-- Restriction of a cellular map commutes with inclusion of a skeleton into the complex. -/
@[reassoc]
lemma skeletonMap_comp_inclusion_complex (n : ℕ) :
    skeletonMap C C' hf n ≫
      TopCat.ofHom (ContinuousMap.inclusion (skeletonLT C' n).subset_complex) =
    TopCat.ofHom (ContinuousMap.inclusion (skeletonLT C n).subset_complex) ≫ f := by
  ext x
  rfl

/-- Restriction of the identity map to a skeleton is the identity. -/
@[simp]
lemma skeletonMap_id (n : ℕ) :
    skeletonMap C C (isCellular_id C) n = 𝟙 (skeletonObj C n) := by
  ext x
  rfl

variable (C'' : Set Z) [RelCWComplex C'' F]
  {g : TopCat.of C' ⟶ TopCat.of C''} (hg : IsCellular C' C'' g)

/-- Restriction to a skeleton respects composition of cellular maps. -/
@[reassoc]
lemma skeletonMap_comp (n : ℕ) :
    skeletonMap C C'' (IsCellular.comp C C' hf hg) n =
      skeletonMap C C' hf n ≫ skeletonMap C' C'' hg n := by
  ext x
  rfl

/-- For a commuting square of cellular morphisms of relative CW complexes, the induced
restrictions `skeletonMap` commute on every skeleton. -/
@[reassoc]
theorem skeletonMap_comm {X₁ X₂ Y₁ Y₂ : Type w}
    [TopologicalSpace X₁] [T2Space X₁] [TopologicalSpace X₂] [T2Space X₂]
    [TopologicalSpace Y₁] [T2Space Y₁] [TopologicalSpace Y₂] [T2Space Y₂]
    {C₁ D₁ : Set X₁} {C₂ D₂ : Set X₂} {C₁' E₁ : Set Y₁} {C₂' E₂ : Set Y₂}
    [RelCWComplex C₁ D₁] [RelCWComplex C₂ D₂] [RelCWComplex C₁' E₁] [RelCWComplex C₂' E₂]
    {i₁ : TopCat.of C₁ ⟶ TopCat.of C₁'} {i₂ : TopCat.of C₂ ⟶ TopCat.of C₂'}
    {f : TopCat.of C₁ ⟶ TopCat.of C₂} {g : TopCat.of C₁' ⟶ TopCat.of C₂'}
    (hi₁ : IsCellular C₁ C₁' i₁) (hi₂ : IsCellular C₂ C₂' i₂)
    (hf : IsCellular C₁ C₂ f) (hg : IsCellular C₁' C₂' g) (hcomm : i₁ ≫ g = f ≫ i₂) (n : ℕ) :
    skeletonMap C₁ C₁' hi₁ n ≫ skeletonMap C₁' C₂' hg n =
      skeletonMap C₁ C₂ hf n ≫ skeletonMap C₂ C₂' hi₂ n := by
  rw [← skeletonMap_comp, ← skeletonMap_comp]
  exact skeletonMap_congr C₁ C₂' hcomm _ _ n

/-- For a commuting square of continuous maps that are cellular on `Set.univ`, the induced
restrictions `skeletonMap` commute on every skeleton. -/
@[reassoc]
theorem skeletonMap_univ_comm {X₁ X₂ Y₁ Y₂ : Type w}
    [TopologicalSpace X₁] [T2Space X₁] [TopologicalSpace X₂] [T2Space X₂]
    [TopologicalSpace Y₁] [T2Space Y₁] [TopologicalSpace Y₂] [T2Space Y₂]
    {D₁ : Set X₁} {D₂ : Set X₂} {E₁ : Set Y₁} {E₂ : Set Y₂}
    [RelCWComplex (Set.univ : Set X₁) D₁] [RelCWComplex (Set.univ : Set X₂) D₂]
    [RelCWComplex (Set.univ : Set Y₁) E₁] [RelCWComplex (Set.univ : Set Y₂) E₂]
    {i₁ : C(X₁, Y₁)} {i₂ : C(X₂, Y₂)} {f : C(X₁, X₂)} {g : C(Y₁, Y₂)}
    (hi₁ : IsCellular (Set.univ : Set X₁) (Set.univ : Set Y₁)
      (TopCat.ofHom (i₁.restrictPreimage Set.univ)))
    (hi₂ : IsCellular (Set.univ : Set X₂) (Set.univ : Set Y₂)
      (TopCat.ofHom (i₂.restrictPreimage Set.univ)))
    (hf : IsCellular (Set.univ : Set X₁) (Set.univ : Set X₂)
      (TopCat.ofHom (f.restrictPreimage Set.univ)))
    (hg : IsCellular (Set.univ : Set Y₁) (Set.univ : Set Y₂)
      (TopCat.ofHom (g.restrictPreimage Set.univ)))
    (hcomm : ∀ x, g (i₁ x) = i₂ (f x)) (n : ℕ) :
    skeletonMap _ _ hi₁ n ≫ skeletonMap _ _ hg n =
      skeletonMap _ _ hf n ≫ skeletonMap _ _ hi₂ n := by
  refine skeletonMap_comm hi₁ hi₂ hf hg ?_ n
  rw [TopCat.ofHom_restrictPreimage_univ_eq, TopCat.ofHom_restrictPreimage_univ_eq,
    TopCat.ofHom_restrictPreimage_univ_eq, TopCat.ofHom_restrictPreimage_univ_eq]
  refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
  simpa [TopCat.ofHom_apply] using hcomm x.val

section Range

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {D : Set X} {C' E : Set Y} [RelCWComplex C' E]

section

variable [RelCWComplex (Set.univ : Set X) D]

/-- The range of a map of relative CW complexes `f : X → C'` as a subcomplex of `C'`, when `f` maps
the base onto the base and carries the characteristic map of every cell `i`, on the closed unit
ball, onto that of a cell `ι n i` of the same dimension. Its cells are the cells `ι n i`. -/
def rangeSubcomplex (f : X → Y)
    (ι : ∀ n, cell (Set.univ : Set X) n → cell C' n)
    (hι : ∀ n i, ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, f (map n i x) = map n (ι n i) x)
    (hD : f '' D = E) : Subcomplex C' :=
  have himage {n : ℕ} (i : cell (Set.univ : Set X) n) {s : Set (Fin n → ℝ)}
      (hs : s ⊆ closedBall 0 1) : map n (ι n i) '' s = f '' (map n i '' s) := by
    rw [Set.image_image]
    exact Set.image_congr fun x hx ↦ (hι n i x (hs hx)).symm
  RelCWComplex.Subcomplex.mk' _ (Set.range f) (fun n ↦ Set.range (ι n))
    (by
      rintro n ⟨_, i, rfl⟩
      rw [closedCell, himage i subset_rfl]
      exact Set.image_subset_range _ _)
    (by
      refine .trans ?_ ((congrArg (f '' ·) (RelCWComplex.union_iUnion_openCell_eq_complex
        (C := (Set.univ : Set X)))).trans Set.image_univ)
      simp only [Set.image_union, hD, Set.iUnion_coe_set, Set.mem_range, Set.iUnion_exists,
        Set.iUnion_iUnion_eq', Set.image_iUnion, openCell, himage _ ball_subset_closedBall])

variable (f : X → Y) (ι : ∀ n, cell (Set.univ : Set X) n → cell C' n)
  (hι : ∀ n i, ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, f (map n i x) = map n (ι n i) x)
  (hD : f '' D = E)

@[simp]
theorem coe_rangeSubcomplex : (rangeSubcomplex f ι hι hD : Set Y) = Set.range f :=
  (rfl)

/-- The points of the range subcomplex are the points of the range. -/
@[simp]
theorem mem_rangeSubcomplex {y : Y} : y ∈ rangeSubcomplex f ι hι hD ↔ y ∈ Set.range f := by
  rw [← SetLike.mem_coe, coe_rangeSubcomplex]

@[simp]
theorem rangeSubcomplex_I (n : ℕ) : (rangeSubcomplex f ι hι hD).I n = Set.range (ι n) :=
  (rfl)

end

variable [T2Space X] {C : Set X} [RelCWComplex C D] {f : X → Y}

/-- A map of relative CW complexes carrying the base into the base and every open cell into an open
cell of the same dimension preserves and reflects the skeleta. -/
theorem _root_.Set.MapsTo.mem_skeletonLT_iff (hD : Set.MapsTo f D E)
    (hf : ∀ (n : ℕ) (i : cell C n), ∃ j : cell C' n, Set.MapsTo f (openCell n i) (openCell n j))
    {n : ℕ∞} {x : X} (hx : x ∈ C) : f x ∈ skeletonLT C' n ↔ x ∈ skeletonLT C n := by
  simp only [RelCWComplex.mem_skeletonLT_iff]
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hxD ↦ ?_
    obtain ⟨m, i, hi⟩ : ∃ m, ∃ i : cell C m, x ∈ openCell m i := by
      simpa [hxD] using (RelCWComplex.union_iUnion_openCell_eq_complex (C := C)).superset hx
    -- The image of `x` lies in an open cell of the same dimension, so in no other one, and not in
    -- the base.
    obtain ⟨i', hi'⟩ := hf m i
    obtain h | ⟨k, hk, j, hj⟩ := h
    · exact (Set.disjoint_left.1 (disjointBase m i') (hi' hi) h).elim
    · cases eq_of_not_disjoint_openCell (Set.not_disjoint_iff.2 ⟨_, hi' hi, hj⟩)
      exact ⟨_, hk, i, hi⟩
  · refine Or.imp (@hD x) ?_
    rintro ⟨k, hk, i, hi⟩
    obtain ⟨i', hi'⟩ := hf k i
    exact ⟨k, hk, i', hi' hi⟩

/-- A map of relative CW complexes carrying the base into the base and each characteristic map onto
one of the same dimension on the closed ball preserves and reflects the skeleta. -/
theorem _root_.Set.MapsTo.mem_skeletonLT_iff_of_map_eq (hD : Set.MapsTo f D E)
    (hf : ∀ (n : ℕ) (i : cell C n), ∃ i' : cell C' n,
      ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, f (map n i x) = map n i' x)
    {n : ℕ∞} {x : X} (hx : x ∈ C) : f x ∈ skeletonLT C' n ↔ x ∈ skeletonLT C n :=
  hD.mem_skeletonLT_iff (fun n i ↦ (hf n i).imp fun i' hi' ↦ by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, (hi' y (ball_subset_closedBall hy)).symm⟩) hx

end Range

end TauCeti
