/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Cylinder
public import TauCeti.Topology.CWComplex.Classical.Map
public import TauCeti.Topology.CWComplex.Classical.Pushout
public import TauCeti.Topology.CWComplex.Classical.Sigma
public import TauCeti.Topology.Homotopy.MappingCylinder

/-!
# The mapping cylinder of a cellular map

Let `g : X → Y` be a cellular map of Hausdorff CW complexes. Its mapping cylinder, the quotient of
`I × X ⊕ Y` identifying `(1, x)` with `g x`, is a CW complex (`TauCeti.MappingCylinder.cwComplex`).
Its cells are those of `X`, in the bottom face `t = 0`, those of `Y`, and an `(n + 1)`-cell
`e × (0, 1)` for every `n`-cell `e` of `X`. In particular the bottom face, a copy of `X`, is a
subcomplex: the characteristic map of a cell of `X` followed by the inclusion of the bottom face is
the characteristic map of a cell of the cylinder (`TauCeti.MappingCylinder.coe_map_inclCell`). So
every cellular map is, up to a homotopy equivalence of its target, the inclusion of a subcomplex.

The mapping cylinder is the pushout which glues the cylinder `X × I`, a CW complex relative to
`X × {0, 1}` (`TauCeti.relCWComplexCylinder`), to the CW complex `X ⊕ Y` along the identity of `X`
at `0` and `g` at `1`. This gluing map is cellular as `g` is, so the CW structure is that of
`CategoryTheory.IsPushout.cwComplexOfMapsToSkeletonLT`.

## Main definitions

* `TauCeti.MappingCylinder.cwComplex`: the CW structure on the mapping cylinder of a cellular map.
* `TauCeti.MappingCylinder.inclCell`, `TauCeti.MappingCylinder.mkBaseCell` and
  `TauCeti.MappingCylinder.cylCell`: the cells of the mapping cylinder given by the cells of the
  source and of the target, and by the products of the cells of the source with the open interval.
* `TauCeti.MappingCylinder.cellZeroEquiv` and `TauCeti.MappingCylinder.cellSuccEquiv`: these are all
  the cells.

## Main results

* `TauCeti.MappingCylinder.coe_map_inclCell`, `TauCeti.MappingCylinder.coe_map_mkBaseCell` and
  `TauCeti.MappingCylinder.map_cylCell_apply`: their characteristic maps.
* `TauCeti.MappingCylinder.t2Space_of_cwComplex`: the mapping cylinder is Hausdorff.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0
  (mapping cylinders).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex unitInterval

universe u

namespace TauCeti.MappingCylinder

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

section Ends

/-- The two ends of the mapping cylinder: `X` at `false` and `Y` at `true`. -/
private abbrev End (X Y : Type u) (b : ULift.{u} Bool) : Type u :=
  bif b.down then Y else X

private instance (b : ULift.{u} Bool) : TopologicalSpace (End X Y b) :=
  match b with
  | ⟨false⟩ => ‹TopologicalSpace X›
  | ⟨true⟩ => ‹TopologicalSpace Y›

private instance [T2Space X] [T2Space Y] (b : ULift.{u} Bool) : T2Space (End X Y b) :=
  match b with
  | ⟨false⟩ => ‹T2Space X›
  | ⟨true⟩ => ‹T2Space Y›

private instance [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)] (b : ULift.{u} Bool) :
    CWComplex (univ : Set (End X Y b)) :=
  match b with
  | ⟨false⟩ => ‹CWComplex (univ : Set X)›
  | ⟨true⟩ => ‹CWComplex (univ : Set Y)›

/-- The disjoint union of the two ends. -/
private abbrev Ends (X Y : Type u) : Type u := Σ b, End X Y b

variable (g : C(X, Y))

/-- The two ends of the cylinder. -/
private abbrev cylBase (X : Type u) : Set (X × I) := univ ×ˢ {0, 1} ∪ ∅ ×ˢ univ

omit [TopologicalSpace X] in
private theorem snd_eq_one_of_ne {p : cylBase X} (hp : p.val.2 ≠ 0) : p.val.2 = 1 := by
  simpa [hp] using p.property

/-- The inclusion of an end into the disjoint union of the ends. -/
private def inEnd (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (b : ULift.{u} Bool) :
    C(End X Y b, Ends X Y) :=
  ⟨Sigma.mk b, continuous_sigmaMk⟩

private def leftEnd (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] : C(X, Ends X Y) :=
  inEnd X Y ⟨false⟩

private def rightEnd (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] : C(Y, Ends X Y) :=
  inEnd X Y ⟨true⟩

/-- The gluing map of the ends of the cylinder: the identity at `0` and `g` at `1`. -/
private def glue : C(cylBase X, Ends X Y) where
  toFun p := if p.val.2 = 0 then leftEnd X Y p.val.1 else rightEnd X Y (g p.val.1)
  continuous_toFun := by
    have h : IsClopen {p : cylBase X | p.val.2 = 0} := by
      refine ⟨isClosed_eq (by fun_prop) continuous_const, ?_⟩
      have : {p : cylBase X | p.val.2 = 0} = {p : cylBase X | p.val.2 = 1}ᶜ := by
        ext p
        by_cases hp : p.val.2 = 0
        · simp [hp]
        · simp [snd_eq_one_of_ne hp]
      rw [this]
      exact (isClosed_eq (by fun_prop) continuous_const).isOpen_compl
    refine Continuous.if (fun p hp ↦ by simp [h.frontier_eq] at hp) ?_ ?_
    · exact (leftEnd X Y).continuous.comp
        (continuous_fst.comp continuous_subtypeVal)
    · exact (rightEnd X Y).continuous.comp
        (g.continuous.comp (continuous_fst.comp continuous_subtypeVal))

private def endsMap : C(Ends X Y, MappingCylinder g) :=
  ContinuousMap.sigma fun
    | ⟨false⟩ => incl g
    | ⟨true⟩ => mkBase g

private def cylMap : C(↥((univ : Set X) ×ˢ (univ : Set I)), MappingCylinder g) :=
  (mkCyl g).comp ⟨fun p ↦ (p.val.2, p.val.1), by fun_prop⟩

private theorem glue_apply (p : cylBase X) :
    glue g p = if p.val.2 = 0 then leftEnd X Y p.val.1 else rightEnd X Y (g p.val.1) := rfl

@[simp] private theorem cylMap_apply (p : ↥((univ : Set X) ×ˢ (univ : Set I))) :
    cylMap g p = mkCyl g (p.val.2, p.val.1) := rfl

@[simp] private theorem endsMap_leftEnd (x : X) :
    endsMap g (leftEnd X Y x) = incl g x := rfl

@[simp] private theorem endsMap_rightEnd (y : Y) :
    endsMap g (rightEnd X Y y) = mkBase g y := rfl

private theorem cylMap_eq_endsMap_glue (p : cylBase X) :
    cylMap g ⟨p, mem_univ _, mem_univ _⟩ = endsMap g (glue g p) := by
  rw [cylMap_apply]
  by_cases hp : p.val.2 = 0
  · simp [glue, hp, endsMap, leftEnd, inEnd]
  · simp [glue, snd_eq_one_of_ne hp, endsMap, rightEnd, inEnd]

/-- The map out of the mapping cylinder given by maps out of the cylinder and out of the two ends
which agree on the ends of the cylinder. -/
private def desc {Z : Type u} [TopologicalSpace Z]
    (u : C(↥((univ : Set X) ×ˢ (univ : Set I)), Z)) (v : C(Ends X Y, Z))
    (huv : ∀ p : cylBase X, u ⟨p, mem_univ _, mem_univ _⟩ = v (glue g p)) :
    C(MappingCylinder g, Z) :=
  lift (u.comp ⟨fun q ↦ ⟨(q.2, q.1), mem_univ _, mem_univ _⟩, by fun_prop⟩) (v.comp (rightEnd X Y))
    fun x ↦ (huv ⟨(x, 1), by simp⟩).trans (by simp [glue])

private theorem desc_cylMap {Z : Type u} [TopologicalSpace Z]
    (u : C(↥((univ : Set X) ×ˢ (univ : Set I)), Z)) (v : C(Ends X Y, Z))
    (huv : ∀ p : cylBase X, u ⟨p, mem_univ _, mem_univ _⟩ = v (glue g p))
    (p : ↥((univ : Set X) ×ˢ (univ : Set I))) : desc g u v huv (cylMap g p) = u p :=
  lift_mkCyl _ _

private theorem desc_endsMap {Z : Type u} [TopologicalSpace Z]
    (u : C(↥((univ : Set X) ×ˢ (univ : Set I)), Z)) (v : C(Ends X Y, Z))
    (huv : ∀ p : cylBase X, u ⟨p, mem_univ _, mem_univ _⟩ = v (glue g p))
    (e : Ends X Y) : desc g u v huv (endsMap g e) = v e := by
  obtain ⟨⟨_ | _⟩, x⟩ := e
  · have h : glue g ⟨(x, 0), by simp⟩ = ⟨⟨false⟩, x⟩ := by simp [glue, leftEnd, inEnd]
    rw [← h, ← cylMap_eq_endsMap_glue, desc_cylMap, huv]
  -- On the true summand, `endsMap` reduces to `mkBase` by the definition of `End`.
  · exact lift_mkBase _ _

variable [T2Space X] [CWComplex (univ : Set X)]

attribute [local instance] relCWComplexCylinder

/-- The mapping cylinder is the pushout gluing the cylinder on the source to its two ends. -/
private theorem isPushout :
    IsPushout (relCWBaseInclusion ((univ : Set X) ×ˢ (univ : Set I)))
      (TopCat.ofHom (glue g)) (TopCat.ofHom (cylMap g)) (TopCat.ofHom (endsMap g)) := by
  have w : relCWBaseInclusion ((univ : Set X) ×ˢ (univ : Set I)) ≫ TopCat.ofHom (cylMap g) =
      TopCat.ofHom (glue g) ≫ TopCat.ofHom (endsMap g) := by
    ext p
    -- Composition in TopCat evaluates pointwise and relCWBaseInclusion is subtype inclusion.
    exact cylMap_eq_endsMap_glue g p
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w (fun s ↦ TopCat.ofHom (desc g s.inl.hom s.inr.hom
    fun p ↦ ConcreteCategory.congr_hom s.condition p)) (fun s ↦ ?_) (fun s ↦ ?_)
    fun s m hl hr ↦ ?_⟩⟩
  · ext p
    exact desc_cylMap g _ _ _ p
  · ext p
    exact desc_endsMap g _ _ _ p
  · have hs p := ConcreteCategory.congr_hom s.condition p
    refine TopCat.hom_ext (hom_ext (fun q ↦ ?_) fun y ↦ ?_)
    -- Evaluating the TopCat composites unfolds cylMap on the swapped pair (by Prod eta)
    -- and endsMap via ContinuousMap.sigma on the true summand, giving mkCyl and mkBase.
    · exact (ConcreteCategory.congr_hom hl ⟨(q.2, q.1), mem_univ _, mem_univ _⟩).trans
        (desc_cylMap g _ _ hs _).symm
    · exact (ConcreteCategory.congr_hom hr ⟨⟨true⟩, y⟩).trans (desc_endsMap g _ _ hs _).symm

/-- The mapping cylinder of a map from a Hausdorff CW complex to a Hausdorff space is Hausdorff. -/
theorem t2Space_of_cwComplex [T2Space Y] : T2Space (MappingCylinder g) :=
  (isPushout g).t2Space

attribute [local instance] t2Space_of_cwComplex

variable [T2Space Y] [CWComplex (univ : Set Y)]
variable {g} (hg : ∀ n : ℕ, MapsTo g (skeletonLT (univ : Set X) (n : ℕ∞))
  (skeletonLT (univ : Set Y) (n : ℕ∞)))

include hg in
private theorem glue_mem_skeletonLT (n : ℕ) (c : cell ((univ : Set X) ×ˢ (univ : Set I)) n)
    (p : cylBase X) (hp : (p : X × I) ∈ cellFrontier n c) :
    glue g p ∈ (skeletonLT (univ : Set (Ends X Y)) n : Set (Ends X Y)) := by
  cases n with
  | zero => exact (isEmpty_cell_relCWComplexCylinder_zero.false c).elim
  | succ n =>
    have hx : p.val.1 ∈ skeletonLT (univ : Set X) ((n + 1 : ℕ) : ℕ∞) := by
      refine (closedCell_subset_skeletonLT n (cellCylinderEquiv n c)).trans
        (skeletonLT_mono (by norm_cast)) ?_
      rw [cellFrontier_relCWComplexCylinder] at hp
      exact hp.elim (fun h ↦ cellFrontier_subset_closedCell _ _ h.1) fun h ↦ h.1
    rw [glue_apply]
    split_ifs
    -- The two endpoint inclusions are sigma constructors at false and true, respectively.
    · exact CWComplex.sigmaMk_mem_skeletonLT (X := End X Y) ⟨false⟩ hx
    · exact CWComplex.sigmaMk_mem_skeletonLT (X := End X Y) ⟨true⟩ (hg _ hx)

variable (g) in
/-- **The mapping cylinder of a cellular map is a CW complex.** The source at the bottom and the
target at the top are glued to the cylinder on the source, whose cells are the products of the cells
of the source with the open interval. The cells are listed by
`TauCeti.MappingCylinder.cellZeroEquiv` and `TauCeti.MappingCylinder.cellSuccEquiv`. -/
@[instance_reducible]
def cwComplex (hg : ∀ n : ℕ, MapsTo g (skeletonLT (univ : Set X) (n : ℕ∞))
    (skeletonLT (univ : Set Y) (n : ℕ∞))) : CWComplex (univ : Set (MappingCylinder g)) :=
  (isPushout g).cwComplexOfMapsToSkeletonLT (glue_mem_skeletonLT hg)

/-- The cell of the mapping cylinder given by a cell of the source, in the bottom face. -/
def inclCell (n : ℕ) (c : cell (univ : Set X) n) :
    letI := cwComplex g hg
    cell (univ : Set (MappingCylinder g)) n :=
  ((isPushout g).cwComplexOfMapsToSkeletonLTCellEquiv (glue_mem_skeletonLT hg) n).symm
    (.inl ((CWComplex.sigmaUnivCellEquiv n).symm ⟨⟨false⟩, c⟩))

/-- The characteristic map of a cell of the bottom face is that of the cell of the source, followed
by the inclusion of the source. -/
@[simp]
theorem coe_map_inclCell (n : ℕ) (c : cell (univ : Set X) n) :
    letI := cwComplex g hg
    ⇑(map n (inclCell hg n c)) = incl g ∘ map n c := by
  funext x
  refine ((isPushout g).cwComplexOfMapsToSkeletonLT_map_inl (glue_mem_skeletonLT hg) n _ x).trans ?_
  rw [CWComplex.coe_map_sigmaUniv]
  -- `TopCat.ofHom` evaluates the underlying map, and the false summand is `leftEnd`.
  exact endsMap_leftEnd g _

/-- The cell of the mapping cylinder given by a cell of the target. -/
def mkBaseCell (n : ℕ) (c : cell (univ : Set Y) n) :
    letI := cwComplex g hg
    cell (univ : Set (MappingCylinder g)) n :=
  ((isPushout g).cwComplexOfMapsToSkeletonLTCellEquiv (glue_mem_skeletonLT hg) n).symm
    (.inl ((CWComplex.sigmaUnivCellEquiv n).symm ⟨⟨true⟩, c⟩))

/-- The characteristic map of a cell of the target, in the mapping cylinder, is its characteristic
map in the target followed by the inclusion of the target. -/
@[simp]
theorem coe_map_mkBaseCell (n : ℕ) (c : cell (univ : Set Y) n) :
    letI := cwComplex g hg
    ⇑(map n (mkBaseCell hg n c)) = mkBase g ∘ map n c := by
  funext x
  refine ((isPushout g).cwComplexOfMapsToSkeletonLT_map_inl (glue_mem_skeletonLT hg) n _ x).trans ?_
  rw [CWComplex.coe_map_sigmaUniv]
  -- `TopCat.ofHom` evaluates the underlying map, and the true summand is `rightEnd`.
  exact endsMap_rightEnd g _

/-- The cells of the two ends are those of the source and those of the target. -/
private def endsCellEquiv (n : ℕ) :
    (Σ b, cell (univ : Set (End X Y b)) n) ≃ cell (univ : Set X) n ⊕ cell (univ : Set Y) n where
  toFun
    | ⟨⟨false⟩, c⟩ => .inl c
    | ⟨⟨true⟩, c⟩ => .inr c
  invFun := Sum.elim (fun c ↦ ⟨⟨false⟩, c⟩) fun c ↦ ⟨⟨true⟩, c⟩
  left_inv := by rintro ⟨⟨_ | _⟩, c⟩ <;> rfl
  right_inv := by rintro (c | c) <;> rfl

/-- The `(n + 1)`-cell of the mapping cylinder given by an `n`-cell `c` of the source: the product
of `c` with the open interval. -/
def cylCell (n : ℕ) (c : cell (univ : Set X) n) :
    letI := cwComplex g hg
    cell (univ : Set (MappingCylinder g)) (n + 1) :=
  ((isPushout g).cwComplexOfMapsToSkeletonLTCellEquiv (glue_mem_skeletonLT hg) (n + 1)).symm
    (.inr ((cellCylinderEquiv n).symm c))

/-- The characteristic map of the product of an `n`-cell `c` of the source with the open interval.
On the closed unit ball it is the characteristic map of `c` in the first `n` coordinates and the
affine map of `[-1, 1]` onto `[0, 1]` in the last one. -/
@[simp]
theorem map_cylCell_apply (n : ℕ) (c : cell (univ : Set X) n)
    (x : Metric.closedBall (0 : Fin (n + 1) → ℝ) 1) :
    letI := cwComplex g hg
    map (n + 1) (cylCell hg n c) x =
      mkCyl g (projIcc 0 1 zero_le_one ((x.val (Fin.last n) + 1) / 2),
        map n c (Fin.init x.val)) := by
  refine ((isPushout g).cwComplexOfMapsToSkeletonLT_map_inr (glue_mem_skeletonLT hg)
    (n + 1) _ x).trans ?_
  -- The underlying map of TopCat.ofHom is the given continuous map.
  refine (cylMap_apply g _).trans ?_
  simp only [map_relCWComplexCylinder_apply, Equiv.apply_symm_apply]

/-- The `0`-cells of the mapping cylinder are those of the source and those of the target. -/
def cellZeroEquiv :
    letI := cwComplex g hg
    cell (univ : Set (MappingCylinder g)) 0 ≃ cell (univ : Set X) 0 ⊕ cell (univ : Set Y) 0 :=
  letI := cwComplex g hg
  ((isPushout g).cwComplexOfMapsToSkeletonLTCellEquiv (glue_mem_skeletonLT hg) 0).trans
    ((Equiv.sumEmpty _ _).trans ((CWComplex.sigmaUnivCellEquiv 0).trans (endsCellEquiv 0)))

/-- A `0`-cell of the source corresponds to the same cell in the bottom face. -/
@[simp]
theorem cellZeroEquiv_symm_inl (c : cell (univ : Set X) 0) :
    (cellZeroEquiv hg).symm (.inl c) = inclCell hg 0 c := (rfl)

/-- A `0`-cell of the target corresponds to the same cell in the mapping cylinder. -/
@[simp]
theorem cellZeroEquiv_symm_inr (c : cell (univ : Set Y) 0) :
    (cellZeroEquiv hg).symm (.inr c) = mkBaseCell hg 0 c := (rfl)

/-- The `(n + 1)`-cells of the mapping cylinder are the `(n + 1)`-cells of the source and of the
target and the products of the `n`-cells of the source with the open interval. -/
def cellSuccEquiv (n : ℕ) :
    letI := cwComplex g hg
    cell (univ : Set (MappingCylinder g)) (n + 1) ≃
      (cell (univ : Set X) (n + 1) ⊕ cell (univ : Set Y) (n + 1)) ⊕ cell (univ : Set X) n :=
  ((isPushout g).cwComplexOfMapsToSkeletonLTCellEquiv (glue_mem_skeletonLT hg) (n + 1)).trans
    (Equiv.sumCongr ((CWComplex.sigmaUnivCellEquiv (n + 1)).trans (endsCellEquiv (n + 1)))
      (cellCylinderEquiv n))

/-- A cell of the source corresponds to the same cell in the bottom face. -/
@[simp]
theorem cellSuccEquiv_symm_inl_inl (n : ℕ) (c : cell (univ : Set X) (n + 1)) :
    (cellSuccEquiv hg n).symm (.inl (.inl c)) = inclCell hg (n + 1) c := (rfl)

/-- A cell of the target corresponds to the same cell in the mapping cylinder. -/
@[simp]
theorem cellSuccEquiv_symm_inl_inr (n : ℕ) (c : cell (univ : Set Y) (n + 1)) :
    (cellSuccEquiv hg n).symm (.inl (.inr c)) = mkBaseCell hg (n + 1) c := (rfl)

/-- A cell of the source also gives its product with the open interval. -/
@[simp]
theorem cellSuccEquiv_symm_inr (n : ℕ) (c : cell (univ : Set X) n) :
    (cellSuccEquiv hg n).symm (.inr c) = cylCell hg n c := (rfl)

@[simp]
theorem cellZeroEquiv_inclCell (c : cell (univ : Set X) 0) :
    (cellZeroEquiv hg) (inclCell hg 0 c) = .inl c := by
  rw [← Equiv.eq_symm_apply, cellZeroEquiv_symm_inl]

@[simp]
theorem cellZeroEquiv_mkBaseCell (c : cell (univ : Set Y) 0) :
    (cellZeroEquiv hg) (mkBaseCell hg 0 c) = .inr c := by
  rw [← Equiv.eq_symm_apply, cellZeroEquiv_symm_inr]

@[simp]
theorem cellSuccEquiv_inclCell (n : ℕ) (c : cell (univ : Set X) (n + 1)) :
    (cellSuccEquiv hg n) (inclCell hg (n + 1) c) = .inl (.inl c) := by
  rw [← Equiv.eq_symm_apply, cellSuccEquiv_symm_inl_inl]

@[simp]
theorem cellSuccEquiv_mkBaseCell (n : ℕ) (c : cell (univ : Set Y) (n + 1)) :
    (cellSuccEquiv hg n) (mkBaseCell hg (n + 1) c) = .inl (.inr c) := by
  rw [← Equiv.eq_symm_apply, cellSuccEquiv_symm_inl_inr]

@[simp]
theorem cellSuccEquiv_cylCell (n : ℕ) (c : cell (univ : Set X) n) :
    (cellSuccEquiv hg n) (cylCell hg n c) = .inr c := by
  rw [← Equiv.eq_symm_apply, cellSuccEquiv_symm_inr]

end Ends

end TauCeti.MappingCylinder
