/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Topology.Category.TopCat.OpenEmbedding
import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Topology.Homotopy.Trans

/-!
# Attaching families of cells over a parameter space

Let `A` be a subspace of a space `Y`, and let `α i : P × ∂D^{k i} → A` be continuous families of
attaching maps, parametrized by a space `P`. Attaching, over each `p ∈ P`, one disc `D^{k i}` along
each `α i p` gives the *fiberwise adjunction space*

`(P × A) ∪_α ⨆ᵢ (P × D^{k i})`,

the pushout in `TopCat` of `(p, s) ↦ (p, α i (p, s))` along the inclusions
`P × ∂D^{k i} → P × D^{k i}` (`TauCeti.fiberwiseCellAttachment`). It lies over `P`
(`TauCeti.fiberwiseCellAttachmentProj`), and its points over `p` are those of the attachment
`A ∪_{α p} ⨆ᵢ D^{k i}`.
Characteristic families `χ i : P × D^{k i} → Y` restricting to `α i` on the boundary spheres induce
the comparison map `(P × A) ∪_α ⨆ᵢ (P × D^{k i}) → P × Y` over `P`
(`TauCeti.fiberwiseCellComparison`). These are the families of cell attachments met when the charts
of a Morse function at a critical level vary continuously with a parameter.

Homotopy inverses of comparison maps come from two sources. A left homotopy inverse of `Φ₀`
transfers to `Φ₁` along a map `X₁ → X₀` over `P` which is a homotopy equivalence relative to
`P × A` compatible with the comparison maps, such as a fiberwise reattachment map with its inverse
(`TauCeti.exists_homotopyRel_comp_fiberwiseCellComparison_id`), and so does a right homotopy
inverse (`TauCeti.exists_homotopyRel_fiberwiseCellComparison_comp_id`). And when the attaching
maps do not depend on the parameter, factoring through an attachment `X = Z ∪_a ⨆ᵢ D^{k i}`,
the map `P × X → (P × A) ∪_α ⨆ᵢ (P × D^{k i})` sending `(p, x)` to the point `x` over `p`
(`TauCeti.fiberwiseCellAttachmentOfProd`, for locally compact `P`) turns a homotopy inverse of a
map `X → Y` through which the characteristic maps factor into a homotopy inverse over `P` of the
comparison map: a left one relative to `Z` gives one relative to `P × A`
(`TauCeti.exists_homotopyRel_fiberwiseCellAttachmentOfProd_comp_fiberwiseCellComparison`, when
`e : Z → A` is surjective), and a right one relative to `S ⊆ Y` gives one relative to `P × S`
(`TauCeti.exists_homotopyRel_fiberwiseCellComparison_comp_fiberwiseCellAttachmentOfProd`).

The construction is natural in the parameter space: along a continuous map `g : P' → P`, the
attachments of the restricted families map to the original ones over `g`
(`TauCeti.fiberwiseCellAttachmentMap`), compatibly with the comparison maps
(`TauCeti.fiberwiseCellComparison_fiberwiseCellAttachmentMap`). In particular, for the inclusion of
a subspace `P' ⊆ P`, restricting the data to `P'` gives the same construction over `P'`.

For Milnor's fiberwise reattachment map between two characteristic families, see
`TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Reattachment.Basic`; for disc reparametrizations
and strict adjunction homeomorphisms, see
`TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Reparam`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Lemma 3.6 and Remark 3.3.
-/

public section

noncomputable section

open CategoryTheory Limits Set unitInterval

universe u

namespace TauCeti

variable {P Y : Type u} [TopologicalSpace P] [TopologicalSpace Y] {A : Set Y} {ι : Type u}
  {k : ι → ℕ}

section Attachment

/-- The coproduct of the maps `(p, s) ↦ (p, α i (p, s))` from `P × ∂D^{k i}` to `P × A`. -/
def fiberwiseAttachingMap (α : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A)) :
    (∐ fun i ↦ TopCat.of (P × TopCat.diskBoundary.{u} (k i))) ⟶ TopCat.of (P × A) :=
  Sigma.desc fun i ↦ TopCat.ofHom (ContinuousMap.fst.prodMk (α i))

variable (P k) in
/-- The coproduct of the inclusions `P × ∂D^{k i} → P × D^{k i}`. -/
def fiberwiseBoundaryInclusion :
    (∐ fun i ↦ TopCat.of (P × TopCat.diskBoundary.{u} (k i))) ⟶
      ∐ fun i ↦ TopCat.of (P × TopCat.disk.{u} (k i)) :=
  Limits.Sigma.map fun i ↦
    TopCat.ofHom ((ContinuousMap.id P).prodMap (TopCat.diskBoundaryInclusion (k i)).hom)

/-- The **fiberwise adjunction space** `(P × A) ∪_α ⨆ᵢ (P × D^{k i})` of a family of attaching maps
`α i : P × ∂D^{k i} → A`: over each `p`, one disc `D^{k i}` is attached to `A` along each
`α i (p, ·)`. It is the pushout in `TopCat` of `TauCeti.fiberwiseAttachingMap α` along
`TauCeti.fiberwiseBoundaryInclusion` (`TauCeti.isPushout_fiberwiseCellAttachment`). -/
def fiberwiseCellAttachment (α : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A)) : TopCat.{u} :=
  pushout (fiberwiseAttachingMap α) (fiberwiseBoundaryInclusion P k)

/-- The inclusion of `P × A` into the fiberwise adjunction space. -/
def fiberwiseCellAttachmentIncl (α : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A)) :
    TopCat.of (P × A) ⟶ fiberwiseCellAttachment α :=
  pushout.inl _ _

/-- The family over `P` of characteristic maps `P × D^{k i} → (P × A) ∪_α ⨆ᵢ (P × D^{k i})` of the
cells attached along `α i`. -/
def fiberwiseCellAttachmentCell (α : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A)) (i : ι) :
    TopCat.of (P × TopCat.disk.{u} (k i)) ⟶ fiberwiseCellAttachment α :=
  Sigma.ι (fun i ↦ TopCat.of (P × TopCat.disk.{u} (k i))) i ≫ pushout.inr _ _

variable (α : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A))

/-- The fiberwise adjunction space is the pushout of the attaching maps along the boundary
inclusions, with the inclusion of `P × A` and the characteristic maps of the cells as its legs. -/
theorem isPushout_fiberwiseCellAttachment :
    IsPushout (fiberwiseAttachingMap α) (fiberwiseBoundaryInclusion P k)
      (fiberwiseCellAttachmentIncl α) (Sigma.desc (fiberwiseCellAttachmentCell α)) := by
  have h : Sigma.desc (fiberwiseCellAttachmentCell α) =
      (pushout.inr _ _ : _ ⟶ fiberwiseCellAttachment α) :=
    Sigma.hom_ext _ _ fun i ↦ by rw [Sigma.ι_comp_desc, fiberwiseCellAttachmentCell]
  rw [h]
  exact IsPushout.of_hasPushout _ _

/-- On the `i`-th summand, the coproduct of the attaching maps is `(p, s) ↦ (p, α i (p, s))`. -/
@[simp]
theorem fiberwiseAttachingMap_ι (i : ι) (x : P × TopCat.diskBoundary.{u} (k i)) :
    fiberwiseAttachingMap α
        (Sigma.ι (fun i ↦ TopCat.of (P × TopCat.diskBoundary.{u} (k i))) i x) =
      (x.1, α i x) := by
  rw [← ConcreteCategory.comp_apply, fiberwiseAttachingMap, Sigma.ι_comp_desc]
  rfl

/-- On the `i`-th summand, the coproduct of the boundary inclusions is the inclusion
`P × ∂D^{k i} → P × D^{k i}`. -/
@[simp]
theorem fiberwiseBoundaryInclusion_ι (i : ι) (x : P × TopCat.diskBoundary.{u} (k i)) :
    fiberwiseBoundaryInclusion P k
        (Sigma.ι (fun i ↦ TopCat.of (P × TopCat.diskBoundary.{u} (k i))) i x) =
      Sigma.ι (fun i ↦ TopCat.of (P × TopCat.disk.{u} (k i))) i
        (x.1, TopCat.diskBoundaryInclusion (k i) x.2) := by
  rw [fiberwiseBoundaryInclusion, Sigma.ι_map_apply]
  rfl

/-- On the boundary spheres, the characteristic maps of the cells are the attaching maps followed by
the inclusion of `P × A`. -/
theorem fiberwiseCellAttachmentCell_diskBoundaryInclusion (i : ι) (p : P)
    (s : TopCat.diskBoundary.{u} (k i)) :
    fiberwiseCellAttachmentCell α i (p, TopCat.diskBoundaryInclusion (k i) s) =
      fiberwiseCellAttachmentIncl α (p, α i (p, s)) := by
  have h := (isPushout_fiberwiseCellAttachment α).w_apply
    (Sigma.ι (fun i ↦ TopCat.of (P × TopCat.diskBoundary.{u} (k i))) i (p, s))
  rw [fiberwiseAttachingMap_ι, fiberwiseBoundaryInclusion_ι, ← ConcreteCategory.comp_apply,
    Sigma.ι_comp_desc] at h
  exact h.symm

/-- A map on `P × A` and maps on the families of discs which agree along the attaching maps induce
a map out of the fiberwise adjunction space. -/
def fiberwiseCellAttachmentDesc {Z : TopCat.{u}} (g : TopCat.of (P × A) ⟶ Z)
    (G : ∀ i, TopCat.of (P × TopCat.disk.{u} (k i)) ⟶ Z)
    (hG : ∀ i p s, G i (p, TopCat.diskBoundaryInclusion (k i) s) = g (p, α i (p, s))) :
    fiberwiseCellAttachment α ⟶ Z :=
  (isPushout_fiberwiseCellAttachment α).desc g (Sigma.desc G) (Sigma.hom_ext _ _ fun i ↦ by
    ext ⟨p, s⟩
    simp only [ConcreteCategory.comp_apply]
    rw [fiberwiseAttachingMap_ι, fiberwiseBoundaryInclusion_ι, ← ConcreteCategory.comp_apply,
      Sigma.ι_comp_desc]
    exact (hG i p s).symm)

section Desc

variable {Z : TopCat.{u}} (g : TopCat.of (P × A) ⟶ Z)
  (G : ∀ i, TopCat.of (P × TopCat.disk.{u} (k i)) ⟶ Z)
  (hG : ∀ i p s, G i (p, TopCat.diskBoundaryInclusion (k i) s) = g (p, α i (p, s)))

@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentIncl_desc :
    fiberwiseCellAttachmentIncl α ≫ fiberwiseCellAttachmentDesc α g G hG = g :=
  IsPushout.inl_desc _ _ _ _

@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentCell_desc (i : ι) :
    fiberwiseCellAttachmentCell α i ≫ fiberwiseCellAttachmentDesc α g G hG = G i := by
  rw [fiberwiseCellAttachmentDesc, ← Sigma.ι_comp_desc (fiberwiseCellAttachmentCell α) i,
    Category.assoc, IsPushout.inr_desc, Sigma.ι_comp_desc]

@[simp]
theorem fiberwiseCellAttachmentDesc_fiberwiseCellAttachmentIncl (x : P × A) :
    fiberwiseCellAttachmentDesc α g G hG (fiberwiseCellAttachmentIncl α x) = g x :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentIncl_desc α g G hG) x

@[simp]
theorem fiberwiseCellAttachmentDesc_fiberwiseCellAttachmentCell (i : ι)
    (x : P × TopCat.disk.{u} (k i)) :
    fiberwiseCellAttachmentDesc α g G hG (fiberwiseCellAttachmentCell α i x) = G i x :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentCell_desc α g G hG i) x

end Desc

/-- Continuous maps out of the fiberwise adjunction space agree as soon as they agree on `P × A`
and on the cells. -/
theorem fiberwiseCellAttachment_continuousMap_ext {W : Type u} [TopologicalSpace W]
    {g g' : C(fiberwiseCellAttachment α, W)}
    (h₀ : ∀ x, g (fiberwiseCellAttachmentIncl α x) = g' (fiberwiseCellAttachmentIncl α x))
    (h : ∀ i x, g (fiberwiseCellAttachmentCell α i x) = g' (fiberwiseCellAttachmentCell α i x)) :
    g = g' := by
  refine (isPushout_fiberwiseCellAttachment α).continuousMap_ext h₀ fun z ↦ ?_
  obtain ⟨i, x, rfl⟩ := TopCat.exists_sigma_ι_eq _ z
  rw [← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]
  exact h i x

/-- Maps out of the fiberwise adjunction space are determined by their restrictions to `P × A` and
to the cells. -/
theorem fiberwiseCellAttachment_hom_ext {Z : TopCat.{u}} {g g' : fiberwiseCellAttachment α ⟶ Z}
    (h₀ : ∀ x, g (fiberwiseCellAttachmentIncl α x) = g' (fiberwiseCellAttachmentIncl α x))
    (h : ∀ i x, g (fiberwiseCellAttachmentCell α i x) = g' (fiberwiseCellAttachmentCell α i x)) :
    g = g' :=
  TopCat.hom_ext (fiberwiseCellAttachment_continuousMap_ext α h₀ h)

/-- Every point of the fiberwise adjunction space lies in `P × A` or in a cell. -/
theorem range_fiberwiseCellAttachmentIncl_union_iUnion_range_fiberwiseCellAttachmentCell :
    range (fiberwiseCellAttachmentIncl α) ∪ ⋃ i, range (fiberwiseCellAttachmentCell α i) =
      univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  by_cases hy : y ∈ range (fiberwiseCellAttachmentIncl α)
  · exact Or.inl hy
  rw [← mem_compl_iff,
    ← TopCat.image_compl_range_of_isPushout (isPushout_fiberwiseCellAttachment α)] at hy
  obtain ⟨z, -, rfl⟩ := hy
  obtain ⟨i, x, rfl⟩ := TopCat.exists_sigma_ι_eq _ z
  refine Or.inr (mem_iUnion.2 ⟨i, x, ?_⟩)
  rw [← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]

section CylinderDesc

variable {W : Type u} [TopologicalSpace W]

/-- The map `I × ((P × A) ∪_α ⨆ᵢ (P × D^{k i})) → W` glued from `L : I × (P × A) → W` and maps
`C i : I × (P × D^{k i}) → W` that agree along the attaching maps: the form of
`TauCeti.fiberwiseCellAttachmentDesc` for homotopies out of the fiberwise adjunction space. -/
def fiberwiseCellAttachmentCylinderDesc (L : C(I × (P × A), W))
    (C : ∀ i, C(I × (P × TopCat.disk.{u} (k i)), W))
    (hC : ∀ i t p s, C i (t, (p, TopCat.diskBoundaryInclusion (k i) s)) = L (t, (p, α i (p, s)))) :
    C(I × fiberwiseCellAttachment α, W) :=
  (isPushout_fiberwiseCellAttachment α).cylinderDesc L
    (TopCat.sigmaCylinderDesc (F := fun i ↦ TopCat.of (P × TopCat.disk.{u} (k i))) C) fun t b ↦ by
      obtain ⟨i, x, rfl⟩ := TopCat.exists_sigma_ι_eq _ b
      rw [fiberwiseAttachingMap_ι, fiberwiseBoundaryInclusion_ι, TopCat.sigmaCylinderDesc_ι]
      exact (hC i t x.1 x.2).symm

variable (L : C(I × (P × A), W)) (C : ∀ i, C(I × (P × TopCat.disk.{u} (k i)), W))
  (hC : ∀ i t p s, C i (t, (p, TopCat.diskBoundaryInclusion (k i) s)) = L (t, (p, α i (p, s))))

@[simp]
theorem fiberwiseCellAttachmentCylinderDesc_fiberwiseCellAttachmentIncl (t : I) (x : P × A) :
    fiberwiseCellAttachmentCylinderDesc α L C hC (t, fiberwiseCellAttachmentIncl α x) = L (t, x) :=
  (isPushout_fiberwiseCellAttachment α).cylinderDesc_inl L _ _ t x

@[simp]
theorem fiberwiseCellAttachmentCylinderDesc_fiberwiseCellAttachmentCell (t : I) (i : ι)
    (x : P × TopCat.disk.{u} (k i)) :
    fiberwiseCellAttachmentCylinderDesc α L C hC (t, fiberwiseCellAttachmentCell α i x) =
      C i (t, x) := by
  rw [← Sigma.ι_comp_desc (fiberwiseCellAttachmentCell α) i, ConcreteCategory.comp_apply]
  exact ((isPushout_fiberwiseCellAttachment α).cylinderDesc_inr L _ _ t _).trans
    (TopCat.sigmaCylinderDesc_ι (F := fun i ↦ TopCat.of (P × TopCat.disk.{u} (k i))) C t i x)

end CylinderDesc

/-- The projection of the fiberwise adjunction space `(P × A) ∪_α ⨆ᵢ (P × D^{k i})` to the parameter
space `P`. -/
def fiberwiseCellAttachmentProj : fiberwiseCellAttachment α ⟶ TopCat.of P :=
  fiberwiseCellAttachmentDesc α (TopCat.ofHom (ContinuousMap.fst : C(P × A, P)))
    (fun i ↦ TopCat.ofHom (ContinuousMap.fst : C(P × TopCat.disk.{u} (k i), P)))
    fun _ _ _ ↦ rfl

@[simp]
theorem fiberwiseCellAttachmentProj_fiberwiseCellAttachmentIncl (x : P × A) :
    fiberwiseCellAttachmentProj α (fiberwiseCellAttachmentIncl α x) = x.1 :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentIncl_desc α _ _ _) x

@[simp]
theorem fiberwiseCellAttachmentProj_fiberwiseCellAttachmentCell (i : ι)
    (x : P × TopCat.disk.{u} (k i)) :
    fiberwiseCellAttachmentProj α (fiberwiseCellAttachmentCell α i x) = x.1 :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentCell_desc α _ _ _ i) x

/-- A property of the points of the fiberwise adjunction space holds as soon as it holds at the
points of `P × A` and of the cells. -/
@[elab_as_elim]
theorem fiberwiseCellAttachment_induction {motive : fiberwiseCellAttachment α → Prop}
    (h₀ : ∀ x : P × A, motive (fiberwiseCellAttachmentIncl α x))
    (h : ∀ i (x : P × TopCat.disk.{u} (k i)), motive (fiberwiseCellAttachmentCell α i x))
    (y : fiberwiseCellAttachment α) : motive y := by
  obtain ⟨x, rfl⟩ | hy :=
    (range_fiberwiseCellAttachmentIncl_union_iUnion_range_fiberwiseCellAttachmentCell α).symm ▸
      mem_univ y
  · exact h₀ x
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hy
    exact h i x

section Comparison

variable (χ : ∀ i, C(P × TopCat.disk.{u} (k i), Y))
  (hχ : ∀ i p s, χ i (p, TopCat.diskBoundaryInclusion (k i) s) = α i (p, s))

/-- The **comparison map** `(P × A) ∪_α ⨆ᵢ (P × D^{k i}) → P × Y` over `P` of a family of
characteristic maps `χ i : P × D^{k i} → Y` restricting to the attaching maps `α i` on the boundary
spheres: it is the inclusion on `P × A` and `(p, x) ↦ (p, χ i (p, x))` on the `i`-th cell. -/
def fiberwiseCellComparison : fiberwiseCellAttachment α ⟶ TopCat.of (P × Y) :=
  fiberwiseCellAttachmentDesc α
    (TopCat.ofHom ((ContinuousMap.id P).prodMap ⟨Subtype.val, continuous_subtypeVal⟩))
    (fun i ↦ TopCat.ofHom (ContinuousMap.fst.prodMk (χ i))) fun i p s ↦ Prod.ext rfl (hχ i p s)

@[simp]
theorem fiberwiseCellComparison_fiberwiseCellAttachmentIncl (x : P × A) :
    fiberwiseCellComparison α χ hχ (fiberwiseCellAttachmentIncl α x) = (x.1, (x.2 : Y)) :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentIncl_desc α _ _ _) x

@[simp]
theorem fiberwiseCellComparison_fiberwiseCellAttachmentCell (i : ι)
    (x : P × TopCat.disk.{u} (k i)) :
    fiberwiseCellComparison α χ hχ (fiberwiseCellAttachmentCell α i x) = (x.1, χ i x) :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentCell_desc α _ _ _ i) x

/-- The comparison map lies over `P`. -/
@[simp]
theorem fst_fiberwiseCellComparison (y : fiberwiseCellAttachment α) :
    (fiberwiseCellComparison α χ hχ y).1 = fiberwiseCellAttachmentProj α y :=
  fiberwiseCellAttachment_induction α
    (fun x ↦ by rw [fiberwiseCellComparison_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentProj_fiberwiseCellAttachmentIncl])
    (fun i x ↦ by rw [fiberwiseCellComparison_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentProj_fiberwiseCellAttachmentCell]) y

end Comparison

end Attachment

section HomotopyInverse

variable (α₀ α₁ : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A))
  (χ₀ χ₁ : ∀ i, C(P × TopCat.disk.{u} (k i), Y))
  (hχ₀ : ∀ i p s, χ₀ i (p, TopCat.diskBoundaryInclusion (k i) s) = α₀ i (p, s))
  (hχ₁ : ∀ i p s, χ₁ i (p, TopCat.diskBoundaryInclusion (k i) s) = α₁ i (p, s))
  (Ψ : C(fiberwiseCellAttachment α₁, fiberwiseCellAttachment α₀))
  (Ψ' : C(fiberwiseCellAttachment α₀, fiberwiseCellAttachment α₁))
  (hΨ : ∀ x, Ψ (fiberwiseCellAttachmentIncl α₁ x) = fiberwiseCellAttachmentIncl α₀ x)
  (hΨP : ∀ y, fiberwiseCellAttachmentProj α₀ (Ψ y) = fiberwiseCellAttachmentProj α₁ y)
  (hΨ'P : ∀ y, fiberwiseCellAttachmentProj α₁ (Ψ' y) = fiberwiseCellAttachmentProj α₀ y)
  (H : ((fiberwiseCellComparison α₀ χ₀ hχ₀).hom.comp Ψ).HomotopyRel
    (fiberwiseCellComparison α₁ χ₁ hχ₁).hom (range (fiberwiseCellAttachmentIncl α₁)))
  (hH : ∀ t y, (H (t, y)).1 = fiberwiseCellAttachmentProj α₁ y)
  (H' : (Ψ'.comp Ψ).HomotopyRel (ContinuousMap.id _) (range (fiberwiseCellAttachmentIncl α₁)))
  (hH' : ∀ t y, fiberwiseCellAttachmentProj α₁ (H' (t, y)) = fiberwiseCellAttachmentProj α₁ y)
  (g₀ : C(P × Y, fiberwiseCellAttachment α₀))
  (hg₀P : ∀ y, fiberwiseCellAttachmentProj α₀ (g₀ y) = y.1)
  (G₀ : (g₀.comp (fiberwiseCellComparison α₀ χ₀ hχ₀).hom).HomotopyRel (ContinuousMap.id _)
    (range (fiberwiseCellAttachmentIncl α₀)))
  (hG₀ : ∀ t y, fiberwiseCellAttachmentProj α₀ (G₀ (t, y)) = fiberwiseCellAttachmentProj α₀ y)

include hΨ hΨP hΨ'P hH hH' hg₀P hG₀ in
/-- **Left homotopy inverses of comparison maps transfer along homotopy equivalences.** Let
`Ψ : X₁ → X₀` be a map over `P` between two fiberwise adjunction spaces which is the identity on
`P × A`, with a map `Ψ'` over `P` in the other direction such that `Ψ' ∘ Ψ` is homotopic to the
identity, and with `Φ₀ ∘ Ψ` homotopic to `Φ₁`, both relative to `P × A` through maps over `P`. If
`g₀` is a left homotopy inverse over `P` of `Φ₀`, then `Ψ' ∘ g₀ ∘ Φ₁` is homotopic to the identity
relative to `P × A` through maps over `P`: `Ψ' ∘ g₀` is a left homotopy inverse of `Φ₁`. -/
theorem exists_homotopyRel_comp_fiberwiseCellComparison_id :
    ∃ G : ((Ψ'.comp g₀).comp (fiberwiseCellComparison α₁ χ₁ hχ₁).hom).HomotopyRel
        (ContinuousMap.id _) (range (fiberwiseCellAttachmentIncl α₁)),
      ∀ t y, fiberwiseCellAttachmentProj α₁ (G (t, y)) = fiberwiseCellAttachmentProj α₁ y := by
  have hmono : range (fiberwiseCellAttachmentIncl α₁) ⊆
      Ψ ⁻¹' range (fiberwiseCellAttachmentIncl α₀) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, (hΨ x).symm⟩
  -- `Ψ' ∘ g₀ ∘ Φ₁ ≃ Ψ' ∘ g₀ ∘ Φ₀ ∘ Ψ ≃ Ψ' ∘ Ψ ≃ id`.
  let F₁ := H.symm.compContinuousMap (Ψ'.comp g₀)
  let F₂ : ((Ψ'.comp g₀).comp ((fiberwiseCellComparison α₀ χ₀ hχ₀).hom.comp Ψ)).HomotopyRel
      (Ψ'.comp Ψ) (range (fiberwiseCellAttachmentIncl α₁)) :=
    ((G₀.precomp Ψ).mono hmono).compContinuousMap Ψ'
  have h₁ (t y) :
      fiberwiseCellAttachmentProj α₁ (F₁ (t, y)) = fiberwiseCellAttachmentProj α₁ y := by
    simp [F₁, hΨ'P, hg₀P, hH]
  have h₂ (t y) :
      fiberwiseCellAttachmentProj α₁ (F₂ (t, y)) = fiberwiseCellAttachmentProj α₁ y := by
    have h := congrArg (fiberwiseCellAttachmentProj α₁)
      (((G₀.precomp Ψ).mono hmono).compContinuousMap_apply Ψ' (t, y))
    rw [ContinuousMap.HomotopyRel.mono_apply, ContinuousMap.HomotopyRel.precomp_apply] at h
    exact h.trans ((hΨ'P _).trans ((hG₀ _ _).trans (hΨP y)))
  exact ⟨F₁.trans (F₂.trans H'), ContinuousMap.Homotopy.trans_apply_mem
    (S := fun y ↦ fiberwiseCellAttachmentProj α₁ ⁻¹' {fiberwiseCellAttachmentProj α₁ y}) h₁
    (ContinuousMap.Homotopy.trans_apply_mem h₂ hH')⟩

variable (hΨ' : ∀ x, Ψ' (fiberwiseCellAttachmentIncl α₀ x) = fiberwiseCellAttachmentIncl α₁ x)
  (H'' : (Ψ.comp Ψ').HomotopyRel (ContinuousMap.id _) (range (fiberwiseCellAttachmentIncl α₀)))
  (hH'' : ∀ t y, fiberwiseCellAttachmentProj α₀ (H'' (t, y)) = fiberwiseCellAttachmentProj α₀ y)
  {T : Set (P × Y)} (hT : MapsTo g₀ T (range (fiberwiseCellAttachmentIncl α₀)))
  (G₀' : ((fiberwiseCellComparison α₀ χ₀ hχ₀).hom.comp g₀).HomotopyRel (ContinuousMap.id _) T)
  (hG₀' : ∀ t y, (G₀' (t, y)).1 = y.1)

include hΨ'P hH hg₀P hΨ' hH'' hT hG₀' in
/-- **Right homotopy inverses of comparison maps transfer along homotopy equivalences.** Let
`Ψ : X₁ → X₀` and `Ψ' : X₀ → X₁` be maps over `P` between two fiberwise adjunction spaces, with
`Ψ'` the identity on `P × A`, `Ψ ∘ Ψ'` homotopic to the identity relative to `P × A`, and `Φ₀ ∘ Ψ`
homotopic to `Φ₁` relative to `P × A`, both through maps over `P`. If `g₀` is a right homotopy
inverse over `P` of `Φ₀`, with `Φ₀ ∘ g₀` homotopic to the identity relative to a set `T` which `g₀`
sends into `P × A` through maps over `P`, then `Φ₁ ∘ Ψ' ∘ g₀` is homotopic to the identity relative
to `T` through maps over `P`: `Ψ' ∘ g₀` is a right homotopy inverse of `Φ₁`. -/
theorem exists_homotopyRel_fiberwiseCellComparison_comp_id :
    ∃ G : ((fiberwiseCellComparison α₁ χ₁ hχ₁).hom.comp (Ψ'.comp g₀)).HomotopyRel
        (ContinuousMap.id _) T,
      ∀ t y, (G (t, y)).1 = y.1 := by
  have hmono₁ : T ⊆ Ψ'.comp g₀ ⁻¹' range (fiberwiseCellAttachmentIncl α₁) := fun y hy ↦ by
    obtain ⟨x, hx⟩ := hT hy
    exact ⟨x, by rw [ContinuousMap.comp_apply, ← hx, hΨ']⟩
  -- `Φ₁ ∘ Ψ' ∘ g₀ ≃ Φ₀ ∘ Ψ ∘ Ψ' ∘ g₀ ≃ Φ₀ ∘ g₀ ≃ id`.
  let F₁ := (H.symm.precomp (Ψ'.comp g₀)).mono hmono₁
  let F₂ := ((H''.precomp g₀).mono hT.subset_preimage).compContinuousMap
    (fiberwiseCellComparison α₀ χ₀ hχ₀).hom
  have h₁ (t y) : (F₁ (t, y)).1 = y.1 := by
    simp [F₁, hH, hΨ'P, hg₀P]
  have h₂ (t y) : (F₂ (t, y)).1 = y.1 := by
    rw [ContinuousMap.HomotopyRel.compContinuousMap_apply, ContinuousMap.HomotopyRel.mono_apply,
      ContinuousMap.HomotopyRel.precomp_apply, fst_fiberwiseCellComparison, hH'', hg₀P]
  exact ⟨F₁.trans (F₂.trans G₀'), ContinuousMap.Homotopy.trans_apply_mem
    (S := fun y : P × Y ↦ Prod.fst ⁻¹' {y.1}) h₁ (ContinuousMap.Homotopy.trans_apply_mem h₂ hG₀')⟩

end HomotopyInverse

section Const

variable [LocallyCompactSpace P] (α : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A))
  {Z X : TopCat.{u}} {a : (∐ fun i ↦ TopCat.diskBoundary.{u} (k i)) ⟶ Z} {j : Z ⟶ X}
  {j' : (∐ fun i ↦ TopCat.disk.{u} (k i)) ⟶ X}
  (hX : IsPushout a (Limits.Sigma.map fun i ↦ TopCat.diskBoundaryInclusion.{u} (k i)) j j')
  (e : C(Z, A))
  (he : ∀ i p s, α i (p, s) = e (a (Sigma.ι (fun i ↦ TopCat.diskBoundary.{u} (k i)) i s)))

omit [LocallyCompactSpace P] in
/-- The cells of `(P × A) ∪_α ⨆ᵢ (P × D^{k i})`, curried in `P`, send the point `w` of the `i`-th
disc to the family over `P` of the points `w` of the `i`-th cell. -/
private theorem sigmaDesc_curry_fiberwiseCellAttachmentCell_apply (i : ι)
    (w : TopCat.disk.{u} (k i)) (p : P) :
    (Sigma.desc (f := fun i ↦ TopCat.disk.{u} (k i)) fun i ↦ TopCat.ofHom
        ((fiberwiseCellAttachmentCell α i).hom.comp ContinuousMap.prodSwap).curry)
        (Sigma.ι (fun i ↦ TopCat.disk.{u} (k i)) i w) p =
      fiberwiseCellAttachmentCell α i (p, w) := by
  have hd := ConcreteCategory.congr_hom (Sigma.ι_comp_desc (f := fun i ↦ TopCat.disk.{u} (k i))
      (fun i ↦ TopCat.ofHom ((fiberwiseCellAttachmentCell α i).hom.comp
        ContinuousMap.prodSwap).curry) i) w
  rw [ConcreteCategory.comp_apply] at hd
  rw [hd]
  -- The disc is not syntactically `TopCat.of _`, so `hom_ofHom` does not fire; unfold by `change`.
  change ((fiberwiseCellAttachmentCell α i).hom.comp ContinuousMap.prodSwap).curry w p = _
  simp only [ContinuousMap.curry_apply, ContinuousMap.comp_apply, ContinuousMap.prodSwap_apply]

/-- The map `X → C(P, (P × A) ∪_α ⨆ᵢ (P × D^{k i}))` sending a point of the attachment
`X = Z ∪_a ⨆ᵢ D^{k i}` to the family over `P` of the corresponding points. -/
private def fiberwiseCellAttachmentOfProdCurry
    (he : ∀ i p s, α i (p, s) = e (a (Sigma.ι (fun i ↦ TopCat.diskBoundary.{u} (k i)) i s))) :
    X ⟶ TopCat.of C(P, fiberwiseCellAttachment α) :=
  hX.desc
    (TopCat.ofHom ((fiberwiseCellAttachmentIncl α).hom.comp
      (((ContinuousMap.id P).prodMap e).comp ContinuousMap.prodSwap)).curry)
    (Sigma.desc fun i ↦ TopCat.ofHom
      ((fiberwiseCellAttachmentCell α i).hom.comp ContinuousMap.prodSwap).curry)
    (Sigma.hom_ext _ _ fun i ↦ by
      ext s p
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, Sigma.ι_map_apply,
        sigmaDesc_curry_fiberwiseCellAttachmentCell_apply]
      have h := fiberwiseCellAttachmentCell_diskBoundaryInclusion α i p s
      rw [he] at h
      exact h.symm)

/-- For a family of attaching maps `α` which does not depend on the parameter, factoring as
`α i (p, s) = e (a s)` through the attaching map `a` of an attachment `X = Z ∪_a ⨆ᵢ D^{k i}`, the
map `P × X → (P × A) ∪_α ⨆ᵢ (P × D^{k i})` sending `(p, x)` to the point `x` over `p`. It is
`(p, z) ↦ (p, e z)` on `P × Z` and the identity on the cells (`P` is locally compact). -/
def fiberwiseCellAttachmentOfProd
    (he : ∀ i p s, α i (p, s) = e (a (Sigma.ι (fun i ↦ TopCat.diskBoundary.{u} (k i)) i s))) :
    C(P × X, fiberwiseCellAttachment α) :=
  (fiberwiseCellAttachmentOfProdCurry α hX e he).hom.uncurry.comp ContinuousMap.prodSwap

private theorem fiberwiseCellAttachmentOfProd_apply (p : P) (x : X) :
    fiberwiseCellAttachmentOfProd α hX e he (p, x) =
      fiberwiseCellAttachmentOfProdCurry α hX e he x p :=
  rfl

@[simp]
theorem fiberwiseCellAttachmentOfProd_apply_inl (p : P) (z : Z) :
    fiberwiseCellAttachmentOfProd α hX e he (p, j z) = fiberwiseCellAttachmentIncl α (p, e z) := by
  rw [fiberwiseCellAttachmentOfProd_apply, fiberwiseCellAttachmentOfProdCurry,
    ← ConcreteCategory.comp_apply, IsPushout.inl_desc]
  simp only [ConcreteCategory.hom_ofHom, ContinuousMap.curry_apply, ContinuousMap.comp_apply,
    ContinuousMap.prodSwap_apply, ContinuousMap.prodMap_apply, ContinuousMap.coe_id, Prod.map_apply,
    id_eq]

@[simp]
theorem fiberwiseCellAttachmentOfProd_apply_inr (p : P) (i : ι) (w : TopCat.disk.{u} (k i)) :
    fiberwiseCellAttachmentOfProd α hX e he
        (p, j' (Sigma.ι (fun i ↦ TopCat.disk.{u} (k i)) i w)) =
      fiberwiseCellAttachmentCell α i (p, w) := by
  rw [fiberwiseCellAttachmentOfProd_apply, fiberwiseCellAttachmentOfProdCurry,
    ← ConcreteCategory.comp_apply, IsPushout.inr_desc,
    sigmaDesc_curry_fiberwiseCellAttachmentCell_apply]

/-- The map `P × X → (P × A) ∪_α ⨆ᵢ (P × D^{k i})` lies over `P`. -/
@[simp]
theorem fiberwiseCellAttachmentProj_fiberwiseCellAttachmentOfProd (x : P × X) :
    fiberwiseCellAttachmentProj α (fiberwiseCellAttachmentOfProd α hX e he x) = x.1 := by
  obtain ⟨p, x⟩ := x
  refine congrArg (fun g : C(X, P) ↦ g x) (hX.continuousMap_ext
    (f := ((fiberwiseCellAttachmentProj α).hom.comp (fiberwiseCellAttachmentOfProd α hX e he)).comp
      ((ContinuousMap.const X p).prodMk (ContinuousMap.id X)))
    (g := ContinuousMap.const X p) (fun z ↦ ?_) fun w ↦ ?_)
  · exact (congrArg _ (fiberwiseCellAttachmentOfProd_apply_inl α hX e he p z)).trans
      (fiberwiseCellAttachmentProj_fiberwiseCellAttachmentIncl α _)
  · obtain ⟨i, w, rfl⟩ := TopCat.exists_sigma_ι_eq _ w
    exact (congrArg _ (fiberwiseCellAttachmentOfProd_apply_inr α hX e he p i w)).trans
      (fiberwiseCellAttachmentProj_fiberwiseCellAttachmentCell α i _)

variable (χ : ∀ i, C(P × TopCat.disk.{u} (k i), Y))
  (hχ : ∀ i p s, χ i (p, TopCat.diskBoundaryInclusion (k i) s) = α i (p, s))
  (Φ₀ : C(X, Y)) (hΦ₀Z : ∀ z, Φ₀ (j z) = e z)
  (hΦ₀χ : ∀ i p w, Φ₀ (j' (Sigma.ι (fun i ↦ TopCat.disk.{u} (k i)) i w)) = χ i (p, w))

include hΦ₀Z hΦ₀χ in
/-- If the characteristic maps factor as `χ i (p, w) = Φ₀ w` through a map `Φ₀ : X → Y` from the
attachment `X = Z ∪_a ⨆ᵢ D^{k i}` which is `e` on `Z`, the comparison map sends the point `x` over
`p` to `(p, Φ₀ x)`. -/
theorem fiberwiseCellComparison_fiberwiseCellAttachmentOfProd (x : P × X) :
    fiberwiseCellComparison α χ hχ (fiberwiseCellAttachmentOfProd α hX e he x) = (x.1, Φ₀ x.2) := by
  obtain ⟨p, x⟩ := x
  refine congrArg (fun g : C(X, P × Y) ↦ g x) (hX.continuousMap_ext
    (f := ((fiberwiseCellComparison α χ hχ).hom.comp (fiberwiseCellAttachmentOfProd α hX e he)).comp
      ((ContinuousMap.const X p).prodMk (ContinuousMap.id X)))
    (g := (ContinuousMap.const X p).prodMk Φ₀) (fun z ↦ ?_) fun w ↦ ?_)
  · exact (congrArg _ (fiberwiseCellAttachmentOfProd_apply_inl α hX e he p z)).trans
      ((fiberwiseCellComparison_fiberwiseCellAttachmentIncl α χ hχ _).trans
        (Prod.ext rfl (hΦ₀Z z).symm))
  · obtain ⟨i, w, rfl⟩ := TopCat.exists_sigma_ι_eq _ w
    exact (congrArg _ (fiberwiseCellAttachmentOfProd_apply_inr α hX e he p i w)).trans
      ((fiberwiseCellComparison_fiberwiseCellAttachmentCell α χ hχ i _).trans
        (Prod.ext rfl (hΦ₀χ i p w).symm))

include hΦ₀Z hΦ₀χ in
/-- **A right homotopy inverse over `P` for an attachment which does not depend on the
parameter.** Let the attaching maps factor as `α i (p, s) = e (a s)` through an attachment
`X = Z ∪_a ⨆ᵢ D^{k i}`, and the characteristic maps as `χ i (p, w) = Φ₀ w` through a map
`Φ₀ : X → Y` which is `e` on `Z`. If `Φ₀ ∘ g` is homotopic to the identity of `Y` relative to `S`,
then the comparison map `(P × A) ∪_α ⨆ᵢ (P × D^{k i}) → P × Y` composed with `(p, y) ↦ (p, g y)` is
homotopic to the identity relative to `P × S`, by the homotopy `(t, (p, y)) ↦ (p, H (t, y))` over
`P`. -/
theorem exists_homotopyRel_fiberwiseCellComparison_comp_fiberwiseCellAttachmentOfProd
    (g : C(Y, X)) {S : Set Y} (H : (Φ₀.comp g).HomotopyRel (ContinuousMap.id Y) S) :
    ∃ G : ((fiberwiseCellComparison α χ hχ).hom.comp ((fiberwiseCellAttachmentOfProd α hX e he).comp
        ((ContinuousMap.id P).prodMap g))).HomotopyRel (ContinuousMap.id _) {y | y.2 ∈ S},
      ∀ t y, (G (t, y)).1 = y.1 := by
  have hΦ (y : P × Y) := fiberwiseCellComparison_fiberwiseCellAttachmentOfProd α hX e he χ hχ Φ₀
    hΦ₀Z hΦ₀χ (y.1, g y.2)
  refine ⟨{ toHomotopy :=
              ((ContinuousMap.Homotopy.refl ContinuousMap.fst).prodMk
                (H.toHomotopy.compContinuousMap ContinuousMap.snd)).cast
                  (ContinuousMap.ext fun y ↦ (hΦ y).symm) (ContinuousMap.ext fun _ ↦ rfl)
            prop' := fun t y hy ↦ ?_ }, fun _ _ ↦ rfl⟩
  -- On `P × S`, `H` is constant, equal to `Φ₀ ∘ g`.
  have h : (y.1, H (t, y.2)) = (y.1, Φ₀ (g y.2)) := by
    rw [H.eq_fst t hy, ContinuousMap.comp_apply]
  exact h.trans (hΦ y).symm

/-- The map `(t, (p, w)) ↦ (p, H (t, w))` on the cylinder over the `i`-th family of discs, for a
homotopy `H` of `X`. -/
private def fiberwiseCellAttachmentOfProdCellHomotopy (H : C(I × X, X)) (i : ι) :
    C(I × (P × TopCat.disk.{u} (k i)), fiberwiseCellAttachment α) :=
  ⟨fun q ↦ fiberwiseCellAttachmentOfProd α hX e he
    (q.2.1, H (q.1, j' (Sigma.ι (fun i ↦ TopCat.disk.{u} (k i)) i q.2.2))), by fun_prop⟩

/-- The homotopy `(t, (p, x)) ↦ (p, H (t, x))` of `(P × A) ∪_α ⨆ᵢ (P × D^{k i})`, for a homotopy
`H` of `X = Z ∪_a ⨆ᵢ D^{k i}` fixing `Z`. -/
private def fiberwiseCellAttachmentOfProdHomotopy (H : C(I × X, X))
    (hH : ∀ t z, H (t, j z) = j z) : C(I × fiberwiseCellAttachment α, fiberwiseCellAttachment α) :=
  fiberwiseCellAttachmentCylinderDesc α ((fiberwiseCellAttachmentIncl α).hom.comp ContinuousMap.snd)
    (fiberwiseCellAttachmentOfProdCellHomotopy α hX e he H) fun i t p s ↦ by
      have hw := hX.w_apply (Sigma.ι (fun i ↦ TopCat.diskBoundary.{u} (k i)) i s)
      rw [Sigma.ι_map_apply] at hw
      rw [ContinuousMap.comp_apply, ContinuousMap.snd_apply, he]
      exact (congrArg (fun x ↦ fiberwiseCellAttachmentOfProd α hX e he (p, x))
        ((congrArg (fun x ↦ H (t, x)) hw.symm).trans (hH t _))).trans
          (fiberwiseCellAttachmentOfProd_apply_inl α hX e he p _)

private theorem fiberwiseCellAttachmentOfProdHomotopy_fiberwiseCellAttachmentIncl
    (H : C(I × X, X)) (hH : ∀ t z, H (t, j z) = j z) (t : I) (x : P × A) :
    fiberwiseCellAttachmentOfProdHomotopy α hX e he H hH (t, fiberwiseCellAttachmentIncl α x) =
      fiberwiseCellAttachmentIncl α x :=
  fiberwiseCellAttachmentCylinderDesc_fiberwiseCellAttachmentIncl α _ _ _ t x

private theorem fiberwiseCellAttachmentOfProdHomotopy_fiberwiseCellAttachmentCell
    (H : C(I × X, X)) (hH : ∀ t z, H (t, j z) = j z) (t : I) (i : ι)
    (x : P × TopCat.disk.{u} (k i)) :
    fiberwiseCellAttachmentOfProdHomotopy α hX e he H hH (t, fiberwiseCellAttachmentCell α i x) =
      fiberwiseCellAttachmentOfProd α hX e he
        (x.1, H (t, j' (Sigma.ι (fun i ↦ TopCat.disk.{u} (k i)) i x.2))) :=
  fiberwiseCellAttachmentCylinderDesc_fiberwiseCellAttachmentCell α _ _ _ t i x

include hΦ₀Z hΦ₀χ in
/-- **A left homotopy inverse over `P` for an attachment which does not depend on the parameter.**
Let the attaching maps factor as `α i (p, s) = e (a s)` through an attachment
`X = Z ∪_a ⨆ᵢ D^{k i}` with `e : Z → A` surjective, and the characteristic maps as
`χ i (p, w) = Φ₀ w` through a map `Φ₀ : X → Y` which is `e` on `Z`. If `g ∘ Φ₀` is homotopic to the
identity of `X` relative to `Z`, then `(p, y) ↦ (p, g y)` composed with the comparison map
`(P × A) ∪_α ⨆ᵢ (P × D^{k i}) → P × Y` is homotopic to the identity relative to `P × A`, by the
homotopy `(t, (p, x)) ↦ (p, H (t, x))` over `P`. When `g ∘ Φ₀` is the identity, the constant
homotopy shows that `(p, y) ↦ (p, g y)` is a left inverse of the comparison map. -/
theorem exists_homotopyRel_fiberwiseCellAttachmentOfProd_comp_fiberwiseCellComparison
    (hes : Function.Surjective e) (g : C(Y, X))
    (H : (g.comp Φ₀).HomotopyRel (ContinuousMap.id X) (range j)) :
    ∃ G : (((fiberwiseCellAttachmentOfProd α hX e he).comp ((ContinuousMap.id P).prodMap g)).comp
        (fiberwiseCellComparison α χ hχ).hom).HomotopyRel (ContinuousMap.id _)
          (range (fiberwiseCellAttachmentIncl α)),
      ∀ t y, fiberwiseCellAttachmentProj α (G (t, y)) = fiberwiseCellAttachmentProj α y := by
  have hH (t : I) (z : Z) : H (t, j z) = j z := H.eq_snd t (mem_range_self z)
  -- `(p, y) ↦ (p, g y)` composed with the comparison map is the identity on `P × A`.
  have hincl (x : P × A) :
      ((fiberwiseCellAttachmentOfProd α hX e he).comp ((ContinuousMap.id P).prodMap g))
        (fiberwiseCellComparison α χ hχ (fiberwiseCellAttachmentIncl α x)) =
          fiberwiseCellAttachmentIncl α x := by
    obtain ⟨p, a'⟩ := x
    obtain ⟨z, rfl⟩ := hes a'
    rw [fiberwiseCellComparison_fiberwiseCellAttachmentIncl]
    exact (congrArg (fun x ↦ fiberwiseCellAttachmentOfProd α hX e he (p, x))
      ((congrArg g (hΦ₀Z z)).symm.trans (H.fst_eq_snd (mem_range_self z)))).trans
        (fiberwiseCellAttachmentOfProd_apply_inl α hX e he p z)
  have hGincl := fiberwiseCellAttachmentOfProdHomotopy_fiberwiseCellAttachmentIncl α hX e he
    H.toContinuousMap hH
  have hGcell := fiberwiseCellAttachmentOfProdHomotopy_fiberwiseCellAttachmentCell α hX e he
    H.toContinuousMap hH
  refine ⟨{ toContinuousMap := fiberwiseCellAttachmentOfProdHomotopy α hX e he H.toContinuousMap hH
            map_zero_left := fun y ↦ ?_
            map_one_left := fun y ↦ ?_
            prop' := ?_ }, fun t y ↦ ?_⟩
  · refine fiberwiseCellAttachment_induction α (fun x ↦ ?_) (fun i x ↦ ?_) y
    · exact (hGincl 0 x).trans (hincl x).symm
    · refine (hGcell 0 i x).trans ?_
      rw [ContinuousMap.HomotopyWith.coe_toContinuousMap, H.apply_zero, ContinuousMap.comp_apply,
        hΦ₀χ i x.1 x.2]
      exact congrArg
        ((fiberwiseCellAttachmentOfProd α hX e he).comp ((ContinuousMap.id P).prodMap g))
        (fiberwiseCellComparison_fiberwiseCellAttachmentCell α χ hχ i x).symm
  · refine fiberwiseCellAttachment_induction α (fun x ↦ ?_) (fun i x ↦ ?_) y
    · exact hGincl 1 x
    · refine (hGcell 1 i x).trans ?_
      rw [ContinuousMap.HomotopyWith.coe_toContinuousMap, H.apply_one, ContinuousMap.id_apply]
      exact fiberwiseCellAttachmentOfProd_apply_inr α hX e he x.1 i x.2
  · rintro t _ ⟨x, rfl⟩
    exact (hGincl t x).trans (hincl x).symm
  · refine fiberwiseCellAttachment_induction α (fun x ↦ ?_) (fun i x ↦ ?_) y
    · exact congrArg _ (hGincl t x)
    · exact (congrArg _ (hGcell t i x)).trans
        ((fiberwiseCellAttachmentProj_fiberwiseCellAttachmentOfProd α hX e he _).trans
          (fiberwiseCellAttachmentProj_fiberwiseCellAttachmentCell α i x).symm)

end Const

section BaseChange

variable {P' : Type u} [TopologicalSpace P'] (g : C(P', P))

variable (α : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A))
  (α' : ∀ i, C(P' × TopCat.diskBoundary.{u} (k i), A)) (hα : ∀ i p s, α' i (p, s) = α i (g p, s))

/-- The map of fiberwise adjunction spaces over a map `g : P' → P` of parameter spaces, for
families of attaching maps `α' i (p, s) = α i (g p, s)` restricted along `g`: it is `g × id` on
`P' × A` and on each family of discs. For the inclusion of a subspace `P' ⊆ P`, it includes the
attachment of the restricted families into the attachment over `P`. -/
def fiberwiseCellAttachmentMap : fiberwiseCellAttachment α' ⟶ fiberwiseCellAttachment α :=
  fiberwiseCellAttachmentDesc α'
    (TopCat.ofHom (g.prodMap (ContinuousMap.id A)) ≫ fiberwiseCellAttachmentIncl α)
    (fun i ↦ TopCat.ofHom (g.prodMap (ContinuousMap.id _)) ≫ fiberwiseCellAttachmentCell α i)
    fun i p s ↦ by
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hα]
      exact fiberwiseCellAttachmentCell_diskBoundaryInclusion α i (g p) s

@[simp]
theorem fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl (x : P' × A) :
    fiberwiseCellAttachmentMap g α α' hα (fiberwiseCellAttachmentIncl α' x) =
      fiberwiseCellAttachmentIncl α (g x.1, x.2) :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentIncl_desc α' _ _ _) x

@[simp]
theorem fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell (i : ι)
    (x : P' × TopCat.disk.{u} (k i)) :
    fiberwiseCellAttachmentMap g α α' hα (fiberwiseCellAttachmentCell α' i x) =
      fiberwiseCellAttachmentCell α i (g x.1, x.2) :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentCell_desc α' _ _ _ i) x

/-- The map of fiberwise adjunction spaces lies over `g`. -/
@[simp]
theorem fiberwiseCellAttachmentProj_fiberwiseCellAttachmentMap (y : fiberwiseCellAttachment α') :
    fiberwiseCellAttachmentProj α (fiberwiseCellAttachmentMap g α α' hα y) =
      g (fiberwiseCellAttachmentProj α' y) :=
  fiberwiseCellAttachment_induction α'
    (fun x ↦ by rw [fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentProj_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentProj_fiberwiseCellAttachmentIncl])
    (fun i x ↦ by rw [fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentProj_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentProj_fiberwiseCellAttachmentCell]) y

/-- The map of fiberwise adjunction spaces over the identity of `P` is the identity. -/
@[simp]
theorem fiberwiseCellAttachmentMap_id
    (hα : ∀ i p s, α i (p, s) = α i (ContinuousMap.id P p, s)) :
    fiberwiseCellAttachmentMap (ContinuousMap.id P) α α hα = 𝟙 _ := by
  refine fiberwiseCellAttachment_hom_ext α (fun x ↦ ?_) fun i x ↦ ?_
  · rw [fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl, ContinuousMap.id_apply,
      ConcreteCategory.id_apply]
  · rw [fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell, ContinuousMap.id_apply,
      ConcreteCategory.id_apply]

/-- Maps of fiberwise adjunction spaces compose along composites of parameter maps. -/
@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentMap_comp {P'' : Type u} [TopologicalSpace P''] (g' : C(P'', P'))
    (α'' : ∀ i, C(P'' × TopCat.diskBoundary.{u} (k i), A))
    (hα' : ∀ i p s, α'' i (p, s) = α' i (g' p, s)) :
    fiberwiseCellAttachmentMap g' α' α'' hα' ≫ fiberwiseCellAttachmentMap g α α' hα =
      fiberwiseCellAttachmentMap (g.comp g') α α''
        (fun i p s ↦ (hα' i p s).trans (hα i (g' p) s)) := by
  refine fiberwiseCellAttachment_hom_ext α'' (fun x ↦ ?_) fun i x ↦ ?_
  · rw [ConcreteCategory.comp_apply, fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl, ContinuousMap.comp_apply]
  · rw [ConcreteCategory.comp_apply, fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell, ContinuousMap.comp_apply]

/-- The map of fiberwise adjunction spaces over `g` intertwines the comparison maps of
characteristic families `χ' i (p, x) = χ i (g p, x)` restricted along `g`. -/
theorem fiberwiseCellComparison_fiberwiseCellAttachmentMap
    (χ : ∀ i, C(P × TopCat.disk.{u} (k i), Y))
    (hχ : ∀ i p s, χ i (p, TopCat.diskBoundaryInclusion (k i) s) = α i (p, s))
    (χ' : ∀ i, C(P' × TopCat.disk.{u} (k i), Y))
    (hχ' : ∀ i p s, χ' i (p, TopCat.diskBoundaryInclusion (k i) s) = α' i (p, s))
    (hχχ' : ∀ i p x, χ' i (p, x) = χ i (g p, x)) (y : fiberwiseCellAttachment α') :
    fiberwiseCellComparison α χ hχ (fiberwiseCellAttachmentMap g α α' hα y) =
      (g (fiberwiseCellComparison α' χ' hχ' y).1, (fiberwiseCellComparison α' χ' hχ' y).2) :=
  fiberwiseCellAttachment_induction α'
    (fun x ↦ by rw [fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl,
      fiberwiseCellComparison_fiberwiseCellAttachmentIncl,
      fiberwiseCellComparison_fiberwiseCellAttachmentIncl])
    (fun i x ↦ by rw [fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell,
      fiberwiseCellComparison_fiberwiseCellAttachmentCell,
      fiberwiseCellComparison_fiberwiseCellAttachmentCell, hχχ']) y


end BaseChange

end TauCeti
