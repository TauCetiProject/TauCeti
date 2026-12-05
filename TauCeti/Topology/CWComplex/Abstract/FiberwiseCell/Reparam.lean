/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Attachment

/-!
# Reparametrizing the discs of a fiberwise cell attachment

Self-maps `h i (p, ·)` of the disc pairs `(D^{k i}, ∂D^{k i})`, continuous in `p`, reparametrize the
discs of a fiberwise adjunction space `(P × A) ∪_α ⨆ᵢ (P × D^{k i})`:
`TauCeti.fiberwiseCellAttachmentReparam` is the map over `P` from the attachment along
`α' i (p, s) = α i (p, h i (p, s))` to the attachment along `α`, the identity on `P × A` and
`(p, x) ↦ (p, h i (p, x))` on the discs. It need not be a homeomorphism. It composes along
composites of disc self-maps (`TauCeti.fiberwiseCellAttachmentReparam_comp`), is the identity when
`h i (p, w) = w` (`TauCeti.fiberwiseCellAttachmentReparam_eq_id`), is natural in the parameter space
(`TauCeti.fiberwiseCellAttachmentReparam_comp_fiberwiseCellAttachmentMap`), and intertwines
comparison maps (`TauCeti.fiberwiseCellAttachmentReparam_comp_fiberwiseCellComparison`).

When the attaching maps agree on the nose up to fiberwise homeomorphisms of the disc pairs, it is
the family version of the adjunction homeomorphism `id ⊔ h`, relative to `P × A`:
`TauCeti.fiberwiseCellAttachmentIso` takes, besides `h`, a family `h' i` of self-maps of the discs,
jointly continuous in `(p, x)` and preserving the boundary spheres, with
`h' i (p, h i (p, x)) = x` and `h i (p, h' i (p, x)) = x`, and gives the homeomorphism over `P`
whose inverse is the reparametrization by `h'`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Lemma 3.6 and Remark 3.3.
-/

public section

noncomputable section

open CategoryTheory Set

universe u

namespace TauCeti

variable {P Y : Type u} [TopologicalSpace P] [TopologicalSpace Y] {A : Set Y} {ι : Type u}
  {k : ι → ℕ}

section Reparam

variable (α α' : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A))
  (h : ∀ i, C(P × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i)))
  (hh : ∀ i p, MapsTo (fun w ↦ h i (p, w)) (range (TopCat.diskBoundaryInclusion (k i)))
    (range (TopCat.diskBoundaryInclusion (k i))))
  (hα : ∀ i p s s', h i (p, TopCat.diskBoundaryInclusion (k i) s) =
    TopCat.diskBoundaryInclusion (k i) s' → α' i (p, s) = α i (p, s'))

/-- **Reparametrizing the discs of a fiberwise adjunction space.** Let `h i (p, ·)` be self-maps of
the disc pairs `(D^{k i}, ∂D^{k i})`, continuous in `p`, and let `α' i (p, s) = α i (p, h i (p, s))`
on the boundary spheres. This is the map `(P × A) ∪_{α'} ⨆ᵢ (P × D^{k i}) → (P × A) ∪_α ⨆ᵢ
(P × D^{k i})` which is the identity on `P × A` and `(p, x) ↦ (p, h i (p, x))` on the `i`-th family
of discs. It lies over `P` (`TauCeti.fiberwiseCellAttachmentProj_fiberwiseCellAttachmentReparam`).
-/
def fiberwiseCellAttachmentReparam : fiberwiseCellAttachment α' ⟶ fiberwiseCellAttachment α :=
  fiberwiseCellAttachmentDesc α' (fiberwiseCellAttachmentIncl α)
    (fun i ↦ TopCat.ofHom (ContinuousMap.fst.prodMk (h i)) ≫ fiberwiseCellAttachmentCell α i)
    fun i p s ↦ by
      obtain ⟨s', hs'⟩ := hh i p ⟨s, rfl⟩
      refine (congrArg (fun w ↦ fiberwiseCellAttachmentCell α i (p, w)) hs'.symm).trans ?_
      rw [fiberwiseCellAttachmentCell_diskBoundaryInclusion, hα i p s s' hs'.symm]

@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentIncl_fiberwiseCellAttachmentReparam :
    fiberwiseCellAttachmentIncl α' ≫ fiberwiseCellAttachmentReparam α α' h hh hα =
      fiberwiseCellAttachmentIncl α :=
  fiberwiseCellAttachmentIncl_desc α' _ _ _

@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentCell_fiberwiseCellAttachmentReparam (i : ι) :
    fiberwiseCellAttachmentCell α' i ≫ fiberwiseCellAttachmentReparam α α' h hh hα =
      TopCat.ofHom (ContinuousMap.fst.prodMk (h i)) ≫ fiberwiseCellAttachmentCell α i :=
  fiberwiseCellAttachmentCell_desc α' _ _ _ i

@[simp]
theorem fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentIncl (x : P × A) :
    fiberwiseCellAttachmentReparam α α' h hh hα (fiberwiseCellAttachmentIncl α' x) =
      fiberwiseCellAttachmentIncl α x :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentIncl_desc α' _ _ _) x

@[simp]
theorem fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentCell (i : ι)
    (x : P × TopCat.disk.{u} (k i)) :
    fiberwiseCellAttachmentReparam α α' h hh hα (fiberwiseCellAttachmentCell α' i x) =
      fiberwiseCellAttachmentCell α i (x.1, h i x) :=
  ConcreteCategory.congr_hom (fiberwiseCellAttachmentCell_desc α' _ _ _ i) x

/-- The reparametrization of the discs lies over `P`. -/
@[simp]
theorem fiberwiseCellAttachmentProj_fiberwiseCellAttachmentReparam
    (y : fiberwiseCellAttachment α') :
    fiberwiseCellAttachmentProj α (fiberwiseCellAttachmentReparam α α' h hh hα y) =
      fiberwiseCellAttachmentProj α' y :=
  fiberwiseCellAttachment_induction α'
    (fun x ↦ by rw [fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentProj_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentProj_fiberwiseCellAttachmentIncl])
    (fun i x ↦ by rw [fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentProj_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentProj_fiberwiseCellAttachmentCell]) y

/-- The reparametrization of the discs lies over `P`, as a composite of morphisms. -/
@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentProj :
    fiberwiseCellAttachmentReparam α α' h hh hα ≫ fiberwiseCellAttachmentProj α =
      fiberwiseCellAttachmentProj α' := by
  ext y
  exact fiberwiseCellAttachmentProj_fiberwiseCellAttachmentReparam ..

/-- Reparametrizing the discs by `g` and then by `h` is reparametrizing them by
`(p, x) ↦ h i (p, g i (p, x))`. -/
@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentReparam_comp (α'' : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A))
    (g : ∀ i, C(P × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i)))
    (hg : ∀ i p, MapsTo (fun w ↦ g i (p, w)) (range (TopCat.diskBoundaryInclusion (k i)))
      (range (TopCat.diskBoundaryInclusion (k i))))
    (hα' : ∀ i p s s', g i (p, TopCat.diskBoundaryInclusion (k i) s) =
      TopCat.diskBoundaryInclusion (k i) s' → α'' i (p, s) = α' i (p, s')) :
    fiberwiseCellAttachmentReparam α' α'' g hg hα' ≫ fiberwiseCellAttachmentReparam α α' h hh hα =
      fiberwiseCellAttachmentReparam α α'' (fun i ↦ (h i).comp (ContinuousMap.fst.prodMk (g i)))
        (fun i p ↦ (hh i p).comp (hg i p)) fun i p s s'' hs ↦ by
          obtain ⟨s', hs'⟩ := hg i p ⟨s, rfl⟩
          rw [hα' i p s s' hs'.symm]
          exact hα i p s' s'' (by rw [hs']; exact hs) := by
  -- `rw` cannot rewrite the right sides: the boundary-preservation proof of the composite is
  -- only defeq to the one the lemmas instantiate, so they are closed by the lemmas directly.
  refine fiberwiseCellAttachment_hom_ext α'' (fun x ↦ ?_) fun i x ↦ ?_
  · rw [ConcreteCategory.comp_apply, fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentIncl]
    exact (fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentIncl ..).symm
  · rw [ConcreteCategory.comp_apply, fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentCell]
    exact (fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentCell α α''
      (fun i ↦ (h i).comp (ContinuousMap.fst.prodMk (g i))) _ _ i x).symm

/-- Reparametrizing the discs by maps fixing every point is the identity. -/
theorem fiberwiseCellAttachmentReparam_eq_id (hα : ∀ i p s s',
      h i (p, TopCat.diskBoundaryInclusion (k i) s) = TopCat.diskBoundaryInclusion (k i) s' →
        α i (p, s) = α i (p, s'))
    (hid : ∀ i p w, h i (p, w) = w) : fiberwiseCellAttachmentReparam α α h hh hα = 𝟙 _ := by
  refine fiberwiseCellAttachment_hom_ext α (fun x ↦ ?_) fun i x ↦ ?_
  · rw [fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentIncl, ConcreteCategory.id_apply]
  · rw [fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentCell, ConcreteCategory.id_apply, hid]

/-- Reparametrizing the discs by the second projection `P × D^{k i} → D^{k i}` is the identity. -/
@[simp]
theorem fiberwiseCellAttachmentReparam_snd
    (hh : ∀ i p, MapsTo
      (fun w ↦ (ContinuousMap.snd : C(P × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i))) (p, w))
      (range (TopCat.diskBoundaryInclusion (k i))) (range (TopCat.diskBoundaryInclusion (k i))))
    (hα : ∀ i p s s', (ContinuousMap.snd : C(P × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i)))
      (p, TopCat.diskBoundaryInclusion (k i) s) = TopCat.diskBoundaryInclusion (k i) s' →
        α i (p, s) = α i (p, s')) :
    fiberwiseCellAttachmentReparam α α (fun _ ↦ ContinuousMap.snd) hh hα = 𝟙 _ :=
  fiberwiseCellAttachmentReparam_eq_id _ _ _ _ fun _ _ _ ↦ rfl

/-- Reparametrizing the discs commutes with the maps of fiberwise adjunction spaces over
`g : P' → P`, for families `β i (p, s) = α i (g p, s)`, `β' i (p, s) = α' i (g p, s)` and
self-maps `h' i (p, x) = h i (g p, x)` of the discs restricted along `g`. -/
@[reassoc]
theorem fiberwiseCellAttachmentReparam_comp_fiberwiseCellAttachmentMap {P' : Type u}
    [TopologicalSpace P'] (g : C(P', P)) (β β' : ∀ i, C(P' × TopCat.diskBoundary.{u} (k i), A))
    (hβ : ∀ i p s, β i (p, s) = α i (g p, s)) (hβ' : ∀ i p s, β' i (p, s) = α' i (g p, s))
    (h' : ∀ i, C(P' × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i)))
    (hh' : ∀ i p, MapsTo (fun w ↦ h' i (p, w)) (range (TopCat.diskBoundaryInclusion (k i)))
      (range (TopCat.diskBoundaryInclusion (k i))))
    (hβα : ∀ i p s s', h' i (p, TopCat.diskBoundaryInclusion (k i) s) =
      TopCat.diskBoundaryInclusion (k i) s' → β' i (p, s) = β i (p, s'))
    (hhh' : ∀ i p x, h' i (p, x) = h i (g p, x)) :
    fiberwiseCellAttachmentReparam β β' h' hh' hβα ≫ fiberwiseCellAttachmentMap g α β hβ =
      fiberwiseCellAttachmentMap g α' β' hβ' ≫ fiberwiseCellAttachmentReparam α α' h hh hα := by
  refine fiberwiseCellAttachment_hom_ext β' (fun x ↦ ?_) fun i x ↦ ?_ <;>
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  · rw [fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentMap_fiberwiseCellAttachmentIncl,
      fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentIncl]
  · obtain ⟨p, w⟩ := x
    rw [fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentMap_fiberwiseCellAttachmentCell,
      fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentCell, hhh']

/-- Reparametrizing the discs intertwines the comparison maps of characteristic families
`χ' i (p, x) = χ i (p, h i (p, x))`. -/
@[reassoc]
theorem fiberwiseCellAttachmentReparam_comp_fiberwiseCellComparison
    (χ : ∀ i, C(P × TopCat.disk.{u} (k i), Y))
    (hχ : ∀ i p s, χ i (p, TopCat.diskBoundaryInclusion (k i) s) = α i (p, s))
    (χ' : ∀ i, C(P × TopCat.disk.{u} (k i), Y))
    (hχ' : ∀ i p s, χ' i (p, TopCat.diskBoundaryInclusion (k i) s) = α' i (p, s))
    (hχχ' : ∀ i p x, χ' i (p, x) = χ i (p, h i (p, x))) :
    fiberwiseCellAttachmentReparam α α' h hh hα ≫ fiberwiseCellComparison α χ hχ =
      fiberwiseCellComparison α' χ' hχ' := by
  refine fiberwiseCellAttachment_hom_ext α' (fun x ↦ ?_) fun i x ↦ ?_ <;>
    rw [ConcreteCategory.comp_apply]
  · rw [fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentIncl,
      fiberwiseCellComparison_fiberwiseCellAttachmentIncl,
      fiberwiseCellComparison_fiberwiseCellAttachmentIncl]
  · obtain ⟨p, w⟩ := x
    rw [fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentCell,
      fiberwiseCellComparison_fiberwiseCellAttachmentCell,
      fiberwiseCellComparison_fiberwiseCellAttachmentCell, hχχ']

end Reparam

section Iso

variable (α α' : ∀ i, C(P × TopCat.diskBoundary.{u} (k i), A))
  (h h' : ∀ i, C(P × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i)))
  (hh : ∀ i p, MapsTo (fun w ↦ h i (p, w)) (range (TopCat.diskBoundaryInclusion (k i)))
    (range (TopCat.diskBoundaryInclusion (k i))))
  (hh' : ∀ i p, MapsTo (fun w ↦ h' i (p, w)) (range (TopCat.diskBoundaryInclusion (k i)))
    (range (TopCat.diskBoundaryInclusion (k i))))
  (hh'h : ∀ i p w, h' i (p, h i (p, w)) = w) (hhh' : ∀ i p w, h i (p, h' i (p, w)) = w)
  (hα : ∀ i p s s', h i (p, TopCat.diskBoundaryInclusion (k i) s) =
    TopCat.diskBoundaryInclusion (k i) s' → α' i (p, s) = α i (p, s'))

/-- **Reparametrizing the discs of a fiberwise adjunction space by homeomorphisms.** When the
self-maps `h i (p, ·)` of the disc pairs have inverses `h' i (p, ·)`, continuous in `p` and also
preserving the boundary spheres, the reparametrization of the discs by `h`
(`TauCeti.fiberwiseCellAttachmentReparam`) is a homeomorphism
`(P × A) ∪_{α'} ⨆ᵢ (P × D^{k i}) ≅ (P × A) ∪_α ⨆ᵢ (P × D^{k i})` over `P`, with inverse the
reparametrization of the discs by `h'`. -/
def fiberwiseCellAttachmentIso : fiberwiseCellAttachment α' ≅ fiberwiseCellAttachment α where
  hom := fiberwiseCellAttachmentReparam α α' h hh hα
  inv := fiberwiseCellAttachmentReparam α' α h' hh' fun i p s s' hs ↦
    (hα i p s' s (by rw [← hs]; exact hhh' i p _)).symm
  hom_inv_id := by
    rw [fiberwiseCellAttachmentReparam_comp]
    exact fiberwiseCellAttachmentReparam_eq_id _ _ _ _ hh'h
  inv_hom_id := by
    rw [fiberwiseCellAttachmentReparam_comp]
    exact fiberwiseCellAttachmentReparam_eq_id _ _ _ _ hhh'

theorem fiberwiseCellAttachmentIso_hom :
    (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).hom =
      fiberwiseCellAttachmentReparam α α' h hh hα := by
  unfold fiberwiseCellAttachmentIso; rfl

theorem fiberwiseCellAttachmentIso_inv :
    (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).inv =
      fiberwiseCellAttachmentReparam α' α h' hh' fun i p s s' hs ↦
        (hα i p s' s (by rw [← hs]; exact hhh' i p _)).symm := by
  unfold fiberwiseCellAttachmentIso; rfl

@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentIncl_fiberwiseCellAttachmentIso_hom :
    fiberwiseCellAttachmentIncl α' ≫
        (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).hom =
      fiberwiseCellAttachmentIncl α := by
  rw [fiberwiseCellAttachmentIso_hom]
  exact fiberwiseCellAttachmentIncl_fiberwiseCellAttachmentReparam ..

@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentCell_fiberwiseCellAttachmentIso_hom (i : ι) :
    fiberwiseCellAttachmentCell α' i ≫
        (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).hom =
      TopCat.ofHom (ContinuousMap.fst.prodMk (h i)) ≫ fiberwiseCellAttachmentCell α i := by
  rw [fiberwiseCellAttachmentIso_hom]
  exact fiberwiseCellAttachmentCell_fiberwiseCellAttachmentReparam ..

@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentIncl_fiberwiseCellAttachmentIso_inv :
    fiberwiseCellAttachmentIncl α ≫
        (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).inv =
      fiberwiseCellAttachmentIncl α' := by
  rw [fiberwiseCellAttachmentIso_inv]
  exact fiberwiseCellAttachmentIncl_fiberwiseCellAttachmentReparam ..

@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentCell_fiberwiseCellAttachmentIso_inv (i : ι) :
    fiberwiseCellAttachmentCell α i ≫
        (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).inv =
      TopCat.ofHom (ContinuousMap.fst.prodMk (h' i)) ≫ fiberwiseCellAttachmentCell α' i := by
  rw [fiberwiseCellAttachmentIso_inv]
  exact fiberwiseCellAttachmentCell_fiberwiseCellAttachmentReparam ..

@[simp]
theorem fiberwiseCellAttachmentIso_hom_fiberwiseCellAttachmentIncl (x : P × A) :
    (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).hom
        (fiberwiseCellAttachmentIncl α' x) =
      fiberwiseCellAttachmentIncl α x := by
  rw [fiberwiseCellAttachmentIso_hom]
  exact fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentIncl ..

@[simp]
theorem fiberwiseCellAttachmentIso_hom_fiberwiseCellAttachmentCell (i : ι)
    (x : P × TopCat.disk.{u} (k i)) :
    (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).hom
        (fiberwiseCellAttachmentCell α' i x) =
      fiberwiseCellAttachmentCell α i (x.1, h i x) := by
  rw [fiberwiseCellAttachmentIso_hom]
  exact fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentCell ..

@[simp]
theorem fiberwiseCellAttachmentIso_inv_fiberwiseCellAttachmentIncl (x : P × A) :
    (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).inv
        (fiberwiseCellAttachmentIncl α x) =
      fiberwiseCellAttachmentIncl α' x := by
  rw [fiberwiseCellAttachmentIso_inv]
  exact fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentIncl ..

@[simp]
theorem fiberwiseCellAttachmentIso_inv_fiberwiseCellAttachmentCell (i : ι)
    (x : P × TopCat.disk.{u} (k i)) :
    (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).inv
        (fiberwiseCellAttachmentCell α i x) =
      fiberwiseCellAttachmentCell α' i (x.1, h' i x) := by
  rw [fiberwiseCellAttachmentIso_inv]
  exact fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentCell ..

/-- The reparametrization of the discs by homeomorphisms lies over `P`. -/
@[simp]
theorem fiberwiseCellAttachmentProj_fiberwiseCellAttachmentIso_hom
    (y : fiberwiseCellAttachment α') :
    fiberwiseCellAttachmentProj α
        ((fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).hom y) =
      fiberwiseCellAttachmentProj α' y := by
  rw [fiberwiseCellAttachmentIso_hom]
  exact fiberwiseCellAttachmentProj_fiberwiseCellAttachmentReparam ..

/-- The inverse of the reparametrization of the discs by homeomorphisms lies over `P`. -/
@[simp]
theorem fiberwiseCellAttachmentProj_fiberwiseCellAttachmentIso_inv
    (y : fiberwiseCellAttachment α) :
    fiberwiseCellAttachmentProj α'
        ((fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).inv y) =
      fiberwiseCellAttachmentProj α y := by
  rw [fiberwiseCellAttachmentIso_inv]
  exact fiberwiseCellAttachmentProj_fiberwiseCellAttachmentReparam ..

/-- The reparametrization of the discs by homeomorphisms lies over `P`, as a composite of
morphisms. -/
@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentIso_hom_fiberwiseCellAttachmentProj :
    (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).hom ≫
        fiberwiseCellAttachmentProj α =
      fiberwiseCellAttachmentProj α' := by
  rw [fiberwiseCellAttachmentIso_hom]
  exact fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentProj ..

/-- The inverse of the reparametrization of the discs by homeomorphisms lies over `P`, as a
composite of morphisms. -/
@[reassoc (attr := simp)]
theorem fiberwiseCellAttachmentIso_inv_fiberwiseCellAttachmentProj :
    (fiberwiseCellAttachmentIso α α' h h' hh hh' hh'h hhh' hα).inv ≫
        fiberwiseCellAttachmentProj α' =
      fiberwiseCellAttachmentProj α := by
  rw [fiberwiseCellAttachmentIso_inv]
  exact fiberwiseCellAttachmentReparam_fiberwiseCellAttachmentProj ..

end Iso

end TauCeti
