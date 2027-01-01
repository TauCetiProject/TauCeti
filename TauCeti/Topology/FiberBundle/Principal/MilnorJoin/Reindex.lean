/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Basic
import TauCeti.Data.Finsupp.MapDomain

/-!
# Moving the coordinates of Milnor's join

An injection `τ : ℕ ↪ ℕ` moves the coordinates of Milnor's join `TauCeti.MilnorTotalSpace G`
(`TauCeti.MilnorTotalSpace.reindex`): the weight of a point at `i`, and its label there if this
weight is positive, are moved to `τ i`. This is the map of joins induced by `τ` and the identity of
`G`. It is continuous, functorial in `τ`, and commutes with the maps
`TauCeti.MilnorTotalSpace.map` induced by continuous maps of `G` and with the right action of `G`.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436.
* T. tom Dieck, *Algebraic Topology*, EMS Textbooks in Mathematics, 2008, §14.4.
-/

public section

noncomputable section

open Function MulOpposite Set

namespace TauCeti.MilnorTotalSpace

variable {G : Type*} (τ : ℕ ↪ ℕ)

/-- The map of vertices of the join that moves the index along `τ` and keeps the label. -/
private def reindexVertex (v : Σ _ : ℕ, G) : Σ _ : ℕ, G := ⟨τ v.1, v.2⟩

private theorem reindexVertex_injective : Injective (reindexVertex (G := G) τ) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  exact Sigma.ext (τ.injective h₁) h₂

private def reindexPt (p : MilnorTotalSpace G) : MilnorTotalSpace G :=
  letI := Classical.decEq ℕ; letI := Classical.decEq G
  ofRealization ((indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G) τ τ.injective
    fun _ ↦ _root_.id).realizationMap p.toRealization)

private theorem val_reindexPt (p : MilnorTotalSpace G) :
    (reindexPt τ p).val = Finsupp.mapDomain (reindexVertex τ) p.val := by
  let _ := Classical.decEq ℕ; let _ := Classical.decEq G
  have hp : p.val = p.toRealization.val := val_ofRealization p.toRealization
  rw [reindexPt, val_ofRealization, hp]
  refine (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
    (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G) τ τ.injective fun _ ↦ _root_.id)
      p.toRealization).trans ?_
  exact congrArg (Finsupp.mapDomain · p.toRealization.val) (funext (indexedJoinMap_apply
    (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G) τ τ.injective fun _ ↦ _root_.id))

private theorem weight_reindexPt (p : MilnorTotalSpace G) (i : ℕ) :
    weight i (reindexPt τ p) = extend τ (weight · p) 0 i := by
  have h : Sigma.fst ∘ reindexVertex (G := G) τ = τ ∘ Sigma.fst := rfl
  rw [weight_def, val_reindexPt, ← Finsupp.mapDomain_comp, h, Finsupp.mapDomain_comp,
    Finsupp.coe_mapDomain_eq_extend τ.injective]
  exact congrArg (extend τ · 0 i) (funext fun j ↦ (weight_def j p).symm)

private theorem label_reindexPt {p : MilnorTotalSpace G} {i : ℕ} (hi : 0 < weight i p) :
    label (τ i) (reindexPt τ p) = label i p := by
  refine (eq_label_of_val_pos ?_).symm
  have h : (⟨τ i, label i p⟩ : Σ _ : ℕ, G) = reindexVertex τ ⟨i, label i p⟩ := rfl
  rwa [val_reindexPt, h, Finsupp.mapDomain_apply_of_injective (reindexVertex_injective τ),
    val_label_eq_weight (mem_coordSet_iff.2 hi)]

variable [TopologicalSpace G]

/-- **Moving the coordinates of the join** along an injection `τ` of the indices: the weight of `p`
at `i` is that of `reindex τ p` at `τ i`, and so is the label if this weight is positive. The
weights of `reindex τ p` outside the range of `τ` are zero. -/
def reindex : C(MilnorTotalSpace G, MilnorTotalSpace G) where
  toFun := reindexPt τ
  continuous_toFun := by
    refine continuous_iff.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> simp only [weight_reindexPt] <;>
      by_cases h : ∃ j, τ j = i
    · obtain ⟨j, rfl⟩ := h
      simpa only [τ.injective.extend_apply] using continuous_weight j
    · simpa only [extend_apply' _ _ _ h] using continuous_const
    · obtain ⟨j, rfl⟩ := h
      simp only [τ.injective.extend_apply]
      exact ((continuousOn_label j).mono fun p ↦ mem_coordSet_iff.2).congr fun p ↦
        label_reindexPt τ
    · simp [extend_apply' _ _ _ h]

/-- The coordinate vector of `reindex τ p` is that of `p`, with the vertices moved along `τ`. -/
theorem val_reindex (p : MilnorTotalSpace G) :
    (reindex τ p).val =
      Finsupp.mapDomain (fun v : Σ _ : ℕ, G ↦ (⟨τ v.1, v.2⟩ : Σ _ : ℕ, G)) p.val :=
  val_reindexPt τ p

/-- The weight of `reindex τ p` at `τ i` is the weight of `p` at `i`. -/
@[simp]
theorem weight_reindex (i : ℕ) (p : MilnorTotalSpace G) :
    weight (τ i) (reindex τ p) = weight i p :=
  (weight_reindexPt τ p _).trans (τ.injective.extend_apply _ _ _)

/-- The weights of `reindex τ p` outside the range of `τ` are zero. -/
@[simp]
theorem weight_reindex_of_notMem_range {i : ℕ} (hi : i ∉ range τ) (p : MilnorTotalSpace G) :
    weight i (reindex τ p) = 0 :=
  (weight_reindexPt τ p _).trans (extend_apply' _ _ _ hi)

/-- The label of `reindex τ p` at `τ i` is the label of `p` at `i`, if the weight there is
positive. -/
@[simp]
theorem label_reindex {i : ℕ} {p : MilnorTotalSpace G} (hi : p ∈ coordSet G i) :
    label (τ i) (reindex τ p) = label i p :=
  label_reindexPt τ (mem_coordSet_iff.1 hi)

/-- The point `reindex τ p` is determined by its weights and by its labels at the indices `τ i` for
which `p` has positive weight at `i`. -/
theorem eq_reindex {p q : MilnorTotalSpace G} (hw : ∀ i, weight (τ i) q = weight i p)
    (hl : ∀ i, p ∈ coordSet G i → label (τ i) q = label i p) : q = reindex τ p := by
  -- The weights of `reindex τ p` are at most those of `q`, hence equal to them.
  have h : ∀ i, weight i q = weight i (reindex τ p) := fun i ↦
    (weight_eq_of_forall_weight_le (fun i ↦ by
      by_cases h : i ∈ range τ
      · obtain ⟨j, rfl⟩ := h
        rw [hw, weight_reindex]
      · rw [weight_reindex_of_notMem_range τ h]
        exact weight_nonneg i q) i).symm
  refine ext_coord h fun i hi ↦ ?_
  by_cases hr : i ∈ range τ
  · obtain ⟨j, rfl⟩ := hr
    have hj : p ∈ coordSet G j := by simpa [hw] using hi
    rw [hl j hj, label_reindex τ hj]
  · simp [h, weight_reindex_of_notMem_range τ hr] at hi

/-- Moving the coordinates along the identity changes nothing. -/
@[simp]
theorem reindex_refl : reindex (.refl ℕ) = ContinuousMap.id (MilnorTotalSpace G) :=
  ContinuousMap.ext fun _ ↦ (eq_reindex _ (by simp) (by simp)).symm

/-- Moving the coordinates along `τ` and then along `ρ` is moving them along the composite. -/
@[simp]
theorem reindex_trans (ρ : ℕ ↪ ℕ) :
    reindex (G := G) (τ.trans ρ) = (reindex ρ).comp (reindex τ) := by
  refine ContinuousMap.ext fun p ↦ (eq_reindex _ (fun i ↦ by simp) fun i hi ↦ ?_).symm
  have hi' : reindex τ p ∈ coordSet G (τ i) := by simpa using hi
  rw [Embedding.trans_apply, ContinuousMap.comp_apply, label_reindex ρ hi', label_reindex τ hi]

/-- Moving the coordinates carries the vertices at `i` to those at `τ i`. -/
@[simp]
theorem reindex_vertex (i : ℕ) (a : G) : reindex τ (vertex i a) = vertex (τ i) a := by
  refine (eq_reindex τ (fun j ↦ by simp) fun j hj ↦ ?_).symm
  obtain rfl : j = i := by
    by_contra h
    simp [h] at hj
  simp

/-- Moving the coordinates commutes with the map of joins induced by a continuous map of labels. -/
theorem map_reindex {G' : Type*} [TopologicalSpace G'] (f : C(G, G')) (p : MilnorTotalSpace G) :
    map f (reindex τ p) = reindex τ (map f p) := by
  refine eq_reindex τ (fun i ↦ by simp) fun i hi ↦ ?_
  have hi' : p ∈ coordSet G i := by simpa [mem_coordSet_iff] using hi
  have hi'' : reindex τ p ∈ coordSet G (τ i) := by simpa [mem_coordSet_iff] using hi'
  rw [label_map f hi'', label_reindex τ hi', label_map f hi']

/-- Moving the coordinates commutes with the right action of `G`. -/
@[simp]
theorem reindex_op_smul [Monoid G] (g : G) (p : MilnorTotalSpace G) :
    reindex τ (op g • p) = op g • reindex τ p := by
  refine (eq_reindex τ (by simp) fun i hi ↦ ?_).symm
  have hi' : p ∈ coordSet G i := by simpa using hi
  rw [label_op_smul g (by simpa using hi'), label_reindex τ hi', label_op_smul g hi']

end TauCeti.MilnorTotalSpace
