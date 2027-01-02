/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.StructureGroup

/-!
# Base-dependent changes of fibre and gluing of trivializations

Two local trivializations of a map `proj : Z → B` can be combined in two ways that are needed
to trivialize a `G`-bundle over a square.

* A **gauge**: if `T` is a trivialization over a base set `U` and `e` is a trivialization over a
  base set `V`, and `r : B → B` is a continuous map carrying `V` into `U ∩ V`, then changing the
  fibre coordinate of `e` at the base point `b` by the coordinate change from `e` to `T` at
  `r b` gives a trivialization `gauge e T V r` over `V`. It agrees with `T` at the points where
  `r` is the identity and is `G`-compatible with every trivialization that `e` and `T` are
  `G`-compatible with. The continuity of the gauge uses joint continuity of coordinate changes
  (`Bundle.Trivialization.continuousOn_coordChange`); no continuity of `proj` off `e.source` and
  no topology on the structure group is needed.

* A **gluing**: if two trivializations `e₁` and `e₂` agree over the overlap of their base sets,
  then they glue to a trivialization over the union of the base sets. The construction uses the
  pasting lemma for open covers, and gluing preserves `G`-compatibility.

These two operations are the local steps of
`TauCeti.IsStructureGroupAtlas.exists_trivialization_baseSet_eq_univ_square`, proved in
`TauCeti.Topology.FiberBundle.Square`.

## Main results

* `Bundle.Trivialization.gauge`: a trivialization obtained by a base-dependent change of fibre.
* `Bundle.Trivialization.gauge_apply`: its forward formula.
* `Bundle.Trivialization.gauge_symm_apply`: its inverse formula.
* `Bundle.Trivialization.gauge_eq_of_retraction`: at a fixed point of the retraction it agrees
  with the target trivialization.
* `Bundle.Trivialization.IsCompatible.gauge`: the gauge of `G`-compatible trivializations is
  `G`-compatible with every trivialization they are compatible with.
* `Bundle.Trivialization.glueOfEqOn`: gluing two trivializations that agree on their overlap.
* `Bundle.Trivialization.glueOfEqOn_apply_left`, `Bundle.Trivialization.glueOfEqOn_apply_right`:
  its forward values on the two base sets.
* `Bundle.Trivialization.IsCompatible.glueOfEqOn`: gluing preserves `G`-compatibility.

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §11.
-/

public section

noncomputable section

open Bundle Set Function

namespace Bundle.Trivialization

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {proj : Z → B}

/-! ### Base-dependent changes of fibre -/

/-- The coordinate change `(b, v) ↦ e.coordChange T (r b) v` is continuous on `V × F` whenever
`r` is continuous and maps `V` into the common base set of `e` and `T`. -/
theorem continuousOn_coordChange_comp_retraction (e T : Trivialization F proj) {V : Set B}
    {r : B → B} (hr : Continuous r) (hrV : ∀ b ∈ V, r b ∈ e.baseSet ∩ T.baseSet) :
    ContinuousOn (fun q : B × F => e.coordChange T (r q.1) q.2) (V ×ˢ univ) := by
  have hcomp : ContinuousOn (fun q : B × F => (r q.1, q.2)) (V ×ˢ univ) :=
    ((hr.comp continuous_fst).continuousOn).prodMk continuous_snd.continuousOn
  have hmaps : MapsTo (fun q : B × F => (r q.1, q.2)) (V ×ˢ univ)
      ((e.baseSet ∩ T.baseSet) ×ˢ univ) := fun q hq => ⟨hrV q.1 hq.1, mem_univ _⟩
  exact (e.continuousOn_coordChange T).comp hcomp hmaps

/-- **Base-dependent change of fibre.** Let `e` and `T` be trivializations of `proj : Z → B`, let
`V` be an open set contained in `e.baseSet` and let `r : B → B` be continuous with
`r b ∈ e.baseSet ∩ T.baseSet` for `b ∈ V`. Then `e.gauge T V hV r` is the trivialization over `V`
whose fibre coordinate at `z` is the `e`-coordinate of `z` read in `T` at `r (proj z)`. If
`r b = b`, it agrees with `T` over `b`. -/
def gauge (e T : Trivialization F proj) (V : Set B) (hVopen : IsOpen V) (hV : V ⊆ e.baseSet)
    (r : B → B) (hr : Continuous r) (hrV : ∀ b ∈ V, r b ∈ e.baseSet ∩ T.baseSet) :
    Trivialization F proj where
  toOpenPartialHomeomorph :=
    { toFun := fun z => (proj z, e.coordChange T (r (proj z)) (e z).2)
      invFun := fun q => e.toOpenPartialHomeomorph.symm (q.1, T.coordChange e (r q.1) q.2)
      source := proj ⁻¹' V
      target := V ×ˢ univ
      map_source' := fun z hz => ⟨hz, mem_univ _⟩
      map_target' := fun q hq => by
        change proj (e.toOpenPartialHomeomorph.symm (q.1, T.coordChange e (r q.1) q.2)) ∈ V
        rw [e.proj_symm_apply' (hV hq.1)]
        exact hq.1
      left_inv' := fun z hz => by
        have hb : proj z ∈ V := hz
        have hmem := hrV (proj z) hb
        change e.toOpenPartialHomeomorph.symm
          (proj z, T.coordChange e (r (proj z))
            (e.coordChange T (r (proj z)) (e z).2)) = z
        have hcoord : T.coordChange e (r (proj z))
            (e.coordChange T (r (proj z)) (e z).2) = (e z).2 := by
          rw [coordChange_coordChange e T e hmem.1 hmem.2,
            e.coordChange_same_apply hmem.1]
        rw [hcoord, e.mk_proj_snd' (hV hb)]
        exact e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 (hV hb))
      right_inv' := fun q hq => by
        have hb : q.1 ∈ V := hq.1
        have hmem := hrV q.1 hb
        rw [e.proj_symm_apply' (hV hb)]
        rw [e.apply_symm_apply' (hV hb)]
        ext
        · rfl
        · rw [coordChange_coordChange T e T hmem.2 hmem.1, T.coordChange_same_apply hmem.2]
      continuousOn_toFun := by
        have hbase : ContinuousOn (fun q : B × F => (q.1, e.coordChange T (r q.1) q.2))
            (V ×ˢ univ) :=
          continuous_fst.continuousOn.prodMk (e.continuousOn_coordChange_comp_retraction T hr hrV)
        have heV : ContinuousOn e (proj ⁻¹' V) :=
          e.continuousOn_toFun.mono fun z hz => e.mem_source.2 (hV hz)
        have hmaps : MapsTo e (proj ⁻¹' V) (V ×ˢ univ) := fun z hz => by
          refine ⟨?_, mem_univ _⟩
          rw [e.coe_fst' (hV hz)]
          exact hz
        have hcomp := hbase.comp heV hmaps
        refine hcomp.congr fun z hz => ?_
        simp only [Function.comp_apply]
        rw [e.coe_fst' (hV hz)]
      continuousOn_invFun := by
        have hbase : ContinuousOn (fun q : B × F => (q.1, T.coordChange e (r q.1) q.2))
            (V ×ˢ univ) :=
          continuous_fst.continuousOn.prodMk
            (T.continuousOn_coordChange_comp_retraction e hr fun b hb =>
              ⟨(hrV b hb).2, (hrV b hb).1⟩)
        have hmaps : MapsTo (fun q : B × F => (q.1, T.coordChange e (r q.1) q.2)) (V ×ˢ univ)
            e.target := fun q hq => by
          rw [e.target_eq]
          exact ⟨hV hq.1, mem_univ _⟩
        exact e.continuousOn_invFun.comp hbase hmaps
      open_source := e.isOpen_preimage hVopen hV
      open_target := hVopen.prod isOpen_univ }
  baseSet := V
  open_baseSet := hVopen
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun _ _ => rfl

/-- The forward formula of `Bundle.Trivialization.gauge`. -/
@[simp]
theorem gauge_apply (e T : Trivialization F proj) (V : Set B) (hVopen : IsOpen V)
    (hV : V ⊆ e.baseSet) (r : B → B) (hr : Continuous r)
    (hrV : ∀ b ∈ V, r b ∈ e.baseSet ∩ T.baseSet) (z : Z) :
    e.gauge T V hVopen hV r hr hrV z = (proj z, e.coordChange T (r (proj z)) (e z).2) :=
  (rfl)

/-- The inverse formula of `Bundle.Trivialization.gauge`. -/
@[simp]
theorem gauge_symm_apply (e T : Trivialization F proj) (V : Set B) (hVopen : IsOpen V)
    (hV : V ⊆ e.baseSet) (r : B → B) (hr : Continuous r)
    (hrV : ∀ b ∈ V, r b ∈ e.baseSet ∩ T.baseSet) (q : B × F) :
    (e.gauge T V hVopen hV r hr hrV).toOpenPartialHomeomorph.symm q =
      e.toOpenPartialHomeomorph.symm (q.1, T.coordChange e (r q.1) q.2) :=
  (rfl)

/-- The base set of `Bundle.Trivialization.gauge` is `V`. -/
@[simp]
theorem gauge_baseSet (e T : Trivialization F proj) (V : Set B) (hVopen : IsOpen V)
    (hV : V ⊆ e.baseSet) (r : B → B) (hr : Continuous r)
    (hrV : ∀ b ∈ V, r b ∈ e.baseSet ∩ T.baseSet) :
    (e.gauge T V hVopen hV r hr hrV).baseSet = V :=
  (rfl)

/-- At a fixed point of the retraction, the gauge agrees with the target trivialization. -/
theorem gauge_eq_of_retraction (e T : Trivialization F proj) (V : Set B) (hVopen : IsOpen V)
    (hV : V ⊆ e.baseSet) (r : B → B) (hr : Continuous r)
    (hrV : ∀ b ∈ V, r b ∈ e.baseSet ∩ T.baseSet) {z : Z} (hz : proj z ∈ V)
    (hfix : r (proj z) = proj z) :
    e.gauge T V hVopen hV r hr hrV z = T z := by
  have hmem := hrV (proj z) hz
  have hmem' : proj z ∈ e.baseSet ∩ T.baseSet := by
    have h := hmem
    rwa [hfix] at h
  rw [gauge_apply, hfix, ← T.mk_proj_snd' hmem'.2]
  exact congrArg (fun w => (proj z, w)) (e.coordChange_apply_snd T hmem'.1)

/-- The coordinate change from the gauge into a trivialization `e''` is the coordinate change
from `e` into `e''`, precomposed with the transition from `T` to `e` at the retracted point. -/
theorem gauge_coordChange (e T e'' : Trivialization F proj) (V : Set B) (hVopen : IsOpen V)
    (hV : V ⊆ e.baseSet) (r : B → B) (hr : Continuous r)
    (hrV : ∀ b ∈ V, r b ∈ e.baseSet ∩ T.baseSet) (b : B) (v : F) :
    (e.gauge T V hVopen hV r hr hrV).coordChange e'' b v =
      e.coordChange e'' b (T.coordChange e (r b) v) := by
  rw [coordChange, gauge_symm_apply]
  conv_rhs => rw [coordChange]

/-- The gauge is `G`-compatible with every trivialization that both `e` and `T` are
`G`-compatible with. -/
theorem IsCompatible.gauge {G : Subgroup (F ≃ₜ F)} {e T e'' : Trivialization F proj}
    (he : e.IsCompatible G e'') (V : Set B) (hVopen : IsOpen V) (hV : V ⊆ e.baseSet)
    (r : B → B) (hr : Continuous r) (hrV : ∀ b ∈ V, r b ∈ e.baseSet ∩ T.baseSet)
    (hET : ∀ b (hb : b ∈ V),
      e.coordChangeHomeomorph T (hrV b hb).1 (hrV b hb).2 ∈ G) :
    (e.gauge T V hVopen hV r hr hrV).IsCompatible G e'' := by
  rw [isCompatible_iff]
  intro b hb hb''
  have hmem := hrV b hb
  have hb_e : b ∈ e.baseSet := hV hb
  have hcoord : e.coordChangeHomeomorph e'' hb_e hb'' ∈ G :=
    he.coordChangeHomeomorph_mem hb_e hb''
  have hTe : T.coordChangeHomeomorph e hmem.2 hmem.1 ∈ G := by
    have h := G.inv_mem (hET b hb)
    change (e.coordChangeHomeomorph T hmem.1 hmem.2).symm ∈ G at h
    rwa [coordChangeHomeomorph_symm] at h
  convert G.mul_mem hcoord hTe using 1
  ext v
  rw [Homeomorph.mul_apply, coordChangeHomeomorph_coe, coordChangeHomeomorph_coe]
  exact gauge_coordChange e T e'' V hVopen hV r hr hrV b v

/-! ### Gluing trivializations that agree on their overlap -/

open Classical in
/-- The forward map of the gluing of two trivializations: `e₁` over its base set and `e₂`
elsewhere. -/
private def glueFun (e₁ e₂ : Trivialization F proj) (z : Z) : B × F :=
  if proj z ∈ e₁.baseSet then e₁ z else e₂ z

open Classical in
/-- The inverse map of the gluing of two trivializations: the inverse of `e₁` over its base set
and the inverse of `e₂` elsewhere. -/
private def glueInvFun (e₁ e₂ : Trivialization F proj) (q : B × F) : Z :=
  if q.1 ∈ e₁.baseSet then e₁.toOpenPartialHomeomorph.symm q else e₂.toOpenPartialHomeomorph.symm q

private theorem glueFun_apply_of_mem (e₁ e₂ : Trivialization F proj) {z : Z}
    (h : proj z ∈ e₁.baseSet) : glueFun e₁ e₂ z = e₁ z := by
  simp [glueFun, h]

private theorem glueFun_apply_of_notMem (e₁ e₂ : Trivialization F proj) {z : Z}
    (h : proj z ∉ e₁.baseSet) : glueFun e₁ e₂ z = e₂ z := by
  simp [glueFun, h]

private theorem glueInvFun_apply_of_mem (e₁ e₂ : Trivialization F proj) {b : B} {v : F}
    (h : b ∈ e₁.baseSet) : glueInvFun e₁ e₂ (b, v) = e₁.toOpenPartialHomeomorph.symm (b, v) := by
  simp [glueInvFun, h]

private theorem glueInvFun_apply_of_notMem (e₁ e₂ : Trivialization F proj) {b : B} {v : F}
    (h : b ∉ e₁.baseSet) : glueInvFun e₁ e₂ (b, v) = e₂.toOpenPartialHomeomorph.symm (b, v) := by
  simp [glueInvFun, h]

/-- **Gluing of trivializations.** Two trivializations `e₁` and `e₂` of `proj : Z → B` which agree
over every point of the overlap of their base sets glue to a trivialization over the union of
their base sets. -/
def glueOfEqOn (e₁ e₂ : Trivialization F proj)
    (h : EqOn e₁ e₂ (proj ⁻¹' (e₁.baseSet ∩ e₂.baseSet))) : Trivialization F proj where
  toOpenPartialHomeomorph :=
    { toFun := glueFun e₁ e₂
      invFun := glueInvFun e₁ e₂
      source := proj ⁻¹' (e₁.baseSet ∪ e₂.baseSet)
      target := (e₁.baseSet ∪ e₂.baseSet) ×ˢ univ
      map_source' := fun z hz => by
        by_cases h₁ : proj z ∈ e₁.baseSet
        · refine ⟨?_, mem_univ _⟩
          rw [glueFun_apply_of_mem e₁ e₂ h₁, e₁.coe_fst' h₁]
          exact Set.mem_union_left _ h₁
        · have h₂ : proj z ∈ e₂.baseSet := by
            rcases hz with h₁' | h₂'
            · exact (h₁ h₁').elim
            · exact h₂'
          refine ⟨?_, mem_univ _⟩
          rw [glueFun_apply_of_notMem e₁ e₂ h₁, e₂.coe_fst' h₂]
          exact Set.mem_union_right _ h₂
      map_target' := fun q hq => by
        rcases hq.1 with h₁ | h₂
        · change proj (glueInvFun e₁ e₂ q) ∈ e₁.baseSet ∪ e₂.baseSet
          rw [glueInvFun_apply_of_mem e₁ e₂ h₁, e₁.proj_symm_apply' h₁]
          exact Set.mem_union_left _ h₁
        · by_cases h₁ : q.1 ∈ e₁.baseSet
          · change proj (glueInvFun e₁ e₂ q) ∈ e₁.baseSet ∪ e₂.baseSet
            rw [glueInvFun_apply_of_mem e₁ e₂ h₁, e₁.proj_symm_apply' h₁]
            exact Set.mem_union_left _ h₁
          · change proj (glueInvFun e₁ e₂ q) ∈ e₁.baseSet ∪ e₂.baseSet
            rw [glueInvFun_apply_of_notMem e₁ e₂ h₁, e₂.proj_symm_apply' h₂]
            exact Set.mem_union_right _ h₂
      left_inv' := fun z hz => by
        by_cases h₁ : proj z ∈ e₁.baseSet
        · have hfst : (e₁ z).1 = proj z := e₁.coe_fst' h₁
          rw [glueFun_apply_of_mem e₁ e₂ h₁, glueInvFun_apply_of_mem e₁ e₂ (hfst ▸ h₁)]
          exact e₁.left_inv (e₁.mem_source.2 h₁)
        · have h₂ : proj z ∈ e₂.baseSet := by
            rcases hz with h₁' | h₂'
            · exact (h₁ h₁').elim
            · exact h₂'
          have hfst : (e₂ z).1 = proj z := e₂.coe_fst' h₂
          rw [glueFun_apply_of_notMem e₁ e₂ h₁, glueInvFun_apply_of_notMem e₁ e₂ (hfst ▸ h₁)]
          exact e₂.left_inv (e₂.mem_source.2 h₂)
      right_inv' := fun q hq => by
        by_cases h₁ : q.1 ∈ e₁.baseSet
        · have hproj : proj (e₁.toOpenPartialHomeomorph.symm q) = q.1 := e₁.proj_symm_apply' h₁
          rw [glueInvFun_apply_of_mem e₁ e₂ h₁, glueFun_apply_of_mem e₁ e₂ (hproj.symm ▸ h₁)]
          exact e₁.apply_symm_apply' h₁
        · have h₂ : q.1 ∈ e₂.baseSet := by
            rcases hq.1 with h₁' | h₂'
            · exact (h₁ h₁').elim
            · exact h₂'
          have hproj : proj (e₂.toOpenPartialHomeomorph.symm q) = q.1 := e₂.proj_symm_apply' h₂
          rw [glueInvFun_apply_of_notMem e₁ e₂ h₁,
            glueFun_apply_of_notMem e₁ e₂ (hproj.symm ▸ h₁)]
          exact e₂.apply_symm_apply' h₂
      continuousOn_toFun := by
        have h₁ : ContinuousOn (glueFun e₁ e₂) (e₁.source) :=
          e₁.continuousOn_toFun.congr fun z hz =>
            glueFun_apply_of_mem e₁ e₂ (by rwa [e₁.source_eq] at hz)
        have h₂ : ContinuousOn (glueFun e₁ e₂) (e₂.source) := by
          refine e₂.continuousOn_toFun.congr fun z hz => ?_
          have hz₂ : proj z ∈ e₂.baseSet := by rwa [e₂.source_eq] at hz
          by_cases h₁ : proj z ∈ e₁.baseSet
          · rw [glueFun_apply_of_mem e₁ e₂ h₁]
            exact h ⟨h₁, hz₂⟩
          · exact glueFun_apply_of_notMem e₁ e₂ h₁
        have hu := h₁.union_of_isOpen h₂ e₁.open_source e₂.open_source
        simpa only [e₁.source_eq, e₂.source_eq, preimage_union] using hu
      continuousOn_invFun := by
        have hsymm (b : B) (hb₁ : b ∈ e₁.baseSet) (hb₂ : b ∈ e₂.baseSet) (v : F) :
            e₁.toOpenPartialHomeomorph.symm (b, v) = e₂.toOpenPartialHomeomorph.symm (b, v) := by
          have hz₁ : e₁.toOpenPartialHomeomorph.symm (b, v) ∈
              proj ⁻¹' (e₁.baseSet ∩ e₂.baseSet) := by
            rw [mem_preimage, e₁.proj_symm_apply' hb₁]
            exact ⟨hb₁, hb₂⟩
          have hE := h hz₁
          have hE₂ : e₂ (e₁.toOpenPartialHomeomorph.symm (b, v)) = (b, v) := by
            rw [← hE, e₁.apply_symm_apply' hb₁]
          refine e₂.eq_of_apply_eq (a := e₁.toOpenPartialHomeomorph.symm (b, v))
            (b := e₂.toOpenPartialHomeomorph.symm (b, v)) ?_ ?_ ?_
          · rw [e₁.proj_symm_apply' hb₁]
            exact hb₂
          · rw [e₂.proj_symm_apply' hb₂]
            exact hb₂
          · rw [hE₂, e₂.apply_symm_apply' hb₂]
        have h₁ : ContinuousOn (glueInvFun e₁ e₂) e₁.target := by
          refine e₁.continuousOn_invFun.congr fun q hq => ?_
          have hq₁ : q.1 ∈ e₁.baseSet := by
            rw [e₁.target_eq] at hq
            exact hq.1
          exact glueInvFun_apply_of_mem e₁ e₂ hq₁
        have h₂ : ContinuousOn (glueInvFun e₁ e₂) e₂.target := by
          refine e₂.continuousOn_invFun.congr fun q hq => ?_
          have hq₂ : q.1 ∈ e₂.baseSet := by
            rw [e₂.target_eq] at hq
            exact hq.1
          by_cases h₁ : q.1 ∈ e₁.baseSet
          · rw [glueInvFun_apply_of_mem e₁ e₂ h₁]
            exact hsymm q.1 h₁ hq₂ q.2
          · exact glueInvFun_apply_of_notMem e₁ e₂ h₁
        have hu := h₁.union_of_isOpen h₂ e₁.open_target e₂.open_target
        simpa only [e₁.target_eq, e₂.target_eq, union_prod] using hu
      open_source := by
        rw [preimage_union]
        exact (e₁.isOpen_preimage e₁.open_baseSet subset_rfl).union
          (e₂.isOpen_preimage e₂.open_baseSet subset_rfl)
      open_target := (e₁.open_baseSet.union e₂.open_baseSet).prod isOpen_univ }
  baseSet := e₁.baseSet ∪ e₂.baseSet
  open_baseSet := e₁.open_baseSet.union e₂.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun z hz => by
    change (glueFun e₁ e₂ z).1 = proj z
    by_cases h₁ : proj z ∈ e₁.baseSet
    · rw [glueFun_apply_of_mem e₁ e₂ h₁]
      exact e₁.coe_fst' h₁
    · have h₂ : proj z ∈ e₂.baseSet := by
        rcases hz with h₁' | h₂'
        · exact (h₁ h₁').elim
        · exact h₂'
      rw [glueFun_apply_of_notMem e₁ e₂ h₁]
      exact e₂.coe_fst' h₂

/-- The base set of `Bundle.Trivialization.glueOfEqOn`. -/
@[simp]
theorem glueOfEqOn_baseSet (e₁ e₂ : Trivialization F proj)
    (h : EqOn e₁ e₂ (proj ⁻¹' (e₁.baseSet ∩ e₂.baseSet))) :
    (glueOfEqOn e₁ e₂ h).baseSet = e₁.baseSet ∪ e₂.baseSet :=
  (rfl)

/-- The gluing agrees with the first trivialization on its base set. -/
theorem glueOfEqOn_apply_left (e₁ e₂ : Trivialization F proj)
    (h : EqOn e₁ e₂ (proj ⁻¹' (e₁.baseSet ∩ e₂.baseSet))) {z : Z}
    (hz : proj z ∈ e₁.baseSet) : glueOfEqOn e₁ e₂ h z = e₁ z := by
  change glueFun e₁ e₂ z = e₁ z
  exact glueFun_apply_of_mem e₁ e₂ hz

/-- The gluing agrees with the second trivialization on its base set. -/
theorem glueOfEqOn_apply_right (e₁ e₂ : Trivialization F proj)
    (h : EqOn e₁ e₂ (proj ⁻¹' (e₁.baseSet ∩ e₂.baseSet))) {z : Z}
    (hz : proj z ∈ e₂.baseSet) : glueOfEqOn e₁ e₂ h z = e₂ z := by
  change glueFun e₁ e₂ z = e₂ z
  by_cases h₁ : proj z ∈ e₁.baseSet
  · rw [glueFun_apply_of_mem e₁ e₂ h₁]
    exact h ⟨h₁, hz⟩
  · exact glueFun_apply_of_notMem e₁ e₂ h₁

/-- Gluing two `G`-compatible trivializations preserves `G`-compatibility. -/
theorem IsCompatible.glueOfEqOn {G : Subgroup (F ≃ₜ F)} {e₁ e₂ e'' : Trivialization F proj}
    (h : EqOn e₁ e₂ (proj ⁻¹' (e₁.baseSet ∩ e₂.baseSet)))
    (h₁ : e₁.IsCompatible G e'') (h₂ : e₂.IsCompatible G e'') :
    (glueOfEqOn e₁ e₂ h).IsCompatible G e'' := by
  rw [isCompatible_iff]
  intro b hb hb''
  rw [glueOfEqOn_baseSet] at hb
  rw [Set.mem_union] at hb
  rcases hb with hb₁ | hb₂
  · have hEq : EqOn (Bundle.Trivialization.glueOfEqOn e₁ e₂ h) e₁ (proj ⁻¹' {b}) := by
      intro z hz
      exact glueOfEqOn_apply_left e₁ e₂ h (hz ▸ hb₁)
    have hc : (Bundle.Trivialization.glueOfEqOn e₁ e₂ h).coordChange e'' b =
        e₁.coordChange e'' b :=
      coordChange_eq_of_eqOn _ _ e'' hb hb₁ hEq
    convert h₁.coordChangeHomeomorph_mem hb₁ hb'' using 1
    ext v
    exact congrFun hc v
  · have hEq : EqOn (Bundle.Trivialization.glueOfEqOn e₁ e₂ h) e₂ (proj ⁻¹' {b}) := by
      intro z hz
      exact glueOfEqOn_apply_right e₁ e₂ h (hz ▸ hb₂)
    have hc : (Bundle.Trivialization.glueOfEqOn e₁ e₂ h).coordChange e'' b =
        e₂.coordChange e'' b :=
      coordChange_eq_of_eqOn _ _ e'' hb hb₂ hEq
    convert h₂.coordChangeHomeomorph_mem hb₂ hb'' using 1
    ext v
    exact congrFun hc v

/-- If two trivializations both agree with a third one on prescribed subsets of their base sets,
their gluing agrees with it on the union of those subsets. -/
theorem glueOfEqOn_eqOn {e₀ : Trivialization F proj} (e₁ e₂ : Trivialization F proj)
    (h : EqOn e₁ e₂ (proj ⁻¹' (e₁.baseSet ∩ e₂.baseSet))) {S : Set B}
    (hS : S ⊆ e₁.baseSet ∪ e₂.baseSet)
    (h₁ : EqOn e₁ e₀ (proj ⁻¹' (S ∩ e₁.baseSet)))
    (h₂ : EqOn e₂ e₀ (proj ⁻¹' (S ∩ e₂.baseSet))) :
    EqOn (glueOfEqOn e₁ e₂ h) e₀ (proj ⁻¹' S) := by
  intro z hz
  have hzS : proj z ∈ S := hz
  have hmem : proj z ∈ e₁.baseSet ∪ e₂.baseSet := hS hzS
  rw [Set.mem_union] at hmem
  rcases hmem with hb₁ | hb₂
  · rw [glueOfEqOn_apply_left e₁ e₂ h hb₁]
    exact h₁ ⟨hzS, hb₁⟩
  · by_cases hb₁ : proj z ∈ e₁.baseSet
    · rw [glueOfEqOn_apply_left e₁ e₂ h hb₁]
      exact h₁ ⟨hzS, hb₁⟩
    · rw [glueOfEqOn_apply_right e₁ e₂ h hb₂]
      exact h₂ ⟨hzS, hb₂⟩

end Bundle.Trivialization
