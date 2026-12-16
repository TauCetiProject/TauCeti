/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Bundle
public import TauCeti.Topology.FiberBundle.Principal.Extension
public import TauCeti.Topology.PartitionOfUnity.Gap

/-!
# Classifying maps of numerable principal bundles

A partition of unity whose positive weights lie in their chart domains defines a continuous
map to the strong-coordinate Milnor join. It is equivariant when the charts are, and the
partition may have any index type.
After grouping its gaps by cardinality, the label of each positive weight is read in a chart
selected from the unique finite set carrying that gap. Zero weights require no chart.

An equivariant map to the join descends along the bundle projection, and the original principal
bundle is isomorphic to the pullback of the Milnor bundle along the descended map.

The coordinate construction follows John Milnor, *Construction of Universal Bundles, II*, §§2–3,
and Tammo tom Dieck, *Algebraic Topology*, Proposition 14.4.5. The refinement is
`PartitionOfUnity.gapPartition`, the countable partition of Proposition 13.1.8 of tom Dieck.
-/

public section

open Bundle Filter Function MulOpposite Set Topology

namespace TauCeti.PrincipalBundle

variable {G B : Type*} [TopologicalSpace G] [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)]

section Partition

variable [One G] {ι : Type*} (ρ : PartitionOfUnity ι B)
  (e : ι → Trivialization G (π G P))
  (he : ∀ i, support (ρ i) ⊆ (e i).baseSet)

/-- The label at a positive gap weight is the fibre coordinate in the chart chosen from its
positive-gap set. Away from positive weights its value is immaterial. -/
private noncomputable def gapLabel (i : ℕ) (p : TotalSpace G P) : G :=
  if h : 0 < ρ.gapPartition i p.proj then
    let hE := (ρ.exists_gap_pos_of_gapPartition_pos h).choose_spec.2
    (e (ρ.gap_pos_iff.mp hE).1.choose p).2
  else 1

private theorem gapLabel_eq {E : Finset ι} {p : TotalSpace G P}
    (hp : 0 < ρ.gap E p.proj) :
    gapLabel ρ e E.card p = (e (ρ.gap_pos_iff.mp hp).1.choose p).2 := by
  have h := (ρ.gap_pos_iff.mp hp).1
  have hpos : 0 < ρ.gapPartition E.card p.proj := by
    rw [ρ.gapPartition_card_eq hp]
    exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr h)) hp
  rw [gapLabel, dite_eq_left hpos]
  let S := ρ.exists_gap_pos_of_gapPartition_pos hpos
  let readLabel : {A : Finset ι // 0 < ρ.gap A p.proj} → G :=
    fun A ↦ (e (ρ.gap_pos_iff.mp A.property).1.choose p).2
  have hEq : S.choose = E := ρ.eq_of_gap_pos_of_card_eq S.choose_spec.2 hp S.choose_spec.1
  exact congrArg readLabel
    (Subtype.ext (a1 := ⟨S.choose, S.choose_spec.2⟩) (a2 := ⟨E, hp⟩) hEq)

private noncomputable def milnorMapAux (p : TotalSpace G P) : MilnorTotalSpace G :=
  MilnorTotalSpace.ofFinsetCoord (ρ.gapPartition.finsupport p.proj)
    (fun i ↦ ρ.gapPartition i p.proj) (gapLabel ρ e · p)
    (fun i _ ↦ ρ.gapPartition.nonneg i p.proj) (ρ.gapPartition.sum_finsupport (mem_univ _))

private theorem weight_milnorMapAux (i : ℕ) (p : TotalSpace G P) :
    MilnorTotalSpace.weight i (milnorMapAux ρ e p) = ρ.gapPartition i p.proj := by
  by_cases h : ρ.gapPartition i p.proj = 0 <;>
    simp [milnorMapAux, PartitionOfUnity.mem_finsupport, h]

private theorem label_milnorMapAux {i : ℕ} {p : TotalSpace G P}
    (hp : 0 < ρ.gapPartition i p.proj) :
    MilnorTotalSpace.label i (milnorMapAux ρ e p) = gapLabel ρ e i p :=
  MilnorTotalSpace.label_ofFinsetCoord _ _ _ _ _
    ((ρ.gapPartition.mem_finsupport _).2 hp.ne') hp

variable [∀ b, TopologicalSpace (P b)] [FiberBundle G P]

include he in
private theorem continuousOn_gapLabel (i : ℕ) :
    ContinuousOn (gapLabel ρ e i) {p | 0 < ρ.gapPartition i p.proj} := by
  intro p hp
  obtain ⟨E, rfl, hE⟩ := ρ.exists_gap_pos_of_gapPartition_pos hp
  let j := (ρ.gap_pos_iff.mp hE).1.choose
  have hj : j ∈ E := (ρ.gap_pos_iff.mp hE).1.choose_spec
  have hchart : p ∈ (e j).source := (e j).mem_source.2 (he j (ρ.pos_of_gap_pos hE hj).ne')
  have hc := ((e j).continuousAt hchart).snd
  have hgap : {q : TotalSpace G P | 0 < ρ.gap E q.proj} ∈ 𝓝 p :=
    (isOpen_lt continuous_const ((ρ.continuous_gap E).comp
      (FiberBundle.continuous_proj G P))).mem_nhds hE
  have heq : gapLabel ρ e E.card =ᶠ[𝓝 p] fun q ↦ (e j q).2 :=
    Filter.mem_of_superset hgap fun q hq ↦ gapLabel_eq ρ e hq
  exact (hc.congr_of_eventuallyEq heq).continuousWithinAt

/-- The continuous map to the Milnor join of a principal bundle with a subordinate partition of
unity. Its coordinates use the countable gap partition of the given weights. -/
noncomputable def milnorMap : C(TotalSpace G P, MilnorTotalSpace G) where
  toFun := milnorMapAux ρ e
  continuous_toFun := MilnorTotalSpace.continuous_iff.mpr ⟨
    fun i ↦ ((ρ.gapPartition i).continuous.comp (FiberBundle.continuous_proj G P)).congr
      (fun p ↦ (weight_milnorMapAux ρ e i p).symm),
    fun i ↦ by
      simp only [weight_milnorMapAux]
      exact (continuousOn_gapLabel ρ e he i).congr (fun _ hp ↦ label_milnorMapAux ρ e hp)⟩

/-- The join weights of the classifying map on total spaces are the recoloured partition weights
at the base point. -/
@[simp] theorem weight_milnorMap (i : ℕ) (p : TotalSpace G P) :
    MilnorTotalSpace.weight i (milnorMap ρ e he p) = ρ.gapPartition i p.proj :=
  weight_milnorMapAux ρ e i p

/-- On a positive gap region the label is the fibre coordinate in one fixed chart from that
region's finite set of indices. -/
theorem exists_label_milnorMap_eq {E : Finset ι} (hE : E.Nonempty) :
    ∃ j ∈ E, ∀ p : TotalSpace G P, 0 < ρ.gap E p.proj →
      MilnorTotalSpace.label E.card (milnorMap ρ e he p) = (e j p).2 := by
  refine ⟨hE.choose, hE.choose_spec, fun p hp ↦ ?_⟩
  have hpos : 0 < ρ.gapPartition E.card p.proj := by
    rw [ρ.gapPartition_card_eq hp]
    exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hE)) hp
  exact (label_milnorMapAux ρ e hpos).trans (gapLabel_eq ρ e hp)

end Partition

section Equivariance

variable [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] {ι : Type*} (ρ : PartitionOfUnity ι B)
  (e : ι → Trivialization G (π G P)) [∀ i, (e i).IsEquivariant]
  (he : ∀ i, support (ρ i) ⊆ (e i).baseSet)

include he in
private theorem gapLabel_op_smul (i : ℕ) (p : TotalSpace G P)
    (hp : 0 < ρ.gapPartition i p.proj) (g : G) :
    gapLabel ρ e i (op g • p) = gapLabel ρ e i p * g := by
  obtain ⟨E, rfl, hE⟩ := ρ.exists_gap_pos_of_gapPartition_pos hp
  rw [gapLabel_eq ρ e (p := op g • p) hE, gapLabel_eq ρ e hE]
  exact (e _).snd_apply_smul (he _ (ρ.pos_of_gap_pos hE (ρ.gap_pos_iff.mp hE).1.choose_spec).ne')
    p.snd g

variable [∀ b, TopologicalSpace (P b)] [FiberBundle G P]

/-- The map to the join commutes with the principal right action. -/
@[simp] theorem milnorMap_op_smul (p : TotalSpace G P) (g : G) :
    milnorMap ρ e he (op g • p) = op g • milnorMap ρ e he p := by
  have hproj : (op g • p).proj = p.proj := rfl
  refine MilnorTotalSpace.ext_coord (fun i ↦ by simp only [MilnorTotalSpace.weight_smul,
    weight_milnorMap, hproj]) (fun i hp ↦ ?_)
  have hpos : 0 < ρ.gapPartition i p.proj := by
    simpa only [MilnorTotalSpace.mem_coordSet_iff, weight_milnorMap, hproj] using hp
  rw [MilnorTotalSpace.label_op_smul g (by
    simpa only [MilnorTotalSpace.mem_coordSet_iff, weight_milnorMap, hproj] using hpos)]
  exact (label_milnorMapAux ρ e (p := op g • p) hpos).trans
    ((gapLabel_op_smul ρ e he i p hpos g).trans
      (congrArg (· * g) (label_milnorMapAux ρ e hpos).symm))

end Equivariance

section Descent

variable [Group G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

variable (F : C(TotalSpace G P, MilnorTotalSpace G))
  (hF : ∀ (p : TotalSpace G P) (g : G), F (op g • p) = op g • F p)

include hF in
private theorem milnorClassifyingMap_factorsThrough :
    Function.FactorsThrough (fun p ↦ milnorClassifyingSpaceProj G (F p)) (π G P) := by
  rintro ⟨b, p⟩ ⟨c, q⟩ (rfl : b = c)
  have h : (⟨b, q⟩ : TotalSpace G P) = op (division G p q) • ⟨b, p⟩ :=
    (smul_division_mk p q).symm
  simp only [h, hF, milnorClassifyingSpaceProj_smul]

/-- The continuous map on bases induced by an equivariant map into the Milnor join. -/
noncomputable def milnorClassifyingMap : C(B, MilnorClassifyingSpace G) :=
  Topology.IsQuotientMap.lift (f := ⟨π G P, FiberBundle.continuous_proj G P⟩)
    (FiberBundle.isQuotientMap_proj G P)
    ⟨fun p ↦ milnorClassifyingSpaceProj G (F p),
      (continuous_milnorClassifyingSpaceProj G).comp F.continuous⟩
    (milnorClassifyingMap_factorsThrough F hF)

/-- The induced map on bases commutes with the two bundle projections. -/
@[simp] theorem milnorClassifyingMap_proj (p : TotalSpace G P) :
    milnorClassifyingMap F hF p.proj = milnorClassifyingSpaceProj G (F p) :=
  ContinuousMap.congr_fun (Topology.IsQuotientMap.lift_comp
    (f := ⟨π G P, FiberBundle.continuous_proj G P⟩) (FiberBundle.isQuotientMap_proj G P)
    ⟨fun q ↦ milnorClassifyingSpaceProj G (F q),
      (continuous_milnorClassifyingSpaceProj G).comp F.continuous⟩
    (milnorClassifyingMap_factorsThrough F hF)) p

/-- Pulling back the equivariant map to the join precomposes its classifying map with the base
map. -/
theorem milnorClassifyingMap_pullback {A : Type*} [TopologicalSpace A] (f : C(A, B)) :
    let _ := nonempty_fiber_of_nonempty G P
    let F' := F.comp ⟨Pullback.lift f, Pullback.continuous_lift G P f⟩
    let hF' : ∀ (p : TotalSpace G ((f : A → B) *ᵖ P)) (g : G),
        F' (op g • p) = op g • F' p := fun p g ↦ by
      have hLift : Pullback.lift f (op g • p) = op g • Pullback.lift f p := rfl
      simpa only [F', ContinuousMap.comp_apply, ContinuousMap.coe_mk, hLift] using
        hF (Pullback.lift f p) g
    milnorClassifyingMap F' hF' = (milnorClassifyingMap F hF).comp f := by
  intro _ F' hF'
  apply ContinuousMap.ext
  intro a
  obtain ⟨p, rfl⟩ := FiberBundle.surjective_proj G ((f : A → B) *ᵖ P) a
  refine (milnorClassifyingMap_proj F' hF' p).trans ?_
  simpa only [F', ContinuousMap.comp_apply, ContinuousMap.coe_mk, Pullback.lift_proj] using
    (milnorClassifyingMap_proj F hF (Pullback.lift f p)).symm

private noncomputable def milnorPullbackMap (b : B) (p : P b) :
    ((milnorClassifyingMap F hF : B → MilnorClassifyingSpace G) *ᵖ (MilnorBundleFiber G)) b :=
  ⟨F ⟨b, p⟩, MulAction.orbitRel.Quotient.mem_orbit.mpr
    ((milnorClassifyingSpaceProj_def _).symm.trans (milnorClassifyingMap_proj F hF ⟨b, p⟩).symm)⟩

private theorem milnorPullbackMap_op_smul (b : B) (p : P b) (g : G) :
    milnorPullbackMap F hF b (op g • p) = op g • milnorPullbackMap F hF b p :=
  Subtype.ext (hF ⟨b, p⟩ g)

private theorem continuous_milnorPullbackMap :
    Continuous (fun p : TotalSpace G P ↦
      (⟨p.proj, milnorPullbackMap F hF p.proj p.snd⟩ :
        TotalSpace G ((milnorClassifyingMap F hF : B → MilnorClassifyingSpace G) *ᵖ
          (MilnorBundleFiber G)))) := by
  refine Bundle.Pullback.continuous_iff.mpr ⟨FiberBundle.continuous_proj G P, ?_⟩
  refine ((MilnorBundleFiber.totalSpaceHomeomorph G).symm.continuous.comp F.continuous).congr ?_
  intro p
  apply (MilnorBundleFiber.totalSpaceEquiv G).injective
  simp only [Function.comp_apply, MilnorBundleFiber.coe_totalSpaceHomeomorph_symm,
    _root_.Equiv.apply_symm_apply, MilnorBundleFiber.totalSpaceEquiv_apply]
  rfl

variable [IsTopologicalGroup G]

/-- An equivariant map into the Milnor join identifies the principal bundle with the pullback
along its induced map on bases. The forward fibre map is the given map into the join. -/
noncomputable def milnorPullbackEquiv :
    PrincipalBundle.Equiv G P
      ((milnorClassifyingMap F hF : B → MilnorClassifyingSpace G) *ᵖ (MilnorBundleFiber G)) where
  toEquiv b := (Extend.idEquiv b).symm.trans (Extend.equivOfEquivariant (MonoidHom.id G)
    continuous_id (milnorPullbackMap F hF) (milnorPullbackMap_op_smul F hF) b)
  continuous_toFun := (continuous_milnorPullbackMap F hF).congr fun p ↦
    congrArg (TotalSpace.mk p.proj) (by simp)
  continuous_invFun :=
    ((Extend.idHomeomorph (G := G) (P := P)).continuous.comp
      (Extend.homeomorphOfEquivariant (MonoidHom.id G) continuous_id (milnorPullbackMap F hF)
        (milnorPullbackMap_op_smul F hF) (continuous_milnorPullbackMap F hF)).symm.continuous).congr
      fun p ↦ by
        rw [Function.comp_apply, Extend.homeomorphOfEquivariant_symm_apply,
          Extend.idHomeomorph_apply, _root_.Equiv.symm_trans_apply, _root_.Equiv.symm_symm]
  map_smul b p g := by
    simp only [_root_.Equiv.trans_apply, Extend.idEquiv_symm_apply, Extend.equivOfEquivariant_inl]
    exact milnorPullbackMap_op_smul F hF b p g

/-- The forward map of the pullback isomorphism has the prescribed value in the Milnor join. -/
@[simp] theorem milnorPullbackEquiv_toEquiv_val (b : B) (p : P b) :
    ((milnorPullbackEquiv F hF).toEquiv b p).val = F ⟨b, p⟩ := by
  simp [milnorPullbackEquiv, milnorPullbackMap]

end Descent

end TauCeti.PrincipalBundle
