/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.PositiveSection
public import TauCeti.Topology.VectorBundle.Orientation.Comap
public import TauCeti.Topology.VectorBundle.UnitSection
public import TauCeti.Topology.VectorBundle.Riemannian.Existence
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.Riemannian.Pullback
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
public import TauCeti.Analysis.Normed.Module.Orientation

/-!
# Oriented real line bundles

An orientation and a continuous fibre metric select a unique positive unit vector in every fibre
of a real line bundle.  The selected vectors form a continuous section: locally, normalize an
actual positive basis supplied by the orientation; uniqueness makes these local normalizations
agree with the pointwise selection.

The resulting section identifies the bundle isometrically with the trivial real line bundle.  Its
total-space map is `TauCeti.VectorBundle.unitSectionHomeomorph`, so the inverse coordinate of a
vector `v` is exactly its inner product with the selected unit vector.

## References

* D. Husemoller, *Fibre Bundles*, third edition, Springer (1994), Chapter 3, Section 2,
  Theorem 2.5, and Chapter 5, Section 7, Proposition 7.3, Theorem 7.4 and Remark 7.5.
-/

public section

noncomputable section

open Bundle Module Set
open scoped InnerProductSpace Topology

namespace TauCeti.VectorBundleOrientation

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]

private theorem basisSingleton_orientation_eq_of_exists {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hV : finrank ℝ V = 1) (o : Orientation ℝ V (Fin 1)) {v : V}
    (hv : v ≠ 0) (hpos : ∃ β : Basis (Fin 1) ℝ V, β default = v ∧ β.orientation = o) :
    (FiniteDimensional.basisSingleton (Fin 1) hV v hv).orientation = o := by
  obtain ⟨β, hβv, hβo⟩ := hpos
  rw [← hβo]
  congr 1
  exact Basis.eq_of_apply_eq fun i ↦ by
    rw [Unique.eq_default i, FiniteDimensional.basisSingleton_apply, hβv]

private theorem eq_of_positive_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hV : finrank ℝ V = 1) (o : Orientation ℝ V (Fin 1)) {v w : V}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvpos : ∃ β : Basis (Fin 1) ℝ V, β default = v ∧ β.orientation = o)
    (hwpos : ∃ β : Basis (Fin 1) ℝ V, β default = w ∧ β.orientation = o) : v = w := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
  exact (TauCeti.eq_of_orientation_basisSingleton_eq hV (hw.trans hv.symm) hv0 hw0
    ((basisSingleton_orientation_eq_of_exists hV o hw0 hwpos).trans
      (basisSingleton_orientation_eq_of_exists hV o hv0 hvpos).symm)).symm

/-- The positive unit vector selected by an orientation of a real line bundle. -/
def positiveUnitSection (o : VectorBundleOrientation F E (Fin 1)) (hF : finrank ℝ F = 1)
    (b : B) : E b := by
  letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  letI : FiniteDimensional ℝ (E b) := VectorBundle.finiteDimensional ℝ F E b
  let hE := (VectorBundle.finrank_eq ℝ F E b).trans hF
  let β := (o b).someBasis ((Fintype.card_fin 1).trans hE.symm)
  exact NormedSpace.normalize (β default)

omit [IsContinuousRiemannianBundle F E] in
/-- The selected positive vector has unit norm. -/
@[simp]
theorem norm_positiveUnitSection (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) (b : B) : ‖o.positiveUnitSection hF b‖ = 1 := by
  let _ : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let _ : FiniteDimensional ℝ (E b) := VectorBundle.finiteDimensional ℝ F E b
  let hE := (VectorBundle.finrank_eq ℝ F E b).trans hF
  let β := (o b).someBasis ((Fintype.card_fin 1).trans hE.symm)
  exact NormedSpace.norm_normalize (β.ne_zero default)

omit [IsContinuousRiemannianBundle F E] in
/-- The selected unit vector is positive for the prescribed fibre orientation. -/
theorem exists_basis_positiveUnitSection (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) (b : B) :
    ∃ β : Basis (Fin 1) ℝ (E b), β default = o.positiveUnitSection hF b ∧
      β.orientation = o b := by
  let _ : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  let _ : FiniteDimensional ℝ (E b) := VectorBundle.finiteDimensional ℝ F E b
  let hE := (VectorBundle.finrank_eq ℝ F E b).trans hF
  let γ := (o b).someBasis ((Fintype.card_fin 1).trans hE.symm)
  have hγ : γ default ≠ 0 := γ.ne_zero default
  have hc : 0 < ‖γ default‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hγ)
  have hn : ‖γ default‖⁻¹ • γ default ≠ 0 := smul_ne_zero hc.ne' hγ
  refine ⟨FiniteDimensional.basisSingleton (Fin 1) hE (‖γ default‖⁻¹ • γ default) hn,
    ?_, ?_⟩
  · rw [FiniteDimensional.basisSingleton_apply]
    rfl
  rw [orientation_basisSingleton_smul_of_pos hE hc]
  have hsingle : FiniteDimensional.basisSingleton (Fin 1) hE (γ default) hγ = γ :=
    Basis.eq_of_apply_eq fun i ↦ by
      rw [Unique.eq_default i, FiniteDimensional.basisSingleton_apply]
  rw [hsingle, Orientation.someBasis_orientation]

omit [IsContinuousRiemannianBundle F E] in
/-- A positive unit vector in a fibre is the selected one. -/
theorem eq_positiveUnitSection (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) {b : B} {v : E b} (hv : ‖v‖ = 1)
    (hpos : ∃ β : Basis (Fin 1) ℝ (E b), β default = v ∧ β.orientation = o b) :
    v = o.positiveUnitSection hF b :=
  eq_of_positive_unit ((VectorBundle.finrank_eq ℝ F E b).trans hF) (o b) hv
    (o.norm_positiveUnitSection hF b) hpos (o.exists_basis_positiveUnitSection hF b)

omit [IsContinuousRiemannianBundle F E] in
/-- Normalizing any positive vector in a fibre gives the selected positive unit vector. -/
theorem normalize_eq_positiveUnitSection (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) {b : B} {v : E b} (hv : v ≠ 0)
    (hpos : ∃ β : Basis (Fin 1) ℝ (E b), β default = v ∧ β.orientation = o b) :
    NormedSpace.normalize v = o.positiveUnitSection hF b := by
  apply o.eq_positiveUnitSection hF (NormedSpace.norm_normalize hv)
  have hE := (VectorBundle.finrank_eq ℝ F E b).trans hF
  have hc : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  have hn : ‖v‖⁻¹ • v ≠ 0 := smul_ne_zero hc.ne' hv
  refine ⟨FiniteDimensional.basisSingleton (Fin 1) hE (‖v‖⁻¹ • v) hn, ?_, ?_⟩
  · rw [FiniteDimensional.basisSingleton_apply]
    rfl
  rw [orientation_basisSingleton_smul_of_pos hE hc]
  exact basisSingleton_orientation_eq_of_exists hE (o b) hv hpos

/-- The positive unit vectors selected by an orientation form a continuous section. -/
theorem continuous_positiveUnitSection (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) :
    Continuous fun b ↦ TotalSpace.mk' F b (o.positiveUnitSection hF b) := by
  rw [continuous_iff_continuousAt]
  intro b
  obtain ⟨U, hU, s, hs, hpos⟩ :=
    o.exists_continuousOn_section_basis_orientation_eq ((Fintype.card_fin 1).trans hF.symm) b
  have hs0 : ∀ x ∈ U, s x ≠ 0 := fun x hx ↦ by
    obtain ⟨β, hβ, -⟩ := hpos x hx
    exact hβ ▸ β.ne_zero default
  have hn := hs.normalize_bundle_of_continuousFiberNorm hs0
  refine (hn.continuousAt hU).congr_of_eventuallyEq ?_
  filter_upwards [hU] with x hx
  exact congrArg (TotalSpace.mk' F x)
    (o.normalize_eq_positiveUnitSection hF (hs0 x hx) (hpos x hx)).symm

/-- The total-space trivialization determined by the positive unit section. Its forward map is
`(b, t) ↦ (b, t • u b)` and its inverse coordinate is `⟪v, u (π v)⟫`. -/
def positiveUnitHomeomorph (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) : B × ℝ ≃ₜ TotalSpace F E :=
  VectorBundle.unitSectionHomeomorph F E hF (o.continuous_positiveUnitSection hF)
    (o.norm_positiveUnitSection hF)

@[simp]
theorem positiveUnitHomeomorph_apply (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) (p : B × ℝ) :
    o.positiveUnitHomeomorph hF p =
      TotalSpace.mk' F p.1 (p.2 • o.positiveUnitSection hF p.1) :=
  VectorBundle.unitSectionHomeomorph_apply (F := F) (E := E) hF
    (o.continuous_positiveUnitSection hF)
    (o.norm_positiveUnitSection hF) p

@[simp]
theorem positiveUnitHomeomorph_symm_apply (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) (p : TotalSpace F E) :
    (o.positiveUnitHomeomorph hF).symm p =
      (p.proj, inner ℝ p.snd (o.positiveUnitSection hF p.proj)) :=
  VectorBundle.unitSectionHomeomorph_symm_apply (F := F) (E := E) hF
    (o.continuous_positiveUnitSection hF)
    (o.norm_positiveUnitSection hF) p

/-- On each fibre, the positive unit trivialization is a real linear isometry. -/
def positiveUnitLinearIsometryEquiv (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) (b : B) : ℝ ≃ₗᵢ[ℝ] E b := by
  letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  letI : FiniteDimensional ℝ (E b) := VectorBundle.finiteDimensional ℝ F E b
  let L : ℝ →ₗᵢ[ℝ] E b := LinearIsometry.toSpanSingleton ℝ (E b)
    (o.norm_positiveUnitSection hF b)
  exact L.toLinearIsometryEquiv ((finrank_self ℝ).trans
    ((VectorBundle.finrank_eq ℝ F E b).trans hF).symm)

omit [IsContinuousRiemannianBundle F E] in
@[simp]
theorem positiveUnitLinearIsometryEquiv_apply (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) (b : B) (t : ℝ) :
    o.positiveUnitLinearIsometryEquiv hF b t = t • o.positiveUnitSection hF b :=
  (rfl)

omit [IsContinuousRiemannianBundle F E] in
/-- The fibre isometry transports the standard orientation of the real line to the prescribed
orientation. -/
theorem map_positiveUnitLinearIsometryEquiv_orientation
    (o : VectorBundleOrientation F E (Fin 1)) (hF : finrank ℝ F = 1) (b : B) :
    Orientation.map (Fin 1) (o.positiveUnitLinearIsometryEquiv hF b).toLinearEquiv
        (FiniteDimensional.basisSingleton (Fin 1) (finrank_self ℝ) 1 one_ne_zero).orientation =
      o b := by
  rw [← Basis.orientation_map]
  have hu : o.positiveUnitSection hF b ≠ 0 :=
    norm_ne_zero_iff.mp ((o.norm_positiveUnitSection hF b).trans_ne one_ne_zero)
  rw [← basisSingleton_orientation_eq_of_exists
    ((VectorBundle.finrank_eq ℝ F E b).trans hF) (o b) hu
      (o.exists_basis_positiveUnitSection hF b)]
  congr 1
  exact Basis.eq_of_apply_eq fun i ↦ by
    rw [Basis.map_apply, Unique.eq_default i, FiniteDimensional.basisSingleton_apply,
      FiniteDimensional.basisSingleton_apply]
    change (1 : ℝ) • o.positiveUnitSection hF b = o.positiveUnitSection hF b
    rw [one_smul]

omit [IsContinuousRiemannianBundle F E] in
/-- Pullback preserves the selected positive unit section for the pulled-back metric. -/
theorem positiveUnitSection_pullback {B' : Type*} [TopologicalSpace B'] (f : C(B', B))
    (o : VectorBundleOrientation F E (Fin 1)) (hF : finrank ℝ F = 1) (b : B') :
    (o.pullback f).positiveUnitSection hF b = o.positiveUnitSection hF (f b) := by
  symm
  apply (o.pullback f).eq_positiveUnitSection hF
  · exact o.norm_positiveUnitSection hF (f b)
  rw [pullback_apply]
  exact o.exists_basis_positiveUnitSection hF (f b)

omit [IsContinuousRiemannianBundle F E] in
/-- Reversing the orientation negates the selected positive unit section. -/
@[simp]
theorem positiveUnitSection_neg (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) (b : B) :
    (-o).positiveUnitSection hF b = -o.positiveUnitSection hF b := by
  symm
  apply (-o).eq_positiveUnitSection hF
  · rw [norm_neg, o.norm_positiveUnitSection]
  have hu : o.positiveUnitSection hF b ≠ 0 :=
    norm_ne_zero_iff.mp ((o.norm_positiveUnitSection hF b).trans_ne one_ne_zero)
  let hE := (VectorBundle.finrank_eq ℝ F E b).trans hF
  refine ⟨FiniteDimensional.basisSingleton (Fin 1) hE (-o.positiveUnitSection hF b)
    (neg_ne_zero.2 hu), FiniteDimensional.basisSingleton_apply .., ?_⟩
  rw [orientation_basisSingleton_neg]
  exact congrArg Neg.neg <| basisSingleton_orientation_eq_of_exists hE (o b) hu
    (o.exists_basis_positiveUnitSection hF b)

end TauCeti.VectorBundleOrientation

namespace TauCeti.VectorBundleOrientation

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- An orientation of a bundle, regarded as an orientation of the copy carrying a chosen
continuous Riemannian metric. -/
def withFiberMetric (o : VectorBundleOrientation F E (Fin 1))
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) :
    VectorBundleOrientation F (WithFiberMetric g) (Fin 1) :=
  o.comap (F' := F) (E' := WithFiberMetric g) (g := ContinuousMap.id B)
    (φ := fun b ↦ (WithFiberMetric.toWithFiberMetric g b).symm)
    ((Fintype.card_fin 1).trans hF.symm)
    (WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_symm g)

/-- The selected positive unit vector, transported back from the metric copy to the original
fibre. -/
def positiveUnitSectionOfMetric (o : VectorBundleOrientation F E (Fin 1))
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) (b : B) : E b :=
  (WithFiberMetric.toWithFiberMetric g b).symm
    ((o.withFiberMetric g hF).positiveUnitSection hF b)

/-- The identity of total spaces from the copy carrying `g` back to the original bundle. -/
def withFiberMetricTotalSpaceHomeomorph (g : ContinuousRiemannianMetric F E) :
    TotalSpace F (WithFiberMetric g) ≃ₜ TotalSpace F E where
  toFun p := TotalSpace.mk' F p.proj ((WithFiberMetric.toWithFiberMetric g p.proj).symm p.snd)
  invFun p := TotalSpace.mk' F p.proj (WithFiberMetric.toWithFiberMetric g p.proj p.snd)
  left_inv p := by
    rcases p with ⟨b, v⟩
    change TotalSpace.mk' F b
      (WithFiberMetric.toWithFiberMetric g b
        ((WithFiberMetric.toWithFiberMetric g b).symm v)) = TotalSpace.mk' F b v
    exact congrArg (TotalSpace.mk' F b)
      ((WithFiberMetric.toWithFiberMetric g b).apply_symm_apply v)
  right_inv p := by
    rcases p with ⟨b, v⟩
    change TotalSpace.mk' F b
      ((WithFiberMetric.toWithFiberMetric g b).symm
        (WithFiberMetric.toWithFiberMetric g b v)) = TotalSpace.mk' F b v
    exact congrArg (TotalSpace.mk' F b)
      ((WithFiberMetric.toWithFiberMetric g b).symm_apply_apply v)
  continuous_toFun := WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_symm g
  continuous_invFun :=
    (WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_iff g).2 continuous_id

@[simp]
theorem withFiberMetricTotalSpaceHomeomorph_apply (g : ContinuousRiemannianMetric F E)
    (p : TotalSpace F (WithFiberMetric g)) :
    withFiberMetricTotalSpaceHomeomorph g p =
      TotalSpace.mk' F p.proj ((WithFiberMetric.toWithFiberMetric g p.proj).symm p.snd) :=
  by
    change TotalSpace.mk' F p.proj
      ((WithFiberMetric.toWithFiberMetric g p.proj).symm p.snd) = _
    rfl

@[simp]
theorem withFiberMetricTotalSpaceHomeomorph_symm_apply
    (g : ContinuousRiemannianMetric F E) (p : TotalSpace F E) :
    (withFiberMetricTotalSpaceHomeomorph g).symm p =
      TotalSpace.mk' F p.proj (WithFiberMetric.toWithFiberMetric g p.proj p.snd) :=
  by
    change TotalSpace.mk' F p.proj (WithFiberMetric.toWithFiberMetric g p.proj p.snd) = _
    rfl

/-- The positive-unit trivialization of an oriented real line bundle for a supplied continuous
Riemannian metric. The total space is definitionally the total space of the original bundle. -/
def positiveUnitHomeomorphOfMetric (o : VectorBundleOrientation F E (Fin 1))
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) :
    B × ℝ ≃ₜ TotalSpace F E :=
  ((o.withFiberMetric g hF).positiveUnitHomeomorph hF).trans
    (withFiberMetricTotalSpaceHomeomorph g)

@[simp]
theorem positiveUnitHomeomorphOfMetric_apply (o : VectorBundleOrientation F E (Fin 1))
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) (p : B × ℝ) :
    o.positiveUnitHomeomorphOfMetric g hF p =
      TotalSpace.mk' F p.1 (p.2 • o.positiveUnitSectionOfMetric g hF p.1) := by
  rw [positiveUnitHomeomorphOfMetric, Homeomorph.trans_apply,
    (o.withFiberMetric g hF).positiveUnitHomeomorph_apply,
    withFiberMetricTotalSpaceHomeomorph_apply]
  exact congrArg (TotalSpace.mk' F p.1)
    ((WithFiberMetric.toWithFiberMetric g p.1).symm.map_smul p.2 _)

@[simp]
theorem positiveUnitHomeomorphOfMetric_symm_apply
    (o : VectorBundleOrientation F E (Fin 1)) (g : ContinuousRiemannianMetric F E)
    (hF : finrank ℝ F = 1) (p : TotalSpace F E) :
    (o.positiveUnitHomeomorphOfMetric g hF).symm p =
      (p.proj, g.inner p.proj p.snd (o.positiveUnitSectionOfMetric g hF p.proj)) := by
  rw [positiveUnitHomeomorphOfMetric]
  change ((o.withFiberMetric g hF).positiveUnitHomeomorph hF).symm
    ((withFiberMetricTotalSpaceHomeomorph g).symm p) = _
  rw [withFiberMetricTotalSpaceHomeomorph_symm_apply,
    (o.withFiberMetric g hF).positiveUnitHomeomorph_symm_apply]
  have hu := (WithFiberMetric.toWithFiberMetric g p.proj).apply_symm_apply
    ((o.withFiberMetric g hF).positiveUnitSection hF p.proj)
  rw [← hu, WithFiberMetric.inner_toWithFiberMetric]
  rfl

/-- The fibrewise linear equivalence underlying the positive-unit trivialization for a supplied
metric, with codomain presented as the original fibre. -/
def positiveUnitLinearEquivOfMetric (o : VectorBundleOrientation F E (Fin 1))
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) (b : B) :
    ℝ ≃ₗ[ℝ] E b :=
  ((o.withFiberMetric g hF).positiveUnitLinearIsometryEquiv hF b).toLinearEquiv.trans
    (WithFiberMetric.toWithFiberMetric g b).symm.toLinearEquiv

@[simp]
theorem positiveUnitLinearEquivOfMetric_apply (o : VectorBundleOrientation F E (Fin 1))
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) (b : B) (t : ℝ) :
    o.positiveUnitLinearEquivOfMetric g hF b t =
      t • o.positiveUnitSectionOfMetric g hF b := by
  rw [positiveUnitLinearEquivOfMetric, LinearEquiv.trans_apply]
  change (WithFiberMetric.toWithFiberMetric g b).symm
      ((o.withFiberMetric g hF).positiveUnitLinearIsometryEquiv hF b t) = _
  rw [(o.withFiberMetric g hF).positiveUnitLinearIsometryEquiv_apply]
  exact (WithFiberMetric.toWithFiberMetric g b).symm.map_smul t _

@[simp]
theorem positiveUnitLinearEquivOfMetric_symm_apply
    (o : VectorBundleOrientation F E (Fin 1)) (g : ContinuousRiemannianMetric F E)
    (hF : finrank ℝ F = 1) (b : B) (v : E b) :
    (o.positiveUnitLinearEquivOfMetric g hF b).symm v =
      g.inner b v (o.positiveUnitSectionOfMetric g hF b) := by
  apply (o.positiveUnitLinearEquivOfMetric g hF b).injective
  rw [LinearEquiv.apply_symm_apply, o.positiveUnitLinearEquivOfMetric_apply]
  have h := (o.positiveUnitHomeomorphOfMetric g hF).apply_symm_apply
    (TotalSpace.mk' F b v)
  rw [o.positiveUnitHomeomorphOfMetric_symm_apply,
    o.positiveUnitHomeomorphOfMetric_apply] at h
  exact (TotalSpace.mk_inj (F := F)).mp (by simpa using h.symm)

/-- The fibre equivalence for a supplied metric transports the standard orientation of the real
line to the prescribed orientation. -/
theorem map_positiveUnitLinearEquivOfMetric_orientation
    (o : VectorBundleOrientation F E (Fin 1)) (g : ContinuousRiemannianMetric F E)
    (hF : finrank ℝ F = 1) (b : B) :
    Orientation.map (Fin 1) (o.positiveUnitLinearEquivOfMetric g hF b)
        (FiniteDimensional.basisSingleton (Fin 1) (finrank_self ℝ) 1 one_ne_zero).orientation =
      o b := by
  have hmap := map_comap_apply
    (F' := F) (E' := WithFiberMetric g) (g := ContinuousMap.id B)
    (φ := fun x ↦ (WithFiberMetric.toWithFiberMetric g x).symm)
    ((Fintype.card_fin 1).trans hF.symm) o
    (WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_symm g) b
  rw [positiveUnitLinearEquivOfMetric, Orientation.map_trans,
    (o.withFiberMetric g hF).map_positiveUnitLinearIsometryEquiv_orientation]
  exact hmap

variable [∀ b, ContinuousConstSMul ℝ (E b)] [NormalSpace B] [ParacompactSpace B]

/-- A choice of continuous Riemannian metric on a finite-rank real vector bundle. -/
def someContinuousRiemannianMetric (hF : finrank ℝ F = 1) :
    ContinuousRiemannianMetric F E := by
  letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  exact Classical.choice (nonempty_continuousRiemannianMetric (F := F) (E := E))

/-- Every oriented real line bundle over a normal paracompact base is trivial as a bundle. -/
def orientedLineHomeomorph (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) : B × ℝ ≃ₜ TotalSpace F E :=
  o.positiveUnitHomeomorphOfMetric (someContinuousRiemannianMetric hF) hF

/-- The fibrewise linear equivalence supplied by oriented real-line triviality. -/
def orientedLineLinearEquiv (o : VectorBundleOrientation F E (Fin 1))
    (hF : finrank ℝ F = 1) (b : B) : ℝ ≃ₗ[ℝ] E b :=
  o.positiveUnitLinearEquivOfMetric (someContinuousRiemannianMetric hF) hF b

/-- The fibre equivalence supplied by oriented real-line triviality preserves orientation. -/
theorem map_orientedLineLinearEquiv_orientation
    (o : VectorBundleOrientation F E (Fin 1)) (hF : finrank ℝ F = 1) (b : B) :
    Orientation.map (Fin 1) (o.orientedLineLinearEquiv hF b)
        (FiniteDimensional.basisSingleton (Fin 1) (finrank_self ℝ) 1 one_ne_zero).orientation =
      o b :=
  o.map_positiveUnitLinearEquivOfMetric_orientation (someContinuousRiemannianMetric hF) hF b

end TauCeti.VectorBundleOrientation

namespace TauCeti.VectorBundleOrientation

variable {B : Type*} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)]
  [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)]
  [∀ b, ContinuousConstSMul ℝ (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)]
  [∀ b, ContinuousConstSMul ℝ (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

/-- Two oriented real line bundles over the same normal paracompact base have homeomorphic total
spaces, by trivializing both through their positive unit sections. -/
def orientedLineHomeomorphBetween (o₁ : VectorBundleOrientation F₁ E₁ (Fin 1))
    (hF₁ : finrank ℝ F₁ = 1) (o₂ : VectorBundleOrientation F₂ E₂ (Fin 1))
    (hF₂ : finrank ℝ F₂ = 1) : TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂ :=
  (o₁.orientedLineHomeomorph hF₁).symm.trans (o₂.orientedLineHomeomorph hF₂)

/-- The same-base fibrewise linear equivalence between two oriented real line bundles. -/
def orientedLineLinearEquivBetween (o₁ : VectorBundleOrientation F₁ E₁ (Fin 1))
    (hF₁ : finrank ℝ F₁ = 1) (o₂ : VectorBundleOrientation F₂ E₂ (Fin 1))
    (hF₂ : finrank ℝ F₂ = 1) (b : B) : E₁ b ≃ₗ[ℝ] E₂ b :=
  (o₁.orientedLineLinearEquiv hF₁ b).symm.trans (o₂.orientedLineLinearEquiv hF₂ b)

/-- The same-base fibrewise equivalence between oriented real line bundles preserves their
orientations. -/
theorem map_orientedLineLinearEquivBetween_orientation
    (o₁ : VectorBundleOrientation F₁ E₁ (Fin 1)) (hF₁ : finrank ℝ F₁ = 1)
    (o₂ : VectorBundleOrientation F₂ E₂ (Fin 1)) (hF₂ : finrank ℝ F₂ = 1) (b : B) :
    Orientation.map (Fin 1) (o₁.orientedLineLinearEquivBetween hF₁ o₂ hF₂ b) (o₁ b) =
      o₂ b := by
  rw [orientedLineLinearEquivBetween, Orientation.map_trans,
    ← o₁.map_orientedLineLinearEquiv_orientation hF₁ b, ← Orientation.map_symm,
    Equiv.symm_apply_apply, o₂.map_orientedLineLinearEquiv_orientation hF₂ b]

/-- The total-space comparison is induced by the fibrewise linear equivalences. -/
@[simp]
theorem orientedLineHomeomorphBetween_apply
    (o₁ : VectorBundleOrientation F₁ E₁ (Fin 1)) (hF₁ : finrank ℝ F₁ = 1)
    (o₂ : VectorBundleOrientation F₂ E₂ (Fin 1)) (hF₂ : finrank ℝ F₂ = 1)
    (p : TotalSpace F₁ E₁) :
    o₁.orientedLineHomeomorphBetween hF₁ o₂ hF₂ p =
      TotalSpace.mk' F₂ p.proj
        (o₁.orientedLineLinearEquivBetween hF₁ o₂ hF₂ p.proj p.snd) := by
  rw [orientedLineHomeomorphBetween, Homeomorph.trans_apply]
  change (o₂.positiveUnitHomeomorphOfMetric (someContinuousRiemannianMetric hF₂) hF₂)
    ((o₁.positiveUnitHomeomorphOfMetric
      (someContinuousRiemannianMetric hF₁) hF₁).symm p) = _
  rw [positiveUnitHomeomorphOfMetric_symm_apply,
    positiveUnitHomeomorphOfMetric_apply]
  congr 1
  rw [orientedLineLinearEquivBetween, LinearEquiv.trans_apply]
  change _ =
    (o₂.positiveUnitLinearEquivOfMetric (someContinuousRiemannianMetric hF₂) hF₂ p.proj)
      ((o₁.positiveUnitLinearEquivOfMetric
        (someContinuousRiemannianMetric hF₁) hF₁ p.proj).symm p.snd)
  rw [positiveUnitLinearEquivOfMetric_symm_apply,
    positiveUnitLinearEquivOfMetric_apply]

end TauCeti.VectorBundleOrientation
