/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.PositiveSection
public import TauCeti.Topology.VectorBundle.Orientation.Comap
public import TauCeti.Topology.VectorBundle.UnitSection
public import TauCeti.Topology.VectorBundle.Transfer
public import TauCeti.Topology.VectorBundle.Riemannian.Existence
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
public import TauCeti.Analysis.Normed.Module.Orientation

/-!
# Oriented real line bundles

An orientation and continuously varying fibre norms select a unique positive unit vector in every
fibre of a real line bundle.  The selected vectors form a continuous section: locally, normalize
an actual positive basis supplied by the orientation; uniqueness makes these local normalizations
agree with the pointwise selection.

With a continuous fibrewise inner product the resulting section identifies the bundle
isometrically with the trivial real line bundle.  Its total-space map is
`TauCeti.VectorBundle.unitSectionHomeomorph`, so the inverse coordinate of a vector `v` is exactly
its inner product with the selected unit vector.

An ordinary topological vector bundle carries no fibre metric, so the construction is transported
to it through a supplied continuous Riemannian metric `g`, using the copy
`TauCeti.WithFiberMetric g` of its fibres on which `g` is the inner product.  Over a normal
paracompact base such a metric exists, which trivializes every oriented real line bundle and
identifies any two of them by orientation-preserving fibrewise linear equivalences.

## References

* D. Husemoller, *Fibre Bundles*, third edition, Springer (1994), Chapter 3, Section 2,
  Theorem 2.5, and Chapter 5, Section 7, Proposition 7.3, Theorem 7.4 and Remark 7.5.
-/

public section

noncomputable section

open Bundle Module Set
open scoped InnerProductSpace Topology

namespace TauCeti.VectorBundleOrientation

/-! ### The positive unit section -/

section Normed

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]

/-- The positive unit vector selected by an orientation of a real line bundle. -/
def positiveUnitSection (o : VectorBundleOrientation F E ι) (hF : finrank ℝ F = 1)
    (b : B) : E b :=
  letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  letI : FiniteDimensional ℝ (E b) := VectorBundle.finiteDimensional ℝ F E b
  NormedSpace.normalize ((o b).someBasis
    (Fintype.card_unique.trans ((VectorBundle.finrank_eq ℝ F E b).trans hF).symm) default)

/-- The selected positive vector has unit norm. -/
@[simp]
theorem norm_positiveUnitSection (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) (b : B) : ‖o.positiveUnitSection hF b‖ = 1 :=
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  have : FiniteDimensional ℝ (E b) := VectorBundle.finiteDimensional ℝ F E b
  NormedSpace.norm_normalize (((o b).someBasis
    (Fintype.card_unique.trans ((VectorBundle.finrank_eq ℝ F E b).trans hF).symm)).ne_zero default)

/-- The selected unit vector is positive for the prescribed fibre orientation. -/
theorem exists_basis_positiveUnitSection (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) (b : B) :
    ∃ β : Basis ι ℝ (E b), β default = o.positiveUnitSection hF b ∧
      β.orientation = o b :=
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  have : FiniteDimensional ℝ (E b) := VectorBundle.finiteDimensional ℝ F E b
  TauCeti.exists_basis_orientation_eq_normalize
    ((VectorBundle.finrank_eq ℝ F E b).trans hF) (o b)
    ⟨_, rfl, Orientation.someBasis_orientation ..⟩

/-- A positive unit vector in a fibre is the selected one. -/
theorem eq_positiveUnitSection (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) {b : B} {v : E b} (hv : ‖v‖ = 1)
    (hpos : ∃ β : Basis ι ℝ (E b), β default = v ∧ β.orientation = o b) :
    v = o.positiveUnitSection hF b :=
  TauCeti.eq_of_positive_unit ((VectorBundle.finrank_eq ℝ F E b).trans hF) (o b) hv
    (o.norm_positiveUnitSection hF b) hpos (o.exists_basis_positiveUnitSection hF b)

/-- Normalizing any positive vector in a fibre gives the selected positive unit vector. -/
theorem normalize_eq_positiveUnitSection (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) {b : B} {v : E b}
    (hpos : ∃ β : Basis ι ℝ (E b), β default = v ∧ β.orientation = o b) :
    NormedSpace.normalize v = o.positiveUnitSection hF b :=
  o.eq_positiveUnitSection hF
    (NormedSpace.norm_normalize (TauCeti.ne_zero_of_exists_basis_orientation_eq hpos))
    (TauCeti.exists_basis_orientation_eq_normalize
      ((VectorBundle.finrank_eq ℝ F E b).trans hF) (o b) hpos)

/-- The positive unit vectors selected by an orientation form a continuous section. -/
theorem continuous_positiveUnitSection [ContinuousFiberNorm F E]
    (o : VectorBundleOrientation F E ι) (hF : finrank ℝ F = 1) :
    Continuous fun b ↦ TotalSpace.mk' F b (o.positiveUnitSection hF b) := by
  rw [continuous_iff_continuousAt]
  intro b
  obtain ⟨U, hU, s, hs, hpos⟩ :=
    o.exists_continuousOn_section_basis_orientation_eq (Fintype.card_unique.trans hF.symm) b
  have hs0 : ∀ x ∈ U, s x ≠ 0 := fun x hx ↦
    TauCeti.ne_zero_of_exists_basis_orientation_eq (hpos x hx)
  have hn := hs.normalize_bundle_of_continuousFiberNorm hs0
  refine (hn.continuousAt hU).congr_of_eventuallyEq ?_
  filter_upwards [hU] with x hx
  exact congrArg (TotalSpace.mk' F x)
    (o.normalize_eq_positiveUnitSection hF (hpos x hx)).symm

/-- On each fibre, the positive unit trivialization is a real linear isometry. -/
def positiveUnitLinearIsometryEquiv (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) (b : B) : ℝ ≃ₗᵢ[ℝ] E b :=
  letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  letI : FiniteDimensional ℝ (E b) := VectorBundle.finiteDimensional ℝ F E b
  (LinearIsometry.toSpanSingleton ℝ (E b) (o.norm_positiveUnitSection hF b)).toLinearIsometryEquiv
    ((finrank_self ℝ).trans ((VectorBundle.finrank_eq ℝ F E b).trans hF).symm)

@[simp]
theorem positiveUnitLinearIsometryEquiv_apply (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) (b : B) (t : ℝ) :
    o.positiveUnitLinearIsometryEquiv hF b t = t • o.positiveUnitSection hF b :=
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  have : FiniteDimensional ℝ (E b) := VectorBundle.finiteDimensional ℝ F E b
  (LinearIsometry.toLinearIsometryEquiv_apply _ _ t).trans
    (LinearIsometry.toSpanSingleton_apply (o.norm_positiveUnitSection hF b) t)

/-- The fibre isometry transports the standard orientation of the real line to the prescribed
orientation. -/
theorem map_positiveUnitLinearIsometryEquiv_orientation
    (o : VectorBundleOrientation F E ι) (hF : finrank ℝ F = 1) (b : B) :
    Orientation.map ι (o.positiveUnitLinearIsometryEquiv hF b).toLinearEquiv
        (FiniteDimensional.basisSingleton ι (finrank_self ℝ) 1 one_ne_zero).orientation =
      o b := by
  rw [← Basis.orientation_map]
  have hu : o.positiveUnitSection hF b ≠ 0 :=
    norm_ne_zero_iff.mp ((o.norm_positiveUnitSection hF b).trans_ne one_ne_zero)
  rw [← TauCeti.basisSingleton_orientation_eq_of_exists
    ((VectorBundle.finrank_eq ℝ F E b).trans hF) (o b) hu
      (o.exists_basis_positiveUnitSection hF b)]
  congr 1
  refine Basis.eq_of_apply_eq fun i ↦ ?_
  rw [Basis.map_apply, Unique.eq_default i, FiniteDimensional.basisSingleton_apply,
    FiniteDimensional.basisSingleton_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    o.positiveUnitLinearIsometryEquiv_apply, one_smul]

/-- Pullback preserves the selected positive unit section for the pulled-back metric. -/
@[simp]
theorem positiveUnitSection_pullback {B' : Type*} [TopologicalSpace B'] (f : C(B', B))
    (o : VectorBundleOrientation F E ι) (hF : finrank ℝ F = 1) (b : B') :
    (o.pullback f).positiveUnitSection hF b = o.positiveUnitSection hF (f b) := by
  symm
  refine (o.pullback f).eq_positiveUnitSection hF (o.norm_positiveUnitSection hF (f b)) ?_
  rw [pullback_apply]
  exact o.exists_basis_positiveUnitSection hF (f b)

/-- Reversing the orientation negates the selected positive unit section. -/
@[simp]
theorem positiveUnitSection_neg (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) (b : B) :
    (-o).positiveUnitSection hF b = -o.positiveUnitSection hF b := by
  symm
  refine (-o).eq_positiveUnitSection hF (by rw [norm_neg, o.norm_positiveUnitSection]) ?_
  have hu : o.positiveUnitSection hF b ≠ 0 :=
    norm_ne_zero_iff.mp ((o.norm_positiveUnitSection hF b).trans_ne one_ne_zero)
  have hE := (VectorBundle.finrank_eq ℝ F E b).trans hF
  refine ⟨FiniteDimensional.basisSingleton ι hE (-o.positiveUnitSection hF b)
    (neg_ne_zero.2 hu), FiniteDimensional.basisSingleton_apply .., ?_⟩
  rw [TauCeti.orientation_basisSingleton_neg]
  exact congrArg Neg.neg <| TauCeti.basisSingleton_orientation_eq_of_exists hE (o b) hu
    (o.exists_basis_positiveUnitSection hF b)

end Normed

/-! ### The trivialization by the positive unit section -/

section InnerProduct

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]

omit [IsContinuousRiemannianBundle F E] in
/-- The inverse of the fibre isometry reads a vector as its inner product with the selected
positive unit vector. -/
@[simp]
theorem positiveUnitLinearIsometryEquiv_symm_apply (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) (b : B) (v : E b) :
    (o.positiveUnitLinearIsometryEquiv hF b).symm v =
      inner ℝ v (o.positiveUnitSection hF b) := by
  refine (o.positiveUnitLinearIsometryEquiv hF b).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, o.positiveUnitLinearIsometryEquiv_apply]
  exact (VectorBundle.inner_smul_eq_of_finrank_eq_one F hF
    (o.norm_positiveUnitSection hF b) v).symm

/-- The total-space trivialization determined by the positive unit section. Its forward map is
`(b, t) ↦ (b, t • u b)` and its inverse coordinate is `⟪v, u (π v)⟫`. -/
def positiveUnitHomeomorph (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) : B × ℝ ≃ₜ TotalSpace F E :=
  VectorBundle.unitSectionHomeomorph F E hF (o.continuous_positiveUnitSection hF)
    (o.norm_positiveUnitSection hF)

@[simp]
theorem positiveUnitHomeomorph_apply (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) (p : B × ℝ) :
    o.positiveUnitHomeomorph hF p =
      TotalSpace.mk' F p.1 (p.2 • o.positiveUnitSection hF p.1) :=
  VectorBundle.unitSectionHomeomorph_apply (F := F) (E := E) hF
    (o.continuous_positiveUnitSection hF)
    (o.norm_positiveUnitSection hF) p

@[simp]
theorem positiveUnitHomeomorph_symm_apply (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) (p : TotalSpace F E) :
    (o.positiveUnitHomeomorph hF).symm p =
      (p.proj, inner ℝ p.snd (o.positiveUnitSection hF p.proj)) :=
  VectorBundle.unitSectionHomeomorph_symm_apply (F := F) (E := E) hF
    (o.continuous_positiveUnitSection hF)
    (o.norm_positiveUnitSection hF) p

end InnerProduct

/-! ### Transport through a supplied continuous Riemannian metric -/

section WithMetric

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι]

/-- An orientation of a bundle, regarded as an orientation of the copy carrying a chosen
continuous Riemannian metric. -/
def withFiberMetric (o : VectorBundleOrientation F E ι)
    (g : ContinuousRiemannianMetric F E) (hι : Fintype.card ι = finrank ℝ F) :
    VectorBundleOrientation F (WithFiberMetric g) ι :=
  o.comap (F' := F) (E' := WithFiberMetric g) (g := ContinuousMap.id B)
    (φ := fun b ↦ (WithFiberMetric.toWithFiberMetric g b).symm) hι
    (WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_symm g)

/-- The orientation of the metric copy is the original fibre orientation, transported along the
identity of the fibre. -/
theorem withFiberMetric_apply (o : VectorBundleOrientation F E ι)
    (g : ContinuousRiemannianMetric F E) (hι : Fintype.card ι = finrank ℝ F) (b : B) :
    o.withFiberMetric g hι b =
      Orientation.map ι (WithFiberMetric.toWithFiberMetric g b).toLinearEquiv (o b) :=
  comap_apply (E' := WithFiberMetric g) (g := ContinuousMap.id B)
    (φ := fun b ↦ (WithFiberMetric.toWithFiberMetric g b).symm) hι o
    (WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_symm g) b

/-- Transporting the orientation of the metric copy back along the identity of the fibre returns
the original orientation. -/
@[simp]
theorem map_withFiberMetric_apply (o : VectorBundleOrientation F E ι)
    (g : ContinuousRiemannianMetric F E) (hι : Fintype.card ι = finrank ℝ F) (b : B) :
    Orientation.map ι (WithFiberMetric.toWithFiberMetric g b).toLinearEquiv.symm
        (o.withFiberMetric g hι b) = o b :=
  map_comap_apply (E' := WithFiberMetric g) (g := ContinuousMap.id B)
    (φ := fun b ↦ (WithFiberMetric.toWithFiberMetric g b).symm) hι o
    (WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_symm g) b

variable [DecidableEq ι] [Unique ι]

/-- The selected positive unit vector for a supplied metric, transported back from the metric
copy to the original fibre. -/
def positiveUnitSectionOfMetric (o : VectorBundleOrientation F E ι)
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) (b : B) : E b :=
  (WithFiberMetric.toWithFiberMetric g b).symm
    ((o.withFiberMetric g (Fintype.card_unique.trans hF.symm)).positiveUnitSection hF b)

/-- On the metric copy, the transported selected vector is the selected vector. -/
@[simp]
theorem toWithFiberMetric_positiveUnitSectionOfMetric (o : VectorBundleOrientation F E ι)
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) (b : B) :
    WithFiberMetric.toWithFiberMetric g b (o.positiveUnitSectionOfMetric g hF b) =
      (o.withFiberMetric g (Fintype.card_unique.trans hF.symm)).positiveUnitSection hF b :=
  (WithFiberMetric.toWithFiberMetric g b).apply_symm_apply _

/-- The positive-unit trivialization of an oriented real line bundle for a supplied continuous
Riemannian metric. The total space is definitionally the total space of the original bundle. -/
def positiveUnitHomeomorphOfMetric (o : VectorBundleOrientation F E ι)
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) :
    B × ℝ ≃ₜ TotalSpace F E :=
  ((o.withFiberMetric g (Fintype.card_unique.trans hF.symm)).positiveUnitHomeomorph hF).trans
    (TauCeti.totalSpaceHomeomorphOfContinuousLinearEquiv F
      (fun b ↦ (WithFiberMetric.toWithFiberMetric g b).symm)
      (WithFiberMetric.isInducing_totalSpaceMk_toWithFiberMetric_symm g))

@[simp]
theorem positiveUnitHomeomorphOfMetric_apply (o : VectorBundleOrientation F E ι)
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) (p : B × ℝ) :
    o.positiveUnitHomeomorphOfMetric g hF p =
      TotalSpace.mk' F p.1 (p.2 • o.positiveUnitSectionOfMetric g hF p.1) := by
  rw [positiveUnitHomeomorphOfMetric, Homeomorph.trans_apply, positiveUnitHomeomorph_apply,
    totalSpaceHomeomorphOfContinuousLinearEquiv_apply]
  exact congrArg (TotalSpace.mk' F p.1)
    ((WithFiberMetric.toWithFiberMetric g p.1).symm.map_smul p.2 _)

@[simp]
theorem positiveUnitHomeomorphOfMetric_symm_apply
    (o : VectorBundleOrientation F E ι) (g : ContinuousRiemannianMetric F E)
    (hF : finrank ℝ F = 1) (p : TotalSpace F E) :
    (o.positiveUnitHomeomorphOfMetric g hF).symm p =
      (p.proj, g.inner p.proj p.snd (o.positiveUnitSectionOfMetric g hF p.proj)) := by
  rw [positiveUnitHomeomorphOfMetric, Homeomorph.symm_trans_apply,
    totalSpaceHomeomorphOfContinuousLinearEquiv_symm_apply, positiveUnitHomeomorph_symm_apply]
  -- Normalize the projections of the pair and the double inverse left by the two formulas.
  dsimp only [ContinuousLinearEquiv.symm_symm]
  rw [← o.toWithFiberMetric_positiveUnitSectionOfMetric g hF,
    WithFiberMetric.inner_toWithFiberMetric]

/-- The fibrewise linear equivalence underlying the positive-unit trivialization for a supplied
metric, with codomain presented as the original fibre. -/
def positiveUnitLinearEquivOfMetric (o : VectorBundleOrientation F E ι)
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) (b : B) :
    ℝ ≃ₗ[ℝ] E b :=
  ((o.withFiberMetric g (Fintype.card_unique.trans hF.symm)).positiveUnitLinearIsometryEquiv hF
      b).toLinearEquiv.trans (WithFiberMetric.toWithFiberMetric g b).symm.toLinearEquiv

@[simp]
theorem positiveUnitLinearEquivOfMetric_apply (o : VectorBundleOrientation F E ι)
    (g : ContinuousRiemannianMetric F E) (hF : finrank ℝ F = 1) (b : B) (t : ℝ) :
    o.positiveUnitLinearEquivOfMetric g hF b t =
      t • o.positiveUnitSectionOfMetric g hF b := by
  rw [positiveUnitLinearEquivOfMetric, LinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, positiveUnitLinearIsometryEquiv_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv]
  exact (WithFiberMetric.toWithFiberMetric g b).symm.map_smul t _

@[simp]
theorem positiveUnitLinearEquivOfMetric_symm_apply
    (o : VectorBundleOrientation F E ι) (g : ContinuousRiemannianMetric F E)
    (hF : finrank ℝ F = 1) (b : B) (v : E b) :
    (o.positiveUnitLinearEquivOfMetric g hF b).symm v =
      g.inner b v (o.positiveUnitSectionOfMetric g hF b) := by
  rw [LinearEquiv.symm_apply_eq, positiveUnitLinearEquivOfMetric_apply]
  refine (WithFiberMetric.toWithFiberMetric g b).injective ?_
  rw [map_smul, o.toWithFiberMetric_positiveUnitSectionOfMetric g hF,
    ← WithFiberMetric.inner_toWithFiberMetric g b v (o.positiveUnitSectionOfMetric g hF b),
    o.toWithFiberMetric_positiveUnitSectionOfMetric g hF]
  exact (VectorBundle.inner_smul_eq_of_finrank_eq_one F hF
    ((o.withFiberMetric g (Fintype.card_unique.trans hF.symm)).norm_positiveUnitSection hF b)
    (WithFiberMetric.toWithFiberMetric g b v)).symm

/-- The fibre equivalence for a supplied metric transports the standard orientation of the real
line to the prescribed orientation. -/
theorem map_positiveUnitLinearEquivOfMetric_orientation
    (o : VectorBundleOrientation F E ι) (g : ContinuousRiemannianMetric F E)
    (hF : finrank ℝ F = 1) (b : B) :
    Orientation.map ι (o.positiveUnitLinearEquivOfMetric g hF b)
        (FiniteDimensional.basisSingleton ι (finrank_self ℝ) 1 one_ne_zero).orientation =
      o b := by
  rw [positiveUnitLinearEquivOfMetric, Orientation.map_trans,
    (o.withFiberMetric g (Fintype.card_unique.trans hF.symm)
      ).map_positiveUnitLinearIsometryEquiv_orientation,
    ContinuousLinearEquiv.toLinearEquiv_symm, map_withFiberMetric_apply]

end WithMetric

/-! ### Triviality over a normal paracompact base -/

section ChosenMetric

variable {B : Type*} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]

/-- **Every oriented real line bundle over a normal paracompact base is trivial as a bundle.** -/
def orientedLineHomeomorph (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) : B × ℝ ≃ₜ TotalSpace F E :=
  letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  o.positiveUnitHomeomorphOfMetric (TauCeti.someContinuousRiemannianMetric F E) hF

/-- The fibrewise linear equivalence supplied by oriented real-line triviality. -/
def orientedLineLinearEquiv (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) (b : B) : ℝ ≃ₗ[ℝ] E b :=
  letI : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  o.positiveUnitLinearEquivOfMetric (TauCeti.someContinuousRiemannianMetric F E) hF b

/-- The triviality homeomorphism is the fibrewise linear equivalence. -/
@[simp]
theorem orientedLineHomeomorph_apply (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) (p : B × ℝ) :
    o.orientedLineHomeomorph hF p =
      TotalSpace.mk' F p.1 (o.orientedLineLinearEquiv hF p.1 p.2) := by
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  rw [orientedLineHomeomorph, positiveUnitHomeomorphOfMetric_apply, orientedLineLinearEquiv,
    positiveUnitLinearEquivOfMetric_apply]

/-- The inverse of the triviality homeomorphism is the inverse fibrewise linear equivalence. -/
@[simp]
theorem orientedLineHomeomorph_symm_apply (o : VectorBundleOrientation F E ι)
    (hF : finrank ℝ F = 1) (p : TotalSpace F E) :
    (o.orientedLineHomeomorph hF).symm p =
      (p.proj, (o.orientedLineLinearEquiv hF p.proj).symm p.snd) := by
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  rw [orientedLineHomeomorph, positiveUnitHomeomorphOfMetric_symm_apply, orientedLineLinearEquiv,
    positiveUnitLinearEquivOfMetric_symm_apply]

/-- The fibre equivalence supplied by oriented real-line triviality preserves orientation. -/
theorem map_orientedLineLinearEquiv_orientation
    (o : VectorBundleOrientation F E ι) (hF : finrank ℝ F = 1) (b : B) :
    Orientation.map ι (o.orientedLineLinearEquiv hF b)
        (FiniteDimensional.basisSingleton ι (finrank_self ℝ) 1 one_ne_zero).orientation =
      o b :=
  have : FiniteDimensional ℝ F := .of_finrank_eq_succ hF
  o.map_positiveUnitLinearEquivOfMetric_orientation (TauCeti.someContinuousRiemannianMetric F E)
    hF b

end ChosenMetric

/-! ### Comparison of two oriented real line bundles -/

section Between

variable {B : Type*} [TopologicalSpace B] [NormalSpace B] [ParacompactSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)]
  [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)]
  [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)]
  [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]

/-- Two oriented real line bundles over the same normal paracompact base have homeomorphic total
spaces, by trivializing both through their positive unit sections. -/
def orientedLineHomeomorphBetween (o₁ : VectorBundleOrientation F₁ E₁ ι)
    (hF₁ : finrank ℝ F₁ = 1) (o₂ : VectorBundleOrientation F₂ E₂ ι)
    (hF₂ : finrank ℝ F₂ = 1) : TotalSpace F₁ E₁ ≃ₜ TotalSpace F₂ E₂ :=
  (o₁.orientedLineHomeomorph hF₁).symm.trans (o₂.orientedLineHomeomorph hF₂)

/-- The same-base fibrewise linear equivalence between two oriented real line bundles. -/
def orientedLineLinearEquivBetween (o₁ : VectorBundleOrientation F₁ E₁ ι)
    (hF₁ : finrank ℝ F₁ = 1) (o₂ : VectorBundleOrientation F₂ E₂ ι)
    (hF₂ : finrank ℝ F₂ = 1) (b : B) : E₁ b ≃ₗ[ℝ] E₂ b :=
  (o₁.orientedLineLinearEquiv hF₁ b).symm.trans (o₂.orientedLineLinearEquiv hF₂ b)

/-- The comparison equivalence reads a vector through the two trivializations. -/
@[simp]
theorem orientedLineLinearEquivBetween_apply (o₁ : VectorBundleOrientation F₁ E₁ ι)
    (hF₁ : finrank ℝ F₁ = 1) (o₂ : VectorBundleOrientation F₂ E₂ ι)
    (hF₂ : finrank ℝ F₂ = 1) (b : B) (v : E₁ b) :
    o₁.orientedLineLinearEquivBetween hF₁ o₂ hF₂ b v =
      o₂.orientedLineLinearEquiv hF₂ b ((o₁.orientedLineLinearEquiv hF₁ b).symm v) :=
  LinearEquiv.trans_apply ..

/-- The same-base fibrewise equivalence between oriented real line bundles preserves their
orientations. -/
theorem map_orientedLineLinearEquivBetween_orientation
    (o₁ : VectorBundleOrientation F₁ E₁ ι) (hF₁ : finrank ℝ F₁ = 1)
    (o₂ : VectorBundleOrientation F₂ E₂ ι) (hF₂ : finrank ℝ F₂ = 1) (b : B) :
    Orientation.map ι (o₁.orientedLineLinearEquivBetween hF₁ o₂ hF₂ b) (o₁ b) =
      o₂ b := by
  rw [orientedLineLinearEquivBetween, Orientation.map_trans,
    ← o₁.map_orientedLineLinearEquiv_orientation hF₁ b, ← Orientation.map_symm,
    Equiv.symm_apply_apply, o₂.map_orientedLineLinearEquiv_orientation hF₂ b]

/-- The total-space comparison is induced by the fibrewise linear equivalences. -/
@[simp]
theorem orientedLineHomeomorphBetween_apply
    (o₁ : VectorBundleOrientation F₁ E₁ ι) (hF₁ : finrank ℝ F₁ = 1)
    (o₂ : VectorBundleOrientation F₂ E₂ ι) (hF₂ : finrank ℝ F₂ = 1)
    (p : TotalSpace F₁ E₁) :
    o₁.orientedLineHomeomorphBetween hF₁ o₂ hF₂ p =
      TotalSpace.mk' F₂ p.proj
        (o₁.orientedLineLinearEquivBetween hF₁ o₂ hF₂ p.proj p.snd) := by
  rw [orientedLineHomeomorphBetween, Homeomorph.trans_apply, orientedLineHomeomorph_symm_apply,
    orientedLineHomeomorph_apply, orientedLineLinearEquivBetween_apply]

/-- The inverse comparison is induced by the inverse fibrewise linear equivalences. -/
@[simp]
theorem orientedLineHomeomorphBetween_symm_apply
    (o₁ : VectorBundleOrientation F₁ E₁ ι) (hF₁ : finrank ℝ F₁ = 1)
    (o₂ : VectorBundleOrientation F₂ E₂ ι) (hF₂ : finrank ℝ F₂ = 1)
    (p : TotalSpace F₂ E₂) :
    (o₁.orientedLineHomeomorphBetween hF₁ o₂ hF₂).symm p =
      TotalSpace.mk' F₁ p.proj
        ((o₁.orientedLineLinearEquivBetween hF₁ o₂ hF₂ p.proj).symm p.snd) := by
  rw [orientedLineHomeomorphBetween, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
    orientedLineHomeomorph_symm_apply, orientedLineHomeomorph_apply,
    orientedLineLinearEquivBetween, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]

end Between

end TauCeti.VectorBundleOrientation
