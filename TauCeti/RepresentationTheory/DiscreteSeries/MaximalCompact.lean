/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# The maximal compact subgroup `K_ε` of `U(ε)`, its Haar measure and its `K`-type character

Let `ε : ι → ℤˣ` be a sign vector and `U(ε) = TauCeti.Fock.unitaryGroup ε` the unitary group
of the hermitian form of `diag(ε)`. This file builds the maximal compact subgroup
`K = K_ε = U(ε) ∩ U(n)`, its diagonal torus, its Haar probability measure, and the two
functions on `K` built from the product of principal minors
`m_w = Matrix.principalMinorProd · w` that the character theory of `K` is stated with:

* `TauCeti.Fock.maxCompactU ε`: the maximal compact subgroup `K_ε` of `U(ε)`, a compact
  group (`TauCeti.Fock.isCompact_maxCompactU`).
* `TauCeti.Fock.diagTorusK ε`: the diagonal torus of `K_ε`, `diag(t)` for `t : ι → Circle`,
  as an element of `K_ε`.
* `TauCeti.Fock.haarK ε`: the Haar probability measure on `K_ε`
  (`TauCeti.Fock.isProbabilityMeasure_haarK`, `TauCeti.Fock.isHaarMeasure_haarK`).
* `TauCeti.Fock.kTypeNormSq ε w`: the squared `L²` norm `‖m_w‖²_K = ∫_K |m_w(k)|² dk`.
* `TauCeti.Fock.kTypeChar ε w`: the continuous class function on `K_ε`
  `χ_w(g) = (∫_K m_w(y⁻¹ g y) dy) / ‖m_w‖²_K`, the conjugation average of `m_w` normalised
  by its squared norm (`TauCeti.Fock.kTypeChar_conj`).

## Provenance

Adapted from `New.maxCompactU`, `New.haarK` and `New.HCParam.kTypeNormSq`
(`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) and `New.HCParam.kTypeChar`
(`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean`) of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), with two
formulation changes. First, the source realises `K_ε` as a subgroup of `U(ε)` itself
(`(U 1).subgroupOf (U (signMatrix ε))`); here it is realised as a subgroup of `GL ι ℂ`,
the infimum of `U(ε)` and the unitary subgroup, and
`TauCeti.Fock.maxCompactU_subgroupOfEquiv` identifies the two realisations. Second, the
source's Haar measure is Mathlib's `Measure.haarMeasure ⊤`; here it is the normalised
Haar measure `TauCeti.haarProb` of the compact group `K_ε`, the unique Haar probability
measure on it.
-/

public section

open MeasureTheory Matrix
open scoped ComplexConjugate

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-! ### The maximal compact subgroup -/

/-- The **maximal compact subgroup** `K = K_ε = U(ε) ∩ U(n)` of the unitary group `U(ε)` of
the hermitian form of `diag(ε)`: the elements of `U(ε)` that are unitary matrices. As a
group it is `U(p) × U(q)`, the product of the unitary groups of the two sign blocks. -/
def maxCompactU : Subgroup (GL ι ℂ) :=
  unitaryGroup ε ⊓ unitarySubgroup (GL ι ℂ)

theorem mem_maxCompactU_iff {g : GL ι ℂ} :
    g ∈ maxCompactU ε ↔ g ∈ unitaryGroup ε ∧ g ∈ unitarySubgroup (GL ι ℂ) :=
  Iff.rfl

theorem maxCompactU_le_unitaryGroup : maxCompactU ε ≤ unitaryGroup ε :=
  inf_le_left

/-- The unitary group `U(ε)`, as a subset of `GL ι ℂ`, is closed: it is the locus of the
equation `star g * diag(ε) * g = diag(ε)`. -/
theorem isClosed_unitaryGroup : IsClosed (unitaryGroup ε : Set (GL ι ℂ)) := by
  have hcont : Continuous fun g : GL ι ℂ ↦
      star (g : Matrix ι ι ℂ) * signMatrix ε * (g : Matrix ι ι ℂ) :=
    ((continuous_star.comp Units.continuous_val).mul continuous_const).mul
      Units.continuous_val
  have hset : (unitaryGroup ε : Set (GL ι ℂ)) =
      (fun g : GL ι ℂ ↦ star (g : Matrix ι ι ℂ) * signMatrix ε * (g : Matrix ι ι ℂ)) ⁻¹'
        {signMatrix ε} := by
    ext g
    simp [Matrix.mem_unitaryGroupOf_iff]
  rw [hset]
  exact isClosed_singleton.preimage hcont

/-- **`K_ε` is compact**: it is a closed subset of the compact unitary group. -/
theorem isCompact_maxCompactU : IsCompact (maxCompactU ε : Set (GL ι ℂ)) := by
  rw [maxCompactU, Subgroup.coe_inf]
  exact GeneralLinearGroup.isCompact_unitarySubgroup.inter_left (isClosed_unitaryGroup ε)

instance : CompactSpace (maxCompactU ε) :=
  isCompact_iff_compactSpace.1 (isCompact_maxCompactU ε)

/-- The maximal compact subgroup `K_ε`, realised as a subgroup of `U(ε)` by restriction, is
isomorphic to `K_ε` as a subgroup of `GL ι ℂ`. -/
def maxCompactU_subgroupOfEquiv :
    (maxCompactU ε).subgroupOf (unitaryGroup ε) ≃* maxCompactU ε :=
  Subgroup.subgroupOfEquivOfLe (maxCompactU_le_unitaryGroup ε)

/-- The equivalence `maxCompactU_subgroupOfEquiv` preserves the underlying element
of `GL ι ℂ`. -/
@[simp]
theorem coe_subgroupOfEquiv_apply (g : (maxCompactU ε).subgroupOf (unitaryGroup ε)) :
    ((maxCompactU_subgroupOfEquiv ε g : maxCompactU ε) : GL ι ℂ) =
      ((g : unitaryGroup ε) : GL ι ℂ) := by
  simp [maxCompactU_subgroupOfEquiv]

/-- The inverse of `maxCompactU_subgroupOfEquiv` preserves the underlying element
of `GL ι ℂ`. -/
@[simp]
theorem coe_subgroupOfEquiv_symm_apply (g : maxCompactU ε) :
    (((maxCompactU_subgroupOfEquiv ε).symm g : (maxCompactU ε).subgroupOf (unitaryGroup ε)) :
        unitaryGroup ε) = ⟨(g : GL ι ℂ), maxCompactU_le_unitaryGroup ε g.property⟩ := by
  ext1
  simp [maxCompactU_subgroupOfEquiv]

noncomputable instance : MeasurableSpace (maxCompactU ε) := borel _

instance : BorelSpace (maxCompactU ε) := ⟨rfl⟩

instance : FirstCountableTopology (maxCompactU ε) := by
  have : FirstCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℂ))
  exact (IsOpenUnits.isOpenEmbedding_unitsVal.isInducing.comp
    Topology.IsInducing.subtypeVal).firstCountableTopology

/-! ### The Haar probability measure on `K_ε` -/

/-- The Haar measure of total mass one on the maximal compact subgroup `K_ε`. -/
noncomputable def haarK : Measure (maxCompactU ε) := haarProb _

theorem haarK_def : haarK ε = haarProb (maxCompactU ε) := by
  rw [haarK]

instance isProbabilityMeasure_haarK : IsProbabilityMeasure (haarK ε) := by
  rw [haarK_def]
  infer_instance

instance isHaarMeasure_haarK : (haarK ε).IsHaarMeasure := by
  rw [haarK_def]
  infer_instance

/-- The Haar probability measure on `K_ε` has total mass one. -/
theorem haarK_univ : haarK ε Set.univ = 1 :=
  measure_univ (μ := haarK ε)

/-! ### The diagonal torus of `K_ε` -/

/-- The star of the diagonal matrix `diag(t)` times `diag(ε)` times `diag(t)` is `diag(ε)`:
on each diagonal entry, conjugation acts through `star (t i) * t i = 1`. -/
theorem star_diagonal_mul_signMatrix_mul_diagonal (t : ι → Circle) :
    star (Matrix.diagonal fun i ↦ (t i : ℂ)) * signMatrix ε *
      Matrix.diagonal (fun i ↦ (t i : ℂ)) = signMatrix ε := by
  rw [signMatrix_eq_diagonal, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  simp only [Pi.star_apply]
  have h : star (t i : ℂ) * (t i : ℂ) = 1 := by
    rw [RCLike.star_def]
    exact Circle.conj_coe_mul_self _
  calc star (t i : ℂ) * ((ε i : ℤ) : ℂ) * (t i : ℂ)
      = ((ε i : ℤ) : ℂ) * (star (t i : ℂ) * (t i : ℂ)) := by ring
    _ = ((ε i : ℤ) : ℂ) := by rw [h, mul_one]

/-- The diagonal matrix `diag(t)`, for `t : ι → Circle`, as an element of the maximal
compact subgroup `K_ε`: a diagonal matrix with entries of modulus one is unitary, and it
preserves the form of `diag(ε)` because diagonal matrices commute. -/
noncomputable def diagTorusK (t : ι → Circle) : maxCompactU ε :=
  ⟨⟨Matrix.diagonal fun i ↦ (t i : ℂ), star (Matrix.diagonal fun i ↦ (t i : ℂ)),
      Circle.diagonal_mul_star_diagonal t, Circle.star_diagonal_mul_diagonal t⟩,
    (mem_maxCompactU_iff ε).2 ⟨by
      rw [Matrix.mem_unitaryGroupOf_iff]
      -- The membership goal is stated for the constructed unit of `GL ι ℂ`; the
      -- `change` unfolds the two coercions (subgroup element, then unit) so the goal
      -- becomes the matrix equation `star (diag t) * signMatrix ε * diag t = signMatrix ε`
      -- proved by `star_diagonal_mul_signMatrix_mul_diagonal`.
      change star (Matrix.diagonal fun i ↦ (t i : ℂ)) * signMatrix ε *
        Matrix.diagonal (fun i ↦ (t i : ℂ)) = signMatrix ε
      exact star_diagonal_mul_signMatrix_mul_diagonal ε t, by
      rw [mem_unitarySubgroup_iff, Unitary.mem_iff]
      constructor
      · apply Units.ext
        simp only [Units.val_mul, Units.val_one, Units.coe_star]
        exact Circle.star_diagonal_mul_diagonal t
      · apply Units.ext
        simp only [Units.val_mul, Units.val_one, Units.coe_star]
        exact Circle.diagonal_mul_star_diagonal t⟩⟩

/-- The matrix underlying `TauCeti.Fock.diagTorusK ε t` is `diag(t)`. -/
@[simp]
theorem diagTorusK_val (t : ι → Circle) :
    ((diagTorusK ε t : GL ι ℂ) : Matrix ι ι ℂ) = Matrix.diagonal fun i ↦ (t i : ℂ) := by
  rw [diagTorusK]

/-- The diagonal torus of `K_ε` sends `1` to `1`. -/
@[simp]
theorem diagTorusK_one : diagTorusK ε 1 = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp [diagTorusK_val]

/-- The diagonal torus of `K_ε` is multiplicative in `t`. -/
@[simp]
theorem diagTorusK_mul (s t : ι → Circle) :
    diagTorusK ε (s * t) = diagTorusK ε s * diagTorusK ε t := by
  apply Subtype.ext
  apply Units.ext
  simp only [diagTorusK_val, Subgroup.coe_mul, Units.val_mul, Matrix.diagonal_mul_diagonal]
  rfl

/-! ### The norm and the character of a `K`-type -/

/-- The product of principal minors `m_w` is continuous on `K_ε`: it is a product of
determinants of principal submatrices and of `det⁻¹` factors, all continuous on
invertible matrices, and the denominators do not vanish. -/
theorem continuous_principalMinorProd_maxCompactU (w : ι → ℤ) :
    Continuous fun k : maxCompactU ε ↦ ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w := by
  have hval : Continuous fun k : maxCompactU ε ↦ ((k : GL ι ℂ) : Matrix ι ι ℂ) :=
    Units.continuous_val.comp continuous_subtypeVal
  simp only [principalMinorProd_def, principalMinor_def]
  refine continuous_finsetProd _ fun t _ ↦ (hval.matrix_submatrix _ _).matrix_det.div ?_
    fun k ↦ ?_
  · split_ifs
    · exact hval.matrix_det
    · exact continuous_const
  · split_ifs
    · exact GeneralLinearGroup.det_ne_zero _
    · exact one_ne_zero

/-- The squared `L²` norm `‖m_w‖²_K = ∫_K |m_w(k)|² dk` of the product of principal minors
of weight `w` over the maximal compact subgroup `K_ε`, for the Haar probability measure
`TauCeti.Fock.haarK ε`. -/
noncomputable def kTypeNormSq (w : ι → ℤ) : ℝ :=
  ∫ k : maxCompactU ε, ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2 ∂haarK ε

/-- The defining formula of `TauCeti.Fock.kTypeNormSq`. -/
theorem kTypeNormSq_def (w : ι → ℤ) :
    kTypeNormSq ε w =
      ∫ k : maxCompactU ε, ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2
        ∂haarK ε := by
  rw [kTypeNormSq]

/-- The squared `L²` norm of a `K`-type is nonnegative. -/
theorem kTypeNormSq_nonneg (w : ι → ℤ) : 0 ≤ kTypeNormSq ε w := by
  rw [kTypeNormSq_def]
  exact integral_nonneg_of_ae (ae_of_all _ fun _ ↦ by positivity)

/-- The character `χ_w` of a `K`-type of weight `w`: the conjugation average of the product
of principal minors `m_w` over `K_ε`, divided by `‖m_w‖²_K`. It is a continuous class
function on `K_ε` (`TauCeti.Fock.kTypeChar_conj`). -/
noncomputable def kTypeChar (w : ι → ℤ) : C(maxCompactU ε, ℂ) where
  toFun g := (∫ y : maxCompactU ε,
    (((y⁻¹ * g * y : maxCompactU ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w
      ∂haarK ε) / (kTypeNormSq ε w : ℂ)
  continuous_toFun := by
    have hconj : Continuous fun p : maxCompactU ε × maxCompactU ε ↦ p.2⁻¹ * p.1 * p.2 :=
      ((continuous_snd.inv).mul continuous_fst).mul continuous_snd
    have hjoint : Continuous fun p : maxCompactU ε × maxCompactU ε ↦
        (((p.2⁻¹ * p.1 * p.2 : maxCompactU ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w :=
      (continuous_principalMinorProd_maxCompactU ε w).comp hconj
    rw [← (haarK ε).restrict_univ]
    exact (continuous_parametric_integral_of_continuous hjoint isCompact_univ).div_const _

/-- The defining formula of `TauCeti.Fock.kTypeChar`. -/
theorem kTypeChar_apply (w : ι → ℤ) (g : maxCompactU ε) :
    kTypeChar ε w g = (∫ y : maxCompactU ε,
      (((y⁻¹ * g * y : maxCompactU ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w
        ∂haarK ε) / (kTypeNormSq ε w : ℂ) := by
  rw [kTypeChar]
  rfl

/-- The character `χ_w` is a class function on `K_ε`: it is invariant under conjugation,
by the left invariance of the Haar probability measure under the substitution
`y ↦ y * z`. -/
theorem kTypeChar_conj (w : ι → ℤ) (g y : maxCompactU ε) :
    kTypeChar ε w (y⁻¹ * g * y) = kTypeChar ε w g := by
  have key : ∀ z : maxCompactU ε,
      (z⁻¹ * (y⁻¹ * g * y) * z) = ((y * z)⁻¹ * g * (y * z)) := fun z ↦ by group
  have hint : (∫ z : maxCompactU ε,
        (((z⁻¹ * (y⁻¹ * g * y) * z : maxCompactU ε) : GL ι ℂ) :
          Matrix ι ι ℂ).principalMinorProd w ∂haarK ε) =
      ∫ z : maxCompactU ε,
        (((z⁻¹ * g * z : maxCompactU ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w
        ∂haarK ε := by
    calc (∫ z : maxCompactU ε,
          (((z⁻¹ * (y⁻¹ * g * y) * z : maxCompactU ε) : GL ι ℂ) :
            Matrix ι ι ℂ).principalMinorProd w ∂haarK ε) =
        ∫ z : maxCompactU ε,
          ((((y * z)⁻¹ * g * (y * z) : maxCompactU ε) : GL ι ℂ) :
            Matrix ι ι ℂ).principalMinorProd w ∂haarK ε :=
      integral_congr_ae (ae_of_all _ fun z ↦ by simp only [key])
    _ = ∫ z : maxCompactU ε,
          (((z⁻¹ * g * z : maxCompactU ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w
          ∂haarK ε :=
      integral_mul_left_eq_self (μ := haarK ε)
        (fun u : maxCompactU ε ↦
          (((u⁻¹ * g * u : maxCompactU ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) y
  rw [kTypeChar_apply, kTypeChar_apply, hint]

end TauCeti.Fock
