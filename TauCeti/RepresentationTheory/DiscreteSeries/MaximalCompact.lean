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
public import TauCeti.Analysis.Matrix.Exponential.UnitaryGroupOf
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Topology.Algebra.Group.FirstCountable
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalMinorProd
public import TauCeti.RepresentationTheory.Compact.Haar
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The maximal compact subgroup `K_ε` of `U(ε)`, its Haar measure and its `K`-type character

Let `ε : ι → ℤˣ` be a sign vector and `U(ε) = TauCeti.Fock.unitaryGroup ε` the unitary group
of the hermitian form of `diag(ε)`. This file builds the maximal compact subgroup
`K = K_ε = U(ε) ∩ U(n)`, its diagonal torus, its Haar probability measure, and the two
functions on `K` built from the product of principal minors
`m_w = Matrix.principalMinorProd · w` that the character theory of `K` is stated with:

* `TauCeti.Fock.maxCompact ε`: the maximal compact subgroup `K_ε` of `U(ε)`, a compact
  group (`TauCeti.Fock.isCompact_maxCompact`), with surjective exponential map from its Lie
  algebra (`TauCeti.Fock.exists_expU_eq_maxCompact`).
* `TauCeti.Fock.diagTorusK ε`: the diagonal torus of `K_ε`, `diag(t)` for `t : ι → Circle`,
  as a homomorphism `(ι → Circle) →* K_ε`.
* `TauCeti.haarProb (TauCeti.Fock.maxCompact ε)`: the Haar probability measure on `K_ε`.
* `TauCeti.Fock.kTypeNormSq ε w`: the squared `L²` norm `‖m_w‖²_K = ∫_K |m_w(k)|² dk`.
* `TauCeti.Fock.kTypeNormSq_pos`, `TauCeti.Fock.kTypeNormSq_le_one`: the bounds
  `0 < kTypeNormSq ε w ≤ 1`.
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
the infimum of `U(ε)` and the unitary subgroup; `Subgroup.subgroupOfEquivOfLe` applied to
`TauCeti.Fock.maxCompact_le_unitaryGroup` identifies the two realisations. Second, the
source's Haar measure is Mathlib's `Measure.haarMeasure ⊤`; here it is the normalised
Haar measure `TauCeti.haarProb` of the compact group `K_ε`, the unique Haar probability
measure on it.

The bounds `TauCeti.Fock.kTypeNormSq_pos` and `TauCeti.Fock.kTypeNormSq_le_one` are adapted
from `New.HCParam.kTypeNormSq_pos` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) and
`norm_weightMinors_sq_le_exp` (`src/New/Appendix/DiscreteSeries/GaussianShape.lean`) of the same
repository.
-/

public section

open MeasureTheory Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-! ### The maximal compact subgroup -/

/-- The **maximal compact subgroup** `K = K_ε = U(ε) ∩ U(n)` of the unitary group `U(ε)` of
the hermitian form of `diag(ε)`: the elements of `U(ε)` that are unitary matrices. As a
group it is `U(p) × U(q)`, the product of the unitary groups of the two sign blocks. -/
def maxCompact : Subgroup (GL ι ℂ) :=
  unitaryGroup ε ⊓ unitarySubgroup (GL ι ℂ)

@[simp]
theorem mem_maxCompact_iff {g : GL ι ℂ} :
    g ∈ maxCompact ε ↔ g ∈ unitaryGroup ε ∧ g ∈ unitarySubgroup (GL ι ℂ) :=
  Iff.rfl

theorem maxCompact_le_unitaryGroup : maxCompact ε ≤ unitaryGroup ε :=
  inf_le_left

/-- **`K_ε` is compact**: it is a closed subset of the compact unitary group. -/
theorem isCompact_maxCompact : IsCompact (maxCompact ε : Set (GL ι ℂ)) := by
  rw [maxCompact, Subgroup.coe_inf]
  exact GeneralLinearGroup.isCompact_unitarySubgroup.inter_left
    (Matrix.isClosed_unitaryGroupOf (signMatrix ε))

instance : CompactSpace (maxCompact ε) :=
  isCompact_iff_compactSpace.1 (isCompact_maxCompact ε)

noncomputable instance : MeasurableSpace (maxCompact ε) := borel _

instance : BorelSpace (maxCompact ε) := ⟨rfl⟩

/-- Every unitary matrix `A ∈ Matrix.unitaryGroup ι ℂ` is `NormedSpace.exp L` for a
skew-Hermitian matrix `L` (`Lᴴ = -L`) that commutes with every matrix `B` commuting with `A`
and `star A`. -/
theorem _root_.Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup
    {A : Matrix ι ι ℂ} (hA : A ∈ Matrix.unitaryGroup ι ℂ) :
    ∃ L : Matrix ι ι ℂ, Lᴴ = -L ∧ NormedSpace.exp L = A ∧
      ∀ B : Matrix ι ι ℂ, Commute A B → Commute (star A) B → Commute L B := by
  let L : Matrix ι ι ℂ := cfc (fun z : ℂ ↦ (z.arg : ℂ) * Complex.I) A
  have h_skew : Lᴴ = -L := by
    simp [L, ← Matrix.star_eq_conjTranspose, ← cfc_star, cfc_neg]
  have h_exp : ∀ z ∈ spectrum ℂ A, Complex.exp ((z.arg : ℂ) * Complex.I) = z := fun z hz ↦ by
    have h_norm : ‖z‖ = 1 := by simpa using spectrum.subset_circle_of_unitary hA hz
    simpa [h_norm] using Complex.norm_mul_exp_arg_mul_I z
  have h_exp_log : NormedSpace.exp L = A := by
    rw [← CFC.complex_exp_eq_normedSpace_exp,
      ← cfc_comp' (hf := (Matrix.finite_spectrum A).continuousOn _) Complex.exp,
      cfc_congr h_exp, cfc_id' ℂ A]
  exact ⟨L, h_skew, h_exp_log, fun B hAB hAstarB ↦ hAB.cfc hAstarB _⟩

/-- Every `k ∈ TauCeti.Fock.maxCompact ε` is `TauCeti.expU X` for some
`X ∈ Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)` preserving every block-diagonal
centralizer `TauCeti.Fock.blockDiagonalSubalgebra ε'` that contains `k`. -/
theorem exists_expU_eq_maxCompact {ε : ι → ℤˣ} (k : maxCompact ε) :
    ∃ X : Matrix.unitaryLieAlgebraOf (signMatrix ε),
      TauCeti.expU X = ⟨k.1, ((mem_maxCompact_iff ε).1 k.2).1⟩ ∧
        ∀ ε' : ι → ℤˣ, (k.1 : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε' →
          (X : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε' := by
  have hk := (mem_maxCompact_iff ε).1 k.2
  have h_unitary : (k.1 : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hk.2
  obtain ⟨L, h_skew, h_exp_log, h_comm_all⟩ :=
    Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup h_unitary
  have h_comm_sign (ε' : ι → ℤˣ) (h : Commute (k.1 : Matrix ι ι ℂ) (signMatrix ε')) :
      Commute L (signMatrix ε') :=
    h_comm_all _ h (by simpa [Matrix.star_eq_conjTranspose, conjTranspose_signMatrix] using
      h.star_star)
  have h_comm_ε : Commute (k.1 : Matrix ι ι ℂ) (signMatrix ε) :=
    (commute_unitary_iff_star_left_conjugate h_unitary).2 (Matrix.mem_unitaryGroupOf_iff.1 hk.1)
  have h_lie : L ∈ Matrix.unitaryLieAlgebraOf (signMatrix ε) := by
    rw [Matrix.mem_unitaryLieAlgebraOf_iff, h_skew, Matrix.neg_mul, (h_comm_sign ε h_comm_ε).eq]
  exact ⟨⟨L, h_lie⟩, Subtype.ext (Units.ext (by simpa [TauCeti.coe_expU] using h_exp_log)),
    fun ε' hε' ↦ mem_blockDiagonalSubalgebra.2
      (h_comm_sign ε' (mem_blockDiagonalSubalgebra.1 hε'))⟩

/-! ### The diagonal torus of `K_ε` -/

/-- The diagonal torus of the maximal compact subgroup `K_ε`: the homomorphism sending
`t : ι → Circle` to the diagonal matrix `diag(t)`. A diagonal matrix with entries of modulus one
is unitary (`TauCeti.unitaryTorusHom`), and it preserves the form of `diag(ε)` because diagonal
matrices commute. -/
noncomputable def diagTorusK : (ι → Circle) →* maxCompact ε :=
  (Unitary.toUnits.comp (unitaryTorusHom ι)).codRestrict (maxCompact ε) fun t ↦
    (mem_maxCompact_iff ε).2
      ⟨Matrix.mem_unitaryGroupOf_iff.2 (by
          rw [MonoidHom.comp_apply, Unitary.val_toUnits_apply, signMatrix_eq_diagonal]
          simpa [Unitary.conjStarAlgAut_star_apply] using
            Matrix.conjStarAlgAut_diagonal_eq_of_isDiag _ (star (unitaryTorusHom ι t))
              (by simp [Matrix.star_eq_conjTranspose, Matrix.isDiag_diagonal])),
        by
          rw [TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup]
          simpa only [MonoidHom.comp_apply, Unitary.val_toUnits_apply] using
            (unitaryTorusHom ι t).property⟩

/-- The matrix underlying `TauCeti.Fock.diagTorusK ε t` is `diag(t)`. -/
@[simp]
theorem diagTorusK_val (t : ι → Circle) :
    ((diagTorusK ε t : GL ι ℂ) : Matrix ι ι ℂ) = Matrix.diagonal fun i ↦ (t i : ℂ) := by
  simp [diagTorusK]

/-! ### The norm and the character of a `K`-type -/

/-- The product of principal minors `m_w` is continuous on `K_ε`: the general continuity
of `m_w` on `GL ι ℂ` (`Matrix.continuous_principalMinorProd`), restricted to the subgroup. -/
theorem continuous_principalMinorProd_maxCompact (w : ι → ℤ) :
    Continuous fun k : maxCompact ε ↦ ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w :=
  (Matrix.continuous_principalMinorProd w).comp continuous_subtypeVal

/-- The squared `L²` norm `‖m_w‖²_K = ∫_K |m_w(k)|² dk` of the product of principal minors
of weight `w` over the maximal compact subgroup `K_ε`, for the Haar probability measure
`TauCeti.haarProb (TauCeti.Fock.maxCompact ε)`. -/
noncomputable def kTypeNormSq (w : ι → ℤ) : ℝ :=
  ∫ k : maxCompact ε, ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2
    ∂haarProb (maxCompact ε)

/-- The defining formula of `TauCeti.Fock.kTypeNormSq`. -/
theorem kTypeNormSq_def (w : ι → ℤ) :
    kTypeNormSq ε w =
      ∫ k : maxCompact ε, ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2
        ∂haarProb (maxCompact ε) := by
  rw [kTypeNormSq]

/-- The squared `L²` norm of a `K`-type is nonnegative. -/
theorem kTypeNormSq_nonneg (w : ι → ℤ) : 0 ≤ kTypeNormSq ε w := by
  rw [kTypeNormSq_def]
  exact integral_nonneg_of_ae (ae_of_all _ fun _ ↦ by positivity)

/-- The function `k ↦ ‖m_w(k)‖ ^ 2` whose integral is `TauCeti.Fock.kTypeNormSq ε w` is
continuous on `K_ε`. -/
theorem continuous_norm_principalMinorProd_sq_maxCompact (w : ι → ℤ) :
    Continuous fun k : maxCompact ε ↦
      ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2 :=
  ((continuous_principalMinorProd_maxCompact ε w).norm).pow 2

/-- The function `k ↦ ‖m_w(k)‖ ^ 2` whose integral is `TauCeti.Fock.kTypeNormSq ε w` is
integrable for the Haar probability measure on `K_ε`. -/
theorem integrable_norm_principalMinorProd_sq_maxCompact (w : ι → ℤ) :
    Integrable (fun k : maxCompact ε ↦
      ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2) (haarProb (maxCompact ε)) :=
  (continuous_norm_principalMinorProd_sq_maxCompact ε w).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The squared `L²` norm `‖m_w‖²_K` of a `K`-type on `K_ε` is strictly positive. -/
theorem kTypeNormSq_pos (w : ι → ℤ) : 0 < kTypeNormSq ε w := by
  rw [kTypeNormSq_def]
  -- `‖m_w‖ ^ 2` is continuous, nonnegative, and equal to `1` at the identity.
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 1)
    (continuous_norm_principalMinorProd_sq_maxCompact ε w)
    (integrable_norm_principalMinorProd_sq_maxCompact ε w)
    (fun _ ↦ sq_nonneg _) (by simp [Matrix.principalMinorProd_one])

/-- The squared `L²` norm `‖m_w‖²_K` of a `K`-type on `K_ε` is at most `1`. -/
theorem kTypeNormSq_le_one (w : ι → ℤ) : kTypeNormSq ε w ≤ 1 := by
  rw [kTypeNormSq_def]
  calc ∫ k : maxCompact ε, ‖((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w‖ ^ 2
        ∂haarProb (maxCompact ε)
      ≤ ∫ _k : maxCompact ε, (1 : ℝ) ∂haarProb (maxCompact ε) :=
        integral_mono (integrable_norm_principalMinorProd_sq_maxCompact ε w)
          (integrable_const _) fun k ↦ pow_le_one₀ (norm_nonneg _)
            (norm_principalMinorProd_le_one_of_mem_unitaryGroup
              (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp
                ((mem_maxCompact_iff ε).mp k.property).2) w)
    _ = 1 := by simp

/-- The character `χ_w` of a `K`-type of weight `w`: the conjugation average of the product
of principal minors `m_w` over `K_ε`, divided by `‖m_w‖²_K`. It is a continuous class
function on `K_ε` (`TauCeti.Fock.kTypeChar_conj`). -/
noncomputable def kTypeChar (w : ι → ℤ) : C(maxCompact ε, ℂ) where
  toFun g := (∫ y : maxCompact ε,
    (((y⁻¹ * g * y : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w
      ∂haarProb (maxCompact ε)) / (kTypeNormSq ε w : ℂ)
  continuous_toFun := by
    have hconj : Continuous fun p : maxCompact ε × maxCompact ε ↦ p.2⁻¹ * p.1 * p.2 :=
      ((continuous_snd.inv).mul continuous_fst).mul continuous_snd
    have hjoint : Continuous fun p : maxCompact ε × maxCompact ε ↦
        (((p.2⁻¹ * p.1 * p.2 : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w :=
      (continuous_principalMinorProd_maxCompact ε w).comp hconj
    rw [← (haarProb (maxCompact ε)).restrict_univ]
    exact (continuous_parametric_integral_of_continuous hjoint isCompact_univ).div_const _

/-- The defining formula of `TauCeti.Fock.kTypeChar`. -/
theorem kTypeChar_apply (w : ι → ℤ) (g : maxCompact ε) :
    kTypeChar ε w g = (∫ y : maxCompact ε,
      (((y⁻¹ * g * y : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w
        ∂haarProb (maxCompact ε)) / (kTypeNormSq ε w : ℂ) := by
  rw [kTypeChar]
  rfl

/-- The character `χ_w` is a class function on `K_ε`: it is invariant under conjugation,
by the left invariance of the Haar probability measure under the substitution
`y ↦ y * z`. -/
theorem kTypeChar_conj (w : ι → ℤ) (g y : maxCompact ε) :
    kTypeChar ε w (y⁻¹ * g * y) = kTypeChar ε w g := by
  have key : ∀ z : maxCompact ε,
      (z⁻¹ * (y⁻¹ * g * y) * z) = ((y * z)⁻¹ * g * (y * z)) := fun z ↦ by group
  rw [kTypeChar_apply, kTypeChar_apply]
  congr 1
  simp_rw [key]
  exact integral_mul_left_eq_self (μ := haarProb (maxCompact ε))
    (fun u : maxCompact ε ↦
      (((u⁻¹ * g * u : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) y

end TauCeti.Fock
