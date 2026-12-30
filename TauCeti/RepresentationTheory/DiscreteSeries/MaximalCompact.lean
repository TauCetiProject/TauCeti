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
public import TauCeti.Analysis.Matrix.Exponential.Unitary.GroupOf
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Topology.Algebra.Group.FirstCountable
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalMinorProd
public import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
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
  group (`TauCeti.Fock.isCompact_maxCompact`); every element of `K_ε` is `TauCeti.expU X` for
  some `X ∈ 𝔲(ε)` (`TauCeti.Fock.exists_expU_eq_maxCompact`).
* `TauCeti.Fock.mem_maxCompact_iff_mem_blockDiagonalSubalgebra`: an element of `U(ε)` lies in
  `K_ε` if and only if it is block diagonal, that is, commutes with `diag ε`.
* `TauCeti.Fock.mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra`: `K_ε`
  consists of the block diagonal unitary matrices.
* `TauCeti.Fock.indefiniteUnitaryGroupEquiv_mem_maxCompact_iff`: an element of `U(p, q)` goes
  into `K_ε` under the sorting isomorphism `TauCeti.Fock.indefiniteUnitaryGroupEquiv` exactly when
  it is a unitary matrix.
* `TauCeti.Fock.diagTorusK ε`: the diagonal torus of `K_ε`, `diag(t)` for `t : ι → Circle`,
  as a continuous homomorphism `(ι → Circle) →* K_ε` (`TauCeti.Fock.continuous_diagTorusK`),
  with right-multiplication transformation laws for principal minor products
  (`TauCeti.Fock.principalMinorProd_mul_diagTorusK`,
  `TauCeti.Fock.conj_principalMinorProd_mul_diagTorusK`).
* `TauCeti.Fock.star_maxCompact_eq_inv`, `TauCeti.Fock.principalMinorProd_inv_unitaryGroup`,
  `TauCeti.Fock.principalMinorProd_star_mul_inv_mul`: star-inversion on `K_ε` and inversion
  symmetry of `Matrix.principalMinorProd` on `U(ε)`.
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

`TauCeti.Fock.mem_maxCompact_iff_mem_blockDiagonalSubalgebra` is adapted from `New.mem_maxCompactU`
and `New.conjTranspose_mul_self_eq_one_iff_commute`
(`src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean`) of the same repository.

The bounds `TauCeti.Fock.kTypeNormSq_pos` and `TauCeti.Fock.kTypeNormSq_le_one` are adapted
from `New.HCParam.kTypeNormSq_pos` (`src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`) and
`norm_weightMinors_sq_le_exp` (`src/New/Appendix/DiscreteSeries/GaussianShape.lean`) of the same
repository.

`TauCeti.Fock.exists_expU_eq_maxCompact` is adapted from `New.exists_expU_eq_maxCompactU`
(`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`, commit `72fead1`) of the same
repository, generalized so that `X` lies in every centralizer
`TauCeti.Fock.blockDiagonalSubalgebra ε'` containing `k`.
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

variable {ε} in
/-- An element of `U(p, q)` goes into `K_ε` under `TauCeti.Fock.indefiniteUnitaryGroupEquiv`
exactly when it is a unitary matrix. -/
theorem indefiniteUnitaryGroupEquiv_mem_maxCompact_iff
    {g : TauCeti.Matrix.indefiniteUnitaryGroup {i // ε i = 1} {i // ¬ε i = 1} ℂ} :
    (indefiniteUnitaryGroupEquiv ε g : GL ι ℂ) ∈ maxCompact ε ↔
      g.val.val ∈ Matrix.unitaryGroup _ ℂ := by
  rw [mem_maxCompact_iff, and_iff_right (indefiniteUnitaryGroupEquiv ε g).prop,
    coe_indefiniteUnitaryGroupEquiv,
    ← Equiv.map_reindexGL_unitarySubgroup (Equiv.sumCompl fun i ↦ ε i = 1)]
  exact (Subgroup.mem_map_iff_mem (EquivLike.injective _)).trans
    mem_unitarySubgroup_GL_iff_mem_unitaryGroup

/-- **`K_ε` is the block-diagonal part of `U(ε)`.** An element `g` of `U(ε)` lies in `K_ε` if and
only if it is block diagonal, that is, its matrix commutes with `diag ε`
(`TauCeti.Fock.mem_blockDiagonalSubalgebra`). -/
theorem mem_maxCompact_iff_mem_blockDiagonalSubalgebra {g : GL ι ℂ} (hg : g ∈ unitaryGroup ε) :
    g ∈ maxCompact ε ↔ (g : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε := by
  rw [mem_maxCompact_iff, and_iff_right hg, mem_unitarySubgroup_GL_iff_mem_unitaryGroup,
    mem_blockDiagonalSubalgebra]
  exact Matrix.mem_unitary_iff_commute_of_mem_unitaryGroupOf isUnit_signMatrix hg

variable {ε} in
/-- `K_ε` consists of the unitary matrices that are block diagonal for `ε`. -/
theorem mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra {g : GL ι ℂ} :
    g ∈ maxCompact ε ↔ (g : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ ∧
      (g : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε := by
  rw [mem_maxCompact_iff, ← mem_unitarySubgroup_GL_iff_mem_unitaryGroup]
  refine ⟨fun hg ↦ ⟨hg.2, (mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε hg.1).1
    ((mem_maxCompact_iff ε).2 hg)⟩, fun ⟨hu, hb⟩ ↦ ⟨mem_unitaryGroupOf_iff.2 ?_, hu⟩⟩
  exact (commute_unitary_iff_star_left_conjugate
    (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hu)).1 (mem_blockDiagonalSubalgebra.1 hb)

/-- **`K_ε` is compact**: it is a closed subset of the compact unitary group. -/
theorem isCompact_maxCompact : IsCompact (maxCompact ε : Set (GL ι ℂ)) := by
  rw [maxCompact, Subgroup.coe_inf]
  exact GeneralLinearGroup.isCompact_unitarySubgroup.inter_left
    (Matrix.isClosed_unitaryGroupOf (signMatrix ε))

instance : CompactSpace (maxCompact ε) :=
  isCompact_iff_compactSpace.1 (isCompact_maxCompact ε)

instance : SecondCountableTopology (maxCompact ε) :=
  TopologicalSpace.Subtype.secondCountableTopology (maxCompact ε : Set (GL ι ℂ))

noncomputable instance : MeasurableSpace (maxCompact ε) := borel _

instance : BorelSpace (maxCompact ε) := ⟨rfl⟩

variable {ε} in
/-- The conjugate transpose of an element of `K_ε` is its inverse. -/
theorem star_maxCompact_eq_inv (k : maxCompact ε) :
    star ((k : GL ι ℂ) : Matrix ι ι ℂ) = (((k : GL ι ℂ)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) :=
  (TauCeti.coe_inv_eq_star_of_mem_unitarySubgroup ((mem_maxCompact_iff ε).1 k.property).2).symm

variable {ε} in
/-- Inversion symmetry of `Matrix.principalMinorProd` on `U(ε)`:
`m_w(g⁻¹) = conj (m_w(g))` for every `g ∈ U(ε)`. -/
theorem principalMinorProd_inv_unitaryGroup (g : unitaryGroup ε) (w : ι → ℤ) :
    ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w =
      conj (((g : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) := by
  have hval : ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) =
      diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) * ((g : GL ι ℂ) : Matrix ι ι ℂ)ᴴ *
        diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) := by
    rw [← signMatrix_eq_diagonal]
    exact val_inv_unitaryGroup g
  rw [← Complex.star_def, ← principalMinorProd_conjTranspose, principalMinorProd_def,
    principalMinorProd_def]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [← principalMinor_univ, ← principalMinor_univ, hval,
    principalMinor_diagonal_mul_mul_diagonal, principalMinor_diagonal_mul_mul_diagonal]

variable {ε} in
/-- Conjugation of `z⁻¹` by `u ∈ K_ε` conjugates `m_w(u* z u)` for every `z ∈ U(ε)`. -/
theorem principalMinorProd_star_mul_inv_mul (u : maxCompact ε) (z : unitaryGroup ε) (w : ι → ℤ) :
    (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * (((z⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) *
      ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd w =
      conj ((star ((u : GL ι ℂ) : Matrix ι ι ℂ) * ((z : GL ι ℂ) : Matrix ι ι ℂ) *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd w) := by
  let uG : unitaryGroup ε := ⟨u.val, maxCompact_le_unitaryGroup ε u.property⟩
  have h1 : ((((uG⁻¹ * z * uG)⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      (((uG⁻¹ * z⁻¹ * uG : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ) := by
    congr 2
    simp [_root_.mul_inv_rev, mul_assoc]
  have h2 : ((((uG⁻¹ * z * uG)⁻¹ : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w =
      conj ((((uG⁻¹ * z * uG : unitaryGroup ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) := by
    simpa [Subgroup.coe_inv] using principalMinorProd_inv_unitaryGroup (uG⁻¹ * z * uG) w
  rw [h1] at h2
  simpa [star_maxCompact_eq_inv u, uG, Subgroup.coe_inv, Subgroup.coe_mul, Units.val_mul] using h2

/-- Every `k ∈ TauCeti.Fock.maxCompact ε` is `TauCeti.expU X` for some
`X ∈ Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)` that lies in every block-diagonal
centralizer `TauCeti.Fock.blockDiagonalSubalgebra ε'` containing `k`. -/
theorem exists_expU_eq_maxCompact {ε : ι → ℤˣ} (k : maxCompact ε) :
    ∃ X : Matrix.unitaryLieAlgebraOf (signMatrix ε),
      TauCeti.expU X = ⟨k.val, ((mem_maxCompact_iff ε).1 k.property).1⟩ ∧
        ∀ ε' : ι → ℤˣ, (k.val : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε' →
          (X : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε' := by
  have hk := (mem_maxCompact_iff ε).1 k.property
  have h_unitary : (k.val : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ :=
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hk.2
  obtain ⟨L, h_skew, h_exp_log, h_comm_all⟩ :=
    Matrix.exists_skewHermitian_exp_eq_of_mem_unitaryGroup h_unitary
  have h_comm_ε : Commute (k.val : Matrix ι ι ℂ) (signMatrix ε) :=
    (Matrix.mem_unitary_iff_commute_of_mem_unitaryGroupOf isUnit_signMatrix hk.1).1 h_unitary
  have h_lie : L ∈ Matrix.unitaryLieAlgebraOf (signMatrix ε) := by
    rw [Matrix.mem_unitaryLieAlgebraOf_iff, h_skew, Matrix.neg_mul, (h_comm_all _ h_comm_ε).eq]
  exact ⟨⟨L, h_lie⟩, Subtype.ext (Units.ext (by simpa [TauCeti.coe_expU] using h_exp_log)),
    fun ε' hε' ↦ mem_blockDiagonalSubalgebra.2
      (h_comm_all _ (mem_blockDiagonalSubalgebra.1 hε'))⟩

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

/-- The diagonal torus map `TauCeti.Fock.diagTorusK ε : (ι → Circle) →* K_ε` is continuous. -/
@[fun_prop]
theorem continuous_diagTorusK : Continuous (diagTorusK ε) :=
  Continuous.subtype_mk
    ((continuous_subtypeVal.comp (continuous_diagTorus ε)).congr fun t ↦
      Units.ext (by simp [val_diagTorus])) _

variable {ε} in
/-- Right multiplication of `k ∈ K_ε` by the diagonal torus element `diagTorusK ε t` multiplies
`m_w(k)` by the torus character `∏ i, (t i : ℂ) ^ w i`. -/
theorem principalMinorProd_mul_diagTorusK (k : maxCompact ε) (t : ι → Circle) (w : ι → ℤ) :
    (((k * diagTorusK ε t : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w * ∏ i : ι, (t i : ℂ) ^ w i := by
  have hkt : (((k * diagTorusK ε t : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ) * diagonal fun i ↦ (t i : ℂ) := by
    simp [diagTorusK_val, Subgroup.coe_mul, Units.val_mul]
  rw [hkt, (blockTriangular_diagonal _).principalMinorProd_mul_right,
    principalMinorProd_diagonal fun i ↦ Circle.coe_ne_zero (t i)]

variable {ε} in
/-- Right multiplication of `k ∈ K_ε` by `diagTorusK ε t` divides `conj (m_w(k))` by the torus
character `∏ i, (t i : ℂ) ^ w i`. -/
theorem conj_principalMinorProd_mul_diagTorusK (k : maxCompact ε) (t : ι → Circle) (w : ι → ℤ) :
    conj ((((k * diagTorusK ε t : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) =
      conj (((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd w) / ∏ i : ι, (t i : ℂ) ^ w i := by
  have hconj : conj (∏ i : ι, (t i : ℂ) ^ w i) = (∏ i : ι, (t i : ℂ) ^ w i)⁻¹ := by
    simpa only [Circle.coe_zpow] using Circle.starRingEnd_prod_coe Finset.univ fun i ↦ t i ^ w i
  rw [principalMinorProd_mul_diagTorusK, map_mul, hconj, div_eq_mul_inv]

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
