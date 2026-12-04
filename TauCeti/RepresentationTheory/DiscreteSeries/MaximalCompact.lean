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
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import TauCeti.RepresentationTheory.Compact.Haar

/-!
# The maximal compact subgroup `K_ε` of `U(ε)`, its Haar measure and its `K`-type character

Let `ε : ι → ℤˣ` be a sign vector and `U(ε) = TauCeti.Fock.unitaryGroup ε` the unitary group
of the hermitian form of `diag(ε)`. This file builds the maximal compact subgroup
`K = K_ε = U(ε) ∩ U(n)`, its diagonal torus, its Haar probability measure, and the two
functions on `K` built from the product of principal minors
`m_w = Matrix.principalMinorProd · w` that the character theory of `K` is stated with:

* `TauCeti.Fock.maxCompact ε`: the maximal compact subgroup `K_ε` of `U(ε)`, a compact
  group (`TauCeti.Fock.isCompact_maxCompact`).
* `TauCeti.Fock.diagTorusK ε`: the diagonal torus of `K_ε`, `diag(t)` for `t : ι → Circle`,
  as a homomorphism `(ι → Circle) →* K_ε`.
* `TauCeti.haarProb (TauCeti.Fock.maxCompact ε)`: the Haar probability measure on `K_ε`.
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
the infimum of `U(ε)` and the unitary subgroup; `Subgroup.subgroupOfEquivOfLe` applied to
`TauCeti.Fock.maxCompact_le_unitaryGroup` identifies the two realisations. Second, the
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
def maxCompact : Subgroup (GL ι ℂ) :=
  unitaryGroup ε ⊓ unitarySubgroup (GL ι ℂ)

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

/-- `K_ε` is first countable in the subspace topology: `GL ι ℂ` is first countable by the
general instance for units of a matrix ring (`TauCeti/Topology/Instances/Matrix.lean`), and
first countability passes to subspaces. (Mathlib's subtype instance only covers coercions
of sets, not of subgroups, so the subspace step is recorded here.) -/
instance : FirstCountableTopology (maxCompact ε) :=
  Topology.IsInducing.subtypeVal.firstCountableTopology

/-! ### The diagonal torus of `K_ε` -/

/-- The diagonal torus of the maximal compact subgroup `K_ε`: the homomorphism sending
`t : ι → Circle` to the diagonal matrix `diag(t)`. A diagonal matrix with entries of modulus one
is unitary (`TauCeti.unitaryTorusHom`), and it preserves the form of `diag(ε)` because diagonal
matrices commute. -/
noncomputable def diagTorusK : (ι → Circle) →* maxCompact ε :=
  (Unitary.toUnits.comp (unitaryTorusHom ι)).codRestrict (maxCompact ε) fun t ↦
    (mem_maxCompact_iff ε).2
      ⟨Matrix.mem_unitaryGroupOf_iff.2 (by
          simp only [MonoidHom.comp_apply, Unitary.val_toUnits_apply, coe_unitaryTorusHom]
          exact star_diagonal_mul_signMatrix_mul_diagonal t),
        by
          change (Unitary.toUnits.comp (unitaryTorusHom ι)) t ∈ unitarySubgroup (GL ι ℂ)
          rw [MonoidHom.comp_apply, ← TauCeti.coe_unitarySubgroupUnitsEquiv_symm_apply]
          exact (unitarySubgroupUnitsEquiv.symm (unitaryTorusHom ι t)).property⟩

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
