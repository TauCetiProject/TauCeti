/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Stabilization
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Compact
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Prod
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UnitsRange
public import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal

/-!
# Topology of compact real Spin stabilization and block sums

This module equips the first-coordinate stabilization maps and block-sum homomorphisms of
`TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Stabilization` with their topological properties
and transports them to the closed unit-group carriers of
`TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UnitsRange`.

On `Spin(n)` and `Spin(p) × Spin(q)`, continuity follows directly from continuity of quadratic
isometry maps on Spin groups and `TauCeti.continuous_spinGroupProd`. Because the
Spin projection `Spin(m) → SO(m)` is a continuous surjection from a compact group to a Hausdorff
group in every dimension `m`, it is a quotient map; continuity of the corresponding `SO`
stabilization and block-sum homomorphisms descends immediately through the Spin-to-`SO` commutative
squares. Since compact real `Spin` and `SO` groups are compact and Hausdorff, the injective
stabilization maps and the `SO` block sum are closed topological embeddings.

Finally, conjugating by `CliffordAlgebra.spinGroupContinuousMulEquivUnitsRange` and
`QuadraticMap.specialOrthogonalContinuousMulEquivRange` yields the corresponding continuous
homomorphisms on the closed unit-range carriers in `(CliffordAlgebra (realCliffordForm n 0))ˣ` and
`GL(n, ℝ)`, together with their compatibility squares with
`CliffordAlgebra.spinToSpecialOrthogonalUnitsRange`.

## Main definitions

* `TauCeti.realCliffordSpinFirstInclusionContinuousMonoidHom` and
  `TauCeti.realCliffordSpecialOrthogonalFirstInclusionContinuousMonoidHom`:
  first-coordinate stabilization bundled as `ContinuousMonoidHom`s.
* `TauCeti.realCliffordSpinBlockSumContinuousMonoidHom` and
  `TauCeti.realCliffordSpecialOrthogonalBlockSumContinuousMonoidHom`: compact Spin
  and `SO` block sums bundled as `ContinuousMonoidHom`s.
* `TauCeti.realCliffordSpinUnitsRangeFirstInclusion`,
  `TauCeti.realCliffordSpecialOrthogonalRangeFirstInclusion`,
  `TauCeti.realCliffordSpinUnitsRangeBlockSum`, and
  `TauCeti.realCliffordSpecialOrthogonalRangeBlockSum`: the corresponding continuous
  homomorphisms on the closed unit-range carriers.

## Main results

* `TauCeti.continuous_realCliffordSpinFirstInclusion`,
  `TauCeti.isClosedEmbedding_realCliffordSpinFirstInclusion`, and
  `TauCeti.isEmbedding_realCliffordSpinFirstInclusion`: continuity and
  closed-embedding properties of `Spin(n) → Spin(n + 1)`.
* `TauCeti.continuous_realCliffordSpecialOrthogonalFirstInclusion`,
  `TauCeti.isClosedEmbedding_realCliffordSpecialOrthogonalFirstInclusion`, and
  `TauCeti.isEmbedding_realCliffordSpecialOrthogonalFirstInclusion`: continuity and
  closed-embedding properties of `SO(n) → SO(n + 1)`.
* `TauCeti.continuous_realCliffordSpinBlockSum`: continuity of
  `Spin(p) × Spin(q) → Spin(p + q)`.
* `TauCeti.continuous_realCliffordSpecialOrthogonalBlockSum`,
  `TauCeti.isClosedEmbedding_realCliffordSpecialOrthogonalBlockSum`, and
  `TauCeti.isEmbedding_realCliffordSpecialOrthogonalBlockSum`: continuity and
  closed-embedding properties of `SO(p) × SO(q) → SO(p + q)`.
* `TauCeti.spinToSpecialOrthogonalUnitsRange_realCliffordFormZero_comp_firstInclusion` and
  `TauCeti.spinToSpecialOrthogonalUnitsRange_realCliffordFormZero_comp_blockSum`: compatibility
  of the unit-range stabilization and block-sum homomorphisms with the native Spin-to-`SO` carrier
  projection.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I, §2 and Chapter II, §1.
-/

public section

namespace TauCeti

open _root_.CliffordAlgebra TauCeti.CliffordAlgebra TauCeti.QuadraticMap

noncomputable section

/-! ### Continuity and closed embeddings of stabilization and block sum -/

/-- **First-coordinate Spin stabilization `Spin(n) → Spin(n + 1)` is continuous.** -/
@[fun_prop]
theorem continuous_realCliffordSpinFirstInclusion (n : ℕ) :
    Continuous (realCliffordSpinFirstInclusion n) := by
  rw [realCliffordSpinFirstInclusion_eq_spinGroupMap]
  exact (realCliffordSpinFirstInclusionIsometry n).continuous_spinGroupMap

/-- **First-coordinate Spin stabilization `Spin(n) → Spin(n + 1)` is a closed embedding.** -/
theorem isClosedEmbedding_realCliffordSpinFirstInclusion (n : ℕ) :
    Topology.IsClosedEmbedding (realCliffordSpinFirstInclusion n) :=
  (continuous_realCliffordSpinFirstInclusion n).isClosedEmbedding
    (realCliffordSpinFirstInclusion_injective n)

/-- **First-coordinate Spin stabilization `Spin(n) → Spin(n + 1)` is a topological embedding.** -/
theorem isEmbedding_realCliffordSpinFirstInclusion (n : ℕ) :
    Topology.IsEmbedding (realCliffordSpinFirstInclusion n) :=
  (isClosedEmbedding_realCliffordSpinFirstInclusion n).isEmbedding

/-- **First-coordinate Spin stabilization, bundled as a continuous homomorphism.** -/
def realCliffordSpinFirstInclusionContinuousMonoidHom (n : ℕ) :
    realCliffordSpinGroupZero n →ₜ* realCliffordSpinGroupZero (n + 1) :=
  ⟨realCliffordSpinFirstInclusion n, continuous_realCliffordSpinFirstInclusion n⟩

/-- The underlying monoid homomorphism of `realCliffordSpinFirstInclusionContinuousMonoidHom`. -/
@[simp]
theorem coeMonoidHom_realCliffordSpinFirstInclusionContinuousMonoidHom (n : ℕ) :
    (realCliffordSpinFirstInclusionContinuousMonoidHom n :
        realCliffordSpinGroupZero n →* realCliffordSpinGroupZero (n + 1)) =
      realCliffordSpinFirstInclusion n :=
  (rfl)

/-- Evaluating `realCliffordSpinFirstInclusionContinuousMonoidHom` applies
`realCliffordSpinFirstInclusion`. -/
@[simp]
theorem realCliffordSpinFirstInclusionContinuousMonoidHom_apply (n : ℕ)
    (x : realCliffordSpinGroupZero n) :
    realCliffordSpinFirstInclusionContinuousMonoidHom n x =
      realCliffordSpinFirstInclusion n x :=
  (rfl)

/-- **First-coordinate special-orthogonal stabilization `SO(n) → SO(n + 1)` is continuous.** -/
@[fun_prop]
theorem continuous_realCliffordSpecialOrthogonalFirstInclusion (n : ℕ) :
    Continuous (realCliffordSpecialOrthogonalFirstInclusion n) := by
  have hquot : Topology.IsQuotientMap (spinToSpecialOrthogonal (realCliffordForm n 0)) :=
    Topology.IsQuotientMap.of_surjective_continuous
      (spinToSpecialOrthogonal_surjective_of_posDef _ (posDef_realCliffordForm_zero n))
      (continuous_spinToSpecialOrthogonal_pi (realCliffordForm n 0))
  refine hquot.continuous_iff.mpr ?_
  exact ((continuous_spinToSpecialOrthogonal_pi (realCliffordForm (n + 1) 0)).comp
    (continuous_realCliffordSpinFirstInclusion n)).congr fun x ↦
      spinToSpecialOrthogonal_realCliffordSpinFirstInclusion n x

/-- **First-coordinate special-orthogonal stabilization `SO(n) → SO(n + 1)` is a closed
embedding.** -/
theorem isClosedEmbedding_realCliffordSpecialOrthogonalFirstInclusion (n : ℕ) :
    Topology.IsClosedEmbedding (realCliffordSpecialOrthogonalFirstInclusion n) :=
  (continuous_realCliffordSpecialOrthogonalFirstInclusion n).isClosedEmbedding
    (realCliffordSpecialOrthogonalFirstInclusion_injective n)

/-- **First-coordinate special-orthogonal stabilization `SO(n) → SO(n + 1)` is a topological
embedding.** -/
theorem isEmbedding_realCliffordSpecialOrthogonalFirstInclusion (n : ℕ) :
    Topology.IsEmbedding (realCliffordSpecialOrthogonalFirstInclusion n) :=
  (isClosedEmbedding_realCliffordSpecialOrthogonalFirstInclusion n).isEmbedding

/-- **First-coordinate special-orthogonal stabilization, bundled as a continuous homomorphism.** -/
def realCliffordSpecialOrthogonalFirstInclusionContinuousMonoidHom (n : ℕ) :
    specialOrthogonalGroup (realCliffordForm n 0) →ₜ*
      specialOrthogonalGroup (realCliffordForm (n + 1) 0) :=
  ⟨realCliffordSpecialOrthogonalFirstInclusion n,
    continuous_realCliffordSpecialOrthogonalFirstInclusion n⟩

/-- The underlying monoid homomorphism of
`realCliffordSpecialOrthogonalFirstInclusionContinuousMonoidHom`. -/
@[simp]
theorem coeMonoidHom_realCliffordSpecialOrthogonalFirstInclusionContinuousMonoidHom (n : ℕ) :
    (realCliffordSpecialOrthogonalFirstInclusionContinuousMonoidHom n :
        specialOrthogonalGroup (realCliffordForm n 0) →*
          specialOrthogonalGroup (realCliffordForm (n + 1) 0)) =
      realCliffordSpecialOrthogonalFirstInclusion n :=
  (rfl)

/-- Evaluating `realCliffordSpecialOrthogonalFirstInclusionContinuousMonoidHom` applies
`realCliffordSpecialOrthogonalFirstInclusion`. -/
@[simp]
theorem realCliffordSpecialOrthogonalFirstInclusionContinuousMonoidHom_apply (n : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm n 0)) :
    realCliffordSpecialOrthogonalFirstInclusionContinuousMonoidHom n g =
      realCliffordSpecialOrthogonalFirstInclusion n g :=
  (rfl)

/-- **The compact Spin block-sum homomorphism `Spin(p) × Spin(q) → Spin(p + q)` is continuous.** -/
@[fun_prop]
theorem continuous_realCliffordSpinBlockSum (p q : ℕ) :
    Continuous (realCliffordSpinBlockSum p q) :=
  ((realCliffordSplitIsometry p q 0 0).symm.continuous_spinGroupEquiv.comp
    (continuous_spinGroupProd (realCliffordForm p 0) (realCliffordForm q 0))).congr
      fun x ↦ (realCliffordSpinBlockSum_apply p q x).symm

/-- **The compact Spin block-sum homomorphism, bundled as a continuous homomorphism.** -/
def realCliffordSpinBlockSumContinuousMonoidHom (p q : ℕ) :
    realCliffordSpinGroupZero p × realCliffordSpinGroupZero q →ₜ*
      realCliffordSpinGroupZero (p + q) :=
  ⟨realCliffordSpinBlockSum p q, continuous_realCliffordSpinBlockSum p q⟩

/-- The underlying monoid homomorphism of `realCliffordSpinBlockSumContinuousMonoidHom`. -/
@[simp]
theorem coeMonoidHom_realCliffordSpinBlockSumContinuousMonoidHom (p q : ℕ) :
    (realCliffordSpinBlockSumContinuousMonoidHom p q :
        realCliffordSpinGroupZero p × realCliffordSpinGroupZero q →*
          realCliffordSpinGroupZero (p + q)) =
      realCliffordSpinBlockSum p q :=
  (rfl)

/-- Evaluating `realCliffordSpinBlockSumContinuousMonoidHom` applies
`realCliffordSpinBlockSum`. -/
@[simp]
theorem realCliffordSpinBlockSumContinuousMonoidHom_apply (p q : ℕ)
    (x : realCliffordSpinGroupZero p × realCliffordSpinGroupZero q) :
    realCliffordSpinBlockSumContinuousMonoidHom p q x =
      realCliffordSpinBlockSum p q x :=
  (rfl)

/-- **The compact special-orthogonal block-sum homomorphism `SO(p) × SO(q) → SO(p + q)` is
continuous.** -/
@[fun_prop]
theorem continuous_realCliffordSpecialOrthogonalBlockSum (p q : ℕ) :
    Continuous (realCliffordSpecialOrthogonalBlockSum p q) := by
  have hquot : Topology.IsQuotientMap
      (Prod.map (spinToSpecialOrthogonal (realCliffordForm p 0))
        (spinToSpecialOrthogonal (realCliffordForm q 0))) :=
    Topology.IsQuotientMap.of_surjective_continuous
      ((spinToSpecialOrthogonal_surjective_of_posDef _ (posDef_realCliffordForm_zero p)).prodMap
        (spinToSpecialOrthogonal_surjective_of_posDef _ (posDef_realCliffordForm_zero q)))
      ((continuous_spinToSpecialOrthogonal_pi (realCliffordForm p 0)).prodMap
        (continuous_spinToSpecialOrthogonal_pi (realCliffordForm q 0)))
  refine hquot.continuous_iff.mpr ?_
  exact ((continuous_spinToSpecialOrthogonal_pi (realCliffordForm (p + q) 0)).comp
    (continuous_realCliffordSpinBlockSum p q)).congr fun x ↦
      spinToSpecialOrthogonal_realCliffordSpinBlockSum p q x

/-- **The compact special-orthogonal block-sum homomorphism `SO(p) × SO(q) → SO(p + q)` is a closed
embedding.** -/
theorem isClosedEmbedding_realCliffordSpecialOrthogonalBlockSum (p q : ℕ) :
    Topology.IsClosedEmbedding (realCliffordSpecialOrthogonalBlockSum p q) :=
  (continuous_realCliffordSpecialOrthogonalBlockSum p q).isClosedEmbedding
    (realCliffordSpecialOrthogonalBlockSum_injective p q)

/-- **The compact special-orthogonal block-sum homomorphism `SO(p) × SO(q) → SO(p + q)` is a
topological embedding.** -/
theorem isEmbedding_realCliffordSpecialOrthogonalBlockSum (p q : ℕ) :
    Topology.IsEmbedding (realCliffordSpecialOrthogonalBlockSum p q) :=
  (isClosedEmbedding_realCliffordSpecialOrthogonalBlockSum p q).isEmbedding

/-- **The compact special-orthogonal block-sum homomorphism, bundled as a continuous
homomorphism.** -/
def realCliffordSpecialOrthogonalBlockSumContinuousMonoidHom (p q : ℕ) :
    specialOrthogonalGroup (realCliffordForm p 0) ×
        specialOrthogonalGroup (realCliffordForm q 0) →ₜ*
      specialOrthogonalGroup (realCliffordForm (p + q) 0) :=
  ⟨realCliffordSpecialOrthogonalBlockSum p q,
    continuous_realCliffordSpecialOrthogonalBlockSum p q⟩

/-- The underlying monoid homomorphism of
`realCliffordSpecialOrthogonalBlockSumContinuousMonoidHom`. -/
@[simp]
theorem coeMonoidHom_realCliffordSpecialOrthogonalBlockSumContinuousMonoidHom (p q : ℕ) :
    (realCliffordSpecialOrthogonalBlockSumContinuousMonoidHom p q :
        specialOrthogonalGroup (realCliffordForm p 0) ×
            specialOrthogonalGroup (realCliffordForm q 0) →*
          specialOrthogonalGroup (realCliffordForm (p + q) 0)) =
      realCliffordSpecialOrthogonalBlockSum p q :=
  (rfl)

/-- Evaluating `realCliffordSpecialOrthogonalBlockSumContinuousMonoidHom` applies
`realCliffordSpecialOrthogonalBlockSum`. -/
@[simp]
theorem realCliffordSpecialOrthogonalBlockSumContinuousMonoidHom_apply (p q : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm p 0) ×
      specialOrthogonalGroup (realCliffordForm q 0)) :
    realCliffordSpecialOrthogonalBlockSumContinuousMonoidHom p q g =
      realCliffordSpecialOrthogonalBlockSum p q g :=
  (rfl)

/-! ### Compatibility with the closed unit-range carriers -/

/-- **First-coordinate Spin stabilization on the closed Clifford-unit range carriers.** -/
def realCliffordSpinUnitsRangeFirstInclusion (n : ℕ) :
    MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm n 0)) →ₜ*
      MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm (n + 1) 0)) :=
  (spinGroupContinuousMulEquivUnitsRange (realCliffordForm (n + 1) 0) :
      realCliffordSpinGroupZero (n + 1) →ₜ*
        MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm (n + 1) 0))).comp
    ((realCliffordSpinFirstInclusionContinuousMonoidHom n).comp
      ((spinGroupContinuousMulEquivUnitsRange (realCliffordForm n 0)).symm :
        MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm n 0)) →ₜ*
          realCliffordSpinGroupZero n))

/-- Evaluating `realCliffordSpinUnitsRangeFirstInclusion` transports
`realCliffordSpinFirstInclusion` across `spinGroupContinuousMulEquivUnitsRange`. -/
@[simp]
theorem realCliffordSpinUnitsRangeFirstInclusion_apply (n : ℕ)
    (u : MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm n 0))) :
    realCliffordSpinUnitsRangeFirstInclusion n u =
      spinGroupContinuousMulEquivUnitsRange (realCliffordForm (n + 1) 0)
        (realCliffordSpinFirstInclusion n
          ((spinGroupContinuousMulEquivUnitsRange (realCliffordForm n 0)).symm u)) :=
  (rfl)

-- Not `@[simp]`: `spinGroupContinuousMulEquivUnitsRange_apply` simplifies the inner
-- argument, and `realCliffordSpinUnitsRangeFirstInclusion_apply` already handles general inputs.
/-- Evaluating `realCliffordSpinUnitsRangeFirstInclusion` on a canonical unit-range representative
applies `realCliffordSpinFirstInclusion`. -/
theorem realCliffordSpinUnitsRangeFirstInclusion_apply_equiv (n : ℕ)
    (x : realCliffordSpinGroupZero n) :
    realCliffordSpinUnitsRangeFirstInclusion n
        (spinGroupContinuousMulEquivUnitsRange (realCliffordForm n 0) x) =
      spinGroupContinuousMulEquivUnitsRange (realCliffordForm (n + 1) 0)
        (realCliffordSpinFirstInclusion n x) := by
  simp

/-- **First-coordinate special-orthogonal stabilization on the closed `GL(n, ℝ)` range
carriers.** -/
def realCliffordSpecialOrthogonalRangeFirstInclusion (n : ℕ) :
    MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordFormZero n)) →ₜ*
      MonoidHom.range
        (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordFormZero (n + 1))) :=
  ((realCliffordFormZero (n + 1)).specialOrthogonalContinuousMulEquivRange :
      QuadraticMap.specialOrthogonalGroup (realCliffordForm (n + 1) 0) →ₜ* _).comp
    ((realCliffordSpecialOrthogonalFirstInclusionContinuousMonoidHom n).comp
      ((realCliffordFormZero n).specialOrthogonalContinuousMulEquivRange.symm :
        _ →ₜ* QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)))

/-- Evaluating `realCliffordSpecialOrthogonalRangeFirstInclusion` transports
`realCliffordSpecialOrthogonalFirstInclusion` across
`QuadraticMap.specialOrthogonalContinuousMulEquivRange`. -/
@[simp]
theorem realCliffordSpecialOrthogonalRangeFirstInclusion_apply (n : ℕ)
    (u : MonoidHom.range
      (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordFormZero n))) :
    realCliffordSpecialOrthogonalRangeFirstInclusion n u =
      (realCliffordFormZero (n + 1)).specialOrthogonalContinuousMulEquivRange
        (realCliffordSpecialOrthogonalFirstInclusion n
          ((realCliffordFormZero n).specialOrthogonalContinuousMulEquivRange.symm u)) :=
  (rfl)

-- Not `@[simp]`: `QuadraticMap.specialOrthogonalContinuousMulEquivRange_apply` simplifies the
-- inner argument, and `realCliffordSpecialOrthogonalRangeFirstInclusion_apply` handles general
-- inputs.
/-- Evaluating `realCliffordSpecialOrthogonalRangeFirstInclusion` on a canonical matrix-range
representative applies `realCliffordSpecialOrthogonalFirstInclusion`. -/
theorem realCliffordSpecialOrthogonalRangeFirstInclusion_apply_equiv (n : ℕ)
    (g : QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) :
    realCliffordSpecialOrthogonalRangeFirstInclusion n
        ((realCliffordFormZero n).specialOrthogonalContinuousMulEquivRange g) =
      (realCliffordFormZero (n + 1)).specialOrthogonalContinuousMulEquivRange
        (realCliffordSpecialOrthogonalFirstInclusion n g) := by
  simp

/-- **First-coordinate stabilization commutes with `spinToSpecialOrthogonalUnitsRange`.** -/
@[simp]
theorem spinToSpecialOrthogonalUnitsRange_realCliffordFormZero_comp_firstInclusion (n : ℕ) :
    (spinToSpecialOrthogonalUnitsRange (realCliffordFormZero (n + 1))).comp
        (realCliffordSpinUnitsRangeFirstInclusion n) =
      (realCliffordSpecialOrthogonalRangeFirstInclusion n).comp
        (spinToSpecialOrthogonalUnitsRange (realCliffordFormZero n)) :=
  ContinuousMonoidHom.ext fun _ ↦ by simp

/-- **Compact Spin block sum on the closed Clifford-unit range carriers.** -/
def realCliffordSpinUnitsRangeBlockSum (p q : ℕ) :
    MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm p 0)) ×
        MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm q 0)) →ₜ*
      MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm (p + q) 0)) :=
  (spinGroupContinuousMulEquivUnitsRange (realCliffordForm (p + q) 0) :
      realCliffordSpinGroupZero (p + q) →ₜ* _).comp
    ((realCliffordSpinBlockSumContinuousMonoidHom p q).comp
      (((spinGroupContinuousMulEquivUnitsRange (realCliffordForm p 0)).symm :
          _ →ₜ* realCliffordSpinGroupZero p).prodMap
        ((spinGroupContinuousMulEquivUnitsRange (realCliffordForm q 0)).symm :
          _ →ₜ* realCliffordSpinGroupZero q)))

/-- Evaluating `realCliffordSpinUnitsRangeBlockSum` transports `realCliffordSpinBlockSum` across
`spinGroupContinuousMulEquivUnitsRange`. -/
@[simp]
theorem realCliffordSpinUnitsRangeBlockSum_apply (p q : ℕ)
    (u : MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm p 0)) ×
      MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm q 0))) :
    realCliffordSpinUnitsRangeBlockSum p q u =
      spinGroupContinuousMulEquivUnitsRange (realCliffordForm (p + q) 0)
        (realCliffordSpinBlockSum p q
          ((spinGroupContinuousMulEquivUnitsRange (realCliffordForm p 0)).symm u.1,
            (spinGroupContinuousMulEquivUnitsRange (realCliffordForm q 0)).symm u.2)) :=
  (rfl)

-- Not `@[simp]`: `spinGroupContinuousMulEquivUnitsRange_apply` simplifies the inner
-- arguments, and `realCliffordSpinUnitsRangeBlockSum_apply` handles general inputs.
/-- Evaluating `realCliffordSpinUnitsRangeBlockSum` on canonical unit-range representatives applies
`realCliffordSpinBlockSum`. -/
theorem realCliffordSpinUnitsRangeBlockSum_apply_equiv (p q : ℕ)
    (x : realCliffordSpinGroupZero p) (y : realCliffordSpinGroupZero q) :
    realCliffordSpinUnitsRangeBlockSum p q
        (spinGroupContinuousMulEquivUnitsRange (realCliffordForm p 0) x,
          spinGroupContinuousMulEquivUnitsRange (realCliffordForm q 0) y) =
      spinGroupContinuousMulEquivUnitsRange (realCliffordForm (p + q) 0)
        (realCliffordSpinBlockSum p q (x, y)) := by
  simp

/-- **Compact special-orthogonal block sum on the closed `GL` range carriers.** -/
def realCliffordSpecialOrthogonalRangeBlockSum (p q : ℕ) :
    MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordFormZero p)) ×
      MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordFormZero q)) →ₜ*
      MonoidHom.range
        (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordFormZero (p + q))) :=
  ((realCliffordFormZero (p + q)).specialOrthogonalContinuousMulEquivRange :
      QuadraticMap.specialOrthogonalGroup (realCliffordForm (p + q) 0) →ₜ* _).comp
    ((realCliffordSpecialOrthogonalBlockSumContinuousMonoidHom p q).comp
      (((realCliffordFormZero p).specialOrthogonalContinuousMulEquivRange.symm :
           _ →ₜ* QuadraticMap.specialOrthogonalGroup (realCliffordForm p 0)).prodMap
        ((realCliffordFormZero q).specialOrthogonalContinuousMulEquivRange.symm :
           _ →ₜ* QuadraticMap.specialOrthogonalGroup (realCliffordForm q 0))))

/-- Evaluating `realCliffordSpecialOrthogonalRangeBlockSum` transports
`realCliffordSpecialOrthogonalBlockSum` across
`QuadraticMap.specialOrthogonalContinuousMulEquivRange`. -/
@[simp]
theorem realCliffordSpecialOrthogonalRangeBlockSum_apply (p q : ℕ)
    (u : MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordFormZero p)) ×
      MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear (realCliffordFormZero q))) :
    realCliffordSpecialOrthogonalRangeBlockSum p q u =
      (realCliffordFormZero (p + q)).specialOrthogonalContinuousMulEquivRange
        (realCliffordSpecialOrthogonalBlockSum p q
          ((realCliffordFormZero p).specialOrthogonalContinuousMulEquivRange.symm u.1,
            (realCliffordFormZero q).specialOrthogonalContinuousMulEquivRange.symm u.2)) :=
  (rfl)

-- Not `@[simp]`: `QuadraticMap.specialOrthogonalContinuousMulEquivRange_apply` simplifies the
-- inner arguments, and `realCliffordSpecialOrthogonalRangeBlockSum_apply` handles general inputs.
/-- Evaluating `realCliffordSpecialOrthogonalRangeBlockSum` on canonical matrix-range
representatives applies `realCliffordSpecialOrthogonalBlockSum`. -/
theorem realCliffordSpecialOrthogonalRangeBlockSum_apply_equiv (p q : ℕ)
    (g : QuadraticMap.specialOrthogonalGroup (realCliffordForm p 0))
    (h : QuadraticMap.specialOrthogonalGroup (realCliffordForm q 0)) :
    realCliffordSpecialOrthogonalRangeBlockSum p q
        ((realCliffordFormZero p).specialOrthogonalContinuousMulEquivRange g,
          (realCliffordFormZero q).specialOrthogonalContinuousMulEquivRange h) =
      (realCliffordFormZero (p + q)).specialOrthogonalContinuousMulEquivRange
        (realCliffordSpecialOrthogonalBlockSum p q (g, h)) := by
  simp

/-- **Block sum commutes with `spinToSpecialOrthogonalUnitsRange`.** -/
@[simp]
theorem spinToSpecialOrthogonalUnitsRange_realCliffordFormZero_comp_blockSum (p q : ℕ) :
    (spinToSpecialOrthogonalUnitsRange (realCliffordFormZero (p + q))).comp
        (realCliffordSpinUnitsRangeBlockSum p q) =
      (realCliffordSpecialOrthogonalRangeBlockSum p q).comp
        ((spinToSpecialOrthogonalUnitsRange (realCliffordFormZero p)).prodMap
          (spinToSpecialOrthogonalUnitsRange (realCliffordFormZero q))) :=
  ContinuousMonoidHom.ext fun _ ↦ by simp

end

end TauCeti
