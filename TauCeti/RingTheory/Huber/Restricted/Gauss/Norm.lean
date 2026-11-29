/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.AdicHom.Basic
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.UnitWeight
public import TauCeti.RingTheory.MvPowerSeries.Rescale
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic

import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UnitBall

/-!
# The Gauss norm topology on restricted multivariate series

The trivial-weight Huber restricted-series ring and Mathlib's unit-radius restricted-series
subring have the same underlying power series. Their topologies also agree: the Huber topology
requires every coefficient to lie in a prescribed open additive subgroup, while the Gauss norm
measures the supremum of all coefficient norms.

The comparison below is an algebra equivalence continuous in both directions. Over a complete
base it identifies the completed Huber Tate algebra with the Banach algebra of restricted series.
This allows normed-ring results, including Weierstrass division, to be transported to the completed
topological algebra without changing its topology.

More generally, let each weight set be a single multiplicative unit `uᵢ`
(`TauCeti.IsNormMulUnit`), and let `cᵢ = ‖uᵢ‖⁻¹`. The Huber condition `aᵥ ∈ uᵛ · U` says that
`u⁻ᵛ aᵥ ∈ U`, and `‖u⁻ᵛ aᵥ‖ = ‖aᵥ‖ cᵛ`
(`MvPowerSeries.norm_coeff_rescale_units_inv`). So the Huber ring with the weights `{uᵢ}` is the
Gauss-normed ring at the radii `c`, again with the same topology. Radii that are not inverse
norms of multiplicative units of `R` are not reached by such singleton weights.

Over a nontrivially normed field the Gauss-normed algebra is itself a Tate ring, at any positive
polyradii: a constant of norm strictly between `0` and `1` is a pseudouniformiser. At unit radius
its Gauss unit ball is its power-bounded subring, so transporting across the topological ring
comparison identifies the power-bounded subring of `K⟨X₁, …, Xₙ⟩` with `K°⟨X₁, …, Xₙ⟩`.
For an ultrametric normed algebra `A` over such a field, the structure map `A → A⟨X⟩ ⧸ I` to a
quotient of the unit-radius algebra is then adic for the quotient topology.

The normed series are Mathlib's `MvPowerSeries.IsRestricted.subring`, with the Gauss norm
constructed using William Coram's `MvPowerSeries.gaussNorm` infrastructure; no second series
type or norm is introduced here.

## Main results

* `TauCeti.Huber.restrictedMvPowerSeriesGaussEquiv`: the identity ring equivalence between
  Huber restricted series and Gauss-normed restricted series, continuous in both directions.
* `TauCeti.Huber.restrictedMvPowerSeriesCompletionGaussEquiv`: the resulting topological
  ring comparison for the Huber completion over a complete coefficient ring.
* `TauCeti.Huber.restrictedMvPowerSeriesGaussAlgEquiv` and
  `TauCeti.Huber.restrictedMvPowerSeriesCompletionGaussAlgEquiv`: the same comparisons as
  coefficient-algebra equivalences.
* `TauCeti.Huber.isWeightedRestricted_units_iff_isRestricted`: for weights given by
  multiplicative units `uᵢ` with `‖uᵢ‖ * cᵢ = 1`, weighted restrictedness is restrictedness at
  the radii `c`.
* `TauCeti.Huber.weightedRestrictedGaussAlgEquiv`: the identity algebra equivalence between the
  Huber ring with these weights and the Gauss-normed ring at the radii `c`, continuous in both
  directions.
* `TauCeti.Huber.IsTateRing.isRestricted_subring`: over a nontrivially normed field with an
  ultrametric norm, the Gauss-normed algebra of restricted series is a Tate ring.
* `TauCeti.Huber.weightedSubring_powerBoundedSubring_eq`: over an ultrametric normed field `K`,
  the power-bounded subring of `K⟨X₁, …, Xₙ⟩` is `K°⟨X₁, …, Xₙ⟩`.
* `TauCeti.Huber.weightedSubringEquivUnitClosedBall`,
  `TauCeti.Huber.coe_weightedSubringEquivUnitClosedBall`,
  `TauCeti.Huber.coe_weightedSubringEquivUnitClosedBall_symm`,
  `TauCeti.Huber.continuous_weightedSubringEquivUnitClosedBall`,
  `TauCeti.Huber.continuous_weightedSubringEquivUnitClosedBall_symm`, and
  `TauCeti.Huber.isInducing_weightedSubringEquivUnitClosedBall`: canonical ring equivalence
  `K°⟨X₁, …, Xₙ⟩ ≃+* K⟨X₁, …, Xₙ⟩°` for any ultrametric normed field `K`, continuous in both
  directions.
* `TauCeti.Huber.exists_units_norm_mul_weightedC_eq_one`: every nonzero restricted series over
  an ultrametric normed field can be normalized to unit Gauss norm by a scalar unit.
* `TauCeti.Huber.one_le_norm_weightedX_pow_sub_weightedX`: for `q > 1`, `Tᵢ ^ q - Tᵢ` has unit
  Gauss norm at least `1`.
* `TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient`: for an ultrametric
  normed algebra `A` over a nontrivially normed field, the structure map `A → A⟨X⟩ ⧸ I` is adic
  for the quotient topology.

## References

* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, §5.1.1, §5.1.3, and §5.2.1.
* T. Wedhorn, *Adic Spaces*, §5.6, for the restricted-series topology.
-/

public section

namespace TauCeti.Huber

open Filter
open scoped Topology

section Predicate

variable {n : ℕ} {R : Type*} [NormedRing R]

/-- The topological restrictedness condition is Mathlib's normed restrictedness condition at
unit polyradius. -/
theorem isRestricted_iff_isRestricted_one {f : MvPowerSeries (Fin n) R} :
    IsRestricted f ↔ MvPowerSeries.IsRestricted (fun _ ↦ 1) f := by
  rw [isRestricted_iff_coeff, MvPowerSeries.IsRestricted]
  simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
  exact tendsto_zero_iff_norm_tendsto_zero

end Predicate

variable {n : ℕ} {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

/-- The trivial-weight Huber subring is Mathlib's subring of unit-radius restricted series.
This is an equality of subrings; their topological structures are compared separately below. -/
theorem weightedRestrictedSubring_eq_isRestricted_subring :
    weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set R)) isWeightFamily_one_weight =
      MvPowerSeries.IsRestricted.subring (R := R) (fun _ ↦ 1) := by
  rw [weightedRestrictedSubring_one_weight]
  ext f
  rw [mem_restrictedMvPowerSeriesSubring]
  exact isRestricted_iff_isRestricted_one (f := f)

/-- The identity on underlying series identifies the trivial-weight Huber ring with the
Gauss-normed unit-radius restricted-series ring. -/
noncomputable def restrictedMvPowerSeriesGaussEquiv :
    weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set R)) isWeightFamily_one_weight ≃+*
      MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1) :=
  RingEquiv.subringCongr weightedRestrictedSubring_eq_isRestricted_subring

/-- The Gauss comparison preserves the underlying formal power series. -/
@[simp]
theorem coe_restrictedMvPowerSeriesGaussEquiv
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set R))
      isWeightFamily_one_weight) :
    (restrictedMvPowerSeriesGaussEquiv f : MvPowerSeries (Fin n) R) = f :=
  RingEquiv.coe_subringCongr_apply weightedRestrictedSubring_eq_isRestricted_subring f

/-- The inverse Gauss comparison also preserves the underlying formal power series. -/
@[simp]
theorem coe_restrictedMvPowerSeriesGaussEquiv_symm
    (f : MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1)) :
    (restrictedMvPowerSeriesGaussEquiv.symm f : MvPowerSeries (Fin n) R) = f :=
  RingEquiv.coe_subringCongr_apply weightedRestrictedSubring_eq_isRestricted_subring.symm f

/-- The Gauss comparison sends the Huber constant `r` to the constant `r`. -/
@[simp]
theorem restrictedMvPowerSeriesGaussEquiv_weightedC (r : R) :
    restrictedMvPowerSeriesGaussEquiv (n := n)
      (weightedC _ isWeightFamily_one_weight r) = algebraMap R _ r :=
  Subtype.ext (by simp)

/-- The Gauss comparison sends the Huber variable `Xᵢ` to the variable `Xᵢ`. -/
@[simp]
theorem restrictedMvPowerSeriesGaussEquiv_weightedX (i : Fin n) :
    restrictedMvPowerSeriesGaussEquiv (R := R)
      (weightedX _ isWeightFamily_one_weight i) =
        ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X _ i⟩ :=
  Subtype.ext (by simp)

/-- The Gauss comparison sends the Huber inclusion of a polynomial to the Gauss-normed
inclusion of the same polynomial. -/
@[simp]
theorem restrictedMvPowerSeriesGaussEquiv_weightedPolynomialHom (p : MvPolynomial (Fin n) R) :
    restrictedMvPowerSeriesGaussEquiv (weightedPolynomialHom _ isWeightFamily_one_weight p) =
      TauCeti.MvPowerSeries.polynomialToRestricted (fun _ : Fin n ↦ (1 : ℝ)) p :=
  Subtype.ext (by simp)

/-- The identity Gauss comparison also respects the coefficient-algebra structure. -/
noncomputable def restrictedMvPowerSeriesGaussAlgEquiv :
    weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set R)) isWeightFamily_one_weight ≃ₐ[R]
      MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1) :=
  AlgEquiv.ofRingEquiv (f := restrictedMvPowerSeriesGaussEquiv) fun r ↦
    Subtype.ext (by simp only [coe_restrictedMvPowerSeriesGaussEquiv,
      algebraMap_weightedRestrictedSubring, coe_weightedC,
      MvPowerSeries.coe_algebraMap_isRestrictedSubring])

/-- The algebra Gauss comparison has the same underlying map as the ring comparison. -/
@[simp]
theorem coe_restrictedMvPowerSeriesGaussAlgEquiv :
    ⇑(restrictedMvPowerSeriesGaussAlgEquiv (n := n) (R := R)) =
      ⇑(restrictedMvPowerSeriesGaussEquiv (n := n) (R := R)) := (rfl)

/-- The inverse algebra Gauss comparison has the same map as the inverse ring comparison. -/
@[simp]
theorem coe_restrictedMvPowerSeriesGaussAlgEquiv_symm :
    ⇑(restrictedMvPowerSeriesGaussAlgEquiv (n := n) (R := R)).symm =
      ⇑(restrictedMvPowerSeriesGaussEquiv (n := n) (R := R)).symm := (rfl)

/-- The Huber restricted-series topology makes the comparison to the Gauss topology continuous.
All coefficients in a sufficiently small open subgroup give a uniformly small Gauss norm. -/
theorem continuous_restrictedMvPowerSeriesGaussEquiv :
    Continuous (restrictedMvPowerSeriesGaussEquiv (n := n) (R := R)) := by
  refine continuous_of_continuousAt_zero restrictedMvPowerSeriesGaussEquiv ?_
  rw [ContinuousAt, map_zero, NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  let U := IsUltrametricDist.ball_openAddSubgroup R (half_pos hε)
  filter_upwards [(hasBasis_nhds_zero_weightedTopology
    (k := n) (A := R) isWeightFamily_one_weight).mem_of_mem (i := U) trivial] with f hf
  refine lt_of_le_of_lt (MvPowerSeries.norm_le_iff.mpr ?_)
    (half_lt_self hε)
  intro ν
  have h := mem_weightedNhd.mp hf ν
  rw [weightMul_one_weight] at h
  simpa only [coe_restrictedMvPowerSeriesGaussEquiv, one_pow, Finsupp.prod,
    Finset.prod_const_one, mul_one, dist_zero_right] using (Metric.mem_ball.mp h).le

/-- The inverse comparison is continuous for the Gauss topology. A small Gauss norm places
every coefficient in any prescribed open additive subgroup of the coefficient ring. -/
theorem continuous_restrictedMvPowerSeriesGaussEquiv_symm :
    Continuous (restrictedMvPowerSeriesGaussEquiv (n := n) (R := R)).symm := by
  refine continuous_of_continuousAt_zero restrictedMvPowerSeriesGaussEquiv.symm ?_
  rw [ContinuousAt, map_zero, (hasBasis_nhds_zero_weightedTopology
    (k := n) (A := R) isWeightFamily_one_weight).tendsto_right_iff]
  intro U _
  obtain ⟨ε, hε, hU⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.mem_iff.mp
    (U.isOpen.mem_nhds U.zero_mem)
  filter_upwards [NormedAddGroup.nhds_zero_basis_norm_lt.mem_of_mem hε] with f hf
  rw [SetLike.mem_coe, mem_weightedNhd]
  intro ν
  rw [weightMul_one_weight, coe_restrictedMvPowerSeriesGaussEquiv_symm]
  apply hU
  simpa only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one, Set.mem_ofPred_eq] using
    (MvPowerSeries.norm_coeff_mul_prod_le f ν).trans_lt hf

/-- For `q > 1` and any coordinate `i : Fin n`, the restricted series `Tᵢ ^ q - Tᵢ` has
`Tᵢ`-coefficient `-1`, hence unit Gauss norm at least `1`. -/
theorem one_le_norm_weightedX_pow_sub_weightedX [NormOneClass R] (i : Fin n) {q : ℕ}
    (hq : 1 < q) :
    1 ≤ ‖restrictedMvPowerSeriesGaussEquiv
      ((weightedX (fun _ : Fin n ↦ ({1} : Set R)) isWeightFamily_one_weight i) ^ q -
        weightedX (fun _ : Fin n ↦ ({1} : Set R)) isWeightFamily_one_weight i)‖ := by
  set Tᵢ : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set R)) isWeightFamily_one_weight :=
    weightedX _ isWeightFamily_one_weight i
  have hcoeff_pow : MvPowerSeries.coeff (Finsupp.single i 1)
      ((Tᵢ ^ q : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set R))
        isWeightFamily_one_weight) : MvPowerSeries (Fin n) R) = 0 := by
    have hXpow : ((Tᵢ ^ q : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set R))
        isWeightFamily_one_weight) : MvPowerSeries (Fin n) R) =
        MvPowerSeries.monomial (Finsupp.single i q) (1 : R) := by
      rw [Subring.coe_pow, coe_weightedX, MvPowerSeries.X_pow_eq]
    rw [hXpow, MvPowerSeries.coeff_monomial_ne]
    intro heq
    have h1q : 1 = q := by
      have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) heq
      simpa using this
    omega
  have hcoeff_s : MvPowerSeries.coeff (Finsupp.single i 1)
      (((Tᵢ ^ q - Tᵢ : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set R))
        isWeightFamily_one_weight) : MvPowerSeries (Fin n) R)) = -1 := by
    rw [AddSubgroupClass.coe_sub, map_sub, hcoeff_pow, coe_weightedX]
    simp [MvPowerSeries.coeff_X]
  have hle := MvPowerSeries.norm_coeff_le_norm
    (restrictedMvPowerSeriesGaussEquiv (Tᵢ ^ q - Tᵢ)) (Finsupp.single i 1)
  rw [coe_restrictedMvPowerSeriesGaussEquiv, hcoeff_s, norm_neg, norm_one] at hle
  exact hle

section Complete

variable [CompleteSpace R]

/-- Over a complete nonarchimedean normed ring, the completed Huber Tate algebra is the
Gauss-normed ring of unit-radius restricted series. The equivalence is continuous in both
directions by the theorems below. -/
noncomputable def restrictedMvPowerSeriesCompletionGaussEquiv :
    restrictedMvPowerSeriesCompletion n R ≃+*
      MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1) :=
  (restrictedMvPowerSeriesCompletionEquiv n R).trans restrictedMvPowerSeriesGaussEquiv

/-- Over a complete coefficient ring, the completed Gauss comparison is an algebra equivalence.
It composes the completion's coefficient-algebra comparison with the identity on series. -/
noncomputable def restrictedMvPowerSeriesCompletionGaussAlgEquiv :
    restrictedMvPowerSeriesCompletion n R ≃ₐ[R]
      MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1) :=
  (restrictedMvPowerSeriesCompletionAlgEquiv n R).trans restrictedMvPowerSeriesGaussAlgEquiv

/-- The completed algebra Gauss comparison has the same map as the completed ring comparison. -/
@[simp]
theorem coe_restrictedMvPowerSeriesCompletionGaussAlgEquiv :
    ⇑(restrictedMvPowerSeriesCompletionGaussAlgEquiv (n := n) (R := R)) =
      ⇑(restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := R)) := by
  simp [restrictedMvPowerSeriesCompletionGaussAlgEquiv,
    restrictedMvPowerSeriesCompletionGaussEquiv, AlgEquiv.coe_trans, RingEquiv.coe_trans]

/-- The inverse completed algebra Gauss comparison agrees with the inverse ring comparison. -/
@[simp]
theorem coe_restrictedMvPowerSeriesCompletionGaussAlgEquiv_symm :
    ⇑(restrictedMvPowerSeriesCompletionGaussAlgEquiv (n := n) (R := R)).symm =
      ⇑(restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := R)).symm := by
  funext f
  simp [restrictedMvPowerSeriesCompletionGaussAlgEquiv,
    restrictedMvPowerSeriesCompletionGaussEquiv]

/-- On a series in the dense subring, the completed comparison is the identity on formal
power series, regarded as a unit-radius restricted series. -/
@[simp]
theorem restrictedMvPowerSeriesCompletionGaussEquiv_coe
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set R))
      isWeightFamily_one_weight) :
    restrictedMvPowerSeriesCompletionGaussEquiv
        (f : restrictedMvPowerSeriesCompletion n R) = restrictedMvPowerSeriesGaussEquiv f := by
  simp [restrictedMvPowerSeriesCompletionGaussEquiv]

/-- The inverse completed comparison takes a Gauss-normed restricted series to its canonical
image in the Huber completion. -/
@[simp]
theorem restrictedMvPowerSeriesCompletionGaussEquiv_symm_apply
    (f : MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1)) :
    restrictedMvPowerSeriesCompletionGaussEquiv.symm f =
      (restrictedMvPowerSeriesGaussEquiv.symm f : restrictedMvPowerSeriesCompletion n R) := by
  simp [restrictedMvPowerSeriesCompletionGaussEquiv]

/-- The completed comparison is continuous from the canonical completion topology to the
Gauss norm topology. -/
theorem continuous_restrictedMvPowerSeriesCompletionGaussEquiv :
    Continuous (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := R)) :=
  continuous_restrictedMvPowerSeriesGaussEquiv.comp
    uniformContinuous_restrictedMvPowerSeriesCompletionEquiv.continuous

/-- The inverse completed comparison is continuous from the Gauss norm topology to the
canonical completion topology. -/
theorem continuous_restrictedMvPowerSeriesCompletionGaussEquiv_symm :
    Continuous (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := R)).symm :=
  uniformContinuous_restrictedMvPowerSeriesCompletionEquiv_symm.continuous.comp
    continuous_restrictedMvPowerSeriesGaussEquiv_symm

/-- Under the completed Gauss comparison, the polynomials in the completed Huber algebra are the
Gauss-normed polynomial inclusion. -/
theorem restrictedMvPowerSeriesCompletionGaussEquiv_comp_weightedPolynomialHom :
    (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := R)).toRingHom.comp
        (UniformSpace.Completion.coeRingHom.comp
          (weightedPolynomialHom _ isWeightFamily_one_weight)) =
      (TauCeti.MvPowerSeries.polynomialToRestricted (R := R) fun _ : Fin n ↦ (1 : ℝ)).toRingHom :=
  RingHom.ext fun p ↦ by simp [UniformSpace.Completion.coeRingHom]

/-- The inverse completed Gauss comparison sends the Gauss-normed polynomial inclusion to the
polynomials in the completed Huber algebra. -/
theorem restrictedMvPowerSeriesCompletionGaussEquiv_symm_comp_polynomialToRestricted :
    (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := R)).symm.toRingHom.comp
        (TauCeti.MvPowerSeries.polynomialToRestricted (R := R)
          fun _ : Fin n ↦ (1 : ℝ)).toRingHom =
      UniformSpace.Completion.coeRingHom.comp
        (weightedPolynomialHom (k := n) (A := R) _ isWeightFamily_one_weight) := by
  rw [← restrictedMvPowerSeriesCompletionGaussEquiv_comp_weightedPolynomialHom,
    ← RingHom.comp_assoc, RingEquiv.symm_toRingHom_comp_toRingHom, RingHom.id_comp]

/-- The completed Gauss comparison commutes with the coefficient algebra maps. -/
theorem restrictedMvPowerSeriesCompletionGaussEquiv_comp_algebraMap :
    (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := R)).toRingHom.comp
        (algebraMap R (restrictedMvPowerSeriesCompletion n R)) =
      algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1)) :=
  RingHom.ext fun _ ↦ by simp

/-- The inverse completed Gauss comparison commutes with the coefficient algebra maps. -/
theorem restrictedMvPowerSeriesCompletionGaussEquiv_symm_comp_algebraMap :
    (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := R)).symm.toRingHom.comp
        (algebraMap R (MvPowerSeries.IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1))) =
      algebraMap R (restrictedMvPowerSeriesCompletion n R) := by
  rw [← restrictedMvPowerSeriesCompletionGaussEquiv_comp_algebraMap, ← RingHom.comp_assoc,
    RingEquiv.symm_toRingHom_comp_toRingHom, RingHom.id_comp]

/-- The completed Tate algebra over a complete nonarchimedean normed domain is a domain. -/
instance isDomain_restrictedMvPowerSeriesCompletion [IsDomain R] :
    IsDomain (restrictedMvPowerSeriesCompletion n R) :=
  restrictedMvPowerSeriesCompletionGaussEquiv.toMulEquiv.isDomain _

end Complete

section UnitWeight

/-! ### Weights given by multiplicative units

Let each `u i` be a multiplicative unit (`TauCeti.IsNormMulUnit`) and let `‖u i‖ * c i = 1`.
The Huber ring with the weights `Tᵢ = {u i}` and the Gauss-normed ring at the radii `c` then
have the same underlying power series and the same topology. -/

variable (u : Fin n → Rˣ) (hu : ∀ i, IsNormMulUnit (u i : R)) {c : Fin n → ℝ}
  (hc : ∀ i, ‖(u i : R)‖ * c i = 1)

include hu hc in
/-- **Unit weights encode radii.** A series is restricted for the weights `Tᵢ = {u i}` exactly
when it is restricted at the radii `c`. -/
theorem isWeightedRestricted_units_iff_isRestricted {f : MvPowerSeries (Fin n) R} :
    IsWeightedRestricted (fun i ↦ ({(u i : R)} : Set R)) f ↔ MvPowerSeries.IsRestricted c f := by
  rw [isWeightedRestricted_units_iff, isWeightedRestricted_one_weight_iff,
    tendsto_zero_iff_norm_tendsto_zero, MvPowerSeries.IsRestricted]
  simp only [MvPowerSeries.norm_coeff_rescale_units_inv u hu hc]

include hu hc in
/-- The Huber subring with the unit weights `Tᵢ = {u i}` is Mathlib's subring of series
restricted at the radii `c`. This is an equality of subrings; their topologies are compared
below. -/
theorem weightedRestrictedSubring_units_eq_isRestricted_subring :
    weightedRestrictedSubring (fun i ↦ ({(u i : R)} : Set R)) (isWeightFamily_units u) =
      MvPowerSeries.IsRestricted.subring (R := R) c := by
  ext f
  rw [mem_weightedRestrictedSubring, MvPowerSeries.IsRestricted.mem_subring]
  exact isWeightedRestricted_units_iff_isRestricted u hu hc

/-- The identity on underlying series identifies the Huber ring with the unit weights
`Tᵢ = {u i}` with the Gauss-normed ring of series restricted at the radii `c`, as
coefficient algebras. -/
noncomputable def weightedRestrictedGaussAlgEquiv :
    weightedRestrictedSubring (fun i ↦ ({(u i : R)} : Set R)) (isWeightFamily_units u) ≃ₐ[R]
      MvPowerSeries.IsRestricted.subring (R := R) c :=
  AlgEquiv.ofRingEquiv
    (f := RingEquiv.subringCongr (weightedRestrictedSubring_units_eq_isRestricted_subring u hu hc))
    fun r ↦ Subtype.ext (by simp)

/-- The unit-weight Gauss comparison preserves the underlying formal power series. -/
@[simp]
theorem coe_weightedRestrictedGaussAlgEquiv
    (f : weightedRestrictedSubring (fun i ↦ ({(u i : R)} : Set R)) (isWeightFamily_units u)) :
    (weightedRestrictedGaussAlgEquiv u hu hc f : MvPowerSeries (Fin n) R) = f := by
  simp [weightedRestrictedGaussAlgEquiv, RingEquiv.coe_subringCongr_apply]

/-- The inverse unit-weight Gauss comparison preserves the underlying formal power series. -/
@[simp]
theorem coe_weightedRestrictedGaussAlgEquiv_symm
    (f : MvPowerSeries.IsRestricted.subring (R := R) c) :
    ((weightedRestrictedGaussAlgEquiv u hu hc).symm f : MvPowerSeries (Fin n) R) = f := by
  simp [weightedRestrictedGaussAlgEquiv, RingEquiv.coe_subringCongr_apply]

/-- The unit-weight Gauss comparison sends the Huber constant `r` to the constant `r`. -/
@[simp]
theorem weightedRestrictedGaussAlgEquiv_weightedC (r : R) :
    weightedRestrictedGaussAlgEquiv u hu hc (weightedC _ (isWeightFamily_units u) r) =
      algebraMap R _ r :=
  Subtype.ext (by simp)

/-- The unit-weight Gauss comparison sends the Huber variable `Xᵢ` to the variable `Xᵢ`. -/
@[simp]
theorem weightedRestrictedGaussAlgEquiv_weightedX (i : Fin n) :
    weightedRestrictedGaussAlgEquiv u hu hc (weightedX _ (isWeightFamily_units u) i) =
      ⟨MvPowerSeries.X i, MvPowerSeries.isRestricted_X _ i⟩ :=
  Subtype.ext (by simp)

variable [∀ i, Fact (0 < c i)]

/-- The unit-weight Gauss comparison is continuous from the Huber topology to the Gauss norm
topology: coefficients of `f(u⁻¹ X)` in a small ball give a small Gauss norm. -/
theorem continuous_weightedRestrictedGaussAlgEquiv :
    Continuous (weightedRestrictedGaussAlgEquiv u hu hc) := by
  refine continuous_of_continuousAt_zero (weightedRestrictedGaussAlgEquiv u hu hc) ?_
  rw [ContinuousAt, map_zero, NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  let U := IsUltrametricDist.ball_openAddSubgroup R (half_pos hε)
  filter_upwards [(hasBasis_nhds_zero_weightedTopology (isWeightFamily_units u)).mem_of_mem
    (i := U) trivial] with f hf
  refine lt_of_le_of_lt (MvPowerSeries.norm_le_iff.mpr fun ν ↦ ?_)
    (half_lt_self hε)
  have h := (mem_weightedNhd_units_iff u).mp hf ν
  rw [coe_weightedRestrictedGaussAlgEquiv,
    ← MvPowerSeries.norm_coeff_rescale_units_inv u hu hc]
  exact (mem_ball_zero_iff.mp h).le

/-- The inverse unit-weight Gauss comparison is continuous: a small Gauss norm places every
coefficient of `f(u⁻¹ X)` in any prescribed open additive subgroup. -/
theorem continuous_weightedRestrictedGaussAlgEquiv_symm :
    Continuous (weightedRestrictedGaussAlgEquiv u hu hc).symm := by
  refine continuous_of_continuousAt_zero (weightedRestrictedGaussAlgEquiv u hu hc).symm ?_
  rw [ContinuousAt, map_zero,
    (hasBasis_nhds_zero_weightedTopology (isWeightFamily_units u)).tendsto_right_iff]
  intro U _
  obtain ⟨ε, hε, hU⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.mem_iff.mp
    (U.isOpen.mem_nhds U.zero_mem)
  filter_upwards [NormedAddGroup.nhds_zero_basis_norm_lt.mem_of_mem hε] with f hf
  refine (mem_weightedNhd_units_iff u).mpr fun ν ↦ hU ?_
  rw [Set.mem_ofPred_eq, coe_weightedRestrictedGaussAlgEquiv_symm,
    MvPowerSeries.norm_coeff_rescale_units_inv u hu hc]
  exact (MvPowerSeries.norm_coeff_mul_prod_le f ν).trans_lt hf

end UnitWeight

section Tate

variable {σ K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {c : σ → ℝ}
  [∀ i, Fact (0 < c i)]

/-- **The Gauss-normed Tate algebra over a nontrivially normed field is a Tate ring.** Over a
field `K` with a nontrivial ultrametric norm, the ring `K⟨X/c⟩` of restricted power series with
its Gauss norm at positive polyradii `c` is a Tate ring; every constant `ϖ` with `0 < ‖ϖ‖ < 1` is
a pseudouniformiser. -/
instance IsTateRing.isRestricted_subring :
    IsTateRing (MvPowerSeries.IsRestricted.subring (R := K) c) := by
  -- a constant keeps its norm and stays a unit
  obtain ⟨ϖ, h0, h1⟩ := NormedField.exists_norm_lt_one K
  refine IsTateRing.of_isUnit_norm_lt_one
    ((isUnit_iff_ne_zero.mpr (norm_pos_iff.mp h0)).map (algebraMap K _)) ?_
  rwa [norm_algebraMap']

end Tate

section NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Over an ultrametric normed field `K`, the power-bounded subring of `K⟨X₁, …, Xₙ⟩`
is the subring `K°⟨X₁, …, Xₙ⟩` of series with power-bounded coefficients. -/
theorem weightedSubring_powerBoundedSubring_eq (n : ℕ) :
    weightedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
        (powerBoundedSubring K) =
      powerBoundedSubring
        (weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) := by
  ext f
  rw [mem_weightedSubring, mem_weightedNhd, mem_powerBoundedSubring,
    ← isPowerBounded_ringEquiv_iff restrictedMvPowerSeriesGaussEquiv
      continuous_restrictedMvPowerSeriesGaussEquiv
      continuous_restrictedMvPowerSeriesGaussEquiv_symm]
  by_cases hnt : ∃ c : K, 1 < ‖c‖
  · let : NontriviallyNormedField K := ⟨hnt⟩
    rw [← mem_powerBoundedSubring, TauCeti.MvPowerSeries.powerBoundedSubring_eq_unitClosedBall,
      TauCeti.MvPowerSeries.mem_unitClosedBall_iff]
    simp only [weightMul_one_weight, Subring.mem_toAddSubgroup, mem_powerBoundedSubring,
      isPowerBounded_iff_norm_le_one, coe_restrictedMvPowerSeriesGaussEquiv]
  · push Not at hnt
    refine iff_of_true (fun ν ↦ ?_)
      (IsPowerBounded.of_norm_le_one (MvPowerSeries.norm_le_iff.mpr fun ν ↦ ?_))
    · simpa only [weightMul_one_weight, Subring.mem_toAddSubgroup, mem_powerBoundedSubring,
        isPowerBounded_iff_norm_le_one] using hnt _
    · simpa only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one,
        coe_restrictedMvPowerSeriesGaussEquiv] using hnt _

/-- Every nonzero restricted power series `s` over an ultrametric normed field can be rescaled by
a scalar unit `c : Kˣ` to have unit Gauss norm `1`, dividing the Gauss norm of every series by
`‖s‖`. -/
theorem exists_units_norm_mul_weightedC_eq_one
    {s : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight}
    (hs : s ≠ 0) :
    ∃ c : Kˣ,
      ‖restrictedMvPowerSeriesGaussEquiv (s * weightedC _ isWeightFamily_one_weight (c : K))‖ = 1 ∧
        ∀ t : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight,
          ‖restrictedMvPowerSeriesGaussEquiv (t * weightedC _ isWeightFamily_one_weight (c : K))‖ =
            ‖restrictedMvPowerSeriesGaussEquiv t‖ / ‖restrictedMvPowerSeriesGaussEquiv s‖ := by
  have hsnorm_pos : 0 < ‖restrictedMvPowerSeriesGaussEquiv s‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff _ restrictedMvPowerSeriesGaussEquiv.injective).mpr hs)
  obtain ⟨ν, hν⟩ := MvPowerSeries.exists_norm_coeff_eq_norm (restrictedMvPowerSeriesGaussEquiv s)
  set a : K := MvPowerSeries.coeff ν (s : MvPowerSeries (Fin n) K)
  have ha_norm : ‖a‖ = ‖restrictedMvPowerSeriesGaussEquiv s‖ := by
    simpa only [a, coe_restrictedMvPowerSeriesGaussEquiv] using hν
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha_norm.symm ▸ hsnorm_pos)
  refine ⟨Units.mk0 a⁻¹ (inv_ne_zero ha0), ?_, fun t ↦ ?_⟩
  · rw [Units.val_mk0, map_mul, norm_mul, restrictedMvPowerSeriesGaussEquiv_weightedC,
      MvPowerSeries.norm_algebraMap_isRestrictedSubring, norm_inv, ← ha_norm,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha0)]
  · rw [Units.val_mk0, map_mul, norm_mul, restrictedMvPowerSeriesGaussEquiv_weightedC,
      MvPowerSeries.norm_algebraMap_isRestrictedSubring, norm_inv, ← ha_norm, div_eq_mul_inv]

/-- **Unit-ball comparison for integral series.** The Gauss comparison restricts to a ring
equivalence between the integral subring `K°⟨T₁, …, Tₙ⟩` and the Gauss unit ball
`K⟨T₁, …, Tₙ⟩°`. -/
noncomputable def weightedSubringEquivUnitClosedBall :
    weightedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
        (powerBoundedSubring K) ≃+*
      Subring.unitClosedBall (MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)) :=
  restrictedMvPowerSeriesGaussEquiv.restrict _ _ fun f ↦ by
    rw [mem_weightedSubring, mem_weightedNhd, TauCeti.MvPowerSeries.mem_unitClosedBall_iff]
    simp only [weightMul_one_weight, Subring.mem_toAddSubgroup, mem_powerBoundedSubring,
      isPowerBounded_iff_norm_le_one, coe_restrictedMvPowerSeriesGaussEquiv]

/-- `weightedSubringEquivUnitClosedBall` acts on the underlying restricted series via
`restrictedMvPowerSeriesGaussEquiv`. -/
@[simp]
theorem coe_weightedSubringEquivUnitClosedBall
    (f : weightedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
      (powerBoundedSubring K)) :
    (weightedSubringEquivUnitClosedBall f :
        MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)) =
      restrictedMvPowerSeriesGaussEquiv f.val :=
  (rfl)

/-- `weightedSubringEquivUnitClosedBall.symm` acts on the underlying restricted series via
`restrictedMvPowerSeriesGaussEquiv.symm`. -/
@[simp]
theorem coe_weightedSubringEquivUnitClosedBall_symm
    (g : Subring.unitClosedBall (MvPowerSeries.IsRestricted.subring (R := K)
      (fun _ : Fin n ↦ 1))) :
    ((weightedSubringEquivUnitClosedBall.symm g :
        weightedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight
          (powerBoundedSubring K)) :
        weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set K)) isWeightFamily_one_weight) =
      restrictedMvPowerSeriesGaussEquiv.symm g.val :=
  (rfl)

/-- `weightedSubringEquivUnitClosedBall` is continuous for the subspace topologies on
`K°⟨X₁, …, Xₙ⟩` and `K⟨X₁, …, Xₙ⟩°`. -/
theorem continuous_weightedSubringEquivUnitClosedBall :
    Continuous (weightedSubringEquivUnitClosedBall (n := n) (K := K)) :=
  (continuous_restrictedMvPowerSeriesGaussEquiv.comp continuous_subtypeVal).subtype_mk _

/-- `weightedSubringEquivUnitClosedBall.symm` is continuous for the subspace topologies on
`K⟨X₁, …, Xₙ⟩°` and `K°⟨X₁, …, Xₙ⟩`. -/
theorem continuous_weightedSubringEquivUnitClosedBall_symm :
    Continuous (weightedSubringEquivUnitClosedBall (n := n) (K := K)).symm :=
  (continuous_restrictedMvPowerSeriesGaussEquiv_symm.comp continuous_subtypeVal).subtype_mk _

/-- `weightedSubringEquivUnitClosedBall` is a topological embedding (inducing map) between
`K°⟨X₁, …, Xₙ⟩` and `K⟨X₁, …, Xₙ⟩°` with their subspace topologies. -/
theorem isInducing_weightedSubringEquivUnitClosedBall :
    Topology.IsInducing (weightedSubringEquivUnitClosedBall (n := n) (K := K)) :=
  (Homeomorph.mk weightedSubringEquivUnitClosedBall.toEquiv
    continuous_weightedSubringEquivUnitClosedBall
    continuous_weightedSubringEquivUnitClosedBall_symm).isInducing

end NormedField

end TauCeti.Huber

namespace TauCeti.MvPowerSeries

open _root_.MvPowerSeries TauCeti.Huber

variable (K : Type*) [NontriviallyNormedField K] {A : Type*} [NormedCommRing A] [NormedAlgebra K A]
  [IsUltrametricDist A] {m : ℕ}

include K in
/-- The structure map `A → A⟨X₁, …, Xₘ⟩ ⧸ I` is adic for the quotient topology. This supplies
the adicness hypotheses under which `TauCeti.Huber.CompletedTensor` forms the completed tensor
product of two such quotients over `A`. -/
theorem isAdicHom_algebraMap_isRestrictedSubring_quotient
    (I : Ideal (IsRestricted.subring (R := A) (fun _ : Fin m ↦ 1))) :
    IsAdicHom (algebraMap A (IsRestricted.subring (R := A) (fun _ : Fin m ↦ 1) ⧸ I)) := by
  have : IsTateRing A := IsTateRing.of_normedAlgebra K A
  have : IsTateRing (IsRestricted.subring (R := A) (fun _ : Fin m ↦ 1)) :=
    IsTateRing.of_normedAlgebra K _
  rw [IsScalarTower.algebraMap_eq A (IsRestricted.subring (R := A) (fun _ : Fin m ↦ 1)),
    Ideal.Quotient.algebraMap_eq]
  exact (IsAdicHom.of_isOpenQuotientMap (QuotientRing.isOpenQuotientMap_mk _)).comp
    (IsAdicHom.of_isTateRing isometry_algebraMap_isRestrictedSubring.continuous)

end TauCeti.MvPowerSeries
