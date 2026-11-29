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

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UnitBall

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
comparison identifies the power-bounded subring of `K⟨X₁, …, Xₙ⟩` with `K°⟨X₁, …, Xₙ⟩`, and over
complete `K` identifies the completed integral restricted-series ring `𝒪[K]⟨X₁, …, Xₙ⟩`
bicontinuously with the Gauss unit ball `K⟨X₁, …, Xₙ⟩°`.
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
* `TauCeti.Huber.weightedSubring_powerBoundedSubring_eq`: over a nontrivially normed ultrametric
  field `K`, the power-bounded subring of `K⟨X₁, …, Xₙ⟩` is `K°⟨X₁, …, Xₙ⟩`.
* `TauCeti.Huber.restrictedMvPowerSeriesCompletionUnitClosedBallEquiv`: over a complete
  ultrametric normed commutative ring `R` with `‖1‖ = 1`, the bicontinuous ring equivalence
  `restrictedMvPowerSeriesCompletion n R° ≃+* Subring.unitClosedBall (R⟨X₁, …, Xₙ⟩)`.
* `TauCeti.Huber.restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv`: over a nontrivially
  normed ultrametric field `K`, the bicontinuous ring equivalence
  `restrictedMvPowerSeriesCompletion n 𝒪[K] ≃+* restrictedMvPowerSeriesCompletion n K°`.
* `TauCeti.Huber.restrictedMvPowerSeriesCompletionIntegerEquiv`: over a complete nontrivially
  normed ultrametric field `K`, the bicontinuous ring equivalence
  `restrictedMvPowerSeriesCompletion n 𝒪[K] ≃+* Subring.unitClosedBall (K⟨X₁, …, Xₙ⟩)`.
* `RingHom.existsUnique_algHom_of_restrictedMvPowerSeriesCompletion`: unique extension of a
  `K`-compatible homomorphism `𝒪[K]⟨X₁, …, Xₙ⟩ →+* A` to `K⟨X₁, …, Xₙ⟩ →ₐ[K] A`.
* `TauCeti.Huber.exists_units_norm_mul_weightedC_eq_one`: every nonzero restricted series over
  an ultrametric normed field can be normalized to unit Gauss norm by a scalar unit.
* `TauCeti.Huber.one_le_norm_weightedX_pow_sub_weightedX`: for `q > 1`, `Tᵢ ^ q - Tᵢ` has unit
  Gauss norm at least `1`.
* `TauCeti.MvPowerSeries.isAdicHom_algebraMap_isRestrictedSubring_quotient`: for an ultrametric
  normed algebra `A` over a nontrivially normed field, the structure map `A → A⟨X⟩ ⧸ I` is adic
  for the quotient topology.

## References

* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, §5.1.1, §5.1.3, and §5.2.1.
* S. Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105, Springer
  (2014), §6.4, proof of Lemma 5 (pp. 137–138), for the integral-presentation comparison and unique
  extension theorem.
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

section UnitClosedBallEquiv

open _root_.MvPowerSeries TauCeti.MvPowerSeries

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R] [CompleteSpace R]

/-- **Canonical identification of `R°⟨X₁, …, Xₙ⟩` with the Gauss unit ball `R⟨X₁, …, Xₙ⟩°`.**
Over a complete ultrametric normed commutative ring `R` with `‖1‖ = 1`, combining the completed
Gauss comparison over `R°` with `TauCeti.MvPowerSeries.restrictedUnitClosedBallEquiv` identifies
`restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall R)` with
`Subring.unitClosedBall (R⟨X₁, …, Xₙ⟩)`. -/
noncomputable def restrictedMvPowerSeriesCompletionUnitClosedBallEquiv (n : ℕ) :
    restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall R) ≃+*
      Subring.unitClosedBall (IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1)) :=
  (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := Subring.unitClosedBall R)).trans
    restrictedUnitClosedBallEquiv

/-- Unfolding `restrictedMvPowerSeriesCompletionUnitClosedBallEquiv` as the composite of the
completed Gauss comparison over `R°` and `restrictedUnitClosedBallEquiv`. -/
theorem restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_apply (n : ℕ)
    (w : restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall R)) :
    restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n w =
      restrictedUnitClosedBallEquiv
        (restrictedMvPowerSeriesCompletionGaussEquiv (n := n) (R := Subring.unitClosedBall R) w) :=
  (rfl)

/-- On the dense uncompleted subring, `restrictedMvPowerSeriesCompletionUnitClosedBallEquiv` acts by
`restrictedUnitClosedBallEquiv ∘ restrictedMvPowerSeriesGaussEquiv`. -/
@[simp]
theorem restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_coe (n : ℕ)
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set (Subring.unitClosedBall R)))
      isWeightFamily_one_weight) :
    restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n
        (f : restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall R)) =
      restrictedUnitClosedBallEquiv
        (restrictedMvPowerSeriesGaussEquiv (n := n) (R := Subring.unitClosedBall R) f) := by
  simp [restrictedMvPowerSeriesCompletionUnitClosedBallEquiv]

/-- `restrictedMvPowerSeriesCompletionUnitClosedBallEquiv` includes each coefficient from `R°` into
`R`. -/
@[simp]
theorem coeff_restrictedMvPowerSeriesCompletionUnitClosedBallEquiv (n : ℕ)
    (w : restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall R)) (t : Fin n →₀ ℕ) :
    coeff t
        ((restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n w :
          IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1)) : MvPowerSeries (Fin n) R) =
      ((coeff t (toMvPowerSeries n (Subring.unitClosedBall R) w) :
        Subring.unitClosedBall R) : R) := by
  rw [← (restrictedMvPowerSeriesCompletionEquiv n (Subring.unitClosedBall R)).symm_apply_apply w,
    restrictedMvPowerSeriesCompletionEquiv_symm_apply]
  simp

/-- The coefficients of `(restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n).symm f` are
those of `f`. -/
@[simp]
theorem coeff_restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_symm (n : ℕ)
    (f : Subring.unitClosedBall (IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1)))
    (t : Fin n →₀ ℕ) :
    ((coeff t (toMvPowerSeries n (Subring.unitClosedBall R)
        ((restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n).symm f)) :
        Subring.unitClosedBall R) : R) =
      coeff t ((f : IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1)) :
        MvPowerSeries (Fin n) R) := by
  rw [← coeff_restrictedMvPowerSeriesCompletionUnitClosedBallEquiv, RingEquiv.apply_symm_apply]

/-- On the dense uncompleted subring, `restrictedMvPowerSeriesCompletionUnitClosedBallEquiv`
includes each coefficient from `R°` into `R`. -/
theorem coeff_restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_coe (n : ℕ)
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set (Subring.unitClosedBall R)))
      isWeightFamily_one_weight) (t : Fin n →₀ ℕ) :
    coeff t
        ((restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n
            (f : restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall R)) :
          IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1)) : MvPowerSeries (Fin n) R) =
      coeff t (f : MvPowerSeries (Fin n) (Subring.unitClosedBall R)) := by
  simp

/-- The inverse of `restrictedMvPowerSeriesCompletionUnitClosedBallEquiv` takes a series in the
Gauss unit ball to its canonical image in `restrictedMvPowerSeriesCompletion n R°`. -/
theorem restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_symm_apply (n : ℕ)
    (f : Subring.unitClosedBall (IsRestricted.subring (R := R) (fun _ : Fin n ↦ 1))) :
    (restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n).symm f =
      ((restrictedMvPowerSeriesGaussEquiv (n := n) (R := Subring.unitClosedBall R)).symm
          (restrictedUnitClosedBallEquiv.symm f) :
        restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall R)) := by
  simp [restrictedMvPowerSeriesCompletionUnitClosedBallEquiv]

/-- `restrictedMvPowerSeriesCompletionUnitClosedBallEquiv` is continuous from the completion
topology on `R°⟨X₁, …, Xₙ⟩` to the subspace Gauss-norm topology on `R⟨X₁, …, Xₙ⟩°`. -/
theorem continuous_restrictedMvPowerSeriesCompletionUnitClosedBallEquiv (n : ℕ) :
    Continuous (restrictedMvPowerSeriesCompletionUnitClosedBallEquiv (R := R) n) := by
  have hisom : Isometry (restrictedUnitClosedBallEquiv (σ := Fin n) (R := R)) :=
    AddMonoidHomClass.isometry_of_norm _ fun f ↦ by
      rw [AddSubgroupClass.coe_norm, norm_restrictedUnitClosedBallEquiv]
  exact hisom.continuous.comp
    (continuous_restrictedMvPowerSeriesCompletionGaussEquiv (n := n)
      (R := Subring.unitClosedBall R))

/-- The inverse of `restrictedMvPowerSeriesCompletionUnitClosedBallEquiv` is continuous. -/
theorem continuous_restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_symm (n : ℕ) :
    Continuous (restrictedMvPowerSeriesCompletionUnitClosedBallEquiv (R := R) n).symm := by
  have hisom : Isometry (restrictedUnitClosedBallEquiv (σ := Fin n) (R := R)).symm :=
    AddMonoidHomClass.isometry_of_norm _ fun f ↦ by
      rw [← norm_restrictedUnitClosedBallEquiv, RingEquiv.apply_symm_apply,
        AddSubgroupClass.coe_norm]
  exact (continuous_restrictedMvPowerSeriesCompletionGaussEquiv_symm (n := n)
    (R := Subring.unitClosedBall R)).comp hisom.continuous

/-- `restrictedMvPowerSeriesCompletionUnitClosedBallEquiv` maps constants in `R°` to constant
series in `R⟨X₁, …, Xₙ⟩°`. -/
theorem restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_algebraMap (n : ℕ)
    (c : Subring.unitClosedBall R) :
    restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n
        (algebraMap (Subring.unitClosedBall R) _ c) =
      unitClosedBallC c := by
  simp [restrictedMvPowerSeriesCompletionUnitClosedBallEquiv]

/-- `restrictedMvPowerSeriesCompletionUnitClosedBallEquiv` maps canonical constant series in
`R°⟨X₁, …, Xₙ⟩` to constant series in `R⟨X₁, …, Xₙ⟩°`. -/
theorem restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_coe_weightedC (n : ℕ)
    (c : Subring.unitClosedBall R) :
    restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n
        ((weightedC (fun _ : Fin n ↦ ({1} : Set (Subring.unitClosedBall R)))
          isWeightFamily_one_weight c :
            weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set (Subring.unitClosedBall R)))
              isWeightFamily_one_weight) :
          restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall R)) =
      unitClosedBallC c := by
  rw [← algebraMap_completion_weightedRestrictedSubring_apply,
    restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_algebraMap]

/-- The inverse of `restrictedMvPowerSeriesCompletionUnitClosedBallEquiv` sends constant series
in `R⟨X₁, …, Xₙ⟩°` back to constants in `R°`. -/
@[simp]
theorem restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_symm_unitClosedBallC (n : ℕ)
    (c : Subring.unitClosedBall R) :
    (restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n).symm
        (unitClosedBallC (σ := Fin n) c) =
      algebraMap (Subring.unitClosedBall R) _ c := by
  apply (restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n).injective
  rw [RingEquiv.apply_symm_apply,
    restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_algebraMap]

/-- Under `restrictedMvPowerSeriesCompletionUnitClosedBallEquiv`, the polynomial inclusion into
`R°⟨X₁, …, Xₙ⟩` corresponds to `restrictedUnitClosedBallEquiv ∘ polynomialToRestricted`. -/
theorem restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_comp_weightedPolynomialHom (n : ℕ) :
    (restrictedMvPowerSeriesCompletionUnitClosedBallEquiv (R := R) n).toRingHom.comp
        (UniformSpace.Completion.coeRingHom.comp
          (weightedPolynomialHom _ isWeightFamily_one_weight)) =
      (restrictedUnitClosedBallEquiv (σ := Fin n) (R := R)).toRingHom.comp
        (polynomialToRestricted (R := Subring.unitClosedBall R)
          fun _ : Fin n ↦ (1 : ℝ)).toRingHom := by
  refine RingHom.ext fun p ↦ ?_
  simp [restrictedMvPowerSeriesCompletionUnitClosedBallEquiv]

end UnitClosedBallEquiv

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

/-- Over a nontrivially normed ultrametric field `K`, the power-bounded subring of `K⟨X₁, …, Xₙ⟩`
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
      continuous_restrictedMvPowerSeriesGaussEquiv_symm,
    ← mem_powerBoundedSubring, TauCeti.MvPowerSeries.powerBoundedSubring_eq_unitClosedBall,
    TauCeti.MvPowerSeries.mem_unitClosedBall_iff]
  simp only [weightMul_one_weight, Subring.mem_toAddSubgroup, mem_powerBoundedSubring,
    isPowerBounded_iff_norm_le_one, coe_restrictedMvPowerSeriesGaussEquiv]

end Tate

section IntegerEquiv

/-! ### Comparison with completed integral series and unique extension

Following Bosch, *Lectures on Formal and Rigid Geometry*, §6.4, proof of Lemma 5 (pp. 137–138),
identifying the completed integral restricted-series ring `𝒪[K]⟨X₁, …, Xₙ⟩` and `K°⟨X₁, …, Xₙ⟩`
with the Gauss unit ball `K⟨X₁, …, Xₙ⟩°` lets any `K`-compatible ring homomorphism out of
`𝒪[K]⟨X₁, …, Xₙ⟩` extend uniquely to a `K`-algebra homomorphism out of `K⟨X₁, …, Xₙ⟩`. -/

open _root_.MvPowerSeries TauCeti.MvPowerSeries
open scoped NormedField Valued

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- **Completed integral restricted series over `𝒪[K]` agree with those over `K°`.**
Transporting coefficients along `TauCeti.integerUnitClosedBallEquiv` identifies
`restrictedMvPowerSeriesCompletion n 𝒪[K]` bicontinuously with
`restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall K)`. -/
noncomputable def restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv (n : ℕ) :
    restrictedMvPowerSeriesCompletion n 𝒪[K] ≃+*
      restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall K) :=
  weightedMapCompletionEquiv (integerUnitClosedBallEquiv (K := K))
    continuous_integerUnitClosedBallEquiv continuous_integerUnitClosedBallEquiv_symm
    isWeightFamily_one_weight isWeightFamily_one_weight
    (fun _ ↦ by simp [Set.image_singleton, map_one])
    (fun _ ↦ by simp [Set.image_singleton, map_one])

/-- `restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv` is continuous. -/
theorem continuous_restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv (n : ℕ) :
    Continuous (restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv (K := K) n) :=
  continuous_weightedMapCompletionEquiv integerUnitClosedBallEquiv
    continuous_integerUnitClosedBallEquiv continuous_integerUnitClosedBallEquiv_symm
    isWeightFamily_one_weight isWeightFamily_one_weight
    (fun _ ↦ by simp [Set.image_singleton, map_one])
    (fun _ ↦ by simp [Set.image_singleton, map_one])

/-- The inverse of `restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv` is continuous. -/
theorem continuous_restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv_symm (n : ℕ) :
    Continuous (restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv (K := K) n).symm :=
  continuous_weightedMapCompletionEquiv_symm integerUnitClosedBallEquiv
    continuous_integerUnitClosedBallEquiv continuous_integerUnitClosedBallEquiv_symm
    isWeightFamily_one_weight isWeightFamily_one_weight
    (fun _ ↦ by simp [Set.image_singleton, map_one])
    (fun _ ↦ by simp [Set.image_singleton, map_one])

/-- `restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv` maps constants in `𝒪[K]` to
constants in `K°`. -/
theorem restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv_algebraMap (n : ℕ) (c : 𝒪[K]) :
    restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv n
        (algebraMap 𝒪[K] (restrictedMvPowerSeriesCompletion n 𝒪[K]) c) =
      algebraMap (Subring.unitClosedBall K)
        (restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall K))
        (integerUnitClosedBallEquiv c) := by
  rw [restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv,
    algebraMap_completion_weightedRestrictedSubring_apply,
    algebraMap_completion_weightedRestrictedSubring_apply,
    weightedMapCompletionEquiv_coe_weightedC]

/-- The inverse of `restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv` maps constants in
`K°` back to constants in `𝒪[K]`. -/
theorem restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv_symm_algebraMap (n : ℕ)
    (c : Subring.unitClosedBall K) :
    (restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv n).symm
        (algebraMap (Subring.unitClosedBall K)
          (restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall K)) c) =
      algebraMap 𝒪[K] (restrictedMvPowerSeriesCompletion n 𝒪[K])
        (integerUnitClosedBallEquiv.symm c) := by
  apply (restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv n).injective
  rw [RingEquiv.apply_symm_apply,
    restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv_algebraMap,
    RingEquiv.apply_symm_apply]

variable [CompleteSpace K]

/-- `restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv` transports each coefficient along
`integerUnitClosedBallEquiv`. -/
@[simp]
theorem coeff_restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv (n : ℕ)
    (w : restrictedMvPowerSeriesCompletion n 𝒪[K]) (t : Fin n →₀ ℕ) :
    coeff t (toMvPowerSeries n (Subring.unitClosedBall K)
        (restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv n w)) =
      integerUnitClosedBallEquiv (coeff t (toMvPowerSeries n 𝒪[K] w)) := by
  rw [← (restrictedMvPowerSeriesCompletionEquiv n 𝒪[K]).symm_apply_apply w,
    restrictedMvPowerSeriesCompletionEquiv_symm_apply]
  let hc : Continuous
      (integerUnitClosedBallEquiv (K := K) : 𝒪[K] →+* Subring.unitClosedBall K) :=
    continuous_integerUnitClosedBallEquiv
  have h1 : restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv (K := K) n
      ((restrictedMvPowerSeriesCompletionEquiv n 𝒪[K] w : _) :
        restrictedMvPowerSeriesCompletion n 𝒪[K]) =
      (weightedMap hc isWeightFamily_one_weight isWeightFamily_one_weight
        (fun _ ↦ by simp [Set.image_singleton, map_one])
        (restrictedMvPowerSeriesCompletionEquiv n 𝒪[K] w) :
        restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall K)) :=
    (weightedMapCompletionEquiv_apply _ _ _ _ _ _ _ _).trans
      (weightedMapCompletion_coe _ _ _ _ _)
  rw [h1, toMvPowerSeries_coe, toMvPowerSeries_coe, coe_weightedMap, MvPowerSeries.coeff_map]
  rfl

/-- The inverse of `restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv` transports each
coefficient along `integerUnitClosedBallEquiv.symm`. -/
@[simp]
theorem coeff_restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv_symm (n : ℕ)
    (w : restrictedMvPowerSeriesCompletion n (Subring.unitClosedBall K)) (t : Fin n →₀ ℕ) :
    coeff t (toMvPowerSeries n 𝒪[K]
        ((restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv n).symm w)) =
      integerUnitClosedBallEquiv.symm
        (coeff t (toMvPowerSeries n (Subring.unitClosedBall K) w)) := by
  apply integerUnitClosedBallEquiv.injective
  rw [RingEquiv.apply_symm_apply,
    ← coeff_restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv,
    RingEquiv.apply_symm_apply]

/-- **Completed integral restricted series agree with the Gauss unit ball** (Bosch, *Lectures on
Formal and Rigid Geometry*, §6.4, proof of Lemma 5, pp. 137–138). Over a complete nontrivially
normed ultrametric field `K`, `restrictedMvPowerSeriesCompletion n 𝒪[K]` is identified with
`Subring.unitClosedBall (K⟨X₁, …, Xₙ⟩)` by transporting
`restrictedMvPowerSeriesCompletionUnitClosedBallEquiv` along
`restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv`. -/
noncomputable def restrictedMvPowerSeriesCompletionIntegerEquiv (n : ℕ) :
    restrictedMvPowerSeriesCompletion n 𝒪[K] ≃+*
      Subring.unitClosedBall (IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)) :=
  (restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv n).trans
    (restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n)

/-- Unfolding `restrictedMvPowerSeriesCompletionIntegerEquiv` as the composite of
`restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv` and
`restrictedMvPowerSeriesCompletionUnitClosedBallEquiv`. -/
theorem restrictedMvPowerSeriesCompletionIntegerEquiv_apply (n : ℕ)
    (f : restrictedMvPowerSeriesCompletion n 𝒪[K]) :
    restrictedMvPowerSeriesCompletionIntegerEquiv n f =
      restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n
        (restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv n f) := (rfl)

/-- `restrictedMvPowerSeriesCompletionIntegerEquiv` includes each coefficient from `𝒪[K]` into
`K`. -/
@[simp]
theorem coeff_restrictedMvPowerSeriesCompletionIntegerEquiv (n : ℕ)
    (w : restrictedMvPowerSeriesCompletion n 𝒪[K]) (t : Fin n →₀ ℕ) :
    coeff t
        ((restrictedMvPowerSeriesCompletionIntegerEquiv n w :
          IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)) : MvPowerSeries (Fin n) K) =
      ((coeff t (toMvPowerSeries n 𝒪[K] w) : 𝒪[K]) : K) := by
  rw [restrictedMvPowerSeriesCompletionIntegerEquiv_apply,
    coeff_restrictedMvPowerSeriesCompletionUnitClosedBallEquiv,
    coeff_restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv,
    coe_integerUnitClosedBallEquiv]

/-- The coefficients of `(restrictedMvPowerSeriesCompletionIntegerEquiv n).symm f` are those of
`f`. -/
@[simp]
theorem coeff_restrictedMvPowerSeriesCompletionIntegerEquiv_symm (n : ℕ)
    (f : Subring.unitClosedBall (IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)))
    (t : Fin n →₀ ℕ) :
    ((coeff t (toMvPowerSeries n 𝒪[K]
        ((restrictedMvPowerSeriesCompletionIntegerEquiv n).symm f)) : 𝒪[K]) : K) =
      coeff t ((f : IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)) :
        MvPowerSeries (Fin n) K) := by
  rw [← coeff_restrictedMvPowerSeriesCompletionIntegerEquiv, RingEquiv.apply_symm_apply]

/-- On the dense uncompleted subring, `restrictedMvPowerSeriesCompletionIntegerEquiv` acts by
`restrictedIntegerEquiv ∘ restrictedMvPowerSeriesGaussEquiv`. -/
@[simp]
theorem restrictedMvPowerSeriesCompletionIntegerEquiv_coe (n : ℕ)
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set 𝒪[K]))
      isWeightFamily_one_weight) :
    restrictedMvPowerSeriesCompletionIntegerEquiv n
        (f : restrictedMvPowerSeriesCompletion n 𝒪[K]) =
      restrictedIntegerEquiv (restrictedMvPowerSeriesGaussEquiv (n := n) (R := 𝒪[K]) f) := by
  refine Subtype.ext <| Subtype.ext <| MvPowerSeries.ext fun t ↦ ?_
  rw [coeff_restrictedMvPowerSeriesCompletionIntegerEquiv, toMvPowerSeries_coe,
    coeff_restrictedIntegerEquiv, coe_restrictedMvPowerSeriesGaussEquiv]

/-- On the dense uncompleted subring, `restrictedMvPowerSeriesCompletionIntegerEquiv` includes each
coefficient from `𝒪[K]` into `K`. -/
theorem coeff_restrictedMvPowerSeriesCompletionIntegerEquiv_coe (n : ℕ)
    (f : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set 𝒪[K]))
      isWeightFamily_one_weight) (t : Fin n →₀ ℕ) :
    coeff t
        ((restrictedMvPowerSeriesCompletionIntegerEquiv n
            (f : restrictedMvPowerSeriesCompletion n 𝒪[K]) :
          IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)) : MvPowerSeries (Fin n) K) =
      coeff t (f : MvPowerSeries (Fin n) 𝒪[K]) := by
  simp

/-- The inverse of `restrictedMvPowerSeriesCompletionIntegerEquiv` unfolds as the inverse of
`restrictedMvPowerSeriesCompletionUnitClosedBallEquiv` followed by the inverse of
`restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv`. -/
theorem restrictedMvPowerSeriesCompletionIntegerEquiv_symm_apply (n : ℕ)
    (f : Subring.unitClosedBall (IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1))) :
    (restrictedMvPowerSeriesCompletionIntegerEquiv n).symm f =
      (restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv n).symm
        ((restrictedMvPowerSeriesCompletionUnitClosedBallEquiv n).symm f) := (rfl)

/-- `restrictedMvPowerSeriesCompletionIntegerEquiv` maps constants in `𝒪[K]` to constant series in
`K⟨X₁, …, Xₙ⟩°`. -/
theorem restrictedMvPowerSeriesCompletionIntegerEquiv_algebraMap (n : ℕ) (c : 𝒪[K]) :
    restrictedMvPowerSeriesCompletionIntegerEquiv n (algebraMap 𝒪[K] _ c) =
      unitClosedBallC (integerUnitClosedBallEquiv c) := by
  rw [restrictedMvPowerSeriesCompletionIntegerEquiv, RingEquiv.trans_apply,
    restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv_algebraMap,
    restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_algebraMap]

/-- The inverse of `restrictedMvPowerSeriesCompletionIntegerEquiv` sends constant series in
`K⟨X₁, …, Xₙ⟩°` back to constants in `𝒪[K]`. -/
@[simp]
theorem restrictedMvPowerSeriesCompletionIntegerEquiv_symm_unitClosedBallC (n : ℕ)
    (c : Subring.unitClosedBall K) :
    (restrictedMvPowerSeriesCompletionIntegerEquiv n).symm
        (unitClosedBallC (σ := Fin n) c) =
      algebraMap 𝒪[K] _ (integerUnitClosedBallEquiv.symm c) := by
  apply (restrictedMvPowerSeriesCompletionIntegerEquiv n).injective
  rw [RingEquiv.apply_symm_apply, restrictedMvPowerSeriesCompletionIntegerEquiv_algebraMap,
    RingEquiv.apply_symm_apply]

/-- Under `restrictedMvPowerSeriesCompletionIntegerEquiv`, the polynomial inclusion into
`𝒪[K]⟨X₁, …, Xₙ⟩` corresponds to `restrictedIntegerEquiv ∘ polynomialToRestricted`. -/
theorem restrictedMvPowerSeriesCompletionIntegerEquiv_comp_weightedPolynomialHom (n : ℕ) :
    (restrictedMvPowerSeriesCompletionIntegerEquiv (K := K) n).toRingHom.comp
        (UniformSpace.Completion.coeRingHom.comp
          (weightedPolynomialHom _ isWeightFamily_one_weight)) =
      (restrictedIntegerEquiv (σ := Fin n) (K := K)).toRingHom.comp
        (polynomialToRestricted (R := 𝒪[K]) fun _ : Fin n ↦ (1 : ℝ)).toRingHom :=
  RingHom.ext fun p ↦ by
    simp [UniformSpace.Completion.coeRingHom]

/-- `restrictedMvPowerSeriesCompletionIntegerEquiv` is continuous from the completion topology on
`𝒪[K]⟨X₁, …, Xₙ⟩` to the subspace Gauss-norm topology on `K⟨X₁, …, Xₙ⟩°`. -/
theorem continuous_restrictedMvPowerSeriesCompletionIntegerEquiv (n : ℕ) :
    Continuous (restrictedMvPowerSeriesCompletionIntegerEquiv (K := K) n) :=
  (continuous_restrictedMvPowerSeriesCompletionUnitClosedBallEquiv (R := K) n).comp
    (continuous_restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv (K := K) n)

/-- The inverse of `restrictedMvPowerSeriesCompletionIntegerEquiv` is continuous. -/
theorem continuous_restrictedMvPowerSeriesCompletionIntegerEquiv_symm (n : ℕ) :
    Continuous (restrictedMvPowerSeriesCompletionIntegerEquiv (K := K) n).symm :=
  (continuous_restrictedMvPowerSeriesCompletionIntegerUnitClosedBallEquiv_symm (K := K) n).comp
    (continuous_restrictedMvPowerSeriesCompletionUnitClosedBallEquiv_symm (R := K) n)

/-- **Unique extension of an integral presentation to a `K`-algebra Tate homomorphism** (Bosch,
*Lectures on Formal and Rigid Geometry*, §6.4, proof of Lemma 5, pp. 137–138). Let `K` be a
complete nontrivially normed ultrametric field, `A` a commutative `K`-algebra, and
`φ : restrictedMvPowerSeriesCompletion n 𝒪[K] →+* A` a ring homomorphism compatible with
`algebraMap K A` on `𝒪[K]`. Then there is a unique `K`-algebra homomorphism
`π : K⟨X₁, …, Xₙ⟩ →ₐ[K] A` extending
`φ ∘ (restrictedMvPowerSeriesCompletionIntegerEquiv n).symm` on `K⟨X₁, …, Xₙ⟩°`, and its Gauss
unit-ball image `(Subring.unitClosedBall _).map π.toRingHom` equals `φ.range`. -/
theorem _root_.RingHom.existsUnique_algHom_of_restrictedMvPowerSeriesCompletion {n : ℕ}
    {A : Type*} [CommRing A] [Algebra K A]
    (φ : restrictedMvPowerSeriesCompletion n 𝒪[K] →+* A)
    (hφ_alg : ∀ c : 𝒪[K], φ (algebraMap 𝒪[K] _ c) = algebraMap K A c) :
    ∃! π : IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1) →ₐ[K] A,
      (∀ f : Subring.unitClosedBall (IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)),
        π f = φ ((restrictedMvPowerSeriesCompletionIntegerEquiv n).symm f)) ∧
      (Subring.unitClosedBall (IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1))).map
          π.toRingHom = φ.range := by
  -- Transport `φ` to a `K°`-compatible ring homomorphism on `K⟨X₁, …, Xₙ⟩°`.
  let e := restrictedMvPowerSeriesCompletionIntegerEquiv (K := K) n
  let ψ : Subring.unitClosedBall (IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1)) →+* A :=
    φ.comp e.symm.toRingHom
  have hψ (c : Subring.unitClosedBall K) :
      ψ (unitClosedBallC c) = algebraMap K A (c : K) := by
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      restrictedMvPowerSeriesCompletionIntegerEquiv_symm_unitClosedBallC,
      hφ_alg, coe_integerUnitClosedBallEquiv_symm]
  -- Extend uniquely from `K⟨X₁, …, Xₙ⟩°` to `K⟨X₁, …, Xₙ⟩` and compute the unit-ball image.
  obtain ⟨π, hπ_ball, hπ_uniq⟩ := ψ.existsUnique_algHom_of_unitClosedBall hψ
  have hπ_eq (f : Subring.unitClosedBall (IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1))) :
      π f = φ (e.symm f) := by
    simpa only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using hπ_ball f
  have hmap :
      (Subring.unitClosedBall (IsRestricted.subring (R := K) (fun _ : Fin n ↦ 1))).map
          π.toRingHom = φ.range := by
    ext a
    simp only [Subring.mem_map, RingHom.mem_range]
    refine ⟨fun ⟨f, hf, hfa⟩ ↦ ⟨e.symm ⟨f, hf⟩, by
        simpa only [← hfa, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using (hπ_eq ⟨f, hf⟩).symm⟩,
      fun ⟨w, hw⟩ ↦ ⟨e w, (e w).property, by
        simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, e.symm_apply_apply, hw] using
          hπ_eq (e w)⟩⟩
  exact ⟨π, ⟨hπ_eq, hmap⟩, fun π' ⟨hπ', _⟩ ↦ hπ_uniq π' fun f ↦ by
    simpa only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using hπ' f⟩

end IntegerEquiv

section NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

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
