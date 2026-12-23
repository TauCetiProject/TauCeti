/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder
public import TauCeti.RingTheory.ReesAlgebra.FibreCone

import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.ReesAlgebra.AssociatedGraded
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded
import TauCeti.RingTheory.RegularLocalRing.MvPowerSeries

/-!
# The fibre cone of the maximal ideal of a power series ring

For the maximal ideal of a local ring the fibre cone is the ordinary Rees quotient.
In a power series ring over a field the variables form a regular system of parameters,
so the associated graded comparison identifies this fibre cone with a polynomial ring.
In two or more variables the subalgebra from a single variable does not give a finite
extension, since the corresponding principal ideal cannot reduce the maximal ideal.

The parameter count follows the argument in `RingHom.faithfullyFlat_mvPowerSeries_map`.
We combine `TauCeti.IsRegularLocalRing.associatedGradedEquiv` with
`Ideal.ReesQuotient.equivAssociatedGraded` to track the variables through the comparison.
-/

public section

open IsLocalRing Ideal

namespace MvPowerSeries

variable {σ k : Type*} [Field k]

/-- In at least two variables no single variable generates a reduction of the maximal ideal. -/
theorem not_isReductionOf_span_X_maximalIdeal [Nontrivial σ] (i : σ) :
    ¬ (Ideal.span {X i}).IsReductionOf (maximalIdeal (MvPowerSeries σ k)) := by
  classical
  obtain ⟨j, hj⟩ := exists_ne i
  have hjm : X j ∈ maximalIdeal (MvPowerSeries σ k) := by
    simp [maximalIdeal_eq_ker_constantCoeff]
  intro h
  obtain ⟨n, hn⟩ := (isReductionOf_def.mp h).2
  have hd := Ideal.mem_span_singleton.mp (Ideal.mul_le_left (hn (Ideal.pow_mem_pow hjm _)))
  have hz := (X_dvd_iff.mp hd) (Finsupp.single j (n + 1)) (by simp [hj])
  simp [coeff_X_pow] at hz

/-- The subalgebra from the ideal of one variable is generated over the coefficient
field by the class of that variable. -/
theorem fibreConeSubalgebra_span_X (i : σ) :
    ((maximalIdeal (MvPowerSeries σ k)).fibreConeSubalgebra
      (Ideal.span {X i})).restrictScalars k =
    Algebra.adjoin k {((maximalIdeal (MvPowerSeries σ k)).fibreConeDegreeOne
      ⟨X i, by simp [maximalIdeal_eq_ker_constantCoeff]⟩)} := by
  let R := MvPowerSeries σ k
  let F := (maximalIdeal R).FibreCone
  let x : maximalIdeal R := ⟨X i, by simp [R, maximalIdeal_eq_ker_constantCoeff]⟩
  have hgen := Ideal.fibreConeSubalgebra_span (I := maximalIdeal R) {x}
  rw [Set.image_singleton, Set.image_singleton] at hgen
  have hr : Set.range (algebraMap R F) = Set.range (algebraMap k F) := by
    rw [IsScalarTower.algebraMap_eq k R F, RingHom.coe_comp]
    refine Set.Subset.antisymm ?_ (Set.range_comp_subset_range _ _)
    rintro _ ⟨f, rfl⟩
    refine ⟨constantCoeff f, ?_⟩
    rw [Function.comp_apply, ← sub_eq_zero, ← map_sub, ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.mem_map_of_mem
    simp [R, maximalIdeal_eq_ker_constantCoeff, ← c_eq_algebraMap]
  rw [hgen]
  ext y
  rw [Subalgebra.mem_restrictScalars, Algebra.mem_adjoin_iff, Algebra.mem_adjoin_iff, hr]

variable [Finite σ]

/-- The fibre cone of the maximal ideal is not finite over the subalgebra from one variable
when there is at least one other variable. -/
theorem not_finite_fibreCone_span_X [Nontrivial σ] (i : σ) :
    ¬ Module.Finite ((maximalIdeal (MvPowerSeries σ k)).fibreConeSubalgebra (Ideal.span {X i}))
      (maximalIdeal (MvPowerSeries σ k)).FibreCone := by
  have hi : Ideal.span {X i} ≤ maximalIdeal (MvPowerSeries σ k) := by
    simp [maximalIdeal_eq_ker_constantCoeff]
  rw [← isReductionOf_iff_finite_fibreCone (IsNoetherian.noetherian _) hi]
  exact not_isReductionOf_span_X_maximalIdeal i

/-- The polynomial algebra over the coefficient field identifies with the fibre cone of the
maximal ideal, sending each indeterminate to the degree-one class of the same variable. -/
theorem exists_fibreConeEquiv_maximalIdeal (σ k : Type*) [Finite σ] [Field k] :
    ∃ e : MvPolynomial σ k ≃ₐ[k] (maximalIdeal (MvPowerSeries σ k)).FibreCone,
      ∀ i : σ, e (MvPolynomial.X i) =
        (maximalIdeal (MvPowerSeries σ k)).fibreConeDegreeOne
          ⟨X i, by simp [maximalIdeal_eq_ker_constantCoeff]⟩ := by
  let R := MvPowerSeries σ k
  let b := Finite.equivFin σ
  let rs : List R := List.ofFn (X ∘ b.symm)
  have hs : Ideal.ofList rs = maximalIdeal R := by
    rw [Ideal.ofList_ofFn, EquivLike.range_comp, maximalIdeal_eq_span_range_X]
  have hn : rs.length ≤ (maximalIdeal R).spanFinrank := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := MvPowerSeries σ k)
    rw [TauCeti.MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add] at h
    rw [List.length_ofFn]
    exact_mod_cast h.ge
  let u : σ ≃ Fin rs.length := b.trans (finCongr List.length_ofFn.symm)
  let c : k ≃ₐ[k] ResidueField R :=
    AlgEquiv.ofBijective (Algebra.ofId k _) bijective_algebraMap_residueField
  let g := (MvPolynomial.renameEquiv (ResidueField R) u).trans
    (TauCeti.IsRegularLocalRing.associatedGradedEquiv hs hn)
  -- The Rees quotient carries its scalar action through the presentation of the residue
  -- field as R modulo its maximal ideal. Use this action to compose the two comparisons.
  let : Algebra (ResidueField R) (maximalIdeal R).ReesQuotient :=
    (inferInstance : Algebra (R ⧸ maximalIdeal R) (maximalIdeal R).ReesQuotient)
  have : IsScalarTower k (ResidueField R) (maximalIdeal R).ReesQuotient :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e := g.trans (Ideal.ReesQuotient.equivAssociatedGraded (maximalIdeal R)).symm
  refine ⟨(MvPolynomial.mapAlgEquiv σ c).trans (e.restrictScalars k), fun i ↦ ?_⟩
  rw [AlgEquiv.trans_apply, MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_X]
  refine (AlgEquiv.restrictScalars_apply k e _).trans ?_
  -- The two equivalences use the residue field and its quotient presentation respectively.
  unfold e g
  erw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, TauCeti.IsRegularLocalRing.associatedGradedEquiv_X]
  erw [ReesQuotient.equivAssociatedGraded_symm_mk, ReesQuotient.mk_apply, fibreConeDegreeOne_apply]
  apply congrArg (Ideal.Quotient.mk _)
  ext1
  simp [rs, u]

end MvPowerSeries
