/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.StandardEtale.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.Pair
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.GaussValuation
import TauCeti.Topology.Algebra.IsUniformGroup.Quotient

/-!
# Rational localisations have standard étale presentations

Let `(A, A⁺)` be a complete Hausdorff Tate pair with pseudouniformiser `ϖ`, let
`s₁, …, sₙ, t ∈ A⁺`, and suppose that `ϖ ^ c` is one of the `sᵢ`. Then the completed rational
localisation `(A⟨s/t⟩, A⟨s/t⟩⁺)` has the standard étale presentation with equations
`t Tᵢ - sᵢ`, Jacobian exponent `c * n`, and `Tᵢ ↦ sᵢ / t`.

## Main definitions

* `TauCeti.Huber.StandardEtalePresentation.ofRational`: this presentation.

## Main results

* `TauCeti.Huber.StandardEtalePresentation.ofRational_F`, `ofRational_k`, `ofRational_π_X`: its
  equations, its exponent and the images of the variables.
* `TauCeti.Huber.tateSeries.jacobian_algebraMap_mul_X_sub_algebraMap`: the Jacobian of the
  system `t Tᵢ - sᵢ` is `t ^ n`.

## References

* K. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, §2.4, Lemma 2.4.13(a).
-/

public section

open UniformSpace Topology TauCeti.Localization

namespace TauCeti.Huber

/-- The Jacobian determinant of the linear system `t Tᵢ - sᵢ` in `n` variables is `t ^ n`. -/
theorem tateSeries.jacobian_algebraMap_mul_X_sub_algebraMap {A : Type*} [CommRing A]
    [TopologicalSpace A] [NonarchimedeanRing A] {n : ℕ} (t : A)
    (s : Fin n → A) :
    tateSeries.jacobian (fun i ↦ algebraMap A (tateSeries n A) t * tateSeries.X n A i -
      algebraMap A (tateSeries n A) (s i)) = algebraMap A (tateSeries n A) t ^ n := by
  have hM : tateSeries.jacobianMatrix (fun i ↦ algebraMap A (tateSeries n A) t *
      tateSeries.X n A i - algebraMap A (tateSeries n A) (s i)) =
      Matrix.diagonal fun _ ↦ algebraMap A (tateSeries n A) t := by
    refine Matrix.ext fun i j ↦ ?_
    rw [tateSeries.jacobianMatrix_apply, Matrix.diagonal_apply, ← Algebra.smul_def, map_sub,
      map_smul, tateSeries.pderiv_algebraMap, sub_zero]
    split_ifs with h
    · rw [h, tateSeries.pderiv_X_self, Algebra.algebraMap_eq_smul_one]
    · rw [tateSeries.pderiv_X_of_ne h, smul_zero]
  rw [tateSeries.jacobian_def, hM, Matrix.det_diagonal, Fin.prod_const]

namespace StandardEtalePresentation

open PairOfDefinition

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A]
  (P : PairOfDefinition A) (U : Pair A) (hP : P.ringOfDefinition ≤ U.plus)
  (T : Finset A) (t : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away t S]
  (hden : HasDenominatorPower P T t S) {n : ℕ} (s : Fin n → A) (hs : ∀ i, s i ∈ T)
  (hT : ∀ a ∈ T, a ∈ Set.range s) (hsU : ∀ i, s i ∈ U.plus) (htU : t ∈ U.plus)
  {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {c : ℕ} {i₀ : Fin n} (hc : s i₀ = ϖ ^ c)

/-- **The standard étale presentation of a rational localisation** `A⟨s/t⟩`: the equations are
`t Tᵢ - sᵢ`, the Jacobian exponent is `c * n` where `ϖ ^ c` is one of the numerators, and the
presenting map sends `Tᵢ` to `sᵢ / t`. -/
noncomputable def ofRational :
    letI := locUniformSpace P T t S hden
    letI := isUniformAddGroup_locUniformSpace P T t S hden
    letI := isTopologicalRing_locUniformSpace P T t S hden
    letI := isHuberRing_completion_locTopology P T t S hden
    letI := uniformContinuousConstSMul_of_continuousConstSMul A S
    StandardEtalePresentation U ϖ (rationalLocalizationPair P U hP T t S hden) := by
  let _ := locUniformSpace P T t S hden
  have _ := isUniformAddGroup_locUniformSpace P T t S hden
  have _ := isTopologicalRing_locUniformSpace P T t S hden
  have _ := isHuberRing_completion_locTopology P T t S hden
  have _ := uniformContinuousConstSMul_of_continuousConstSMul A S
  let V := rationalLocalizationPair P U hP T t S hden
  let φ := toCompletionLoc P T t S hden
  -- the fractions `sᵢ / t` in the plus ring, and the evaluation map `Tᵢ ↦ sᵢ / t`
  let q : Fin n → V.plus := fun i ↦ ⟨((divBy (s i) t : S) : Completion S), by
    simpa [V] using divBy_mem_completedPlusSubring P U.plus T t S hden (hs i)⟩
  let z := tateSeriesPair.evalHom (toCompletionLocHom P U hP T t S hden) q
  let π := z.toRingHom
  have hπ : Continuous π := z.continuous_toRingHom
  have hC : ∀ a, π (algebraMap A (tateSeries n A) a) = φ a := fun a ↦ by
    simp [π, z, φ, tateSeriesPair.toRingHom_evalHom, algebraMap_weightedRestrictedSubring,
      coe_weightedC]
  have hX : ∀ i, π (tateSeries.X n A i) = ((divBy (s i) t : S) : Completion S) := fun i ↦ by
    simp [π, z, q, tateSeriesPair.toRingHom_evalHom, tateSeries.X_eq_weightedX, coe_weightedX]
  have hφ : ∀ a, algebraMap A (Completion S) a = φ a := fun a ↦ by
    rw [toCompletionLoc_apply, Completion.algebraMap_def]
  have htφ : φ t * ((divBy (1 : A) t : S) : Completion S) = 1 := by
    rw [toCompletionLoc_apply, ← Completion.coe_mul, algebraMap_mul_divBy, map_one,
      Completion.coe_one]
  have hsφ : ∀ i, φ t * π (tateSeries.X n A i) = φ (s i) := fun i ↦ by
    rw [hX, toCompletionLoc_apply, toCompletionLoc_apply, ← Completion.coe_mul,
      algebraMap_mul_divBy]
  -- the equations and the closed ideal that they generate
  let F : Fin n → tateSeries n A := fun i ↦
    algebraMap A (tateSeries n A) t * tateSeries.X n A i - algebraMap A (tateSeries n A) (s i)
  let I : Ideal (tateSeries n A) := (Ideal.span (Set.range F)).closure
  have hFI : ∀ i, F i ∈ I := fun i ↦ subset_closure (Ideal.subset_span ⟨i, rfl⟩)
  have hIπ : I ≤ RingHom.ker π := by
    have h : Ideal.span (Set.range F) ≤ RingHom.ker π := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change π (algebraMap A (tateSeries n A) t * tateSeries.X n A i
        - algebraMap A (tateSeries n A) (s i)) = 0
      rw [map_sub, map_mul, hC, hC, hsφ, sub_self])
    exact fun x hx ↦ closure_minimal h (isClosed_singleton.preimage hπ) hx
  -- the model quotient `Q = A⟨T⟩ / I` and the inverse map `A⟨s/t⟩ → Q`
  have : IsClosed (I : Set (tateSeries n A)) := isClosed_closure
  let _ : UniformSpace (tateSeries n A ⧸ I) := IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (tateSeries n A ⧸ I) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (tateSeries n A ⧸ I) :=
    (QuotientRing.isOpenQuotientMap_mk I).completeSpace
  let W := (tateSeriesPair n A U).quotient I
  let m := Ideal.Quotient.mk I
  have hm : Continuous m := continuous_quotient_mk'
  let mC : A →+* tateSeries n A ⧸ I := m.comp (algebraMap A (tateSeries n A))
  have hmC : Continuous mC := by
    refine hm.comp ?_
    rw [algebraMap_weightedRestrictedSubring]
    exact continuous_weightedC isWeightFamily_one_weight
  have hmF : ∀ i, mC t * m (tateSeries.X n A i) = mC (s i) := fun i ↦ by
    have h : m (F i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hFI i)
    simpa [F, mC, map_sub, map_mul, sub_eq_zero] using h
  have hmplus : ∀ f ∈ tateSeriesPlus n A U.plus, m f ∈ W.plus := fun f hf ↦ by
    have h := Pair.Hom.map_mem_plus ((tateSeriesPair n A U).quotientHom I) f
      (by simpa only [Pair.weighted_plus_one_weight] using hf)
    simpa only [Pair.Hom.toRingHom_quotientHom] using h
  have hunit : IsUnit (mC t) := by
    have hu : IsUnit (mC (ϖ ^ c)) := (hϖ.isUnit.pow c).map mC
    rw [← hc, ← hmF i₀] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hpow : ∀ a ∈ T, IsPowerBounded (mC a * ↑hunit.unit⁻¹) := fun a ha ↦ by
    obtain ⟨i, rfl⟩ := hT a ha
    have h : mC (s i) * ↑hunit.unit⁻¹ = m (tateSeries.X n A i) := by
      rw [← hmF i, mul_comm (mC t), mul_assoc, hunit.mul_val_inv, mul_one]
    rw [h]
    exact W.isRingOfIntegralElements.isPowerBounded_of_mem
      (hmplus _ (tateSeries.X_mem_tateSeriesPlus U.plus i))
  have hex := existsUnique_continuous_ringHom_completion_locTopology P T t S hden
    hmC.continuousAt hunit hpow
  let ψ := hex.choose
  have hψ : Continuous ψ := hex.choose_spec.1.1
  have hψφ : ψ.comp φ = mC := hex.choose_spec.1.2
  have hψC : ∀ a, ψ (φ a) = mC a := fun a ↦ RingHom.congr_fun hψφ a
  have hψπ : ψ.comp π = m := by
    refine weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight
      (hψ.comp hπ) hm (fun a ↦ ?_) fun i ↦ ?_
    · rw [← algebraMap_weightedRestrictedSubring, RingHom.comp_apply, hC, hψC]
      rfl
    · rw [← tateSeries.X_eq_weightedX, RingHom.comp_apply]
      apply hunit.mul_left_cancel
      rw [← hψC t, ← map_mul, hsφ, hψC, hψC, hmF]
  let π' : tateSeries n A ⧸ I →+* Completion S := Ideal.Quotient.lift I π fun x hx ↦ hIπ hx
  have hπ' : Continuous π' :=
    (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap.continuous_iff.mpr hπ
  have hπ'ψ : π'.comp ψ = RingHom.id _ := by
    refine eq_id_of_comp_toCompletionLoc_eq_self P T t S hden _ (hπ'.comp hψ) ?_
    refine RingHom.ext fun a ↦ ?_
    change π' (ψ (φ a)) = φ a
    rw [hψC]
    exact hC a
  have hψπ' : ψ.comp π' = RingHom.id _ :=
    Ideal.Quotient.ringHom_ext hψπ
  let e : (tateSeries n A ⧸ I) ≃ₜ Completion S :=
    { toFun := π'
      invFun := ψ
      left_inv := RingHom.congr_fun hψπ'
      right_inv := RingHom.congr_fun hπ'ψ
      continuous_toFun := hπ'
      continuous_invFun := hψ }
  have hker : RingHom.ker π = I := by
    refine le_antisymm (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_) hIπ
    change m x = 0
    rw [← hψπ, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  -- `ψ` sends the plus ring of the localisation into the plus ring of the quotient
  have hψplus : V.plus ≤ W.plus.comap ψ := by
    intro x hx
    have hclosed : IsClosed (W.plus.comap ψ : Set (Completion S)) :=
      (W.plus.toAddSubgroup.isClosed_of_isOpen W.isRingOfIntegralElements.isOpen).preimage hψ
    let R := Algebra.adjoin U.plus (Set.range fun a : T ↦ (divBy (a : A) t : S))
    let g : S →+* tateSeries n A ⧸ I := ψ.comp Completion.coeRingHom
    have hR : R.toSubring ≤ W.plus.comap g := by
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro _ (⟨r, rfl⟩ | ⟨⟨a, ha⟩, rfl⟩)
      · have h : ψ ((algebraMap A S (r : A) : S) : Completion S) = mC r := by
          rw [← toCompletionLoc_apply P T t S hden]
          exact hψC r
        change ψ ((algebraMap A S (r : A) : S) : Completion S) ∈ W.plus
        rw [h]
        refine hmplus _ ?_
        rw [algebraMap_weightedRestrictedSubring]
        exact (weightedC_mem_weightedSubring _).mpr r.property
      · obtain ⟨i, rfl⟩ := hT a ha
        change ψ ((divBy (s i) t : S) : Completion S) ∈ W.plus
        rw [← hX, ← RingHom.comp_apply, hψπ]
        exact hmplus _ (tateSeries.X_mem_tateSeriesPlus U.plus i)
    rw [rationalLocalizationPair_plus, ← SetLike.mem_coe, coe_completedPlusSubring] at hx
    refine closure_minimal ?_ hclosed hx
    rintro _ ⟨y, hy, rfl⟩
    let f : R →+* W.plus := (g.comp R.val.toRingHom).codRestrict W.plus fun r ↦ hR r.property
    have h : IsIntegral W.plus (g y) := IsIntegral.map_of_comp_eq f g (RingHom.ext fun _ ↦ rfl) hy
    have := W.isRingOfIntegralElements.isIntegrallyClosedIn
    obtain ⟨w, hw⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h
    change g y ∈ W.plus
    exact hw ▸ w.property
  exact
    { isPseudoUniformizer := hϖ
      N := n
      F := F
      F_mem_plus := fun i ↦ by
        refine sub_mem (mul_mem ?_ (tateSeries.X_mem_tateSeriesPlus U.plus i)) ?_
        · rw [algebraMap_weightedRestrictedSubring]
          exact (weightedC_mem_weightedSubring _).mpr htU
        · rw [algebraMap_weightedRestrictedSubring]
          exact (weightedC_mem_weightedSubring _).mpr (hsU i)
      k := c * n
      π := { π with commutes' := fun a ↦ (hC a).trans (hφ a).symm }
      isQuotientMap_π := e.isQuotientMap.comp
        (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap
      ker_π := hker
      mem_plus_iff := fun x ↦ by
        let R := (tateSeriesPlus n A U.plus).map π
        constructor
        · intro hx
          have h : ψ x ∈ W.plus := hψplus hx
          rw [Pair.quotient_plus, Pair.weighted_plus_one_weight] at h
          let f : (tateSeriesPlus n A U.plus).map m →+* R :=
            (π'.comp ((tateSeriesPlus n A U.plus).map m).subtype).codRestrict R fun y ↦ by
              obtain ⟨_, g, hg, rfl⟩ := y
              exact ⟨g, hg, rfl⟩
          have hR : IsIntegral R (π' (ψ x)) :=
            IsIntegral.map_of_comp_eq f π' (RingHom.ext fun _ ↦ rfl) h
          rwa [show π' (ψ x) = x from RingHom.congr_fun hπ'ψ x] at hR
        · intro hx
          have hR : ∀ r : R, (r : Completion S) ∈ V.plus := by
            rintro ⟨_, f, hf, rfl⟩
            exact z.map_mem_plus f (by
              simpa only [Pair.weighted_plus_one_weight] using
                (show f ∈ tateSeriesPlus n A U.plus from hf))
          have h : IsIntegral V.plus x :=
            IsIntegral.map_of_comp_eq (R.subtype.codRestrict V.plus hR) (RingHom.id _)
              (RingHom.ext fun _ ↦ rfl) hx
          have := V.isRingOfIntegralElements.isIntegrallyClosedIn
          obtain ⟨w, hw⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp h
          exact hw ▸ w.property
      exists_unit_π_jacobian := by
        have htu : IsUnit (φ t) := IsUnit.of_mul_eq_one _ htφ
        refine ⟨htu.unit ^ n, ?_, ?_⟩
        · change _ = π (tateSeries.jacobian F)
          rw [tateSeries.jacobian_algebraMap_mul_X_sub_algebraMap, map_pow, hC,
            Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        · have h : algebraMap A (Completion S) (ϖ ^ (c * n)) * ↑(htu.unit ^ n)⁻¹
              = π (tateSeries.X n A i₀) ^ n := by
            rw [← inv_pow, pow_mul, map_pow, ← hc, hφ, ← hsφ i₀, mul_pow,
              Units.val_pow_eq_pow_val, mul_comm (φ t ^ n), mul_assoc, ← mul_pow,
              IsUnit.mul_val_inv, one_pow, mul_one]
          rw [h, hX]
          exact pow_mem (q i₀).property n }

@[simp]
theorem ofRational_N :
    letI := locUniformSpace P T t S hden
    letI := isUniformAddGroup_locUniformSpace P T t S hden
    letI := isTopologicalRing_locUniformSpace P T t S hden
    letI := isHuberRing_completion_locTopology P T t S hden
    letI := uniformContinuousConstSMul_of_continuousConstSMul A S
    (ofRational P U hP T t S hden s hs hT hsU htU hϖ hc).N = n := (rfl)

@[simp]
theorem ofRational_k :
    letI := locUniformSpace P T t S hden
    letI := isUniformAddGroup_locUniformSpace P T t S hden
    letI := isTopologicalRing_locUniformSpace P T t S hden
    letI := isHuberRing_completion_locTopology P T t S hden
    letI := uniformContinuousConstSMul_of_continuousConstSMul A S
    (ofRational P U hP T t S hden s hs hT hsU htU hϖ hc).k = c * n := (rfl)

/-- The defining equations of `ofRational` are `t Tᵢ - sᵢ` (transported along
`ofRational_N`). -/
@[simp]
theorem ofRational_F :
    letI := locUniformSpace P T t S hden
    letI := isUniformAddGroup_locUniformSpace P T t S hden
    letI := isTopologicalRing_locUniformSpace P T t S hden
    letI := isHuberRing_completion_locTopology P T t S hden
    letI := uniformContinuousConstSMul_of_continuousConstSMul A S
    cast (congrArg (fun m ↦ Fin m → tateSeries m A)
        (ofRational_N P U hP T t S hden s hs hT hsU htU hϖ hc))
      (ofRational P U hP T t S hden s hs hT hsU htU hϖ hc).F =
      fun i ↦ algebraMap A (tateSeries n A) t * tateSeries.X n A i -
        algebraMap A (tateSeries n A) (s i) := (rfl)

/-- The presenting map of `ofRational` sends `Tᵢ` to `sᵢ / t` (transported along
`ofRational_N`). -/
@[simp]
theorem ofRational_π_X (i : Fin n) :
    letI := locUniformSpace P T t S hden
    letI := isUniformAddGroup_locUniformSpace P T t S hden
    letI := isTopologicalRing_locUniformSpace P T t S hden
    letI := isHuberRing_completion_locTopology P T t S hden
    letI := uniformContinuousConstSMul_of_continuousConstSMul A S
    (ofRational P U hP T t S hden s hs hT hsU htU hϖ hc).π
      (cast (congrArg (tateSeries · A)
        (ofRational_N P U hP T t S hden s hs hT hsU htU hϖ hc).symm)
        (tateSeries.X n A i)) = ((divBy (s i) t : S) : Completion S) := by
  let _ := locUniformSpace P T t S hden
  have _ := isUniformAddGroup_locUniformSpace P T t S hden
  have _ := isTopologicalRing_locUniformSpace P T t S hden
  have _ := isHuberRing_completion_locTopology P T t S hden
  have _ := uniformContinuousConstSMul_of_continuousConstSMul A S
  let V := rationalLocalizationPair P U hP T t S hden
  let q : Fin n → V.plus := fun i ↦ ⟨((divBy (s i) t : S) : Completion S), by
    simpa [V] using divBy_mem_completedPlusSubring P U.plus T t S hden (hs i)⟩
  have h : (tateSeriesPair.evalHom (toCompletionLocHom P U hP T t S hden) q).toRingHom
      (tateSeries.X n A i) = ((divBy (s i) t : S) : Completion S) := by
    simp [q, tateSeriesPair.toRingHom_evalHom, tateSeries.X_eq_weightedX, coe_weightedX]
  exact h

end TauCeti.Huber.StandardEtalePresentation
