/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.StandardEtale.Basic
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Split

import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.GaussValuation
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Eval

/-!
# Composites of standard étale presentations

Let `(A, A⁺)` be a complete Hausdorff Tate pair. If `(C, C⁺)` has a standard étale presentation over
`(A, A⁺)` for the pseudouniformiser `ϖ` and `(D, D⁺)` has one over `(C, C⁺)` for the image
`algebraMap A C ϖ` of the same pseudouniformiser, then `(D, D⁺)` has one over `(A, A⁺)` for `ϖ`.

A presentation `P` of `(C, C⁺)` in `N` variables induces an open quotient map
`A⟨X₁, …, X_N, Y₁, …, Y_M⟩ → C⟨Y₁, …, Y_M⟩`. Its values on series with coefficients in `A⁺` are the
series with coefficients in the open subring `S = π(A⁺⟨X⟩)` of `C`. The equations over `C` need not
have coefficients in `S`, but multiples of them by powers of the pseudouniformiser do. These have
integral lifts, which together with the equations of `P` present `(D, D⁺)`.

## Main definitions

* `TauCeti.Huber.StandardEtalePresentation.tateSeriesHom`: the map
  `A⟨X₁, …, X_N, Y₁, …, Y_M⟩ → C⟨Y₁, …, Y_M⟩` induced by a presentation of `(C, C⁺)`.

## Main results

* `TauCeti.Huber.StandardEtalePresentation.isOpenQuotientMap_tateSeriesHom`,
  `TauCeti.Huber.StandardEtalePresentation.ker_tateSeriesHom` and
  `TauCeti.Huber.StandardEtalePresentation.map_tateSeriesHom_tateSeriesPlus`: it is an open quotient
  map, with its kernel and the image of the series with coefficients in `A⁺`.
* `TauCeti.Huber.StandardEtalePresentation.nonempty_of_comp`: composites of standard étale
  presentations, the second one for the image of the pseudouniformiser of the first one.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Vieweg (1996), §1.7.
* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, §6 (proof of Proposition 6.4).
-/

public section

open Filter Topology

namespace TauCeti.Huber.StandardEtalePresentation

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A] {Aplus : Pair A} {ϖ : A}

section TateSeriesHom

variable {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [Algebra A C] {Cplus : Pair C} (P : StandardEtalePresentation Aplus ϖ Cplus) (M : ℕ)

/-- The continuity of `π` as a ring homomorphism. The lemmas about `tateSeries.mapRingHom` rewrite
only with the statement for this coercion, and not with `P.continuous_π`. -/
private theorem continuous_coe_π : Continuous (P.π : tateSeries P.N A →+* C) := by
  rw [RingHom.coe_coe]
  exact P.continuous_π

/-- The image `π(A⁺⟨X⟩)` of the series with coefficients in `A⁺` is an open subring of `C`. -/
theorem isOpen_map_π_tateSeriesPlus :
    IsOpen ((tateSeriesPlus P.N A Aplus.plus).map (P.π : tateSeries P.N A →+* C) : Set C) := by
  rw [Subring.coe_map]
  exact P.isOpenQuotientMap_π.isOpenMap _
    (isOpen_weightedSubring _ Aplus.isRingOfIntegralElements.isOpen)

/-- The map `A⟨X₁, …, X_N, Y₁, …, Y_M⟩ → C⟨Y₁, …, Y_M⟩` that a presentation `π : A⟨X⟩ → C` induces
on the coefficients of the monomials in `Y`. -/
noncomputable def tateSeriesHom : tateSeries (P.N + M) A →+* tateSeries M C :=
  (tateSeries.mapRingHom (φ := (P.π : tateSeries P.N A →+* C)) P.continuous_coe_π).comp
    ((tateSeries.splitRingEquiv : tateSeries (P.N + M) A ≃+* _) : _ →+* _)

private theorem tateSeriesHom_apply (f : tateSeries (P.N + M) A) :
    P.tateSeriesHom M f = tateSeries.mapRingHom (φ := (P.π : tateSeries P.N A →+* C))
      P.continuous_coe_π (tateSeries.splitRingEquiv f) :=
  rfl

/-- The coefficients of the induced map: `π` applied to the coefficients in `A⟨X⟩`. -/
@[simp]
theorem coeff_tateSeriesHom (f : tateSeries (P.N + M) A) (ν : Fin M →₀ ℕ) :
    MvPowerSeries.coeff ν (P.tateSeriesHom M f : MvPowerSeries (Fin M) C) =
      P.π (MvPowerSeries.coeff ν (tateSeries.splitRingEquiv f :
        MvPowerSeries (Fin M) (tateSeries P.N A))) := by
  rw [tateSeriesHom_apply, tateSeries.coe_mapRingHom, MvPowerSeries.coeff_map,
    RingHom.coe_coe]

/-- On series in `X` alone the induced map is `π`, followed by the inclusion of the constants. -/
@[simp]
theorem tateSeriesHom_renameAlgHom_castAddEmb (f : tateSeries P.N A) :
    P.tateSeriesHom M (tateSeries.renameAlgHom (Fin.castAddEmb M) f) =
      algebraMap C (tateSeries M C) (P.π f) := by
  rw [tateSeriesHom_apply, tateSeries.splitRingEquiv_renameAlgHom_castAddEmb,
    tateSeries.mapRingHom_algebraMap, RingHom.coe_coe]

/-- The induced map sends constants to constants. -/
theorem tateSeriesHom_algebraMap (a : A) :
    P.tateSeriesHom M (algebraMap A (tateSeries (P.N + M) A) a) =
      algebraMap C (tateSeries M C) (algebraMap A C a) := by
  rw [← AlgHom.commutes (tateSeries.renameAlgHom (Fin.castAddEmb M)) a,
    tateSeriesHom_renameAlgHom_castAddEmb, AlgHom.commutes]

/-- The induced map sends a constant series at `a` to the constant series at the image of `a`. -/
@[simp]
theorem tateSeriesHom_weightedC (a : A) :
    P.tateSeriesHom M (weightedC (fun _ : Fin (P.N + M) ↦ ({1} : Set A))
        isWeightFamily_one_weight a) =
      weightedC (fun _ : Fin M ↦ ({1} : Set C)) isWeightFamily_one_weight (algebraMap A C a) := by
  simpa only [algebraMap_weightedRestrictedSubring] using P.tateSeriesHom_algebraMap M a

/-- The induced map sends a variable `Xᵢ` to the constant series at `π(Xᵢ)`. -/
@[simp]
theorem tateSeriesHom_X_castAdd (i : Fin P.N) :
    P.tateSeriesHom M (tateSeries.X (P.N + M) A (Fin.castAdd M i)) =
      algebraMap C (tateSeries M C) (P.π (tateSeries.X P.N A i)) := by
  rw [tateSeriesHom_apply, tateSeries.splitRingEquiv_X_castAdd, tateSeries.mapRingHom_algebraMap,
    RingHom.coe_coe]

/-- The induced map sends a variable `Yⱼ` to `Yⱼ`. -/
@[simp]
theorem tateSeriesHom_X_natAdd (j : Fin M) :
    P.tateSeriesHom M (tateSeries.X (P.N + M) A (Fin.natAdd P.N j)) = tateSeries.X M C j := by
  rw [tateSeriesHom_apply, tateSeries.splitRingEquiv_X_natAdd, tateSeries.mapRingHom_X]

/-- The induced map commutes with the partial derivatives in the variables `Y`. -/
theorem tateSeriesHom_pderiv_natAdd (j : Fin M) (f : tateSeries (P.N + M) A) :
    P.tateSeriesHom M (tateSeries.pderiv (Fin.natAdd P.N j) f) =
      tateSeries.pderiv j (P.tateSeriesHom M f) := by
  rw [tateSeriesHom_apply, tateSeries.splitRingEquiv_pderiv_natAdd, tateSeriesHom_apply,
    tateSeries.pderiv_mapRingHom]

/-- The induced map is an open quotient map. -/
theorem isOpenQuotientMap_tateSeriesHom : IsOpenQuotientMap (P.tateSeriesHom M) := by
  let e : tateSeries (P.N + M) A ≃ₜ tateSeries M (tateSeries P.N A) :=
    { (tateSeries.splitRingEquiv : tateSeries (P.N + M) A ≃+* _).toEquiv with
      continuous_toFun := tateSeries.continuous_splitRingEquiv
      continuous_invFun := tateSeries.continuous_splitRingEquiv_symm }
  exact (IsOpenQuotientMap.tateSeries_mapRingHom (φ := (P.π : tateSeries P.N A →+* C))
    P.isOpenQuotientMap_π).comp e.isOpenQuotientMap

/-- The induced map carries the series with coefficients in `A⁺` onto the series with coefficients
in `π(A⁺⟨X⟩)`. -/
theorem map_tateSeriesHom_tateSeriesPlus :
    (tateSeriesPlus (P.N + M) A Aplus.plus).map (P.tateSeriesHom M) =
      tateSeriesPlus M C
        ((tateSeriesPlus P.N A Aplus.plus).map (P.π : tateSeries P.N A →+* C)) := by
  rw [tateSeriesHom, ← Subring.map_map, tateSeries.map_splitRingEquiv_tateSeriesPlus]
  exact tateSeries.map_mapRingHom_tateSeriesPlus (φ := (P.π : tateSeries P.N A →+* C))
    P.isOpenQuotientMap_π (isOpen_weightedSubring _ Aplus.isRingOfIntegralElements.isOpen)

/-- The kernel of the induced map is the closure of the ideal of the equations of `P`. -/
theorem ker_tateSeriesHom : RingHom.ker (P.tateSeriesHom M) =
    (Ideal.span (Set.range fun i ↦
      tateSeries.renameAlgHom (Fin.castAddEmb M) (P.F i))).closure := by
  have : T2Space C := P.t2Space
  set I := (Ideal.span (Set.range fun i ↦ tateSeries.renameAlgHom (Fin.castAddEmb M) (P.F i)))
  have hIc : IsClosed (I.closure : Set (tateSeries (P.N + M) A)) := by
    rw [Ideal.coe_closure]
    exact isClosed_closure
  refine le_antisymm (fun f hf ↦ ?_) <|
    Ideal.closure_le_ker_of_continuous (P.isOpenQuotientMap_tateSeriesHom M).continuous <|
      Ideal.span_le.mpr ?_
  · let J : Ideal (tateSeries M (tateSeries P.N A)) := I.closure.comap
      (tateSeries.splitRingEquiv : tateSeries (P.N + M) A ≃+* _).symm.toRingHom
    have hJc : IsClosed (J : Set (tateSeries M (tateSeries P.N A))) :=
      hIc.preimage tateSeries.continuous_splitRingEquiv_symm
    -- Series in `X` that vanish in `C` lie in the closed ideal as constant series.
    have hker : RingHom.ker (P.π : tateSeries P.N A →+* C) ≤
        J.comap (algebraMap (tateSeries P.N A) (tateSeries M (tateSeries P.N A))) := by
      have hcont : Continuous (algebraMap (tateSeries P.N A)
          (tateSeries M (tateSeries P.N A))) := by
        rw [algebraMap_weightedRestrictedSubring]
        exact continuous_weightedC _
      rw [P.ker_π]
      refine Ideal.closure_le_of_isClosed (Ideal.span_le.mpr ?_) (hJc.preimage hcont)
      rintro _ ⟨i, rfl⟩
      have hi : tateSeries.renameAlgHom (Fin.castAddEmb M) (P.F i) ∈ I.closure :=
        subset_closure (Ideal.subset_span ⟨i, rfl⟩)
      rw [← tateSeries.splitRingEquiv_symm_algebraMap] at hi
      exact hi
    have hfJ : tateSeries.splitRingEquiv f ∈ J := by
      refine (tateSeries.hasSum_of_monomials_self (tateSeries.splitRingEquiv f)).mem hJc fun ν ↦
        J.mul_mem_right _ (Ideal.mem_comap.mp (hker ?_))
      have h := congrArg (fun g : tateSeries M C ↦
        MvPowerSeries.coeff ν (g : MvPowerSeries (Fin M) C)) (RingHom.mem_ker.mp hf)
      simpa using h
    simpa [J] using hfJ
  · rintro _ ⟨i, rfl⟩
    simp

/-- The morphism of Huber pairs `(A⟨X, Y⟩, A⁺⟨X, Y⟩) → (C⟨Y⟩, C⁺⟨Y⟩)` induced by a presentation. -/
noncomputable def tateSeriesPairHom :
    Pair.Hom (tateSeriesPair (P.N + M) A Aplus) (tateSeriesPair M C Cplus) where
  toRingHom := P.tateSeriesHom M
  continuous_toRingHom := (P.isOpenQuotientMap_tateSeriesHom M).continuous
  map_mem_plus f hf := by
    rw [Pair.weighted_plus_one_weight] at hf ⊢
    have hπ (a : tateSeries P.N A) (ha : a ∈ tateSeriesPlus P.N A Aplus.plus) :
        (P.π : tateSeries P.N A →+* C) a ∈ Cplus.plus := by
      rw [← P.toPairHom_toRingHom]
      exact P.toPairHom.map_mem_plus a (by rwa [Pair.weighted_plus_one_weight])
    exact tateSeries.mapRingHom_mem_tateSeriesPlus P.continuous_coe_π hπ
      (tateSeries.splitRingEquiv_mem_tateSeriesPlus_iff.mpr hf)

@[simp]
theorem toRingHom_tateSeriesPairHom :
    (P.tateSeriesPairHom M).toRingHom = P.tateSeriesHom M :=
  (rfl)

end TateSeriesHom

section Composite

variable {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C] [T2Space C] [Algebra A C] {Cplus : Pair C}

omit [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
/-- The series over `C` with coefficients in `C⁺` are integral over the image of the series with
coefficients in `A⁺`. -/
theorem isIntegral_of_mem_tateSeriesPlus (P : StandardEtalePresentation Aplus ϖ Cplus) (M : ℕ)
    {g : tateSeries M C} (hg : g ∈ tateSeriesPlus M C Cplus.plus) :
    IsIntegral ((tateSeriesPlus (P.N + M) A Aplus.plus).map (P.tateSeriesHom M)) g := by
  rw [P.map_tateSeriesHom_tateSeriesPlus M]
  set S := (tateSeriesPlus P.N A Aplus.plus).map (P.π : tateSeries P.N A →+* C)
  let R := (integralClosure (tateSeriesPlus M C S) (tateSeries M C)).toSubring
  have hSR : tateSeriesPlus M C S ≤ R := fun x hx ↦
    isIntegral_algebraMap (R := tateSeriesPlus M C S) (x := ⟨x, hx⟩)
  -- `R` contains the open subring of the series with coefficients in `S`, so it is closed.
  have hR : IsClosed (R : Set (tateSeries M C)) :=
    R.toAddSubgroup.isClosed_of_isOpen <| AddSubgroup.isOpen_mono
      (H₁ := (tateSeriesPlus M C S).toAddSubgroup) hSR
        (isOpen_weightedSubring _ P.isOpen_map_π_tateSeriesPlus)
  -- `R` is the subring underlying the subalgebra `integralClosure`.
  have : IsIntegrallyClosedIn R (tateSeries M C) :=
    inferInstanceAs (IsIntegrallyClosedIn
      (integralClosure (tateSeriesPlus M C S) (tateSeries M C)) (tateSeries M C))
  let c : C →+* tateSeries M C := algebraMap C (tateSeries M C)
  let d : S →+* tateSeriesPlus M C S :=
    c.restrict _ _ fun _ ha ↦ algebraMap_mem_tateSeriesPlus_iff.mpr ha
  have hC : ∀ a ∈ Cplus.plus,
      weightedC (fun _ : Fin M ↦ ({1} : Set C)) isWeightFamily_one_weight a ∈ R := fun a ha ↦ by
    have ha' : IsIntegral S a := (P.mem_plus_iff _).mp ha
    have hc : IsIntegral (tateSeriesPlus M C S) (c a) := ha'.map_of_comp_eq d c (by ext; rfl)
    rw [Subalgebra.mem_toSubring, mem_integralClosure_iff]
    simpa only [c, algebraMap_weightedRestrictedSubring] using hc
  refine Cplus.weighted_plus_le isWeightFamily_one_weight hR hC
    (fun _ _ ht ↦ hSR (weightedC_mul_weightedX_mem_weightedSubring ht)) ?_
  rw [Pair.weighted_plus_one_weight]
  exact hg

omit [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
/-- The induced morphism of Huber pairs is a quotient mapping. -/
theorem isQuotientMapping_tateSeriesPairHom (P : StandardEtalePresentation Aplus ϖ Cplus)
    (M : ℕ) : (P.tateSeriesPairHom M).IsQuotientMapping := by
  refine (Pair.Hom.isQuotientMapping_iff_isOpenQuotientMap_and_isIntegral _).mpr
    ⟨P.isOpenQuotientMap_tateSeriesHom M, fun g hg ↦ ?_⟩
  rw [Pair.weighted_plus_one_weight] at hg ⊢
  exact P.isIntegral_of_mem_tateSeriesPlus M hg

variable {D : Type*} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
  [Algebra A D] [Algebra C D] [IsScalarTower A C D] {Dplus : Pair D}

omit [Algebra A D] [IsScalarTower A C D] in
/-- The kernel of the composite map `A⟨X, Y⟩ → C⟨Y⟩ → D` is the closure of the ideal generated by
the equations of `P` and by lifts of multiples of the equations of `Q` by units. -/
private theorem ker_comp_tateSeriesHom (P : StandardEtalePresentation Aplus ϖ Cplus)
    (Q : StandardEtalePresentation Cplus (algebraMap A C ϖ) Dplus) {m : Fin Q.N → ℕ}
    {H : Fin Q.N → tateSeries (P.N + Q.N) A}
    (hH : ∀ j, P.tateSeriesHom Q.N (H j) = algebraMap A C ϖ ^ m j • Q.F j) :
    RingHom.ker ((Q.π : tateSeries Q.N C →+* D).comp (P.tateSeriesHom Q.N)) =
      (Ideal.span (Set.range (Fin.append
        (fun i ↦ tateSeries.renameAlgHom (Fin.castAddEmb Q.N) (P.F i)) H))).closure := by
  set Φ := P.tateSeriesHom Q.N
  have hΦ : IsOpenQuotientMap Φ := P.isOpenQuotientMap_tateSeriesHom Q.N
  set F := Fin.append (fun i ↦ tateSeries.renameAlgHom (Fin.castAddEmb Q.N) (P.F i)) H with hF
  set I := (Ideal.span (Set.range F)).closure with hI
  have hIc : IsClosed (I : Set (tateSeries (P.N + Q.N) A)) := by
    rw [hI, Ideal.coe_closure]
    exact isClosed_closure
  have hFI (l) : F l ∈ I := subset_closure (Ideal.subset_span ⟨l, rfl⟩)
  have hker : RingHom.ker Φ ≤ I := by
    rw [P.ker_tateSeriesHom Q.N]
    refine Ideal.closure_le_of_isClosed ((Ideal.span_mono ?_).trans subset_closure) hIc
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castAdd Q.N i, by simp [hF]⟩
  have hcomap : (I.map Φ).comap Φ = I := by
    rw [Ideal.comap_map_of_surjective _ hΦ.surjective]
    exact sup_eq_left.mpr hker
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · -- The image of `I` is closed, because `I` contains the kernel of the open map `Φ`.
    have hmap : IsClosed (I.map Φ : Set (tateSeries Q.N C)) := by
      rw [← hΦ.isQuotientMap.isClosed_preimage, ← Ideal.coe_comap, hcomap]
      exact hIc
    have hQ : RingHom.ker (Q.π : tateSeries Q.N C →+* D) ≤ I.map Φ := by
      rw [Q.ker_π]
      refine Ideal.closure_le_of_isClosed (Ideal.span_le.mpr ?_) hmap
      rintro _ ⟨j, rfl⟩
      have hj : algebraMap A C ϖ ^ m j • Q.F j ∈ I.map Φ := by
        rw [← hH j]
        exact Ideal.mem_map_of_mem Φ (by simpa [hF] using hFI (Fin.natAdd P.N j))
      rw [Algebra.smul_def] at hj
      exact (Ideal.unit_mul_mem_iff_mem _
        ((Q.isPseudoUniformizer.isUnit.pow _).map (algebraMap C (tateSeries Q.N C)))).mp hj
    rw [← hcomap]
    exact hQ hf
  · have : T2Space D := Q.t2Space
    refine Ideal.closure_le_ker_of_continuous (Q.continuous_π.comp hΦ.continuous)
      (Ideal.span_le.mpr ?_)
    rintro _ ⟨l, rfl⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
    · simp [hF, Φ]
    · simp [hF, hH, Algebra.smul_def]

omit [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
/-- The Jacobian determinant of the equations of `P` and of lifts of multiples of series over `C`
maps to the product of the Jacobian determinants, up to the multiples. -/
private theorem tateSeriesHom_jacobian_append (P : StandardEtalePresentation Aplus ϖ Cplus)
    {M : ℕ} {m : Fin M → ℕ} {H : Fin M → tateSeries (P.N + M) A} (G : Fin M → tateSeries M C)
    (hH : ∀ j, P.tateSeriesHom M (H j) = algebraMap A C ϖ ^ m j • G j) :
    P.tateSeriesHom M (tateSeries.jacobian (Fin.append
        (fun i ↦ tateSeries.renameAlgHom (Fin.castAddEmb M) (P.F i)) H)) =
      algebraMap C (tateSeries M C) (P.π P.jacobian * algebraMap A C ϖ ^ ∑ j, m j) *
        tateSeries.jacobian G := by
  rw [tateSeries.jacobian_append_renameAlgHom, map_mul, tateSeriesHom_renameAlgHom_castAddEmb,
    ← P.jacobian_def, RingHom.map_det, map_mul, mul_assoc, tateSeries.jacobian_def]
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum, map_prod, ← Matrix.det_mul_column]
  congr 1
  ext1 i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    tateSeriesHom_pderiv_natAdd, hH, map_smul, tateSeries.jacobianMatrix_apply]
  exact Algebra.smul_def _ _

/-- The Jacobian determinant of the equations of `P` and of lifts of multiples of the equations of
`Q` maps to a unit of `D`, whose inverse has the bound that a presentation needs. -/
private theorem exists_unit_π_tateSeriesHom_jacobian (P : StandardEtalePresentation Aplus ϖ Cplus)
    (Q : StandardEtalePresentation Cplus (algebraMap A C ϖ) Dplus) {m : Fin Q.N → ℕ}
    {H : Fin Q.N → tateSeries (P.N + Q.N) A}
    (hHm : ∀ j, P.tateSeriesHom Q.N (H j) = algebraMap A C ϖ ^ m j • Q.F j) :
    ∃ w : Dˣ, (w : D) = Q.π (P.tateSeriesHom Q.N (tateSeries.jacobian (Fin.append
        (fun i ↦ tateSeries.renameAlgHom (Fin.castAddEmb Q.N) (P.F i)) H))) ∧
      algebraMap A D (ϖ ^ (P.k + ∑ j, m j + Q.k)) * ↑w⁻¹ ∈ Dplus.plus := by
  obtain ⟨u, hu, huk⟩ := P.exists_unit_π_jacobian
  obtain ⟨v, hv, hvk⟩ := Q.exists_unit_π_jacobian
  obtain ⟨t, ht⟩ := Q.isPseudoUniformizer.isUnit
  refine ⟨Units.map (algebraMap C D : C →* D) (u * t ^ ∑ j, m j) * v, ?_, ?_⟩
  · rw [P.tateSeriesHom_jacobian_append Q.F hHm, map_mul Q.π, AlgHom.commutes,
      P.jacobian_def, ← hu, ← hv]
    simp [ht]
  · have ht0 (n : ℕ) : algebraMap A C ϖ ^ n * (↑t⁻¹ : C) ^ n = 1 := by
      rw [← ht, ← mul_pow, Units.mul_inv, one_pow]
    have ht' := congrArg (algebraMap C D) (ht0 (∑ j, m j))
    have hinv : (↑(Units.map (algebraMap C D : C →* D) (u * t ^ ∑ j, m j) * v)⁻¹ : D) =
        algebraMap C D (↑u⁻¹ * (↑t⁻¹ : C) ^ ∑ j, m j) * ↑v⁻¹ := by
      simp [mul_comm]
    convert mul_mem (Q.algebraMap_mem_plus huk) hvk using 1
    rw [hinv, IsScalarTower.algebraMap_apply A C D]
    simp only [map_mul, map_pow, map_one, pow_add] at ht' ⊢
    linear_combination (algebraMap C D (algebraMap A C ϖ) ^ P.k *
      algebraMap C D (algebraMap A C ϖ) ^ Q.k * algebraMap C D (↑u⁻¹ : C) * (↑v⁻¹ : D)) * ht'

/-- **Composites of standard étale presentations.** If `(C, C⁺)` has a standard étale presentation
over `(A, A⁺)` and `(D, D⁺)` has one over `(C, C⁺)` for the image of the same pseudouniformiser,
then `(D, D⁺)` has a standard étale presentation over `(A, A⁺)`. -/
theorem nonempty_of_comp (P : StandardEtalePresentation Aplus ϖ Cplus)
    (Q : StandardEtalePresentation Cplus (algebraMap A C ϖ) Dplus) :
    Nonempty (StandardEtalePresentation Aplus ϖ Dplus) := by
  have hϖ := Q.isPseudoUniformizer
  -- Lift multiples of the equations over `C` to series with coefficients in `A⁺`.
  have hlift (j : Fin Q.N) : ∃ m : ℕ, ∃ h ∈ tateSeriesPlus (P.N + Q.N) A Aplus.plus,
      P.tateSeriesHom Q.N h = algebraMap A C ϖ ^ m • Q.F j := by
    obtain ⟨m, hm⟩ := exists_pow_smul_mem_tateSeriesPlus P.isOpen_map_π_tateSeriesPlus
      hϖ.isTopologicallyNilpotent (Q.F j)
    rw [← P.map_tateSeriesHom_tateSeriesPlus Q.N] at hm
    exact ⟨m, Subring.mem_map.mp hm⟩
  choose m H hH hHm using hlift
  let F : Fin (P.N + Q.N) → tateSeries (P.N + Q.N) A :=
    Fin.append (fun i ↦ tateSeries.renameAlgHom (Fin.castAddEmb Q.N) (P.F i)) H
  let σ : tateSeries (P.N + Q.N) A →ₐ[A] D :=
    { (Q.π : tateSeries Q.N C →+* D).comp (P.tateSeriesHom Q.N) with
      commutes' := fun a ↦ (congrArg Q.π (P.tateSeriesHom_algebraMap Q.N a)).trans <|
        (Q.π.commutes _).trans (IsScalarTower.algebraMap_apply A C D a).symm }
  have hq : IsOpenQuotientMap σ :=
    Q.isOpenQuotientMap_π.comp (P.isOpenQuotientMap_tateSeriesHom Q.N)
  refine ⟨
    { isPseudoUniformizer := P.isPseudoUniformizer
      N := P.N + Q.N
      F := F
      F_mem_plus := fun l ↦ ?_
      k := P.k + ∑ j, m j + Q.k
      π := σ
      isQuotientMap_π := hq.isQuotientMap
      ker_π := ?_
      mem_plus_iff := fun d ↦ ?_
      exists_unit_π_jacobian := ?_ }⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
    · simpa only [F, Fin.append_left] using
        tateSeries.renameAlgHom_mem_tateSeriesPlus _ (P.F_mem_plus i)
    · simpa only [F, Fin.append_right] using hH j
  · exact P.ker_comp_tateSeriesHom Q hHm
  · have h := (Q.isQuotientMapping.comp (P.isQuotientMapping_tateSeriesPairHom Q.N)).mem_plus_iff
      (b := d)
    rw [Pair.Hom.toRingHom_comp, toPairHom_toRingHom, toRingHom_tateSeriesPairHom,
      Pair.weighted_plus_one_weight] at h
    exact h
  · exact P.exists_unit_π_tateSeriesHom_jacobian Q hHm

end Composite

end TauCeti.Huber.StandardEtalePresentation
