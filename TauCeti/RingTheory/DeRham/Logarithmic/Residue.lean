/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Contraction
public import TauCeti.RingTheory.KoszulComplex.Basis
public import TauCeti.RingTheory.DeRham.Logarithmic.Basic

import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Branch residues on affine logarithmic differential forms

In normal crossings coordinates `x : ι → R` with `f = ∏ i ∈ s, x i` and `T = R[1/f]`, choose
an index `k`, an algebra map `π : R →ₐ[A] Q` and a `Q`-algebra `Tk`. For compatibility with
regular pullback in positive degree, we assume the remaining divisor product maps to a unit.
The maps `logFormsCoordinateProjection` and `logFormsCoordinateContraction` depend on the
chosen coordinates. For `k ∈ s`, contraction along the quotient map `R → R/(x k)` gives
the Poincaré residue on the branch.

* `logFormsCoordinateProjection` kills the `k`-th basis one-form and sends the other basis
  one-forms to their images along `π`, with logarithmic factors on `s.erase k`. It extends
  multiplicatively to higher degrees.
* `logFormsCoordinateContraction` extracts the left coefficient of the `k`-th basis one-form.
  It uses `logFormsContractLeft` followed by `logFormsCoordinateProjection`.
* `logFormsCoordinateContractionValue_logFormsWedge` gives the graded product rule,
  including scalar factors.

## Main results

* `coe_logFormsCoordinateProjection_eq_semilinearMap` and
  `coe_logFormsCoordinateContraction_eq_semilinearContraction` express the two maps inside
  the target exterior algebra.
* `logFormsCoordinateContraction_of_coe_eq_logFormsBasisOne_mul` gives the contraction of
  `e_k ∧ β` as `logFormsCoordinateProjection β`.
* `logFormsCoordinateContraction_of_coe_eq_dlogForm_mul_add_degree_zero` and
  `logFormsCoordinateContraction_of_coe_eq_dlogForm_mul_add` give the logarithmic coefficient
  of `dt/t ∧ β + γ` for `t = u · x_k`, `u : Rˣ`, `k ∈ s`, and `π (x_k)` vanishing
  in `Tk`. They require `γ` to have zero contraction and, in positive degree, impose the
  same condition on `β`.
* `logFormsCoordinateProjection_pullbackLogForms_of_D_map_eq_zero` gives agreement with
  regular pullback when the remaining divisor product maps to a unit and the image of
  `π (x k)` in `Tk` has zero differential over `A`.
  `logFormsCoordinateContraction_pullbackLogForms` gives vanishing on regular forms when
  `k ∈ s` and the erased coordinate vanishes in `Tk`.
* `logD_logFormsCoordinateProjection_logFormsBasis` and
  `logD_logFormsCoordinateContraction_logFormsBasis` give closedness on basis forms.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.5) and (3.1.5.2).
* K. Saito, *Theory of logarithmic differential forms and logarithmic vector fields*,
  J. Fac. Sci. Univ. Tokyo Sect. IA Math. 27 (1980), §2 for the residue map.
-/

public section

namespace TauCeti.DeRham

open _root_.KaehlerDifferential _root_.exteriorPower

/-! ### Target generators along an erased divisor -/

section EraseDefs

variable {A R Q Tk : Type*} [CommRing A] [CommRing R] [CommRing Q] [CommRing Tk]
  [Algebra A R] [Algebra A Q] [Algebra Q Tk]
  {ι : Type*} [DecidableEq ι] (x : ι → R) (s : Finset ι) (π : R →ₐ[A] Q) (k : ι)

variable [Algebra A Tk] [IsScalarTower A Q Tk]

private noncomputable def targetOne (i : ι) : Ω[Tk⁄A] :=
  if i = k then 0 else
    logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i • D A Tk (algebraMap Q Tk (π (x i)))

omit [IsScalarTower A Q Tk] in
private theorem targetWedge_eq_smul [LinearOrder ι] {n : ℕ}
    (J : Set.powersetCard ι n) (hkJ : k ∉ J.val) :
    exteriorPower.ιMulti_family Tk n (targetOne (Tk := Tk) x s π k) J =
      (∏ i ∈ J.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i) •
        exteriorPower.ιMulti_family Tk n (fun i ↦ D A Tk (algebraMap Q Tk (π (x i)))) J := by
  rw [← exteriorPower.ιMulti_family_smul, exteriorPower.ιMulti_family, exteriorPower.ιMulti_family]
  congr 1
  funext m
  have hne : Set.powersetCard.ofFinEmbEquiv.symm J m ≠ k := fun h ↦
    hkJ ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J k).mp ⟨m, h⟩)
  simp only [Function.comp_apply, targetOne, ite_eq_right hne]

omit [IsScalarTower A Q Tk] in
private theorem targetWedge_zero [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n)
    (hkJ : k ∈ J.val) : exteriorPower.ιMulti_family Tk n (targetOne (Tk := Tk) x s π k) J = 0 := by
  exact exteriorPower.ιMulti_family_eq_zero_of_mem _ J hkJ (by simp [targetOne])

omit [IsScalarTower A Q Tk] in
private theorem targetWedge_closed [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    d A Tk n (exteriorPower.ιMulti_family Tk n (targetOne (Tk := Tk) x s π k) J) = 0 := by
  by_cases hkJ : k ∈ J.val
  · rw [targetWedge_zero x s π k J hkJ, map_zero]
  · rw [targetWedge_eq_smul x s π k J hkJ]
    exact d_prod_logBasisFactor_smul_ιMulti_family_D (A := A) (T := Tk) (fun i ↦ π (x i))
      (s.erase k) J

private theorem targetBasisForm_mem_logForms [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    exteriorPower.ιMulti_family Tk n (targetOne (Tk := Tk) x s π k) J ∈
      logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n := by
  by_cases hkJ : k ∈ J.val
  · rw [targetWedge_zero x s π k J hkJ]
    exact Submodule.zero_mem _
  · rw [targetWedge_eq_smul x s π k J hkJ]
    exact prod_logBasisFactor_smul_ιMulti_family_D_mem_logForms (A := A) (T := Tk)
      (fun i ↦ π (x i)) (s.erase k) J

private noncomputable def targetBasisForm [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  ⟨_, targetBasisForm_mem_logForms (Tk := Tk) x s π k J⟩

private theorem coe_targetBasisForm [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    (targetBasisForm (Tk := Tk) x s π k J : Forms A Tk n) =
      exteriorPower.ιMulti_family Tk n (targetOne (Tk := Tk) x s π k) J :=
  rfl

private theorem coe_targetBasisForm_of_notMem [LinearOrder ι] {n : ℕ}
    (J : Set.powersetCard ι n) (hkJ : k ∉ J.val) :
    ((targetBasisForm (Tk := Tk) x s π k J : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      (∏ i ∈ J.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i) •
        (List.ofFn fun m ↦ ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
          (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m)))))).prod := by
  simpa only [coe_targetBasisForm, Submodule.coe_smul_of_tower,
    exteriorPower.ιMulti_family_apply_coe,
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, Function.comp_apply] using
    congrArg Subtype.val (targetWedge_eq_smul x s π k J hkJ)

private theorem targetBasisForm_of_mem [LinearOrder ι] {n : ℕ}
    {J : Set.powersetCard ι n} (hkJ : k ∈ J.val) :
    targetBasisForm (Tk := Tk) x s π k J = 0 := by
  apply Subtype.ext
  rw [coe_targetBasisForm, ZeroMemClass.coe_zero]
  exact targetWedge_zero x s π k J hkJ

private theorem logD_targetBasisForm [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n (targetBasisForm (Tk := Tk) x s π k J) = 0 :=
  Subtype.ext <| by
    rw [coe_logD, coe_targetBasisForm, ZeroMemClass.coe_zero]
    exact targetWedge_closed (Tk := Tk) x s π k J

end EraseDefs

/-! ### Coordinate projection and contraction -/

section Core

variable {A R T Q Tk : Type*} [CommRing A] [CommRing R] [CommRing T] [CommRing Q] [CommRing Tk]
  [Algebra A R] [Algebra A T] [Algebra R T] [IsScalarTower A R T]
  [Algebra A Q] [Algebra A Tk] [Algebra Q Tk] [IsScalarTower A Q Tk]
  {ι : Type*} [DecidableEq ι]
  (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R) (s : Finset ι)
  [IsLocalization.Away (∏ i ∈ s, x i) T]
  (hs : ∀ i, D A R (x i) = b i) (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
  (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y)
  (π : R →ₐ[A] Q) (k : ι)

variable (T Tk) in
/-- The semilinear map that assigns each logarithmic one-form its branch coefficient and
restricted one-form for the exterior algebra contraction. -/
noncomputable def logFormsCoordinateContractionCoeffMap :
    logForms A R T (∏ i ∈ s, x i) 1 →ₛₗ[(algebraMap Q Tk).comp (π : R →+* Q)] Tk × Ω[Tk⁄A] :=
  ((logFormsBasisOne T b x s hs hreg hx).semilinearMapEquivFun A
    ((algebraMap Q Tk).comp (π : R →+* Q))).symm
    (fun i ↦ (if i = k then 1 else 0, targetOne (Tk := Tk) x s π k i))

omit [IsScalarTower A Q Tk] in
variable (Tk) in
/-- Evaluation on a logarithmic basis one-form gives its branch indicator and its target
one-form. Both the target form of the branch basis vector and the other branch indicators vanish. -/
@[simp] theorem logFormsCoordinateContractionCoeffMap_logFormsBasisOne (i : ι) :
    logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k
      (logFormsBasisOne T b x s hs hreg hx i) =
      (if i = k then 1 else 0, if i = k then 0 else
        logBasisFactor Tk (fun j ↦ π (x j)) (s.erase k) i •
          D A Tk (algebraMap Q Tk (π (x i)))) := by
  simp only [logFormsCoordinateContractionCoeffMap,
    Module.Basis.semilinearMapEquivFun_symm_apply_basis, targetOne]

variable (T) in
private noncomputable def resRestrictHom :
    ExteriorAlgebra R (logForms A R T (∏ i ∈ s, x i) 1) →+* ExteriorAlgebra Tk Ω[Tk⁄A] :=
  ExteriorAlgebra.semilinearMap
    (LinearMap.snd Tk Tk Ω[Tk⁄A] ∘ₛₗ
      logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k)

omit [IsScalarTower A Q Tk] in
private theorem resRestrictHom_def :
    resRestrictHom T (Tk := Tk) b x s hs hreg hx π k =
      ExteriorAlgebra.semilinearMap
        (LinearMap.snd Tk Tk Ω[Tk⁄A] ∘ₛₗ
      logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k) :=
  rfl

omit [IsScalarTower A Q Tk] in
private theorem resRestrictHom_ι_basisOne (i : ι) :
    resRestrictHom T (Tk := Tk) b x s hs hreg hx π k
      (ExteriorAlgebra.ι R (logFormsBasisOne T b x s hs hreg hx i)) =
      ExteriorAlgebra.ι Tk (targetOne (Tk := Tk) x s π k i) := by
  simp [resRestrictHom_def, ExteriorAlgebra.semilinearMap_ι, targetOne]

private noncomputable def projectionToForms (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) n →ₛₗ[(π : R →+* Q)] Forms A Tk n :=
  let ψ := LinearMap.snd Tk Tk Ω[Tk⁄A] ∘ₛₗ
    logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k
  let e := (exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm
  let F := LinearMap.restrictTargetScalars (π : R →+* Q)
    (fun r z ↦ algebraMap_smul Tk (π r) z) (ExteriorAlgebra.semilinearMapLinear ψ)
  (F.restrict (p := ⋀[R]^n (logForms A R T (∏ i ∈ s, x i) 1))
    (q := (⋀[Tk]^n Ω[Tk⁄A]).restrictScalars Q) (fun z h ↦ by
      dsimp only [F]
      erw [LinearMap.restrictTargetScalars_apply, ExteriorAlgebra.semilinearMapLinear_apply]
      exact ExteriorAlgebra.semilinearMap_mem_exteriorPower (R := R) (R' := Tk)
        (M := logForms A R T (∏ i ∈ s, x i) 1) (M' := Ω[Tk⁄A]) ψ h)).comp e.toLinearMap

private theorem coe_projectionToForms {n : ℕ} (η : logForms A R T (∏ i ∈ s, x i) n) :
    (projectionToForms (Tk := Tk) b x s hs hreg hx π k n η : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      resRestrictHom T (Tk := Tk) b x s hs hreg hx π k
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm η).val := by
  rw [projectionToForms, resRestrictHom_def]
  -- The restricted map uses the target module action through the composite ring homomorphism.
  erw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.restrict_apply]
  dsimp only
  erw [LinearMap.restrictTargetScalars_apply, ExteriorAlgebra.semilinearMapLinear_apply]

private theorem projectionToForms_basis [LinearOrder ι] {n : ℕ} (I : Set.powersetCard ι n) :
    projectionToForms (T := T) (Tk := Tk) b x s hs hreg hx π k n
      (logFormsBasis T b x s hs hreg hx n I) =
        (targetBasisForm (Tk := Tk) x s π k I : Forms A Tk n) := by
  apply Subtype.ext
  rw [coe_projectionToForms, exteriorPowerLogFormsEquiv_symm_logFormsBasis,
    coe_targetBasisForm, resRestrictHom_def, exteriorPower.ιMulti_family_apply_coe,
    exteriorPower.ιMulti_family_apply_coe, ExteriorAlgebra.ιMulti_family,
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.semilinearMap_ιMulti]
  congr 1
  funext i
  simp [Function.comp_def, targetOne]

private theorem projectionToForms_mem {n : ℕ} (η : logForms A R T (∏ i ∈ s, x i) n) :
    projectionToForms (Tk := Tk) b x s hs hreg hx π k n η ∈
      logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let B := logFormsBasis T b x s hs hreg hx n
  let F := projectionToForms (T := T) (Tk := Tk) b x s hs hreg hx π k n
  suffices ⊤ ≤ (logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n).comap F from
    this (Submodule.mem_top : η ∈ (⊤ : Submodule R _))
  rw [← B.span_eq, Submodule.span_le]
  rintro _ ⟨I, rfl⟩
  have he := projectionToForms_basis (T := T) (Tk := Tk) b x s hs hreg hx π k I
  dsimp only [F, B]
  rw [SetLike.mem_coe, Submodule.mem_comap, he]
  exact (targetBasisForm (Tk := Tk) x s π k I).property

variable (Tk) in
/-- The coordinate-dependent projection along `π : R →ₐ[A] Q` that kills the `k`-th
logarithmic basis one-form and sends the others to the corresponding logarithmic forms over `Tk`.
When the remaining divisor maps to a unit and `π (x k)` vanishes in `Tk`, it agrees with
pullback along `π` on regular forms from `R`
(`logFormsCoordinateProjection_pullbackLogForms`). On forms with a pole along the branch,
it depends on `x k`. -/
noncomputable def logFormsCoordinateProjection (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) n →ₛₗ[(π : R →+* Q)]
      logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  (projectionToForms (Tk := Tk) b x s hs hreg hx π k n).codRestrict _
    (projectionToForms_mem b x s hs hreg hx π k)

variable (T) in
/-- Contract a logarithmic form with the coordinate dual to the selected basis one-form. -/
noncomputable def logFormsContractLeft (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) (n + 1) →ₗ[R] logForms A R T (∏ i ∈ s, x i) n :=
  let e := exteriorPowerLogFormsEquiv T b x s hs hreg hx
  let d := (logFormsBasisOne T b x s hs hreg hx).coord k
  (e n).toLinearMap.comp ((TauCeti.koszulDifferential d n).comp
    (e (n + 1)).symm.toLinearMap)

omit [DecidableEq ι] in
/-- The inverse exterior-power comparison intertwines `logFormsContractLeft` with
`CliffordAlgebra.contractLeft` for the selected coordinate functional. -/
theorem coe_exteriorPowerLogFormsEquiv_symm_logFormsContractLeft {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) (n + 1)) :
    ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm
      (logFormsContractLeft T b x s hs hreg hx k n η)).val =
        CliffordAlgebra.contractLeft (Q := 0) ((logFormsBasisOne T b x s hs hreg hx).coord k)
          ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 1)).symm η).val := by
  simp only [logFormsContractLeft, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, TauCeti.coe_koszulDifferential_apply]

variable (Tk) in
/-- The left coefficient of the `k`-th logarithmic basis one-form, mapped along
`π : R →ₐ[A] Q`. When `k ∈ s` and the image of `π (x k)` in `Tk` is zero, the map extracts the
logarithmic coefficient and vanishes on regular forms. -/
noncomputable def logFormsCoordinateContraction (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) (n + 1) →ₛₗ[(π : R →+* Q)]
      logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  (logFormsCoordinateProjection Tk b x s hs hreg hx π k n).comp
    (logFormsContractLeft T b x s hs hreg hx k n)

variable (Tk) in
theorem logFormsCoordinateContraction_def (n : ℕ) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k n =
      (logFormsCoordinateProjection Tk b x s hs hreg hx π k n).comp
        (logFormsContractLeft T b x s hs hreg hx k n) := (rfl)

variable (Tk) in
theorem logFormsCoordinateContraction_apply {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) (n + 1)) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k n α =
      logFormsCoordinateProjection Tk b x s hs hreg hx π k n
        (logFormsContractLeft T b x s hs hreg hx k n α) := (rfl)

variable (T) in
omit [DecidableEq ι] in
/-- The inverse exterior comparison takes contraction to the Koszul differential. -/
@[simp] theorem exteriorPowerLogFormsEquiv_symm_logFormsContractLeft {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) (n + 1)) :
    (exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm
      (logFormsContractLeft T b x s hs hreg hx k n α) =
    TauCeti.koszulDifferential ((logFormsBasisOne T b x s hs hreg hx).coord k) n
      ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 1)).symm α) := by
  simp only [logFormsContractLeft, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

variable (T) in
omit [DecidableEq ι] in
/-- Contracting twice along the same coordinate gives zero. -/
@[simp] theorem logFormsContractLeft_logFormsContractLeft {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) (n + 2)) :
    logFormsContractLeft T b x s hs hreg hx k n
      (logFormsContractLeft T b x s hs hreg hx k (n + 1) α) = 0 := by
  apply (exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm.injective
  simp only [exteriorPowerLogFormsEquiv_symm_logFormsContractLeft,
    TauCeti.koszulDifferential_koszulDifferential, map_zero]

variable (T) in
omit [DecidableEq ι] in
/-- Successive coordinate contractions compose to zero. -/
@[simp] theorem logFormsContractLeft_comp_logFormsContractLeft (n : ℕ) :
    (logFormsContractLeft T b x s hs hreg hx k n).comp
      (logFormsContractLeft T b x s hs hreg hx k (n + 1)) = 0 :=
  LinearMap.ext (logFormsContractLeft_logFormsContractLeft T b x s hs hreg hx k)

variable (Tk) in
/-- `logFormsCoordinateProjection` is induced by the one-form component of
 `logFormsCoordinateContractionCoeffMap`. -/
theorem coe_logFormsCoordinateProjection_eq_semilinearMap {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) n) :
    ((logFormsCoordinateProjection Tk b x s hs hreg hx π k n η : Forms A Tk n) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ExteriorAlgebra.semilinearMap
        (LinearMap.snd Tk Tk Ω[Tk⁄A] ∘ₛₗ
      logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k)
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm η).val := by
  rw [logFormsCoordinateProjection, LinearMap.codRestrict_apply, coe_projectionToForms,
    resRestrictHom_def]

omit [IsScalarTower A Q Tk] in
private theorem resContract_ι_branch_mul
    (z : ExteriorAlgebra R (logForms A R T (∏ i ∈ s, x i) 1)) :
    ExteriorAlgebra.semilinearContraction
      (logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k)
      (ExteriorAlgebra.ι R (logFormsBasisOne T b x s hs hreg hx k) * z) =
      resRestrictHom T (Tk := Tk) b x s hs hreg hx π k z := by
  rw [ExteriorAlgebra.semilinearContraction_ι_mul, resRestrictHom_def]
  simp only [logFormsCoordinateContractionCoeffMap_logFormsBasisOne, ↓reduceIte, map_zero, zero_mul,
    sub_zero,
    one_smul]

omit [IsScalarTower A Q Tk] in
/-- The first coordinate is the scalar extension of the selected basis coefficient. -/
theorem fst_logFormsCoordinateContractionCoeffMap (m : logForms A R T (∏ i ∈ s, x i) 1) :
    (logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k m).1 =
      ((algebraMap Q Tk).comp (π : R →+* Q)) ((logFormsBasisOne T b x s hs hreg hx).coord k m) := by
  let a := (algebraMap Q Tk).comp (π : R →+* Q)
  let B := logFormsBasisOne T b x s hs hreg hx
  have he : LinearMap.fst Tk Tk Ω[Tk⁄A] ∘ₛₗ
      logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k =
      a.toSemilinearMap ∘ₛₗ B.coord k := by
    apply B.ext
    intro i
    simp [B, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  simpa only [LinearMap.comp_apply, LinearMap.fst_apply, RingHom.coe_toSemilinearMap] using
    DFunLike.congr_fun he m

variable (Tk) in
/-- The coordinate contraction agrees with exterior algebra contraction along
`logFormsCoordinateContractionCoeffMap`. -/
theorem coe_logFormsCoordinateContraction_eq_semilinearContraction {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) (n + 1)) :
    ((logFormsCoordinateContraction Tk b x s hs hreg hx π k n η : Forms A Tk n) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ExteriorAlgebra.semilinearContraction
      (logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k)
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 1)).symm η).val := by
  rw [logFormsCoordinateContraction, LinearMap.comp_apply,
    coe_logFormsCoordinateProjection_eq_semilinearMap,
    coe_exteriorPowerLogFormsEquiv_symm_logFormsContractLeft,
    ExteriorAlgebra.semilinearContraction_eq_semilinearMap_contractLeft _ _
      (fst_logFormsCoordinateContractionCoeffMap (T := T) (Tk := Tk) b x s hs hreg hx π k)]

private theorem coe_logFormsCoordinateProjection_logFormsBasisOne (i : ι) :
    ((logFormsCoordinateProjection Tk b x s hs hreg hx π k 1
      (logFormsBasisOne T b x s hs hreg hx i) : Forms A Tk 1) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ExteriorAlgebra.ι Tk (targetOne (Tk := Tk) x s π k i) := by
  rw [coe_logFormsCoordinateProjection_eq_semilinearMap,
    coe_exteriorPowerLogFormsEquiv_symm_one T,
    ← resRestrictHom_def, resRestrictHom_ι_basisOne]

variable (Tk) in
/-- `logFormsCoordinateProjection` annihilates the `k`-th logarithmic basis one-form. -/
@[simp]
theorem logFormsCoordinateProjection_logFormsBasisOne_self :
    logFormsCoordinateProjection Tk b x s hs hreg hx π k 1
      (logFormsBasisOne T b x s hs hreg hx k) = 0 :=
  Subtype.ext <| Subtype.ext <| by
    simp [coe_logFormsCoordinateProjection_logFormsBasisOne, targetOne]

variable (Tk) in
/-- On `dx_j / x_j` for `j ∈ s.erase k`, coordinate projection produces `d(π x_j) / π x_j`. -/
theorem coe_logFormsCoordinateProjection_logFormsBasisOne_of_mem_erase
    {j : ι} (hj : j ∈ s.erase k) (hu : IsUnit (algebraMap Q Tk (π (x j)))) :
    (logFormsCoordinateProjection Tk b x s hs hreg hx π k 1
      (logFormsBasisOne T b x s hs hreg hx j) : Forms A Tk 1) =
      dlogForm A Tk hu.unit :=
  Subtype.ext <| by
    rw [coe_logFormsCoordinateProjection_logFormsBasisOne]
    simp only [targetOne, Finset.ne_of_mem_erase hj, ite_false, logBasisFactor_of_mem _ _ hj,
      Ring.inverse_of_isUnit hu, coe_dlogForm, hu.unit_spec, map_smul]

variable (Tk) in
/-- On `dx_j` for `j ∉ s` and `j ≠ k`, `logFormsCoordinateProjection` produces `d(π x_j)`. -/
@[simp]
theorem coe_logFormsCoordinateProjection_logFormsBasisOne_of_notMem
    {j : ι} (hj : j ∉ s) (hjk : j ≠ k) :
    (logFormsCoordinateProjection Tk b x s hs hreg hx π k 1
      (logFormsBasisOne T b x s hs hreg hx j) : Forms A Tk 1) =
      exteriorPower.ιMulti Tk 1 (fun _ ↦ D A Tk (algebraMap Q Tk (π (x j)))) := by
  have hne : j ∉ s.erase k := fun h ↦ hj (Finset.erase_subset _ _ h)
  apply Subtype.ext
  rw [coe_logFormsCoordinateProjection_logFormsBasisOne]
  simp [targetOne, hjk, logBasisFactor_of_notMem _ _ hne, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_apply]

variable (Tk) in
/-- The second coordinate is the one-form obtained by projecting to the branch. -/
theorem snd_logFormsCoordinateContractionCoeffMap
    (α : logForms A R T (∏ i ∈ s, x i) 1) :
    (logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k α).2 =
      exteriorPower.oneEquiv Tk Ω[Tk⁄A]
        (logFormsCoordinateProjection Tk b x s hs hreg hx π k 1 α).val := by
  apply (exteriorPower.oneEquiv Tk Ω[Tk⁄A]).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [coe_logFormsCoordinateProjection_eq_semilinearMap,
    coe_exteriorPowerLogFormsEquiv_symm_one T, ExteriorAlgebra.semilinearMap_ι]
  simp [oneEquiv_symm_apply, ExteriorAlgebra.ιMulti_apply]

variable (Tk) in
/-- Coordinate projection is multiplicative for the wedge product inside
`ExteriorAlgebra Tk Ω[Tk⁄A]`. -/
@[simp] theorem coe_logFormsCoordinateProjection_logFormsWedge {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) p) (β : logForms A R T (∏ i ∈ s, x i) q) :
    ((logFormsCoordinateProjection Tk b x s hs hreg hx π k (p + q)
        (logFormsWedge T b x s hs hreg hx p q α β) : Forms A Tk (p + q)) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ((logFormsCoordinateProjection Tk b x s hs hreg hx π k p α : Forms A Tk p) :
          ExteriorAlgebra Tk Ω[Tk⁄A]) *
        ((logFormsCoordinateProjection Tk b x s hs hreg hx π k q β : Forms A Tk q) :
          ExteriorAlgebra Tk Ω[Tk⁄A]) := by
  rw [coe_logFormsCoordinateProjection_eq_semilinearMap,
    coe_exteriorPowerLogFormsEquiv_symm_logFormsWedge,
    map_mul, coe_logFormsCoordinateProjection_eq_semilinearMap,
    coe_logFormsCoordinateProjection_eq_semilinearMap]

variable (Tk) in
/-- Coordinate projection preserves the left wedge of a one-form and a form. -/
@[simp] theorem coe_logFormsCoordinateProjection_logFormsWedgeLeft {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) 1) (β : logForms A R T (∏ i ∈ s, x i) n) :
    ((logFormsCoordinateProjection Tk b x s hs hreg hx π k (n + 1)
        (logFormsWedgeLeft T b x s hs hreg hx α n β) : Forms A Tk (n + 1)) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ((logFormsCoordinateProjection Tk b x s hs hreg hx π k 1 α : Forms A Tk 1) :
          ExteriorAlgebra Tk Ω[Tk⁄A]) *
        ((logFormsCoordinateProjection Tk b x s hs hreg hx π k n β : Forms A Tk n) :
          ExteriorAlgebra Tk Ω[Tk⁄A]) := by
  rw [coe_logFormsCoordinateProjection_eq_semilinearMap,
    coe_exteriorPowerLogFormsEquiv_symm_logFormsWedgeLeft, map_mul,
    coe_logFormsCoordinateProjection_eq_semilinearMap,
    coe_logFormsCoordinateProjection_eq_semilinearMap]

variable (Tk) in
/-- A left wedge with the selected logarithmic coordinate projects to zero. -/
@[simp] theorem logFormsCoordinateProjection_logFormsWedgeLeft_logFormsBasisOne {n : ℕ}
    (β : logForms A R T (∏ i ∈ s, x i) n) :
    logFormsCoordinateProjection Tk b x s hs hreg hx π k (n + 1)
      (logFormsWedgeLeft T b x s hs hreg hx (logFormsBasisOne T b x s hs hreg hx k) n β) = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_logFormsCoordinateProjection_logFormsWedgeLeft,
    logFormsCoordinateProjection_logFormsBasisOne_self]
  simp

variable (Tk) in
/-- `logFormsCoordinateContraction` sends the `k`-th logarithmic basis one-form to `1`. -/
@[simp]
theorem zeroEquiv_logFormsCoordinateContraction_logFormsBasisOne_self :
    exteriorPower.zeroEquiv Tk Ω[Tk⁄A]
      (logFormsCoordinateContraction Tk b x s hs hreg hx π k 0
        (logFormsBasisOne T b x s hs hreg hx k)).val = 1 := by
  have hval : (logFormsCoordinateContraction Tk b x s hs hreg hx π k 0
      (logFormsBasisOne T b x s hs hreg hx k)).val = exteriorPower.ιMulti Tk 0 Fin.elim0 :=
    Subtype.ext <| by
      rw [coe_logFormsCoordinateContraction_eq_semilinearContraction,
        coe_exteriorPowerLogFormsEquiv_symm_one T]
      simp [ExteriorAlgebra.semilinearContraction_ι,
        ExteriorAlgebra.ιMulti_apply]
  rw [hval, exteriorPower.zeroEquiv_ιMulti]

variable (Tk) in
/-- `logFormsCoordinateContraction` vanishes on basis one-forms indexed by `j ≠ k`. -/
@[simp]
theorem logFormsCoordinateContraction_logFormsBasisOne_of_ne {j : ι} (hjk : j ≠ k) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k 0
      (logFormsBasisOne T b x s hs hreg hx j) = 0 :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_logFormsCoordinateContraction_eq_semilinearContraction,
      coe_exteriorPowerLogFormsEquiv_symm_one T]
    simp [ExteriorAlgebra.semilinearContraction_ι, hjk]

private theorem logFormsCoordinateProjection_basis_eq [LinearOrder ι]
    {n : ℕ} (I : Set.powersetCard ι n) :
    logFormsCoordinateProjection Tk b x s hs hreg hx π k n (logFormsBasis T b x s hs hreg hx n I) =
      targetBasisForm (Tk := Tk) x s π k I :=
  Subtype.ext <| by
    rw [logFormsCoordinateProjection, LinearMap.codRestrict_apply]
    exact projectionToForms_basis b x s hs hreg hx π k I

variable (Tk) in
/-- Any basis form containing the `k`-th basis one-form vanishes under coordinate projection. -/
@[simp]
theorem logFormsCoordinateProjection_logFormsBasis_of_mem [LinearOrder ι] {n : ℕ}
    {I : Set.powersetCard ι n} (hkI : k ∈ I.val) :
    logFormsCoordinateProjection Tk b x s hs hreg hx π k n
      (logFormsBasis T b x s hs hreg hx n I) = 0 := by
  rw [logFormsCoordinateProjection_basis_eq, targetBasisForm_of_mem _ _ _ _ hkI]

variable (Tk) in
/-- Projection preserves the ordered wedge of coordinates avoiding the branch. -/
theorem logFormsCoordinateProjection_logFormsBasis_of_notMem [LinearOrder ι] {n : ℕ}
    {J : Set.powersetCard ι n} (hkJ : k ∉ J.val) :
    (logFormsCoordinateProjection Tk b x s hs hreg hx π k n
      (logFormsBasis T b x s hs hreg hx n J) : Forms A Tk n) =
      (∏ i ∈ J.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i) •
        exteriorPower.ιMulti_family Tk n (fun i ↦ D A Tk (algebraMap Q Tk (π (x i)))) J := by
  rw [logFormsCoordinateProjection_basis_eq, coe_targetBasisForm, targetWedge_eq_smul _ _ _ _ J hkJ]

variable (Tk) in
/-- The restriction of a basis form avoiding the branch is the ordered product of the
restricted coordinate differentials, with their logarithmic factors. -/
@[simp]
theorem coe_logFormsCoordinateProjection_logFormsBasis_of_notMem [LinearOrder ι] {n : ℕ}
    {J : Set.powersetCard ι n} (hkJ : k ∉ J.val) :
    ((logFormsCoordinateProjection Tk b x s hs hreg hx π k n
      (logFormsBasis T b x s hs hreg hx n J) : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      (∏ i ∈ J.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i) •
        (List.ofFn fun m ↦ ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
          (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m)))))).prod := by
  rw [logFormsCoordinateProjection_basis_eq, coe_targetBasisForm_of_notMem _ _ _ _ J hkJ]

variable (T) in
omit [DecidableEq ι] in
/-- Left contraction removes a chosen coordinate with its exterior sign, or vanishes. -/
theorem logFormsContractLeft_logFormsBasis [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι (n + 1)) :
    letI : DecidableEq ι := LinearOrder.toDecidableEq
    logFormsContractLeft T b x s hs hreg hx k n
        (logFormsBasis T b x s hs hreg hx (n + 1) I) =
        if hkI : k ∈ I.val then TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
          logFormsBasis T b x s hs hreg hx n (Set.powersetCard.eraseOfMem I hkI)
        else 0 := by
      let B := logFormsBasisOne T b x s hs hreg hx
      have hb {m : ℕ} (J : Set.powersetCard ι m) :
          exteriorPowerLogFormsEquiv T b x s hs hreg hx m (B.exteriorPower m J) =
            logFormsBasis T b x s hs hreg hx m J := by
        rw [exteriorPower.basis_apply]
        exact exteriorPowerLogFormsEquiv_ιMulti_family b x s hs hreg hx J
      rw [logFormsContractLeft, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, ← hb I,
        LinearEquiv.symm_apply_apply]
      split_ifs with hkI
      · rw [Module.Basis.koszulDifferential_coord_exteriorPower_basis_of_mem
          (M := logForms A R T (∏ i ∈ s, x i) 1) B hkI, map_zsmul_unit, hb]
      · rw [Module.Basis.koszulDifferential_coord_exteriorPower_basis_of_notMem
          (M := logForms A R T (∏ i ∈ s, x i) 1) B hkI, map_zero]

variable (T) in
omit [DecidableEq ι] in
/-- Contracting a basis vector containing the coordinate erases it with the exterior sign. -/
@[simp] theorem logFormsContractLeft_logFormsBasis_of_mem [LinearOrder ι] {n : ℕ}
    {I : Set.powersetCard ι (n + 1)} (hkI : k ∈ I.val) :
    letI : DecidableEq ι := LinearOrder.toDecidableEq
    logFormsContractLeft T b x s hs hreg hx k n
        (logFormsBasis T b x s hs hreg hx (n + 1) I) =
      TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
        logFormsBasis T b x s hs hreg hx n (Set.powersetCard.eraseOfMem I hkI) := by
  rw [logFormsContractLeft_logFormsBasis, dite_eq_left hkI]

variable (T) in
omit [DecidableEq ι] in
/-- Contraction annihilates basis vectors avoiding the coordinate. -/
@[simp] theorem logFormsContractLeft_logFormsBasis_of_notMem [LinearOrder ι] {n : ℕ}
    {I : Set.powersetCard ι (n + 1)} (hkI : k ∉ I.val) :
    logFormsContractLeft T b x s hs hreg hx k n
      (logFormsBasis T b x s hs hreg hx (n + 1) I) = 0 := by
  rw [logFormsContractLeft_logFormsBasis, dite_eq_right hkI]

variable (T) in
/-- On one-forms, the coordinate contraction recovers the Kronecker delta. -/
theorem zeroEquiv_logFormsContractLeft_logFormsBasisOne (j : ι) :
    exteriorPower.zeroEquiv R _
      ((exteriorPowerLogFormsEquiv T b x s hs hreg hx 0).symm
        (logFormsContractLeft T b x s hs hreg hx k 0 (logFormsBasisOne T b x s hs hreg hx j))) =
      if j = k then 1 else 0 := by
  simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]

variable (T) in
omit [DecidableEq ι] in
/-- Contracting a left wedge with the branch form recovers any form killed by contraction. -/
theorem logFormsContractLeft_logFormsWedgeLeft {n : ℕ}
    (β : logForms A R T (∏ i ∈ s, x i) (n + 1))
    (hβ : logFormsContractLeft T b x s hs hreg hx k n β = 0) :
    logFormsContractLeft T b x s hs hreg hx k (n + 1)
      (logFormsWedgeLeft T b x s hs hreg hx (logFormsBasisOne T b x s hs hreg hx k) (n + 1) β) =
        β := by
  apply (exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 1)).symm.injective
  apply Subtype.ext
  rw [coe_exteriorPowerLogFormsEquiv_symm_logFormsContractLeft,
    coe_exteriorPowerLogFormsEquiv_symm_logFormsWedgeLeft,
    coe_exteriorPowerLogFormsEquiv_symm_one T, CliffordAlgebra.contractLeft_ι_mul,
    ← coe_exteriorPowerLogFormsEquiv_symm_logFormsContractLeft, hβ]
  simp [Module.Basis.coord_apply]

variable (Tk) in
/-- Value of `logFormsCoordinateContraction` on a normal-crossings logarithmic basis vector. -/
theorem logFormsCoordinateContraction_logFormsBasis [LinearOrder ι]
    {n : ℕ} (I : Set.powersetCard ι (n + 1)) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx (n + 1) I) =
      if hkI : k ∈ I.val then
        TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
          logFormsCoordinateProjection Tk b x s hs hreg hx π k n
            (logFormsBasis T b x s hs hreg hx n (Set.powersetCard.eraseOfMem I hkI))
      else 0 :=
  by
    obtain rfl : ‹DecidableEq ι› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
    rw [logFormsCoordinateContraction, LinearMap.comp_apply]
    rw [logFormsContractLeft_logFormsBasis]
    split_ifs
    · exact map_zsmul_unit (logFormsCoordinateProjection (T := T) Tk b x s hs hreg hx π k n) _ _
    · exact map_zero _

variable (Tk) in
/-- On a basis form containing the branch, contraction gives the signed projection
of the basis form with that branch erased. -/
@[simp] theorem logFormsCoordinateContraction_logFormsBasis_of_mem [LinearOrder ι] {n : ℕ}
    {I : Set.powersetCard ι (n + 1)} (hkI : k ∈ I.val) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx (n + 1) I) =
      TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
        logFormsCoordinateProjection Tk b x s hs hreg hx π k n
          (logFormsBasis T b x s hs hreg hx n (Set.powersetCard.eraseOfMem I hkI)) := by
  rw [logFormsCoordinateContraction_logFormsBasis, dite_eq_left hkI]

variable (Tk) in
/-- The contraction of a basis form avoiding the branch is zero. -/
@[simp] theorem logFormsCoordinateContraction_logFormsBasis_of_notMem [LinearOrder ι] {n : ℕ}
    {I : Set.powersetCard ι (n + 1)} (hkI : k ∉ I.val) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k n
      (logFormsBasis T b x s hs hreg hx (n + 1) I) = 0 := by
  rw [logFormsCoordinateContraction_logFormsBasis, dite_eq_right hkI]

variable (Tk) in
/-- Contracting a left wedge by the selected basis one-form projects the other factor. -/
@[simp]
theorem logFormsCoordinateContraction_logFormsWedgeLeft_logFormsBasisOne {n : ℕ}
    (β : logForms A R T (∏ i ∈ s, x i) n) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k n
      (logFormsWedgeLeft T b x s hs hreg hx (logFormsBasisOne T b x s hs hreg hx k) n β) =
        logFormsCoordinateProjection Tk b x s hs hreg hx π k n β := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_logFormsCoordinateContraction_eq_semilinearContraction,
    coe_exteriorPowerLogFormsEquiv_symm_logFormsWedgeLeft,
    coe_exteriorPowerLogFormsEquiv_symm_one T, resContract_ι_branch_mul,
    resRestrictHom_def, coe_logFormsCoordinateProjection_eq_semilinearMap]

variable (Tk) in
/-- `ι_k (e_k ∧ β) = β|_k` for any form factoring as `e_k ∧ β` inside
`ExteriorAlgebra T Ω[T⁄A]`, where `e_k` is the `k`-th logarithmic basis one-form. -/
theorem logFormsCoordinateContraction_of_coe_eq_logFormsBasisOne_mul {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) (n + 1)) (β : logForms A R T (∏ i ∈ s, x i) n)
    (hη : ((η : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
      ((logFormsBasisOne T b x s hs hreg hx k : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A])) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k n η =
      logFormsCoordinateProjection Tk b x s hs hreg hx π k n β := by
  have he : η = logFormsWedgeLeft T b x s hs hreg hx
      (logFormsBasisOne T b x s hs hreg hx k) n β :=
    Subtype.ext <| Subtype.ext <| hη.trans
      (coe_logFormsWedgeLeft b x s hs hreg hx _ β).symm
  rw [he, logFormsCoordinateContraction_logFormsWedgeLeft_logFormsBasisOne]

variable (Tk) in
/-- Coordinate contraction in the target exterior algebra, including degree zero. -/
noncomputable def logFormsCoordinateContractionValue {n : ℕ} :
    logForms A R T (∏ i ∈ s, x i) n →ₛₗ[(π : R →+* Q)] ExteriorAlgebra Tk Ω[Tk⁄A] :=
  let φ := logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k
  let e := (exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm
  (LinearMap.restrictTargetScalars (π : R →+* Q)
    (fun r z ↦ algebraMap_smul Tk (π r) z) (ExteriorAlgebra.semilinearContraction φ)).comp
      ((⋀[R]^n (logForms A R T (∏ i ∈ s, x i) 1)).subtype.comp e.toLinearMap)

variable (Tk) in
theorem logFormsCoordinateContractionValue_apply {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) n) :
    logFormsCoordinateContractionValue Tk b x s hs hreg hx π k α =
      ExteriorAlgebra.semilinearContraction
        (logFormsCoordinateContractionCoeffMap T Tk b x s hs hreg hx π k)
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm α).val := by
  simp only [logFormsCoordinateContractionValue, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearEquiv.coe_toLinearMap]
  erw [LinearMap.restrictTargetScalars_apply]

variable (Tk) in
/-- Coordinate contraction vanishes on scalars. -/
@[simp]
theorem logFormsCoordinateContractionValue_degree_zero
    (α : logForms A R T (∏ i ∈ s, x i) 0) :
    logFormsCoordinateContractionValue Tk b x s hs hreg hx π k α = 0 := by
  rw [logFormsCoordinateContractionValue_apply, exteriorPower.coe_eq_algebraMap_zeroEquiv,
    ExteriorAlgebra.semilinearContraction_algebraMap]

variable (Tk) in
/-- In positive degree the contraction value comes from the logarithmic form. -/
@[simp]
theorem logFormsCoordinateContractionValue_succ {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) (n + 1)) :
    logFormsCoordinateContractionValue Tk b x s hs hreg hx π k α =
      ((logFormsCoordinateContraction Tk b x s hs hreg hx π k n α : Forms A Tk n) :
        ExteriorAlgebra Tk Ω[Tk⁄A]) :=
  (logFormsCoordinateContractionValue_apply Tk b x s hs hreg hx π k α).trans
    ((coe_logFormsCoordinateContraction_eq_semilinearContraction Tk b x s hs hreg hx π k α).symm)

variable (Tk) in
/-- Graded Leibniz rule in the target exterior algebra, including both scalar cases. -/
theorem logFormsCoordinateContractionValue_logFormsWedge {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) p) (β : logForms A R T (∏ i ∈ s, x i) q) :
    logFormsCoordinateContractionValue Tk b x s hs hreg hx π k
        (logFormsWedge T b x s hs hreg hx p q α β) =
      (-1 : ℤ) ^ p • (((logFormsCoordinateProjection Tk b x s hs hreg hx π k p α : Forms A Tk p) :
        ExteriorAlgebra Tk Ω[Tk⁄A]) *
          logFormsCoordinateContractionValue Tk b x s hs hreg hx π k β) +
      logFormsCoordinateContractionValue Tk b x s hs hreg hx π k α *
        ((logFormsCoordinateProjection Tk b x s hs hreg hx π k q β : Forms A Tk q) :
          ExteriorAlgebra Tk Ω[Tk⁄A]) := by
  simp only [logFormsCoordinateContractionValue_apply]
  rw [coe_exteriorPowerLogFormsEquiv_symm_logFormsWedge,
    ExteriorAlgebra.semilinearContraction_mul,
    ← coe_logFormsCoordinateProjection_eq_semilinearMap,
    ← coe_logFormsCoordinateProjection_eq_semilinearMap,
    TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower
      (logFormsCoordinateProjection Tk b x s hs hreg hx π k p α).val.property,
    smul_mul_assoc]
  norm_cast

variable (Tk) in
/-- Graded Leibniz rule for the contraction of two positive-degree forms inside
`ExteriorAlgebra Tk Ω[Tk⁄A]`. -/
theorem coe_logFormsCoordinateContraction_logFormsWedge {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) (p + 1)) (β : logForms A R T (∏ i ∈ s, x i) (q + 1)) :
    ((logFormsCoordinateContraction Tk b x s hs hreg hx π k ((p + 1) + q)
        (logFormsWedge T b x s hs hreg hx (p + 1) (q + 1) α β) :
          Forms A Tk ((p + 1) + q)) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      (-1 : ℤ) ^ (p + 1) •
        (((logFormsCoordinateProjection Tk b x s hs hreg hx π k (p + 1) α : Forms A Tk (p + 1)) :
            ExteriorAlgebra Tk Ω[Tk⁄A]) *
          ((logFormsCoordinateContraction Tk b x s hs hreg hx π k q β : Forms A Tk q) :
            ExteriorAlgebra Tk Ω[Tk⁄A])) +
        ((logFormsCoordinateContraction Tk b x s hs hreg hx π k p α : Forms A Tk p) :
            ExteriorAlgebra Tk Ω[Tk⁄A]) *
          ((logFormsCoordinateProjection Tk b x s hs hreg hx π k (q + 1) β : Forms A Tk (q + 1)) :
            ExteriorAlgebra Tk Ω[Tk⁄A]) := by
  have h := logFormsCoordinateContractionValue_logFormsWedge Tk b x s hs hreg hx π k α β
  simp only [logFormsCoordinateContractionValue_succ] at h
  exact h

variable (Tk) in
/-- `ι_k (α ∧ e_k) = (-1)^p • α|_k` for the `k`-th logarithmic basis one-form `e_k`. -/
@[simp]
theorem logFormsCoordinateContraction_logFormsWedge_logFormsBasisOne_right (p : ℕ)
    (α : logForms A R T (∏ i ∈ s, x i) p) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k p
      (logFormsWedge T b x s hs hreg hx p 1 α (logFormsBasisOne T b x s hs hreg hx k)) =
      (-1 : ℤ) ^ p • logFormsCoordinateProjection Tk b x s hs hreg hx π k p α :=
  Subtype.ext <| Subtype.ext <| by
    have h := logFormsCoordinateContractionValue_logFormsWedge Tk b x s hs hreg hx π k α
      (logFormsBasisOne T b x s hs hreg hx k)
    simp only [logFormsCoordinateContractionValue_succ] at h
    refine h.trans ?_
    rw [logFormsCoordinateProjection_logFormsBasisOne_self, Submodule.coe_zero, Submodule.coe_zero,
      mul_zero,
      add_zero, exteriorPower.coe_eq_algebraMap_zeroEquiv,
      zeroEquiv_logFormsCoordinateContraction_logFormsBasisOne_self, map_one, mul_one]
    simp only [Submodule.coe_smul_of_tower]

variable (Tk) in
/-- `logD` vanishes on the `logFormsCoordinateProjection` image of every basis form. -/
@[simp]
theorem logD_logFormsCoordinateProjection_logFormsBasis [LinearOrder ι]
    {n : ℕ} (I : Set.powersetCard ι n) :
    logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n
      (logFormsCoordinateProjection Tk b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx n I)) = 0 := by
  rw [logFormsCoordinateProjection_basis_eq, logD_targetBasisForm]

variable (Tk) in
/-- `logD` vanishes on the `logFormsCoordinateContraction` image of every basis form. -/
@[simp]
theorem logD_logFormsCoordinateContraction_logFormsBasis [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι (n + 1)) :
    logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n
      (logFormsCoordinateContraction Tk b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx (n + 1) I)) = 0 := by
  by_cases hkI : k ∈ I.val
  · rw [logFormsCoordinateContraction_logFormsBasis_of_mem Tk b x s hs hreg hx π k hkI,
      Units.smul_def,
      map_zsmul (logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n),
      logD_logFormsCoordinateProjection_logFormsBasis, smul_zero]
  · rw [logFormsCoordinateContraction_logFormsBasis_of_notMem Tk b x s hs hreg hx π k hkI, map_zero]

/-! ### Compatibility with pullback and branch equations -/

omit [DecidableEq ι] in
include hs in
private theorem pullback_pullback_basis [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι n) :
    pullback (IsScalarTower.toAlgHom A Q Tk) n (pullback π n (b.exteriorPower n I)) =
      exteriorPower.ιMulti_family Tk n (fun i ↦ D A Tk (algebraMap Q Tk (π (x i)))) I := by
  simp only [exteriorPower.basis_apply, pullback_ιMulti_family, Function.comp_def, ← hs,
    mapSemilinear_D, IsScalarTower.coe_toAlgHom']

-- Away from the erased coordinate, the regular coordinate product cancels the logarithmic
-- factors exactly on the intersection with the remaining divisor.
private theorem coe_logFormsCoordinateProjection_pullbackLogForms_basis_of_notMem [LinearOrder ι]
    {n : ℕ}
    (hu : 0 < n → IsUnit (algebraMap Q Tk (∏ j ∈ s.erase k, π (x j))))
    (I : Set.powersetCard ι n) (hkI : k ∉ I.val) :
    (logFormsCoordinateProjection Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) n (b.exteriorPower n I))).val =
      pullback (IsScalarTower.toAlgHom A Q Tk) n (pullback π n (b.exteriorPower n I)) := by
  obtain rfl : ‹DecidableEq ι› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have hinter : I.val ∩ s = I.val ∩ s.erase k := by
    rw [← Finset.erase_inter_comm, Finset.erase_eq_of_notMem hkI]
  have hcancel : algebraMap Q Tk (π (∏ i ∈ I.val ∩ s, x i)) *
      ∏ i ∈ I.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i = 1 := by
    rw [hinter, map_prod]
    apply prod_inter_mul_prod_logBasisFactor _ _ I.val
    intro i hi
    have hn : 0 < n := I.property ▸ Finset.card_pos.mpr ⟨i, (Finset.mem_inter.mp hi).1⟩
    exact isUnit_of_dvd_unit (map_dvd (algebraMap Q Tk)
      (Finset.dvd_prod_of_mem (fun j ↦ π (x j)) (Finset.mem_inter.mp hi).2)) (hu hn)
  have htarget : (targetBasisForm (Tk := Tk) x s π k I : Forms A Tk n) =
      (∏ i ∈ I.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i) •
        exteriorPower.ιMulti_family Tk n (fun i ↦ D A Tk (algebraMap Q Tk (π (x i)))) I :=
    (coe_targetBasisForm x s π k I).trans (targetWedge_eq_smul x s π k I hkI)
  rw [pullbackLogForms_exteriorPower_basis_eq_smul_logFormsBasis T b x s hs hreg hx I]
  simp only [map_smulₛₗ, RingHom.coe_coe, Submodule.coe_smul_of_tower,
    logFormsCoordinateProjection_basis_eq,
    ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk), htarget, smul_smul, hcancel, one_smul,
    pullback_pullback_basis b x hs π I]

private theorem coe_logFormsCoordinateProjection_pullbackLogForms_basis [LinearOrder ι] {n : ℕ}
    (hu : 0 < n → IsUnit (algebraMap Q Tk (∏ j ∈ s.erase k, π (x j))))
    (hxk : 0 < n → D A Tk (algebraMap Q Tk (π (x k))) = 0) (I : Set.powersetCard ι n) :
    (logFormsCoordinateProjection Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) n (b.exteriorPower n I))).val =
      pullback (IsScalarTower.toAlgHom A Q Tk) n (pullback π n (b.exteriorPower n I)) := by
  by_cases hkI : k ∈ I.val
  · have hzero : (logFormsCoordinateProjection Tk b x s hs hreg hx π k n
        (pullbackLogForms T (∏ i ∈ s, x i) n (b.exteriorPower n I))).val = 0 := by
      simp only [pullbackLogForms_exteriorPower_basis_eq_smul_logFormsBasis T b x s hs hreg hx I,
        map_smulₛₗ, logFormsCoordinateProjection_logFormsBasis_of_mem Tk b x s hs hreg hx π k hkI,
        smul_zero, ZeroMemClass.coe_zero]
    rw [hzero, pullback_pullback_basis b x hs π I]
    symm
    have hn : 0 < n := I.property ▸ Finset.card_pos.mpr ⟨k, hkI⟩
    exact exteriorPower.ιMulti_family_eq_zero_of_mem _ I hkI (hxk hn)
  · exact coe_logFormsCoordinateProjection_pullbackLogForms_basis_of_notMem
      b x s hs hreg hx π k hu I hkI

private theorem logFormsCoordinateProjection_pullbackLogForms_aux {n : ℕ}
    (hu : 0 < n → IsUnit (algebraMap Q Tk (∏ j ∈ s.erase k, π (x j))))
    (hxk : 0 < n → D A Tk (algebraMap Q Tk (π (x k))) = 0) (ω : Forms A R n) :
    logFormsCoordinateProjection Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) n ω) =
      pullbackLogForms Tk (∏ j ∈ s.erase k, π (x j)) n (pullback π n ω) := by
  apply Subtype.ext
  rw [coe_pullbackLogForms]
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have he : (logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n).subtype ∘ₛₗ
      (logFormsCoordinateProjection Tk b x s hs hreg hx π k n ∘ₛₗ
        pullbackLogForms T (∏ i ∈ s, x i) n) =
        pullbackTowerLinear A Q Tk n ∘ₛₗ pullback π n := by
    apply (b.exteriorPower n).ext
    intro I
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, pullbackTowerLinear_apply] using
        coe_logFormsCoordinateProjection_pullbackLogForms_basis (Tk := Tk)
          b x s hs hreg hx π k hu hxk I
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, pullbackTowerLinear_apply] using
    DFunLike.congr_fun he ω

variable (Tk) in
/-- `logFormsCoordinateProjection` commutes with regular pullback in degree zero. -/
@[simp]
theorem logFormsCoordinateProjection_pullbackLogForms_zero (ω : Forms A R 0) :
    logFormsCoordinateProjection Tk b x s hs hreg hx π k 0
      (pullbackLogForms T (∏ i ∈ s, x i) 0 ω) =
      pullbackLogForms Tk (∏ j ∈ s.erase k, π (x j)) 0 (pullback π 0 ω) :=
  logFormsCoordinateProjection_pullbackLogForms_aux b x s hs hreg hx π k
    (fun h ↦ False.elim ((Nat.lt_irrefl 0) h)) (fun h ↦ False.elim ((Nat.lt_irrefl 0) h)) ω

variable (Tk) in
/-- Coordinate projection commutes with regular pullback when the erased coordinate
has vanishing differential over `A` in `Ω[Tk⁄A]`. -/
theorem logFormsCoordinateProjection_pullbackLogForms_of_D_map_eq_zero
    (hu : IsUnit (algebraMap Q Tk (∏ j ∈ s.erase k, π (x j))))
    (hxk : D A Tk (algebraMap Q Tk (π (x k))) = 0) {n : ℕ} (ω : Forms A R n) :
    logFormsCoordinateProjection Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) n ω) =
      pullbackLogForms Tk (∏ j ∈ s.erase k, π (x j)) n (pullback π n ω) :=
  logFormsCoordinateProjection_pullbackLogForms_aux b x s hs hreg hx π k
    (fun _ ↦ hu) (fun _ ↦ hxk) ω

variable (Tk) in
/-- On regular forms pulled back from `R`, coordinate projection agrees with pullback along
`π` whenever the image of `π (x k)` in `Tk` is zero. -/
@[simp]
theorem logFormsCoordinateProjection_pullbackLogForms (hxk : algebraMap Q Tk (π (x k)) = 0)
    (hu : ∀ j, j ≠ k → j ∈ s → IsUnit (algebraMap Q Tk (π (x j))))
    {n : ℕ} (ω : Forms A R n) :
    logFormsCoordinateProjection Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) n ω) =
      pullbackLogForms Tk (∏ j ∈ s.erase k, π (x j)) n (pullback π n ω) :=
  logFormsCoordinateProjection_pullbackLogForms_of_D_map_eq_zero Tk b x s hs hreg hx π k
    (by simpa only [map_prod, IsUnit.prod_iff, Finset.mem_erase, and_imp] using hu)
    (by rw [hxk, map_zero]) ω

variable (Tk) in
/-- Coordinate contraction vanishes on regular `(n + 1)`-forms pulled back from `R`
when `k ∈ s` and the image of `π (x k)` in `Tk` is zero. -/
@[simp]
theorem logFormsCoordinateContraction_pullbackLogForms
    (hk : k ∈ s) (hxk : algebraMap Q Tk (π (x k)) = 0) {n : ℕ}
    (ω : Forms A R (n + 1)) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) (n + 1) ω) = 0 := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  obtain rfl : ‹DecidableEq ι› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have he : logFormsCoordinateContraction Tk b x s hs hreg hx π k n ∘ₛₗ
      pullbackLogForms T (∏ i ∈ s, x i) (n + 1) = 0 := by
    apply (b.exteriorPower (n + 1)).ext
    intro I
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    simp only [pullbackLogForms_exteriorPower_basis_eq_smul_logFormsBasis T b x s hs hreg hx I,
      map_smulₛₗ, RingHom.coe_coe]
    by_cases hkI : k ∈ I.val
    · have hmem : k ∈ I.val ∩ s := Finset.mem_inter.mpr ⟨hkI, hk⟩
      apply Subtype.ext
      rw [Submodule.coe_smul_of_tower, ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk),
        map_prod, map_prod, Finset.prod_eq_zero (f := fun i ↦ algebraMap Q Tk (π (x i))) hmem hxk,
        zero_smul, ZeroMemClass.coe_zero]
    · rw [logFormsCoordinateContraction_logFormsBasis_of_notMem Tk b x s hs hreg hx π k hkI,
        smul_zero]
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun he ω

variable (Tk) in
/-- Coordinate contraction values satisfy the product rule for left wedges in every degree. -/
theorem logFormsCoordinateContractionValue_logFormsWedgeLeft {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) 1) (β : logForms A R T (∏ i ∈ s, x i) n) :
    logFormsCoordinateContractionValue Tk b x s hs hreg hx π k
        (logFormsWedgeLeft T b x s hs hreg hx α n β) =
      (-1 : ℤ) ^ 1 • (((logFormsCoordinateProjection Tk b x s hs hreg hx π k 1 α : Forms A Tk 1) :
        ExteriorAlgebra Tk Ω[Tk⁄A]) *
          logFormsCoordinateContractionValue Tk b x s hs hreg hx π k β) +
      logFormsCoordinateContractionValue Tk b x s hs hreg hx π k α *
        ((logFormsCoordinateProjection Tk b x s hs hreg hx π k n β : Forms A Tk n) :
          ExteriorAlgebra Tk Ω[Tk⁄A]) := by
  have hw := logFormsCoordinateContractionValue_logFormsWedge Tk b x s hs hreg hx π k α β
  simp only [logFormsCoordinateContractionValue_apply] at hw ⊢
  rw [coe_exteriorPowerLogFormsEquiv_symm_logFormsWedgeLeft]
  rwa [coe_exteriorPowerLogFormsEquiv_symm_logFormsWedge] at hw

variable (Tk) in
/-- Contraction of a regular pullback is zero, including degree zero. -/
@[simp] theorem logFormsCoordinateContractionValue_pullbackLogForms
    (hk : k ∈ s) (hxk : algebraMap Q Tk (π (x k)) = 0) {n : ℕ} (ω : Forms A R n) :
    logFormsCoordinateContractionValue Tk b x s hs hreg hx π k
      (pullbackLogForms T (∏ i ∈ s, x i) n ω) = 0 := by
  cases n with
  | zero => exact logFormsCoordinateContractionValue_degree_zero _ _ _ _ _ _ _ _ _ _
  | succ n =>
    rw [logFormsCoordinateContractionValue_succ,
      logFormsCoordinateContraction_pullbackLogForms Tk b x s hs hreg hx π k hk hxk]
    simp

variable (Tk) in
/-- The contraction value vanishes on a wedge of two forms with zero contraction value. -/
theorem logFormsCoordinateContractionValue_logFormsWedge_eq_zero {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) p) (β : logForms A R T (∏ i ∈ s, x i) q)
    (hα : logFormsCoordinateContractionValue Tk b x s hs hreg hx π k α = 0)
    (hβ : logFormsCoordinateContractionValue Tk b x s hs hreg hx π k β = 0) :
    logFormsCoordinateContractionValue Tk b x s hs hreg hx π k
      (logFormsWedge T b x s hs hreg hx p q α β) = 0 := by
  rw [logFormsCoordinateContractionValue_logFormsWedge, hα, hβ, zero_mul, mul_zero,
    smul_zero, add_zero]

variable (Tk) in
/-- The contraction of a wedge of positive-degree forms vanishes when both contractions vanish. -/
theorem logFormsCoordinateContraction_logFormsWedge_eq_zero {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) (p + 1)) (β : logForms A R T (∏ i ∈ s, x i) (q + 1))
    (hα : logFormsCoordinateContraction Tk b x s hs hreg hx π k p α = 0)
    (hβ : logFormsCoordinateContraction Tk b x s hs hreg hx π k q β = 0) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k ((p + 1) + q)
      (logFormsWedge T b x s hs hreg hx (p + 1) (q + 1) α β) = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [← logFormsCoordinateContractionValue_succ, Submodule.coe_zero, Submodule.coe_zero]
  exact logFormsCoordinateContractionValue_logFormsWedge_eq_zero Tk b x s hs hreg hx π k
    α β (by simp [hα]) (by simp [hβ])

variable (Tk) in
/-- Left wedge preserves vanishing of the contraction when both factors have zero
contraction. The second factor may be a scalar. -/
theorem logFormsCoordinateContraction_logFormsWedgeLeft_eq_zero {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) 1) (β : logForms A R T (∏ i ∈ s, x i) n)
    (hα : logFormsCoordinateContraction Tk b x s hs hreg hx π k 0 α = 0)
    (hβ : logFormsCoordinateContractionValue Tk b x s hs hreg hx π k β = 0) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k n
      (logFormsWedgeLeft T b x s hs hreg hx α n β) = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [← logFormsCoordinateContractionValue_succ, Submodule.coe_zero, Submodule.coe_zero]
  have hw := logFormsCoordinateContractionValue_logFormsWedge_eq_zero Tk b x s hs hreg hx π k
    α β (by simp [hα]) hβ
  simp only [logFormsCoordinateContractionValue_apply] at hw ⊢
  rw [coe_exteriorPowerLogFormsEquiv_symm_logFormsWedgeLeft]
  rwa [coe_exteriorPowerLogFormsEquiv_symm_logFormsWedge] at hw

private theorem logFormsCoordinateContraction_of_coe_eq_dlogForm_mul_add_aux (hk : k ∈ s)
    (hxk : algebraMap Q Tk (π (x k)) = 0) (u : Rˣ)
    (t : Tˣ) (ht : (t : T) = algebraMap R T (↑u * x k))
    {n : ℕ} (η γ : logForms A R T (∏ i ∈ s, x i) (n + 1))
    (β : logForms A R T (∏ i ∈ s, x i) n)
    (hη : ((η : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
      (dlogForm A T t : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) +
        ((γ : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]))
    (hβ : logFormsCoordinateContractionValue Tk b x s hs hreg hx π k β = 0)
    (hγ : logFormsCoordinateContraction Tk b x s hs hreg hx π k n γ = 0) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k n η =
      logFormsCoordinateProjection Tk b x s hs hreg hx π k n β := by
  let α := pullbackLogForms T (∏ i ∈ s, x i) 1 (dlogForm A R u)
  let ω := logFormsWedgeLeft T b x s hs hreg hx α n β
  have hωres : logFormsCoordinateContraction Tk b x s hs hreg hx π k n ω = 0 :=
    logFormsCoordinateContraction_logFormsWedgeLeft_eq_zero Tk b x s hs hreg hx π k α β
      (logFormsCoordinateContraction_pullbackLogForms Tk b x s hs hreg hx π k hk hxk _) hβ
  let ζ := logFormsWedgeLeft T b x s hs hreg hx (logFormsBasisOne T b x s hs hreg hx k) n β
  have hζcoe := coe_logFormsWedgeLeft b x s hs hreg hx (logFormsBasisOne T b x s hs hreg hx k) β
  have ht' : t = Units.map (algebraMap R T).toMonoidHom u *
      (IsLocalization.Away.isUnit_of_dvd (S := T) (∏ i ∈ s, x i)
        (Finset.dvd_prod_of_mem x hk)).unit := by
    apply Units.ext
    simp [ht, map_mul, IsUnit.unit_spec]
  have hη_eq : η = ω + ζ + γ := Subtype.ext <| Subtype.ext <| by
    rw [hη, ht', dlogForm_mul, Submodule.coe_add, add_mul,
      ← coe_logFormsBasisOne_of_mem b x s hs hreg hx hk]
    have hαcoe : ((pullbackLogForms T (∏ i ∈ s, x i) 1 (dlogForm A R u) : Forms A T 1) :
        ExteriorAlgebra T Ω[T⁄A]) =
        (dlogForm A T (Units.map (algebraMap R T).toMonoidHom u) : ExteriorAlgebra T Ω[T⁄A]) := by
      simp [pullback_dlogForm]
    rw [← hαcoe, ← hζcoe]
    simp only [ω, ζ, α, coe_logFormsWedgeLeft, Submodule.coe_add, add_assoc]
  rw [hη_eq, map_add, map_add, hωres, hγ, zero_add, add_zero,
    show logFormsCoordinateContraction Tk b x s hs hreg hx π k n ζ = _ from
      logFormsCoordinateContraction_logFormsWedgeLeft_logFormsBasisOne Tk b x s hs hreg hx π k β]

variable (Tk) in
/-- Let `k ∈ s`, let the image of `π (x k)` in `Tk` vanish, and let
`t = u · x_k` with `u : Rˣ`. For a logarithmic `0`-form `β` and a `1`-form `γ` with zero
contraction, the contraction of `dt/t ∧ β + γ` is `logFormsCoordinateProjection β`. -/
theorem logFormsCoordinateContraction_of_coe_eq_dlogForm_mul_add_degree_zero (hk : k ∈ s)
    (hxk : algebraMap Q Tk (π (x k)) = 0)
    (u : Rˣ) (t : Tˣ) (ht : (t : T) = algebraMap R T (↑u * x k))
    (η γ : logForms A R T (∏ i ∈ s, x i) 1) (β : logForms A R T (∏ i ∈ s, x i) 0)
    (hη : ((η : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) =
      (dlogForm A T t : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T 0) : ExteriorAlgebra T Ω[T⁄A]) +
        ((γ : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]))
    (hγ : logFormsCoordinateContraction Tk b x s hs hreg hx π k 0 γ = 0) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k 0 η =
      logFormsCoordinateProjection Tk b x s hs hreg hx π k 0 β := by
  exact logFormsCoordinateContraction_of_coe_eq_dlogForm_mul_add_aux
    b x s hs hreg hx π k hk hxk u t ht η γ β hη
    (logFormsCoordinateContractionValue_degree_zero Tk b x s hs hreg hx π k β) hγ

variable (Tk) in
/-- Let `k ∈ s`, let the image of `π (x k)` in `Tk` vanish, and let
`t = u · x_k` with `u : Rˣ`. For positive-degree logarithmic forms `β` and `γ` with zero
contraction, the contraction of `dt/t ∧ β + γ` is `logFormsCoordinateProjection β`. -/
theorem logFormsCoordinateContraction_of_coe_eq_dlogForm_mul_add (hk : k ∈ s)
    (hxk : algebraMap Q Tk (π (x k)) = 0) (u : Rˣ)
    (t : Tˣ) (ht : (t : T) = algebraMap R T (↑u * x k))
    {n : ℕ} (η γ : logForms A R T (∏ i ∈ s, x i) (n + 2))
    (β : logForms A R T (∏ i ∈ s, x i) (n + 1))
    (hη : ((η : Forms A T (n + 2)) : ExteriorAlgebra T Ω[T⁄A]) =
      (dlogForm A T t : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) +
        ((γ : Forms A T (n + 2)) : ExteriorAlgebra T Ω[T⁄A]))
    (hβ : logFormsCoordinateContraction Tk b x s hs hreg hx π k n β = 0)
    (hγ : logFormsCoordinateContraction Tk b x s hs hreg hx π k (n + 1) γ = 0) :
    logFormsCoordinateContraction Tk b x s hs hreg hx π k (n + 1) η =
      logFormsCoordinateProjection Tk b x s hs hreg hx π k (n + 1) β := by
  refine logFormsCoordinateContraction_of_coe_eq_dlogForm_mul_add_aux
    b x s hs hreg hx π k hk hxk u t ht η γ β hη ?_ hγ
  rw [logFormsCoordinateContractionValue_succ, hβ, Submodule.coe_zero, Submodule.coe_zero]

end Core

end TauCeti.DeRham
