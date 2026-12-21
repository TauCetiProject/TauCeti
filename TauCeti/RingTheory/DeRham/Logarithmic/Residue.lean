/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Contraction
public import TauCeti.RingTheory.DeRham.Logarithmic.Basic

import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Branch residues on affine logarithmic differential forms

In normal crossings coordinates `x : ι → R` with `f = ∏ i ∈ s, x i` and `T = R[1/f]`, choose
any index `k` and algebra map `π : R →ₐ[A] Q`. Set `Tk = Q[1/∏ j ∈ s.erase k, π (x j)]`.
The maps `TauCeti.DeRham.branchRestrict` and `TauCeti.DeRham.branchResidue` operate on logarithmic
basis coefficients. For `k ∈ s`, the quotient map `R → R/(x k)` gives the Poincaré residue on
the branch. For `k ∈ s` and an algebra map `π` with `π (x k) = 0`, the logarithmic coefficient
formula is `branchResidue_of_coe_eq_dlogForm_mul_add`, and `branchResidue_pullbackLogForms` gives
vanishing on regular forms. The map `branchRestrict` depends on the chosen coordinates. When
`π (x k) = 0`, it agrees with pullback along `π` on regular forms pulled back from `R`.

* `branchRestrict` kills the `k`-th basis one-form, sends `dx_j / x_j` (`j ∈ s.erase k`) to
  `d(π x_j) / π x_j`, and sends the other basis one-forms to `d(π x_j)`.
* `branchResidue` is the `(π : R →+* Q)`-semilinear map `Ωⁿ⁺¹(log D) → Ωⁿ_Q(log D')` extracting
  the left coefficient of the `k`-th basis one-form via `ExteriorAlgebra.semilinearContraction`
  and the equivalence `⋀[R]ⁿ⁺¹ Ω¹(log D) ≃ₗ[R] Ωⁿ⁺¹(log D)`.

## Main results

* `TauCeti.DeRham.coe_branchRestrict_eq_semilinearMap` and
  `TauCeti.DeRham.coe_branchResidue_eq_semilinearContraction`: the exterior algebra formulas
  for branch restriction and residue in terms of `TauCeti.DeRham.branchResidueCoeffMap`.
* `TauCeti.DeRham.branchResidue_of_coe_eq_logFormsBasisOne_mul`: the residue of `e_k ∧ β` for the
  `k`-th basis form `e_k` is `branchRestrict β`.
* `TauCeti.DeRham.branchResidue_zero_of_coe_eq_dlogForm_mul_add` and
  `TauCeti.DeRham.branchResidue_of_coe_eq_dlogForm_mul_add`: for a branch equation
  `t = u · x_k` (`u : Rˣ`) with `k ∈ s` and `π (x_k) = 0`, the residue of `dt/t ∧ β + γ`
  is `branchRestrict β` when `γ` has zero residue and `β` has zero residue in positive degree.
* `TauCeti.DeRham.branchRestrict_pullbackLogForms` and
  `TauCeti.DeRham.branchResidue_pullbackLogForms`: when `π (x_k) = 0`, `branchRestrict` agrees
  with pullback along `π` on regular forms. When also `k ∈ s`, `branchResidue` vanishes on
  regular forms.
* `TauCeti.DeRham.logD_branchRestrict_logFormsBasis` and
  `TauCeti.DeRham.logD_branchResidue_logFormsBasis`: `logD` vanishes on the images of every
  basis form under `branchRestrict` and `branchResidue`.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.5) and (3.1.5.2).
* K. Saito, *Theory of logarithmic differential forms and logarithmic vector fields*,
  J. Fac. Sci. Univ. Tokyo Sect. IA Math. 27 (1980), §1.
-/

public section

namespace TauCeti.DeRham

open _root_.KaehlerDifferential _root_.exteriorPower

/-! ### Target generators along an erased divisor -/

section EraseDefs

variable {A R Q Tk : Type*} [CommRing A] [CommRing R] [CommRing Q] [CommRing Tk]
  [Algebra A R] [Algebra A Q] [Algebra Q Tk]
  {ι : Type*} [DecidableEq ι] (x : ι → R) (s : Finset ι) (π : R →ₐ[A] Q) (k : ι)
  [IsLocalization.Away (∏ j ∈ s.erase k, π (x j)) Tk]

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
  obtain ⟨m, hm⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J k).mpr hkJ
  rw [exteriorPower.ιMulti_family]
  exact (exteriorPower.ιMulti Tk n).map_coord_zero m (by simp [Function.comp_apply, hm, targetOne])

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

private theorem coe_targetBasisForm_of_notMem [LinearOrder ι] {n : ℕ}
    (J : Set.powersetCard ι n) (hkJ : k ∉ J.val) :
    ((targetBasisForm (Tk := Tk) x s π k J : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      (∏ i ∈ J.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i) •
        (List.ofFn fun m ↦ ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
          (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m)))))).prod := by
  simpa only [targetBasisForm, Submodule.coe_smul_of_tower, exteriorPower.ιMulti_family_apply_coe,
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, Function.comp_apply] using
    congrArg Subtype.val (targetWedge_eq_smul x s π k J hkJ)

private theorem targetBasisForm_of_mem [LinearOrder ι] {n : ℕ}
    {J : Set.powersetCard ι n} (hkJ : k ∈ J.val) :
    targetBasisForm (Tk := Tk) x s π k J = 0 :=
  Subtype.ext (targetWedge_zero (Tk := Tk) x s π k J hkJ)

private theorem logD_targetBasisForm [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n (targetBasisForm (Tk := Tk) x s π k J) = 0 :=
  Subtype.ext <| by
    rw [coe_logD, ZeroMemClass.coe_zero]
    exact targetWedge_closed (Tk := Tk) x s π k J

end EraseDefs

/-! ### Branch restriction and branch residue -/

section Core

variable {A R T Q Tk : Type*} [CommRing A] [CommRing R] [CommRing T] [CommRing Q] [CommRing Tk]
  [Algebra A R] [Algebra A T] [Algebra R T] [IsScalarTower A R T]
  [Algebra A Q] [Algebra A Tk] [Algebra Q Tk] [IsScalarTower A Q Tk]
  {ι : Type*} [DecidableEq ι]
  (b : Module.Basis ι R Ω[R⁄A]) (x : ι → R) (s : Finset ι)
  [IsLocalization.Away (∏ i ∈ s, x i) T]
  (hs : ∀ i, D A R (x i) = b i) (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors R)
  (hx : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ y, x i ∣ (∏ j ∈ t, x j) * y → x i ∣ y)
  (π : R →ₐ[A] Q) (k : ι) [IsLocalization.Away (∏ j ∈ s.erase k, π (x j)) Tk]

variable (T Tk) in
/-- The semilinear map that assigns each logarithmic one-form its branch coefficient and
restricted one-form for the exterior algebra contraction. -/
noncomputable def branchResidueCoeffMap :
    logForms A R T (∏ i ∈ s, x i) 1 →ₛₗ[(algebraMap Q Tk).comp (π : R →+* Q)] Tk × Ω[Tk⁄A] :=
  ((logFormsBasisOne T b x s hs hreg hx).semilinearMapEquivFun A
    ((algebraMap Q Tk).comp (π : R →+* Q))).symm
    (fun i ↦ (if i = k then 1 else 0, targetOne (Tk := Tk) x s π k i))

omit [IsScalarTower A Q Tk] in
private theorem resPairHom_logFormsBasisOne (i : ι) :
    branchResidueCoeffMap T Tk b x s hs hreg hx π k (logFormsBasisOne T b x s hs hreg hx i) =
      (if i = k then 1 else 0, targetOne (Tk := Tk) x s π k i) := by
  simp only [branchResidueCoeffMap, Module.Basis.semilinearMapEquivFun_symm_apply_basis]

omit [IsScalarTower A Q Tk] in
variable (Tk) in
/-- Evaluation on a logarithmic basis one-form gives its branch indicator and its target
one-form. Both the target form of the branch basis vector and the other branch indicators vanish. -/
theorem branchResidueCoeffMap_logFormsBasisOne (i : ι) :
    branchResidueCoeffMap T Tk b x s hs hreg hx π k (logFormsBasisOne T b x s hs hreg hx i) =
      (if i = k then 1 else 0, if i = k then 0 else
        logBasisFactor Tk (fun j ↦ π (x j)) (s.erase k) i •
          D A Tk (algebraMap Q Tk (π (x i)))) :=
  resPairHom_logFormsBasisOne b x s hs hreg hx π k i

variable (T) in
private noncomputable def resRestrictHom :
    ExteriorAlgebra R (logForms A R T (∏ i ∈ s, x i) 1) →+* ExteriorAlgebra Tk Ω[Tk⁄A] :=
  ExteriorAlgebra.semilinearMap
    (LinearMap.snd Tk Tk Ω[Tk⁄A] ∘ₛₗ branchResidueCoeffMap T Tk b x s hs hreg hx π k)

omit [IsScalarTower A Q Tk] in
private theorem resRestrictHom_def :
    resRestrictHom T (Tk := Tk) b x s hs hreg hx π k =
      ExteriorAlgebra.semilinearMap
        (LinearMap.snd Tk Tk Ω[Tk⁄A] ∘ₛₗ branchResidueCoeffMap T Tk b x s hs hreg hx π k) :=
  rfl

omit [IsScalarTower A Q Tk] in
private theorem resRestrictHom_ι_basisOne (i : ι) :
    resRestrictHom T (Tk := Tk) b x s hs hreg hx π k
      (ExteriorAlgebra.ι R (logFormsBasisOne T b x s hs hreg hx i)) =
      ExteriorAlgebra.ι Tk (targetOne (Tk := Tk) x s π k i) := by
  simp [resRestrictHom_def, ExteriorAlgebra.semilinearMap_ι, resPairHom_logFormsBasisOne]

omit [IsScalarTower A Q Tk] in
private theorem resContract_prod_of_notMem {l : List ι} (hl : k ∉ l) :
    ExteriorAlgebra.semilinearContraction (branchResidueCoeffMap T Tk b x s hs hreg hx π k)
      (((l.map (logFormsBasisOne T b x s hs hreg hx)).map (ExteriorAlgebra.ι R)).prod) = 0 := by
  let φ := branchResidueCoeffMap T Tk b x s hs hreg hx π k
  let l' := l.map (fun i ↦ φ (logFormsBasisOne T b x s hs hreg hx i))
  have hprod : ExteriorAlgebra.semilinearMap φ
      (((l.map (logFormsBasisOne T b x s hs hreg hx)).map (ExteriorAlgebra.ι R)).prod) =
      (l'.map (ExteriorAlgebra.ι Tk)).prod := by
    simp only [l', map_list_prod, List.map_map, Function.comp_def, ExteriorAlgebra.semilinearMap_ι]
  rw [ExteriorAlgebra.semilinearContraction_apply, hprod,
    CliffordAlgebra.contractLeft_prod_map_ι_eq_zero, map_zero]
  intro m hm
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  have hik : i ≠ k := fun h ↦ hl (h ▸ hi)
  simp [φ, resPairHom_logFormsBasisOne, hik]

variable (Tk) in
/-- The coordinate-dependent coefficient map along `π : R →ₐ[A] Q` that kills the `k`-th
logarithmic basis one-form and sends the others to their corresponding forms over `Q`.
When `π (x k) = 0`, it agrees with pullback along `π` on regular forms pulled back from `R`
(`branchRestrict_pullbackLogForms`). On forms with a pole along the branch it depends on `x k`. -/
noncomputable def branchRestrict (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) n →ₛₗ[(π : R →+* Q)]
      logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  letI : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  ((logFormsBasis T b x s hs hreg hx n).semilinearMapEquivFun A
    (π : R →+* Q)).symm
    (targetBasisForm (Tk := Tk) x s π k)

private noncomputable def residueBasisValue [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι (n + 1)) : logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  if hkI : k ∈ I.val then
    TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
      targetBasisForm (Tk := Tk) x s π k (Set.powersetCard.eraseOfMem I hkI)
  else 0

variable (Tk) in
/-- The left coefficient of the `k`-th logarithmic basis one-form, mapped along
`π : R →ₐ[A] Q`. For `k ∈ s`, the quotient map `R → R/(x k)` gives the Poincaré residue on the
branch. For `k ∈ s` and `π (x k) = 0`, see `branchResidue_of_coe_eq_dlogForm_mul_add` and
`branchResidue_pullbackLogForms` for the logarithmic coefficient and regular vanishing formulas. -/
noncomputable def branchResidue (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) (n + 1) →ₛₗ[(π : R →+* Q)]
      logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  letI : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  ((logFormsBasis T b x s hs hreg hx (n + 1)).semilinearMapEquivFun A
    (π : R →+* Q)).symm
    (residueBasisValue (Tk := Tk) x s π k)

private theorem coe_targetBasisForm [LinearOrder ι] {n : ℕ} (I : Set.powersetCard ι n) :
    ((targetBasisForm (Tk := Tk) x s π k I : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ((I.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk)).prod := by
  simp only [targetBasisForm]
  rw [exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
    ← Finset.listMap_orderEmbOfFin_finRange I.val (Set.powersetCard.card_eq I), List.ofFn_eq_map]
  simp only [List.map_map, Function.comp_def, Set.powersetCard.ofFinEmbEquiv_symm_apply]

private theorem coe_targetBasisForm_eq_resRestrict [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι n) :
    ((targetBasisForm (Tk := Tk) x s π k I : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      resRestrictHom T (Tk := Tk) b x s hs hreg hx π k
        (((I.val.sort.map (logFormsBasisOne T b x s hs hreg hx)).map
          (ExteriorAlgebra.ι R)).prod) := by
  rw [coe_targetBasisForm, map_list_prod]
  congr 1; simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left fun i _ ↦
    (resRestrictHom_ι_basisOne (Tk := Tk) b x s hs hreg hx π k i).symm

omit [IsLocalization.Away (∏ j ∈ s.erase k, π (x j)) Tk] in
private theorem coe_semilinearMapEquivFun_symm [LinearOrder ι] {n m : ℕ}
    (f : Set.powersetCard ι n → logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) m)
    (F : ExteriorAlgebra R (logForms A R T (∏ i ∈ s, x i) 1)
      →ₛₗ[(algebraMap Q Tk).comp (π : R →+* Q)] ExteriorAlgebra Tk Ω[Tk⁄A])
    (hf : ∀ I, ((f I : Forms A Tk m) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      F (((I.val.sort.map (logFormsBasisOne T b x s hs hreg hx)).map
        (ExteriorAlgebra.ι R)).prod))
    (η : logForms A R T (∏ i ∈ s, x i) n) :
    ((((logFormsBasis T b x s hs hreg hx n).semilinearMapEquivFun A (π : R →+* Q)).symm f η :
      Forms A Tk m) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      F ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm η).val := by
  let B := logFormsBasis T b x s hs hreg hx n
  let fL := (B.semilinearMapEquivFun A (π : R →+* Q)).symm f
  let coeTarget := ((⋀[Tk]^m Ω[Tk⁄A]).subtype.restrictScalars Q).comp
    (logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) m).subtype
  let coeSource := (⋀[R]^n (logForms A R T (∏ i ∈ s, x i) 1)).subtype.comp
    (exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm.toLinearMap
  have hfL (I : Set.powersetCard ι n) : fL (B I) = f I :=
    Module.Basis.semilinearMapEquivFun_symm_apply_basis A B (π : R →+* Q) f I
  have he : coeTarget ∘ₛₗ fL =
      LinearMap.restrictTargetScalars (π : R →+* Q) F ∘ₛₗ coeSource := B.ext fun I ↦ by
    simpa only [coeTarget, coeSource, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Submodule.subtype_apply, LinearEquiv.coe_toLinearMap, hfL, B,
      LinearMap.restrictTargetScalars_apply,
      coe_exteriorPowerLogFormsEquiv_symm_logFormsBasis T] using hf I
  simpa only [coeTarget, coeSource, fL, B, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Submodule.subtype_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.restrictTargetScalars_apply] using DFunLike.congr_fun he η

variable (Tk) in
/-- Branch restriction is the exterior algebra map induced by the restricted one-form component
of `branchResidueCoeffMap`. -/
theorem coe_branchRestrict_eq_semilinearMap {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) n) :
    ((branchRestrict Tk b x s hs hreg hx π k n η : Forms A Tk n) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ExteriorAlgebra.semilinearMap
        (LinearMap.snd Tk Tk Ω[Tk⁄A] ∘ₛₗ branchResidueCoeffMap T Tk b x s hs hreg hx π k)
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm η).val := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [branchRestrict]
  simpa only [ExteriorAlgebra.semilinearMapLinear_apply] using
    coe_semilinearMapEquivFun_symm b x s hs hreg hx π k
      (targetBasisForm (Tk := Tk) x s π k)
      (ExteriorAlgebra.semilinearMapLinear
        (LinearMap.snd Tk Tk Ω[Tk⁄A] ∘ₛₗ branchResidueCoeffMap T Tk b x s hs hreg hx π k))
      (by simpa only [ExteriorAlgebra.semilinearMapLinear_apply, ← resRestrictHom_def] using
        coe_targetBasisForm_eq_resRestrict (T := T) (Tk := Tk) b x s hs hreg hx π k) η

omit [IsScalarTower A Q Tk] in
private theorem resContract_ι_branch_mul
    (z : ExteriorAlgebra R (logForms A R T (∏ i ∈ s, x i) 1)) :
    ExteriorAlgebra.semilinearContraction (branchResidueCoeffMap T Tk b x s hs hreg hx π k)
      (ExteriorAlgebra.ι R (logFormsBasisOne T b x s hs hreg hx k) * z) =
      resRestrictHom T (Tk := Tk) b x s hs hreg hx π k z := by
  rw [ExteriorAlgebra.semilinearContraction_ι_mul, resRestrictHom_def]
  simp only [resPairHom_logFormsBasisOne, ↓reduceIte, targetOne, map_zero, zero_mul, sub_zero,
    one_smul]

private theorem targetBasisForm_contraction [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι (n + 1)) :
    ((residueBasisValue (Tk := Tk) x s π k I : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ExteriorAlgebra.semilinearContraction (branchResidueCoeffMap T Tk b x s hs hreg hx π k)
      ((I.val.sort.map (logFormsBasisOne T b x s hs hreg hx)).map (ExteriorAlgebra.ι R)).prod := by
  obtain rfl : ‹DecidableEq ι› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rw [residueBasisValue]
  split_ifs with hkI
  · have hmul := TauCeti.ExteriorAlgebra.basis_singleton_mul_basis_erase
      (R := R) (M := logForms A R T (∏ i ∈ s, x i) 1)
      (logFormsBasisOne T b x s hs hreg hx) k I.val hkI
    rw [TauCeti.ExteriorAlgebra.basis_singleton,
      Module.Basis.exteriorAlgebra_eq_prod_map_sort,
      Module.Basis.exteriorAlgebra_eq_prod_map_sort] at hmul
    have hsign := congrArg (TauCeti.ExteriorAlgebra.basisEraseSign k I.val • ·) hmul
    simp only [smul_smul, ← sq, Int.units_sq, one_smul] at hsign
    rw [← hsign, map_zsmul_unit, resContract_ι_branch_mul]
    simp only [Units.smul_def, Submodule.coe_smul_of_tower, coe_targetBasisForm_eq_resRestrict
      (T := T) (Tk := Tk) b x s hs hreg hx π k (Set.powersetCard.eraseOfMem I hkI),
      Set.powersetCard.val_eraseOfMem]
  · rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
      resContract_prod_of_notMem (Tk := Tk) b x s hs hreg hx π k
        (fun h ↦ hkI ((Finset.mem_sort _).mp h))]

variable (Tk) in
/-- Branch residue is the exterior algebra contraction determined by `branchResidueCoeffMap`. -/
theorem coe_branchResidue_eq_semilinearContraction {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) (n + 1)) :
    ((branchResidue Tk b x s hs hreg hx π k n η : Forms A Tk n) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ExteriorAlgebra.semilinearContraction (branchResidueCoeffMap T Tk b x s hs hreg hx π k)
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 1)).symm η).val := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [branchResidue]
  exact coe_semilinearMapEquivFun_symm b x s hs hreg hx π k
    (residueBasisValue (Tk := Tk) x s π k)
    (ExteriorAlgebra.semilinearContraction (branchResidueCoeffMap T Tk b x s hs hreg hx π k))
    (targetBasisForm_contraction (T := T) (Tk := Tk) b x s hs hreg hx π k) η

private theorem coe_branchRestrict_logFormsBasisOne (i : ι) :
    ((branchRestrict Tk b x s hs hreg hx π k 1
      (logFormsBasisOne T b x s hs hreg hx i) : Forms A Tk 1) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ExteriorAlgebra.ι Tk (targetOne (Tk := Tk) x s π k i) := by
  rw [coe_branchRestrict_eq_semilinearMap, coe_exteriorPowerLogFormsEquiv_symm_logFormsBasisOne,
    ← resRestrictHom_def, resRestrictHom_ι_basisOne]

variable (Tk) in
/-- `branchRestrict` annihilates the `k`-th logarithmic basis one-form. -/
@[simp]
theorem branchRestrict_logFormsBasisOne_self :
    branchRestrict Tk b x s hs hreg hx π k 1 (logFormsBasisOne T b x s hs hreg hx k) = 0 :=
  Subtype.ext <| Subtype.ext <| by
    simp [coe_branchRestrict_logFormsBasisOne, targetOne]

variable (Tk) in
/-- On `dx_j / x_j` for `j ∈ s.erase k`, `branchRestrict` produces `d(π x_j) / π x_j`. -/
theorem coe_branchRestrict_logFormsBasisOne_of_mem {j : ι} (hj : j ∈ s.erase k) :
    (branchRestrict Tk b x s hs hreg hx π k 1 (logFormsBasisOne T b x s hs hreg hx j) :
      Forms A Tk 1) =
      dlogForm A Tk (IsLocalization.Away.isUnit_of_dvd (S := Tk) (∏ i ∈ s.erase k, π (x i))
        (Finset.dvd_prod_of_mem (fun i ↦ π (x i)) hj)).unit :=
  Subtype.ext <| by
    rw [coe_branchRestrict_logFormsBasisOne]
    simp [targetOne, Finset.ne_of_mem_erase hj, logBasisFactor_of_mem _ _ hj, coe_dlogForm]

variable (Tk) in
/-- On `dx_j` for `j ∉ s` and `j ≠ k`, `branchRestrict` produces `d(π x_j)`. -/
theorem coe_branchRestrict_logFormsBasisOne_of_notMem {j : ι} (hj : j ∉ s) (hjk : j ≠ k) :
    (branchRestrict Tk b x s hs hreg hx π k 1 (logFormsBasisOne T b x s hs hreg hx j) :
      Forms A Tk 1) =
      pullback (IsScalarTower.toAlgHom A Q Tk) 1
        (exteriorPower.ιMulti Q 1 fun _ ↦ D A Q (π (x j))) :=
  Subtype.ext <| by
    have hne : j ∉ s.erase k := fun h ↦ hj (Finset.erase_subset _ _ h)
    rw [coe_branchRestrict_logFormsBasisOne]
    have hD : D A Tk (algebraMap Q Tk (π (x j))) =
        mapSemilinear (IsScalarTower.toAlgHom A Q Tk) (D A Q (π (x j))) := by
      rw [mapSemilinear_D, IsScalarTower.coe_toAlgHom']
    simpa [targetOne, hjk, logBasisFactor_of_notMem _ _ hne, pullback_ιMulti,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply] using hD

variable (Tk) in
/-- `branchRestrict` is multiplicative for the wedge product inside `ExteriorAlgebra Tk Ω[Tk⁄A]`. -/
theorem coe_branchRestrict_logFormsWedge {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) p) (β : logForms A R T (∏ i ∈ s, x i) q) :
    ((branchRestrict Tk b x s hs hreg hx π k (p + q)
        (logFormsWedge T b x s hs hreg hx p q α β) : Forms A Tk (p + q)) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ((branchRestrict Tk b x s hs hreg hx π k p α : Forms A Tk p) :
          ExteriorAlgebra Tk Ω[Tk⁄A]) *
        ((branchRestrict Tk b x s hs hreg hx π k q β : Forms A Tk q) :
          ExteriorAlgebra Tk Ω[Tk⁄A]) := by
  rw [coe_branchRestrict_eq_semilinearMap, coe_exteriorPowerLogFormsEquiv_symm_logFormsWedge,
    map_mul, coe_branchRestrict_eq_semilinearMap, coe_branchRestrict_eq_semilinearMap]

variable (Tk) in
/-- `branchResidue` sends the `k`-th logarithmic basis one-form to `1`. -/
@[simp]
theorem zeroEquiv_branchResidue_logFormsBasisOne_self :
    exteriorPower.zeroEquiv Tk Ω[Tk⁄A]
      (branchResidue Tk b x s hs hreg hx π k 0
        (logFormsBasisOne T b x s hs hreg hx k)).val = 1 := by
  have hval : (branchResidue Tk b x s hs hreg hx π k 0
      (logFormsBasisOne T b x s hs hreg hx k)).val = exteriorPower.ιMulti Tk 0 Fin.elim0 :=
    Subtype.ext <| by
      rw [coe_branchResidue_eq_semilinearContraction,
        coe_exteriorPowerLogFormsEquiv_symm_logFormsBasisOne]
      simp [ExteriorAlgebra.semilinearContraction_ι, resPairHom_logFormsBasisOne,
        ExteriorAlgebra.ιMulti_apply]
  rw [hval, exteriorPower.zeroEquiv_ιMulti]

variable (Tk) in
/-- The branch residue of `dx_j / x_j` or `dx_j` vanishes for every `j ≠ k`. -/
@[simp]
theorem branchResidue_logFormsBasisOne_of_ne {j : ι} (hjk : j ≠ k) :
    branchResidue Tk b x s hs hreg hx π k 0 (logFormsBasisOne T b x s hs hreg hx j) = 0 :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchResidue_eq_semilinearContraction,
      coe_exteriorPowerLogFormsEquiv_symm_logFormsBasisOne]
    simp [ExteriorAlgebra.semilinearContraction_ι, resPairHom_logFormsBasisOne, hjk]

private theorem branchRestrict_basis_eq [LinearOrder ι] {n : ℕ} (I : Set.powersetCard ι n) :
    branchRestrict Tk b x s hs hreg hx π k n (logFormsBasis T b x s hs hreg hx n I) =
      targetBasisForm (Tk := Tk) x s π k I :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchRestrict_eq_semilinearMap, ← resRestrictHom_def,
      coe_exteriorPowerLogFormsEquiv_symm_logFormsBasis T,
      ← coe_targetBasisForm_eq_resRestrict (Tk := Tk) b x s hs hreg hx π k I]

variable (Tk) in
/-- Any basis form containing the `k`-th basis one-form vanishes under `branchRestrict`. -/
@[simp]
theorem branchRestrict_logFormsBasis_of_mem [LinearOrder ι] {n : ℕ}
    {I : Set.powersetCard ι n} (hkI : k ∈ I.val) :
    branchRestrict Tk b x s hs hreg hx π k n
      (logFormsBasis T b x s hs hreg hx n I) = 0 := by
  rw [branchRestrict_basis_eq, targetBasisForm_of_mem _ _ _ _ hkI]

variable (Tk) in
/-- The restriction of a basis form avoiding the branch is the ordered product of the
restricted coordinate differentials, with their logarithmic factors. -/
theorem coe_branchRestrict_logFormsBasis_of_notMem [LinearOrder ι] {n : ℕ}
    {J : Set.powersetCard ι n} (hkJ : k ∉ J.val) :
    ((branchRestrict Tk b x s hs hreg hx π k n
      (logFormsBasis T b x s hs hreg hx n J) : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      (∏ i ∈ J.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i) •
        (List.ofFn fun m ↦ ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
          (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m)))))).prod := by
  rw [branchRestrict_basis_eq, coe_targetBasisForm_of_notMem _ _ _ _ J hkJ]

variable (Tk) in
/-- Value of `branchResidue` on a normal-crossings logarithmic basis vector. -/
theorem branchResidue_logFormsBasis [LinearOrder ι] {n : ℕ} (I : Set.powersetCard ι (n + 1)) :
    branchResidue Tk b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx (n + 1) I) =
      if hkI : k ∈ I.val then
        TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
          branchRestrict Tk b x s hs hreg hx π k n
            (logFormsBasis T b x s hs hreg hx n (Set.powersetCard.eraseOfMem I hkI))
      else 0 :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchResidue_eq_semilinearContraction,
      coe_exteriorPowerLogFormsEquiv_symm_logFormsBasis T]
    simp only [branchRestrict_basis_eq]
    simpa only [residueBasisValue] using
      (targetBasisForm_contraction (T := T) (Tk := Tk) b x s hs hreg hx π k I).symm

/-- On a basis form containing the branch, the residue is the signed restriction
of the basis form with that branch erased. -/
@[simp] theorem branchResidue_logFormsBasis_of_mem [LinearOrder ι] {n : ℕ}
    {I : Set.powersetCard ι (n + 1)} (hkI : k ∈ I.val) :
    branchResidue Tk b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx (n + 1) I) =
      TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
        branchRestrict Tk b x s hs hreg hx π k n
          (logFormsBasis T b x s hs hreg hx n (Set.powersetCard.eraseOfMem I hkI)) := by
  rw [branchResidue_logFormsBasis, dite_eq_left hkI]

/-- The residue of a basis form avoiding the branch is zero. -/
@[simp] theorem branchResidue_logFormsBasis_of_notMem [LinearOrder ι] {n : ℕ}
    {I : Set.powersetCard ι (n + 1)} (hkI : k ∉ I.val) :
    branchResidue Tk b x s hs hreg hx π k n
      (logFormsBasis T b x s hs hreg hx (n + 1) I) = 0 := by
  rw [branchResidue_logFormsBasis, dite_eq_right hkI]

omit [DecidableEq ι] in
/-- The left wedge by a logarithmic basis one-form, with its degree written as `n + 1`,
agrees with multiplication in both exterior algebras. -/
private theorem exists_logFormsWedge_basisOne_left {n : ℕ} (j : ι)
    (β : logForms A R T (∏ i ∈ s, x i) n) :
    ∃ ξ : logForms A R T (∏ i ∈ s, x i) (n + 1),
      ((ξ : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
        ((logFormsBasisOne T b x s hs hreg hx j : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
          ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) ∧
      ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 1)).symm ξ).val =
        ExteriorAlgebra.ι R (logFormsBasisOne T b x s hs hreg hx j) *
          ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm β).val := by
  rw [← Nat.add_comm 1 n]
  refine ⟨logFormsWedge T b x s hs hreg hx 1 n (logFormsBasisOne T b x s hs hreg hx j)
    β, ?_, ?_⟩
  · rw [coe_logFormsWedge]
  · rw [coe_exteriorPowerLogFormsEquiv_symm_logFormsWedge,
      coe_exteriorPowerLogFormsEquiv_symm_logFormsBasisOne]

variable (Tk) in
/-- `Res_k (e_k ∧ β) = β|_k` for any form factoring as `e_k ∧ β` inside
`ExteriorAlgebra T Ω[T⁄A]`, where `e_k` is the `k`-th logarithmic basis one-form. -/
theorem branchResidue_of_coe_eq_logFormsBasisOne_mul {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) (n + 1)) (β : logForms A R T (∏ i ∈ s, x i) n)
    (hη : ((η : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
      ((logFormsBasisOne T b x s hs hreg hx k : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A])) :
    branchResidue Tk b x s hs hreg hx π k n η =
      branchRestrict Tk b x s hs hreg hx π k n β := by
  obtain ⟨ξ, hξ, hξsymm⟩ :=
    exists_logFormsWedge_basisOne_left b x s hs hreg hx k β
  have hηξ : η = ξ := Subtype.ext (Subtype.ext (hη.trans hξ.symm))
  rw [hηξ]
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_branchResidue_eq_semilinearContraction, hξsymm, resContract_ι_branch_mul,
    resRestrictHom_def, coe_branchRestrict_eq_semilinearMap]

-- Keep the left contraction unbundled so the formula also covers degree zero.
private theorem branchResidue_wedge_aux {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) p) (β : logForms A R T (∏ i ∈ s, x i) (q + 1)) :
    ((branchResidue Tk b x s hs hreg hx π k (p + q)
        (logFormsWedge T b x s hs hreg hx p (q + 1) α β) : Forms A Tk (p + q)) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      (-1 : ℤ) ^ p • (((branchRestrict Tk b x s hs hreg hx π k p α : Forms A Tk p) :
        ExteriorAlgebra Tk Ω[Tk⁄A]) * ((branchResidue Tk b x s hs hreg hx π k q β :
          Forms A Tk q) : ExteriorAlgebra Tk Ω[Tk⁄A])) +
      ExteriorAlgebra.semilinearContraction (branchResidueCoeffMap T Tk b x s hs hreg hx π k)
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx p).symm α).val *
        ((branchRestrict Tk b x s hs hreg hx π k (q + 1) β : Forms A Tk (q + 1)) :
          ExteriorAlgebra Tk Ω[Tk⁄A]) := by
  rw [coe_branchResidue_eq_semilinearContraction,
    show ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (p + q + 1)).symm
      (logFormsWedge T b x s hs hreg hx p (q + 1) α β)).val =
      ((exteriorPowerLogFormsEquiv T b x s hs hreg hx p).symm α).val *
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (q + 1)).symm β).val from
      coe_exteriorPowerLogFormsEquiv_symm_logFormsWedge b x s hs hreg hx α β,
    ExteriorAlgebra.semilinearContraction_mul,
    ← coe_branchRestrict_eq_semilinearMap, ← coe_branchRestrict_eq_semilinearMap,
    ← coe_branchResidue_eq_semilinearContraction,
    TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower
      (branchRestrict Tk b x s hs hreg hx π k p α).val.property,
    smul_mul_assoc]
  norm_cast

variable (Tk) in
/-- Graded Leibniz rule for `branchResidue` inside `ExteriorAlgebra Tk Ω[Tk⁄A]`. -/
theorem coe_branchResidue_logFormsWedge {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) (p + 1)) (β : logForms A R T (∏ i ∈ s, x i) (q + 1)) :
    ((branchResidue Tk b x s hs hreg hx π k ((p + 1) + q)
        (logFormsWedge T b x s hs hreg hx (p + 1) (q + 1) α β) :
          Forms A Tk ((p + 1) + q)) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      (-1 : ℤ) ^ (p + 1) •
        (((branchRestrict Tk b x s hs hreg hx π k (p + 1) α : Forms A Tk (p + 1)) :
            ExteriorAlgebra Tk Ω[Tk⁄A]) *
          ((branchResidue Tk b x s hs hreg hx π k q β : Forms A Tk q) :
            ExteriorAlgebra Tk Ω[Tk⁄A])) +
        ((branchResidue Tk b x s hs hreg hx π k p α : Forms A Tk p) :
            ExteriorAlgebra Tk Ω[Tk⁄A]) *
          ((branchRestrict Tk b x s hs hreg hx π k (q + 1) β : Forms A Tk (q + 1)) :
            ExteriorAlgebra Tk Ω[Tk⁄A]) := by
  rw [branchResidue_wedge_aux, ← coe_branchResidue_eq_semilinearContraction]

variable (Tk) in
/-- `Res_k (α ∧ e_k) = (-1)^p • α|_k` for the `k`-th logarithmic basis one-form `e_k`. -/
@[simp]
theorem branchResidue_logFormsWedge_logFormsBasisOne_right (p : ℕ)
    (α : logForms A R T (∏ i ∈ s, x i) p) :
    branchResidue Tk b x s hs hreg hx π k p
      (logFormsWedge T b x s hs hreg hx p 1 α (logFormsBasisOne T b x s hs hreg hx k)) =
      (-1 : ℤ) ^ p • branchRestrict Tk b x s hs hreg hx π k p α :=
  Subtype.ext <| Subtype.ext <| by
    refine (branchResidue_wedge_aux (Tk := Tk) (q := 0) b x s hs hreg hx π k α
      (logFormsBasisOne T b x s hs hreg hx k)).trans ?_
    rw [coe_branchResidue_eq_semilinearContraction,
      coe_branchRestrict_eq_semilinearMap Tk b x s hs hreg hx π k
        (logFormsBasisOne T b x s hs hreg hx k),
      coe_exteriorPowerLogFormsEquiv_symm_logFormsBasisOne,
      ExteriorAlgebra.semilinearContraction_ι, ExteriorAlgebra.semilinearMap_ι]
    simp only [resPairHom_logFormsBasisOne, LinearMap.comp_apply, LinearMap.snd_apply,
      ↓reduceIte, targetOne, map_zero, mul_zero, add_zero, map_one, mul_one,
      Submodule.coe_smul_of_tower]

variable (Tk) in
/-- `logD` vanishes on the `branchRestrict` image of every basis form. -/
@[simp]
theorem logD_branchRestrict_logFormsBasis [LinearOrder ι] {n : ℕ} (I : Set.powersetCard ι n) :
    logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n
      (branchRestrict Tk b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx n I)) = 0 := by
  rw [branchRestrict_basis_eq, logD_targetBasisForm]

variable (Tk) in
/-- `logD` vanishes on the `branchResidue` image of every basis form. -/
@[simp]
theorem logD_branchResidue_logFormsBasis [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι (n + 1)) :
    logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n
      (branchResidue Tk b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx (n + 1) I)) = 0 := by
  by_cases hkI : k ∈ I.val
  · rw [branchResidue_logFormsBasis_of_mem b x s hs hreg hx π k hkI, Units.smul_def,
      map_zsmul (logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n),
      logD_branchRestrict_logFormsBasis, smul_zero]
  · rw [branchResidue_logFormsBasis_of_notMem b x s hs hreg hx π k hkI, map_zero]

/-! ### Compatibility with pullback and branch equations -/

omit [DecidableEq ι] in
include hs in
private theorem pullback_pullback_basis [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι n) :
    pullback (IsScalarTower.toAlgHom A Q Tk) n (pullback π n (b.exteriorPower n I)) =
      exteriorPower.ιMulti_family Tk n (fun i ↦ D A Tk (algebraMap Q Tk (π (x i)))) I := by
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family, pullback_ιMulti,
    Function.comp_def, ← hs, mapSemilinear_D, IsScalarTower.coe_toAlgHom']

-- Away from the erased coordinate, the regular coordinate product cancels the logarithmic
-- factors exactly on the intersection with the remaining divisor.
private theorem coe_branchRestrict_pullbackLogForms_basis_of_notMem [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι n) (hkI : k ∉ I.val) :
    (branchRestrict Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) n (b.exteriorPower n I))).val =
      pullback (IsScalarTower.toAlgHom A Q Tk) n (pullback π n (b.exteriorPower n I)) := by
  obtain rfl : ‹DecidableEq ι› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have hinter : I.val ∩ s = I.val ∩ s.erase k := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hiI, his⟩ ↦ ⟨hiI, fun h ↦ hkI (h ▸ hiI), his⟩,
      fun ⟨hiI, _, his⟩ ↦ ⟨hiI, his⟩⟩
  have hcancel : algebraMap Q Tk (π (∏ i ∈ I.val ∩ s, x i)) *
      ∏ i ∈ I.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i = 1 := by
    rw [hinter, map_prod, prod_inter_mul_prod_logBasisFactor]
  have htarget : (targetBasisForm (Tk := Tk) x s π k I : Forms A Tk n) =
      (∏ i ∈ I.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i) •
        exteriorPower.ιMulti_family Tk n (fun i ↦ D A Tk (algebraMap Q Tk (π (x i)))) I :=
    targetWedge_eq_smul x s π k I hkI
  rw [pullbackLogForms_exteriorPower_basis_eq_smul_logFormsBasis T b x s hs hreg hx I]
  simp only [map_smulₛₗ, RingHom.coe_coe, Submodule.coe_smul_of_tower, branchRestrict_basis_eq,
    ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk), htarget, smul_smul, hcancel, one_smul,
    pullback_pullback_basis b x hs π I]

private theorem coe_branchRestrict_pullbackLogForms_basis [LinearOrder ι] {n : ℕ}
    (hxk : 0 < n → D A Tk (algebraMap Q Tk (π (x k))) = 0) (I : Set.powersetCard ι n) :
    (branchRestrict Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) n (b.exteriorPower n I))).val =
      pullback (IsScalarTower.toAlgHom A Q Tk) n (pullback π n (b.exteriorPower n I)) := by
  by_cases hkI : k ∈ I.val
  · have hzero : (branchRestrict Tk b x s hs hreg hx π k n
        (pullbackLogForms T (∏ i ∈ s, x i) n (b.exteriorPower n I))).val = 0 := by
      simp only [pullbackLogForms_exteriorPower_basis_eq_smul_logFormsBasis T b x s hs hreg hx I,
        map_smulₛₗ, branchRestrict_basis_eq, targetBasisForm_of_mem _ _ _ _ hkI,
        smul_zero, ZeroMemClass.coe_zero]
    rw [hzero, pullback_pullback_basis b x hs π I, exteriorPower.ιMulti_family]
    obtain ⟨m, hm⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I k).mpr hkI
    symm
    apply (exteriorPower.ιMulti Tk n).map_coord_zero m
    simp only [Function.comp_apply, hm, hxk (Nat.zero_lt_of_lt m.isLt)]
  · exact coe_branchRestrict_pullbackLogForms_basis_of_notMem b x s hs hreg hx π k I hkI

private theorem branchRestrict_pullbackLogForms_aux {n : ℕ}
    (hxk : 0 < n → D A Tk (algebraMap Q Tk (π (x k))) = 0) (ω : Forms A R n) :
    branchRestrict Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) n ω) =
      pullbackLogForms Tk (∏ j ∈ s.erase k, π (x j)) n (pullback π n ω) := by
  apply Subtype.ext
  rw [coe_pullbackLogForms]
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have he : (logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n).subtype ∘ₛₗ
      (branchRestrict Tk b x s hs hreg hx π k n ∘ₛₗ
        pullbackLogForms T (∏ i ∈ s, x i) n) =
        pullbackTowerLinear A Q Tk n ∘ₛₗ pullback π n := by
    apply (b.exteriorPower n).ext
    intro I
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, pullbackTowerLinear_apply] using
        coe_branchRestrict_pullbackLogForms_basis (Tk := Tk) b x s hs hreg hx π k hxk I
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, pullbackTowerLinear_apply] using
    DFunLike.congr_fun he ω

variable (Tk) in
/-- Branch restriction commutes with regular pullback in degree zero. -/
@[simp]
theorem branchRestrict_pullbackLogForms_zero (ω : Forms A R 0) :
    branchRestrict Tk b x s hs hreg hx π k 0
      (pullbackLogForms T (∏ i ∈ s, x i) 0 ω) =
      pullbackLogForms Tk (∏ j ∈ s.erase k, π (x j)) 0 (pullback π 0 ω) :=
  branchRestrict_pullbackLogForms_aux b x s hs hreg hx π k
    (fun h ↦ False.elim ((Nat.lt_irrefl 0) h)) ω

variable (Tk) in
/-- Branch restriction commutes with regular pullback when the branch coordinate has vanishing
differential over the base ring in the target. -/
theorem branchRestrict_pullbackLogForms_of_D_eq_zero (hxk : D A Q (π (x k)) = 0) {n : ℕ}
    (ω : Forms A R n) :
    branchRestrict Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) n ω) =
      pullbackLogForms Tk (∏ j ∈ s.erase k, π (x j)) n (pullback π n ω) := by
  apply branchRestrict_pullbackLogForms_aux b x s hs hreg hx π k _ ω
  intro _
  rw [← IsScalarTower.coe_toAlgHom' A Q Tk, ← mapSemilinear_D, hxk, map_zero]

variable (Tk) in
/-- On regular forms pulled back from `R`, `branchRestrict` agrees with pullback along `π`
whenever `π (x k) = 0`. -/
@[simp]
theorem branchRestrict_pullbackLogForms (hxk : π (x k) = 0) {n : ℕ} (ω : Forms A R n) :
    branchRestrict Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) n ω) =
      pullbackLogForms Tk (∏ j ∈ s.erase k, π (x j)) n (pullback π n ω) :=
  branchRestrict_pullbackLogForms_of_D_eq_zero Tk b x s hs hreg hx π k (by rw [hxk, map_zero]) ω

variable (Tk) in
/-- `branchRestrict` sends a regular `0`-form `pullback r` to `π r`. -/
theorem zeroEquiv_branchRestrict_pullbackLogForms_zero (ω : Forms A R 0) :
    exteriorPower.zeroEquiv Tk Ω[Tk⁄A]
      (branchRestrict Tk b x s hs hreg hx π k 0
        (pullbackLogForms T (∏ i ∈ s, x i) 0 ω)).val =
      algebraMap Q Tk (π (exteriorPower.zeroEquiv R Ω[R⁄A] ω)) := by
  rw [branchRestrict_pullbackLogForms_zero, coe_pullbackLogForms, zeroEquiv_pullback,
    zeroEquiv_pullback, IsScalarTower.coe_toAlgHom']

variable (Tk) in
/-- `branchResidue` vanishes on every regular `(n + 1)`-form pulled back from `R` whenever
`k ∈ s` and `π (x k) = 0`. -/
@[simp]
theorem branchResidue_pullbackLogForms (hk : k ∈ s) (hxk : π (x k) = 0) {n : ℕ}
    (ω : Forms A R (n + 1)) :
    branchResidue Tk b x s hs hreg hx π k n
      (pullbackLogForms T (∏ i ∈ s, x i) (n + 1) ω) = 0 := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  obtain rfl : ‹DecidableEq ι› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  have he : branchResidue Tk b x s hs hreg hx π k n ∘ₛₗ
      pullbackLogForms T (∏ i ∈ s, x i) (n + 1) = 0 := by
    apply (b.exteriorPower (n + 1)).ext
    intro I
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    simp only [pullbackLogForms_exteriorPower_basis_eq_smul_logFormsBasis T b x s hs hreg hx I,
      map_smulₛₗ, RingHom.coe_coe]
    by_cases hkI : k ∈ I.val
    · have hmem : k ∈ I.val ∩ s := Finset.mem_inter.mpr ⟨hkI, hk⟩
      rw [map_prod, Finset.prod_eq_zero (f := fun i ↦ π (x i)) hmem hxk, zero_smul]
    · rw [branchResidue_logFormsBasis_of_notMem b x s hs hreg hx π k hkI, smul_zero]
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun he ω

variable (Tk) in
/-- The residue of a wedge of positive-degree forms vanishes when both residues vanish. -/
theorem branchResidue_logFormsWedge_eq_zero {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) (p + 1)) (β : logForms A R T (∏ i ∈ s, x i) (q + 1))
    (hα : branchResidue Tk b x s hs hreg hx π k p α = 0)
    (hβ : branchResidue Tk b x s hs hreg hx π k q β = 0) :
    branchResidue Tk b x s hs hreg hx π k ((p + 1) + q)
      (logFormsWedge T b x s hs hreg hx (p + 1) (q + 1) α β) = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_branchResidue_logFormsWedge, hα, hβ]
  simp

private theorem branchResidue_mul_eq_zero_of_res_eq_zero {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) 1) (β : logForms A R T (∏ i ∈ s, x i) (n + 1))
    (hα : branchResidue Tk b x s hs hreg hx π k 0 α = 0)
    (hβ : branchResidue Tk b x s hs hreg hx π k n β = 0) :
    ∃ ω : logForms A R T (∏ i ∈ s, x i) (n + 2),
      ((ω : Forms A T (n + 2)) : ExteriorAlgebra T Ω[T⁄A]) =
        ((α : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
          ((β : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) ∧
      branchResidue Tk b x s hs hreg hx π k (n + 1) ω = 0 := by
  -- Index by the residue degree so `Nat.one_add` transports both the wedge and its residue.
  let P (m : ℕ) := ∃ ω : logForms A R T (∏ i ∈ s, x i) (m + 1),
    ((ω : Forms A T (m + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
      ((α : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) ∧
    branchResidue Tk b x s hs hreg hx π k m ω = 0
  have hw : P (1 + n) :=
    ⟨_, coe_logFormsWedge b x s hs hreg hx 1 (n + 1) α β,
      branchResidue_logFormsWedge_eq_zero Tk b x s hs hreg hx π k α β hα hβ⟩
  rw [Nat.one_add] at hw
  exact hw

private theorem branchResidue_of_coe_eq_dlogForm_mul_add_aux (hk : k ∈ s) (u : Rˣ)
    (t : Tˣ) (ht : (t : T) = algebraMap R T (↑u * x k))
    {n : ℕ} (η γ : logForms A R T (∏ i ∈ s, x i) (n + 1))
    (β : logForms A R T (∏ i ∈ s, x i) n)
    (hη : ((η : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
      (dlogForm A T t : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) +
        ((γ : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]))
    (hex : ∃ ω : logForms A R T (∏ i ∈ s, x i) (n + 1),
      ((ω : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
        ((pullbackLogForms T (∏ i ∈ s, x i) 1 (dlogForm A R u) : Forms A T 1) :
          ExteriorAlgebra T Ω[T⁄A]) *
          ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) ∧
      branchResidue Tk b x s hs hreg hx π k n ω = 0)
    (hγ : branchResidue Tk b x s hs hreg hx π k n γ = 0) :
    branchResidue Tk b x s hs hreg hx π k n η =
      branchRestrict Tk b x s hs hreg hx π k n β := by
  obtain ⟨ω, hωcoe, hωres⟩ := hex
  obtain ⟨ζ, hζcoe, _⟩ :=
    exists_logFormsWedge_basisOne_left b x s hs hreg hx k β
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
    rw [← hαcoe, ← hωcoe, ← hζcoe]
    simp only [Submodule.coe_add, add_assoc]
  rw [hη_eq, map_add, map_add, hωres, hγ, zero_add, add_zero,
    branchResidue_of_coe_eq_logFormsBasisOne_mul Tk b x s hs hreg hx π k ζ β hζcoe]

variable (Tk) in
/-- For a branch equation `t = u · x_k`, a logarithmic `0`-form `β`, and a `1`-form `γ` with zero
residue, the residue of `dt/t ∧ β + γ` is `branchRestrict β`. -/
theorem branchResidue_zero_of_coe_eq_dlogForm_mul_add (hk : k ∈ s) (hxk : π (x k) = 0)
    (u : Rˣ) (t : Tˣ) (ht : (t : T) = algebraMap R T (↑u * x k))
    (η γ : logForms A R T (∏ i ∈ s, x i) 1) (β : logForms A R T (∏ i ∈ s, x i) 0)
    (hη : ((η : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) =
      (dlogForm A T t : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T 0) : ExteriorAlgebra T Ω[T⁄A]) +
        ((γ : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]))
    (hγ : branchResidue Tk b x s hs hreg hx π k 0 γ = 0) :
    branchResidue Tk b x s hs hreg hx π k 0 η =
      branchRestrict Tk b x s hs hreg hx π k 0 β := by
  refine branchResidue_of_coe_eq_dlogForm_mul_add_aux b x s hs hreg hx π k hk u t ht η γ β hη ?_ hγ
  obtain ⟨δ, hδ⟩ := (mem_logForms_zero_iff b x s hs hreg hx β.val).mp β.property
  let θ : Forms A R 1 :=
    GradedMonoid.GMul.mul (A := fun i ↦ Forms A R i) (dlogForm A R u) δ
  refine ⟨_, ?_, branchResidue_pullbackLogForms Tk b x s hs hreg hx π k hk hxk θ⟩
  rw [← hδ]
  simpa only [SetLike.coe_gMul, coe_pullbackLogForms] using congrArg Subtype.val
    (pullback_wedge (IsScalarTower.toAlgHom A R T) (dlogForm A R u) δ)

variable (Tk) in
/-- For a branch equation `t = u · x_k` and positive-degree logarithmic forms `β` and `γ` with
zero residue, the residue of `dt/t ∧ β + γ` is `branchRestrict β`. -/
theorem branchResidue_of_coe_eq_dlogForm_mul_add (hk : k ∈ s) (hxk : π (x k) = 0) (u : Rˣ)
    (t : Tˣ) (ht : (t : T) = algebraMap R T (↑u * x k))
    {n : ℕ} (η γ : logForms A R T (∏ i ∈ s, x i) (n + 2))
    (β : logForms A R T (∏ i ∈ s, x i) (n + 1))
    (hη : ((η : Forms A T (n + 2)) : ExteriorAlgebra T Ω[T⁄A]) =
      (dlogForm A T t : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) +
        ((γ : Forms A T (n + 2)) : ExteriorAlgebra T Ω[T⁄A]))
    (hβ : branchResidue Tk b x s hs hreg hx π k n β = 0)
    (hγ : branchResidue Tk b x s hs hreg hx π k (n + 1) γ = 0) :
    branchResidue Tk b x s hs hreg hx π k (n + 1) η =
      branchRestrict Tk b x s hs hreg hx π k (n + 1) β := by
  exact branchResidue_of_coe_eq_dlogForm_mul_add_aux b x s hs hreg hx π k hk u t ht η γ β hη
    (branchResidue_mul_eq_zero_of_res_eq_zero b x s hs hreg hx π k
      (pullbackLogForms T (∏ i ∈ s, x i) 1 (dlogForm A R u)) β
      (branchResidue_pullbackLogForms Tk b x s hs hreg hx π k hk hxk (dlogForm A R u))
      hβ) hγ

end Core

end TauCeti.DeRham
