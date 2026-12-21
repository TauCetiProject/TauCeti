/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.RingTheory.DeRham.Logarithmic.Basic

import TauCeti.Algebra.WordFiltration.Basic
import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Contraction

/-!
# Branch residues on affine logarithmic differential forms

In normal crossings coordinates `x : ι → R` with `f = ∏ i ∈ s, x i` and `T = R[1/f]`, choose
any index `k` and algebra map `π : R →ₐ[A] Q`. Set `Tk = Q[1/∏ j ∈ s.erase k, π (x j)]`.
The maps `TauCeti.DeRham.branchRestrict` and `TauCeti.DeRham.branchResidue` operate on logarithmic
basis coefficients. When `k ∈ s` and `π (x k) = 0`, for example for the quotient `Q = R/(x k)`,
they give the restriction to the branch and its Poincaré residue.

* `branchRestrict` kills the `k`-th basis one-form, sends `dx_j / x_j` (`j ∈ s.erase k`) to
  `d(π x_j) / π x_j`, and sends the other basis one-forms to `d(π x_j)`.
* `branchResidue` is the `(π : R →+* Q)`-semilinear map `Ωⁿ⁺¹(log D) → Ωⁿ_Q(log D')` extracting
  the left coefficient of the `k`-th basis one-form via `ExteriorAlgebra.semilinearContraction`
  and the equivalence `⋀[R]ⁿ⁺¹ Ω¹(log D) ≃ₗ[R] Ωⁿ⁺¹(log D)`.

## Main results

* `TauCeti.DeRham.branchResidue_of_coe_eq_basisOne_mul` and
  `TauCeti.DeRham.branchResidue_dlogForm_unit_mul_wedge_add`: for a branch equation
  `t = u · x_k` (`u : Rˣ`) with `k ∈ s` and `π (x_k) = 0`,
  `Res_k (dt/t ∧ β + γ) = β|_k` when `γ` has zero residue and `β` has zero residue in positive
  degree.
* `TauCeti.DeRham.coe_branchRestrict_pullback` and `TauCeti.DeRham.branchResidue_pullback`:
  when `π (x_k) = 0`, `branchRestrict` agrees with pullback along `π` on regular forms.
  When also `k ∈ s`, `branchResidue` vanishes on regular forms.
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

private noncomputable def resPairVal (i : ι) : Tk × Ω[Tk⁄A] :=
  (if i = k then 1 else 0, targetOne (Tk := Tk) x s π k i)

omit [IsScalarTower A Q Tk] in
private theorem extDeriv_ι_targetOne (i : ι) :
    KaehlerDeRham.extDeriv A Tk (ExteriorAlgebra.ι Tk (targetOne (Tk := Tk) x s π k i)) = 0 := by
  rw [targetOne]; by_cases h1 : i = k
  · simp [h1]
  · rw [ite_eq_right h1]; by_cases h2 : i ∈ s.erase k
    · rw [logBasisFactor_of_mem _ _ h2, map_smul]
      have hu := IsLocalization.Away.isUnit_of_dvd (S := Tk) (∏ j ∈ s.erase k, π (x j))
        (Finset.dvd_prod_of_mem (fun i ↦ π (x i)) h2)
      simpa only [IsUnit.unit_spec] using KaehlerDeRham.extDeriv_units_inv_smul_ι_D (R := A) hu.unit
    · rw [logBasisFactor_of_notMem _ _ h2, one_smul]; exact KaehlerDeRham.extDeriv_ι_D _

omit [IsScalarTower A Q Tk] in
private theorem targetBasisForm_prod_eq_of_notMem [LinearOrder ι] {n : ℕ}
    (J : Set.powersetCard ι n) (hkJ : k ∉ J.val) :
    ((J.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk)).prod =
      (∏ i ∈ J.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i) •
        (List.ofFn fun m ↦ ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
          (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m)))))).prod := by
  have hlist : (J.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk) =
      List.ofFn fun m : Fin n ↦
        logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) (Set.powersetCard.ofFinEmbEquiv.symm J m) •
          ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
            (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m))))) :=
    by
      rw [← Finset.listMap_orderEmbOfFin_finRange J.val (Set.powersetCard.card_eq J),
        List.ofFn_eq_map, List.map_map, List.map_map]
      refine List.map_congr_left fun m _ ↦ ?_
      have hne : Set.powersetCard.ofFinEmbEquiv.symm J m ≠ k := fun h ↦
        hkJ ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J k).mp ⟨m, h⟩)
      simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply] at hne ⊢
      rw [targetOne, ite_eq_right hne, map_smul]
  rw [hlist, ← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm J]
  exact (MultilinearMap.mkPiAlgebraFin Tk n (ExteriorAlgebra Tk Ω[Tk⁄A])).map_smul_univ
    (fun m ↦ logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k)
      (Set.powersetCard.ofFinEmbEquiv.symm J m))
    (fun m ↦ ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
      (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m))))))

omit [IsScalarTower A Q Tk] in
private theorem target_prod_zero [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n)
    (hkJ : k ∈ J.val) :
    ((J.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk)).prod = 0 :=
  List.prod_eq_zero <| by
    simp only [List.mem_map]; exact ⟨_, ⟨k, (Finset.mem_sort _).mpr hkJ, rfl⟩, by simp [targetOne]⟩

omit [IsScalarTower A Q Tk] in
private theorem target_prod_closed [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    KaehlerDeRham.extDeriv A Tk
      ((J.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk)).prod = 0 := by
  refine (KaehlerDeRham.isDGAlgebra A Tk).mem_cycles.mp (Subalgebra.list_prod_mem _ fun v hv ↦ ?_)
  obtain ⟨_, ⟨i, _, rfl⟩, rfl⟩ := by simpa only [List.mem_map] using hv
  exact (IsDGAlgebra.mem_cycles _).mpr (extDeriv_ι_targetOne (Tk := Tk) x s π k i)

private theorem targetBasisForm_mem_logForms [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    let z := ((J.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk)).prod
    ∃ hz : z ∈ ⋀[Tk]^n Ω[Tk⁄A],
      (⟨z, hz⟩ : Forms A Tk n) ∈ logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n := by
  have hz : ((J.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk)).prod ∈
      ⋀[Tk]^n Ω[Tk⁄A] := by
    have hm := TauCeti.Algebra.prod_map_mem_range_pow (ExteriorAlgebra.ι Tk)
      (J.val.sort.map (targetOne (Tk := Tk) x s π k))
    rwa [List.length_map, Finset.length_sort, Set.powersetCard.card_eq J] at hm
  refine ⟨hz, ?_⟩
  by_cases hkJ : k ∈ J.val
  · have h0 := target_prod_zero (Tk := Tk) x s π k J hkJ
    exact (show (⟨_, hz⟩ : Forms A Tk n) = 0 from Subtype.ext h0) ▸ Submodule.zero_mem _
  · let e := Set.powersetCard.ofFinEmbEquiv.symm J
    have hmul : (∏ j ∈ s.erase k, π (x j)) • (⟨_, hz⟩ : Forms A Tk n) =
        pullback (IsScalarTower.toAlgHom A Q Tk) n ((∏ j ∈ s.erase k \ J.val, π (x j)) •
          exteriorPower.ιMulti Q n (fun m ↦ D A Q (π (x (e m))))) := Subtype.ext <| by
      rw [Submodule.coe_smul_of_tower, ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk),
        pullback_toAlgHom_smul, pullback_ιMulti, Submodule.coe_smul_of_tower,
        exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
        ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk)]
      dsimp only
      rw [targetBasisForm_prod_eq_of_notMem (Tk := Tk) x s π k J hkJ, smul_smul,
        prod_mul_prod_logBasisFactor]
      simp only [Function.comp_apply, mapSemilinear_D, IsScalarTower.coe_toAlgHom']
      -- The scalar-tower pullback and the target generators use the same algebra map on
      -- each differential in the ordered list.
      rfl
    have hd : d A Tk n ⟨_, hz⟩ = 0 := Subtype.ext <| by
      rw [coe_d, ZeroMemClass.coe_zero]
      exact target_prod_closed (Tk := Tk) x s π k J
    rw [mem_logForms_iff]; exact ⟨⟨_, hmul.symm⟩, ⟨0, by rw [hd, smul_zero, map_zero]⟩⟩

private noncomputable def targetBasisForm [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  let h := targetBasisForm_mem_logForms (Tk := Tk) x s π k J; ⟨⟨_, h.1⟩, h.2⟩

private theorem coe_targetBasisForm_of_notMem [LinearOrder ι] {n : ℕ}
    (J : Set.powersetCard ι n) (hkJ : k ∉ J.val) :
    ((targetBasisForm (Tk := Tk) x s π k J : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      (∏ i ∈ J.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i) •
        (List.ofFn fun m ↦ ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
          (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m)))))).prod :=
  targetBasisForm_prod_eq_of_notMem (Tk := Tk) x s π k J hkJ

private theorem targetBasisForm_of_mem [LinearOrder ι] {n : ℕ}
    {J : Set.powersetCard ι n} (hkJ : k ∈ J.val) :
    targetBasisForm (Tk := Tk) x s π k J = 0 := Subtype.ext <| Subtype.ext <|
  target_prod_zero (Tk := Tk) x s π k J hkJ

private theorem logD_targetBasisForm [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n (targetBasisForm (Tk := Tk) x s π k J) = 0 :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_logD, coe_d, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
    exact target_prod_closed (Tk := Tk) x s π k J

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

variable (T) in
private noncomputable def resPairHom :
    logForms A R T (∏ i ∈ s, x i) 1 →ₛₗ[(algebraMap Q Tk).comp (π : R →+* Q)] Tk × Ω[Tk⁄A] :=
  ((logFormsBasisOne T b x s hs hreg hx).semilinearMapEquivFun A
    ((algebraMap Q Tk).comp (π : R →+* Q))).symm (resPairVal (Tk := Tk) x s π k)

variable (T) in
private noncomputable def resRestrictHom :
    ExteriorAlgebra R (logForms A R T (∏ i ∈ s, x i) 1) →+* ExteriorAlgebra Tk Ω[Tk⁄A] :=
  ExteriorAlgebra.semilinearMap
    (LinearMap.snd Tk Tk Ω[Tk⁄A] ∘ₛₗ resPairHom T (Tk := Tk) b x s hs hreg hx π k)

omit [IsScalarTower A Q Tk] in
private theorem resRestrictHom_def :
    resRestrictHom T (Tk := Tk) b x s hs hreg hx π k =
      ExteriorAlgebra.semilinearMap
        (LinearMap.snd Tk Tk Ω[Tk⁄A] ∘ₛₗ resPairHom T (Tk := Tk) b x s hs hreg hx π k) :=
  rfl

omit [IsScalarTower A Q Tk] in
private theorem resRestrictHom_ι_basisOne (i : ι) :
    resRestrictHom T (Tk := Tk) b x s hs hreg hx π k
      (ExteriorAlgebra.ι R (logFormsBasisOne T b x s hs hreg hx i)) =
      ExteriorAlgebra.ι Tk (targetOne (Tk := Tk) x s π k i) := by
  simp [resRestrictHom, resPairHom, ExteriorAlgebra.semilinearMap_ι, resPairVal]

private theorem resRestrictHom_smul (r : R)
    (z : ExteriorAlgebra R (logForms A R T (∏ i ∈ s, x i) 1)) :
    resRestrictHom T (Tk := Tk) b x s hs hreg hx π k (r • z) =
      π r • resRestrictHom T (Tk := Tk) b x s hs hreg hx π k z := by
  rw [resRestrictHom, ExteriorAlgebra.semilinearMap_smul, RingHom.comp_apply, RingHom.coe_coe,
    IsScalarTower.algebraMap_smul]

omit [IsScalarTower A Q Tk] in
private theorem resContract_prod_of_notMem {l : List ι} (hl : k ∉ l) :
    ExteriorAlgebra.semilinearContraction (resPairHom T (Tk := Tk) b x s hs hreg hx π k)
      (((l.map (logFormsBasisOne T b x s hs hreg hx)).map (ExteriorAlgebra.ι R)).prod) = 0 := by
  induction l with
  | nil => simp
  | cons i is ih =>
    have hik : i ≠ k := fun h ↦ hl (by simp [h])
    simp only [List.map_cons, List.prod_cons]
    rw [ExteriorAlgebra.semilinearContraction_ι_mul,
      ih (fun h ↦ hl (List.mem_cons_of_mem i h)), mul_zero, sub_zero]
    simp [resPairHom, resPairVal, hik]

/-- The coefficient map along `π : R →ₐ[A] Q` that kills the `k`-th logarithmic basis one-form
and sends the others to their corresponding forms over `Q`. When `k ∈ s` and `π (x k) = 0`,
this is restriction of logarithmic forms to the branch `k`. -/
noncomputable def branchRestrict (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) n →ₛₗ[(π : R →+* Q)]
      logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  letI : LinearOrder ι := coordinateOrder ι
  ((logFormsBasisUnordered (T := T) b x s hs hreg hx n).semilinearMapEquivFun A
    (π : R →+* Q)).symm
    (targetBasisForm (Tk := Tk) x s π k)

/-- The left coefficient of the `k`-th logarithmic basis one-form, mapped along
`π : R →ₐ[A] Q`. When `k ∈ s` and `π (x k) = 0`, this is the Poincaré branch residue. -/
noncomputable def branchResidue (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) (n + 1) →ₛₗ[(π : R →+* Q)]
      logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  letI : LinearOrder ι := coordinateOrder ι
  ((logFormsBasisUnordered (T := T) b x s hs hreg hx (n + 1)).semilinearMapEquivFun A
    (π : R →+* Q)).symm
    fun I ↦ if hkI : k ∈ I.val then
      TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
        targetBasisForm (Tk := Tk) x s π k (Set.powersetCard.eraseOfMem I hkI)
    else 0

private theorem coe_targetBasisForm [LinearOrder ι] {n : ℕ} (I : Set.powersetCard ι n) :
    ((targetBasisForm (Tk := Tk) x s π k I : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ((I.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk)).prod :=
  rfl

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
    (F : ExteriorAlgebra R (logForms A R T (∏ i ∈ s, x i) 1) →ₛₗ[(π : R →+* Q)]
      ExteriorAlgebra Tk Ω[Tk⁄A])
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
  have he : coeTarget ∘ₛₗ fL = F ∘ₛₗ coeSource := B.ext fun I ↦ by
    change ((fL (B I) : Forms A Tk m) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      F ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm (B I)).val
    rw [show fL (B I) = f I from
        Module.Basis.semilinearMapEquivFun_symm_apply_basis A B (π : R →+* Q) f I,
      hf, coe_exteriorPowerLogFormsEquiv_symm_basis T]
  exact DFunLike.congr_fun he η

private theorem coe_branchRestrict_eq_resRestrict {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) n) :
    ((branchRestrict (Tk := Tk) b x s hs hreg hx π k n η : Forms A Tk n) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      resRestrictHom T (Tk := Tk) b x s hs hreg hx π k
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm η).val := by
  let : LinearOrder ι := coordinateOrder ι
  rw [branchRestrict, logFormsBasisUnordered_eq]
  exact coe_semilinearMapEquivFun_symm b x s hs hreg hx π k
    (targetBasisForm (Tk := Tk) x s π k)
    { (resRestrictHom T (Tk := Tk) b x s hs hreg hx π k).toAddMonoidHom with
      map_smul' := resRestrictHom_smul (T := T) b x s hs hreg hx π k }
    (coe_targetBasisForm_eq_resRestrict (T := T) (Tk := Tk) b x s hs hreg hx π k) η

private theorem targetBasisForm_contraction [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι (n + 1)) :
    ((((if hkI : k ∈ I.val then
        TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
          targetBasisForm (Tk := Tk) x s π k (Set.powersetCard.eraseOfMem I hkI)
      else 0) : logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n) : Forms A Tk n) :
        ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ExteriorAlgebra.semilinearContraction (resPairHom T (Tk := Tk) b x s hs hreg hx π k)
      ((I.val.sort.map (logFormsBasisOne T b x s hs hreg hx)).map (ExteriorAlgebra.ι R)).prod := by
  split_ifs with hkI
  · have hmul := TauCeti.ExteriorAlgebra.basis_singleton_mul_basis_erase
      (R := R) (M := logForms A R T (∏ i ∈ s, x i) 1)
      (logFormsBasisOne T b x s hs hreg hx) k I.val hkI
    rw [TauCeti.ExteriorAlgebra.basis_singleton,
      Module.Basis.exteriorAlgebra_eq_prod_map_sort,
      Module.Basis.exteriorAlgebra_eq_prod_map_sort] at hmul
    have hsign := congrArg (TauCeti.ExteriorAlgebra.basisEraseSign k I.val • ·) hmul
    simp only [smul_smul, ← sq, Int.units_sq, one_smul] at hsign
    rw [← hsign, map_zsmul_unit, ExteriorAlgebra.semilinearContraction_ι_mul]
    simp only [resPairHom, Module.Basis.semilinearMapEquivFun_symm_apply_basis, resPairVal,
      ↓reduceIte, targetOne, map_zero, zero_mul, sub_zero, one_smul, Units.smul_def,
      Submodule.coe_smul_of_tower, coe_targetBasisForm_eq_resRestrict
      (T := T) (Tk := Tk) b x s hs hreg hx π k (Set.powersetCard.eraseOfMem I hkI),
      Set.powersetCard.val_eraseOfMem]
    rw [resRestrictHom_def, resPairHom]
    -- The ordered basis and the branch API use different decidable equality instances.
    have herase : @Finset.erase ι (fun i j ↦ LinearOrder.toDecidableEq i j) I.val k =
        I.val.erase k := by
      ext i
      simp only [Finset.mem_erase]
    rw [herase]
  · rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
      resContract_prod_of_notMem (Tk := Tk) b x s hs hreg hx π k
        (fun h ↦ hkI ((Finset.mem_sort _).mp h))]

private theorem coe_branchResidue_eq_semilinearContraction {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) (n + 1)) :
    ((branchResidue (Tk := Tk) b x s hs hreg hx π k n η : Forms A Tk n) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ExteriorAlgebra.semilinearContraction (resPairHom T (Tk := Tk) b x s hs hreg hx π k)
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 1)).symm η).val := by
  let : LinearOrder ι := coordinateOrder ι
  rw [branchResidue, logFormsBasisUnordered_eq]
  let F : ExteriorAlgebra R (logForms A R T (∏ i ∈ s, x i) 1) →ₛₗ[
      (algebraMap Q Tk).comp (π : R →+* Q)] ExteriorAlgebra Tk Ω[Tk⁄A] :=
    ExteriorAlgebra.semilinearContraction (resPairHom T (Tk := Tk) b x s hs hreg hx π k)
  exact coe_semilinearMapEquivFun_symm b x s hs hreg hx π k
    (fun I ↦ if hkI : k ∈ I.val then
      TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
        targetBasisForm (Tk := Tk) x s π k (Set.powersetCard.eraseOfMem I hkI)
      else 0)
    { toFun := F
      map_add' := map_add F
      map_smul' := fun r z ↦ by
        simpa only [RingHom.comp_apply, RingHom.coe_coe, IsScalarTower.algebraMap_smul] using
          map_smulₛₗ F r z }
    (targetBasisForm_contraction (T := T) (Tk := Tk) b x s hs hreg hx π k) η

/-- `branchRestrict` annihilates the `k`-th logarithmic basis one-form. -/
@[simp]
theorem branchRestrict_logFormsBasisOne_self :
    branchRestrict (Tk := Tk) b x s hs hreg hx π k 1 (logFormsBasisOne T b x s hs hreg hx k) = 0 :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchRestrict_eq_resRestrict, coe_exteriorPowerLogFormsEquiv_symm_basisOne,
      resRestrictHom_ι_basisOne]
    simp [targetOne]

/-- On `dx_j / x_j` for `j ∈ s.erase k`, `branchRestrict` produces `d(π x_j) / π x_j`. -/
theorem coe_branchRestrict_logFormsBasisOne_of_mem {j : ι} (hj : j ∈ s.erase k) :
    (branchRestrict (Tk := Tk) b x s hs hreg hx π k 1 (logFormsBasisOne T b x s hs hreg hx j) :
      Forms A Tk 1) =
      dlogForm A Tk (IsLocalization.Away.isUnit_of_dvd (S := Tk) (∏ i ∈ s.erase k, π (x i))
        (Finset.dvd_prod_of_mem (fun i ↦ π (x i)) hj)).unit :=
  Subtype.ext <| by
    rw [coe_branchRestrict_eq_resRestrict, coe_exteriorPowerLogFormsEquiv_symm_basisOne,
      resRestrictHom_ι_basisOne,
      targetOne, ite_eq_right (Finset.ne_of_mem_erase hj), logBasisFactor_of_mem _ _ hj,
      coe_dlogForm, map_smul, IsUnit.unit_spec]

/-- On `dx_j` for `j ∉ s`, `branchRestrict` produces `d(π x_j)`. -/
theorem coe_branchRestrict_logFormsBasisOne_of_notMem {j : ι} (hj : j ∉ s) (hjk : j ≠ k) :
    (branchRestrict (Tk := Tk) b x s hs hreg hx π k 1 (logFormsBasisOne T b x s hs hreg hx j) :
      Forms A Tk 1) =
      pullback (IsScalarTower.toAlgHom A Q Tk) 1
        (exteriorPower.ιMulti Q 1 fun _ ↦ D A Q (π (x j))) :=
  Subtype.ext <| by
    have hne : j ∉ s.erase k := fun h ↦ hj (Finset.erase_subset _ _ h)
    rw [coe_branchRestrict_eq_resRestrict, coe_exteriorPowerLogFormsEquiv_symm_basisOne,
      resRestrictHom_ι_basisOne,
      targetOne, ite_eq_right hjk, logBasisFactor_of_notMem _ _ hne, one_smul,
      pullback_ιMulti, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Function.comp_apply, mapSemilinear_D, IsScalarTower.coe_toAlgHom']

/-- `branchRestrict` is multiplicative for the wedge product inside `ExteriorAlgebra Tk Ω[Tk⁄A]`. -/
theorem coe_branchRestrict_logFormsWedge {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) p) (β : logForms A R T (∏ i ∈ s, x i) q) :
    ((branchRestrict (Tk := Tk) b x s hs hreg hx π k (p + q)
        (logFormsWedge T b x s hs hreg hx p q α β) : Forms A Tk (p + q)) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ((branchRestrict (Tk := Tk) b x s hs hreg hx π k p α : Forms A Tk p) :
          ExteriorAlgebra Tk Ω[Tk⁄A]) *
        ((branchRestrict (Tk := Tk) b x s hs hreg hx π k q β : Forms A Tk q) :
          ExteriorAlgebra Tk Ω[Tk⁄A]) := by
  rw [coe_branchRestrict_eq_resRestrict, coe_exteriorPowerLogFormsEquiv_symm_logFormsWedge, map_mul,
    coe_branchRestrict_eq_resRestrict, coe_branchRestrict_eq_resRestrict]

/-- `branchRestrict` sends a regular `0`-form `pullback r` to `π r`. -/
@[simp]
theorem zeroEquiv_branchRestrict_pullback_zero (ω : Forms A R 0) :
    exteriorPower.zeroEquiv Tk Ω[Tk⁄A]
      (branchRestrict (Tk := Tk) b x s hs hreg hx π k 0
        ⟨pullback (IsScalarTower.toAlgHom A R T) 0 ω, pullback_mem_logForms _ 0 ω⟩).val =
      algebraMap Q Tk (π (exteriorPower.zeroEquiv R Ω[R⁄A] ω)) := by
  let : LinearOrder ι := coordinateOrder ι
  set r := exteriorPower.zeroEquiv R Ω[R⁄A] ω
  let I0 : Set.powersetCard ι 0 := ⟨∅, Finset.card_empty⟩
  have hω : (⟨pullback (IsScalarTower.toAlgHom A R T) 0 ω, pullback_mem_logForms _ 0 ω⟩ :
      logForms A R T (∏ i ∈ s, x i) 0) = r • logFormsBasis T b x s hs hreg hx 0 I0 :=
    Subtype.ext <| (exteriorPower.zeroEquiv T Ω[T⁄A]).injective <| by
      rw [zeroEquiv_pullback, Submodule.coe_smul_of_tower,
        ← IsScalarTower.algebraMap_smul (R := R) (A := T), map_smul, smul_eq_mul]
      have hB : ((logFormsBasis T b x s hs hreg hx 0 I0 : Forms A T 0) :
          ExteriorAlgebra T Ω[T⁄A]) = 1 := by
        rw [← exteriorPowerLogFormsEquiv_ιMulti_family b x s hs hreg hx I0,
          exteriorPower.ιMulti_family, coe_exteriorPowerLogFormsEquiv_ιMulti]
        simp
      have : (logFormsBasis T b x s hs hreg hx 0 I0 : Forms A T 0) =
          exteriorPower.ιMulti T 0 Fin.elim0 := Subtype.ext (by simp [hB])
      rw [this, exteriorPower.zeroEquiv_ιMulti, mul_one]
      -- `r` names the degree-zero coordinate of `ω`, and the tower map is the algebra map.
      rfl
  rw [hω, map_smulₛₗ, RingHom.coe_coe, Submodule.coe_smul_of_tower,
    branchRestrict, logFormsBasisUnordered_eq, Module.Basis.semilinearMapEquivFun_symm_apply_basis,
    ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk), map_smul, smul_eq_mul]
  have hT : (targetBasisForm (Tk := Tk) x s π k I0 : Forms A Tk 0) =
      exteriorPower.ιMulti Tk 0 Fin.elim0 :=
    Subtype.ext (by rw [coe_targetBasisForm]; simp [I0])
  rw [hT, exteriorPower.zeroEquiv_ιMulti, mul_one]

/-- `branchResidue` sends the `k`-th logarithmic basis one-form to `1`. -/
@[simp]
theorem zeroEquiv_branchResidue_logFormsBasisOne_self :
    exteriorPower.zeroEquiv Tk Ω[Tk⁄A]
      (branchResidue (Tk := Tk) b x s hs hreg hx π k 0
        (logFormsBasisOne T b x s hs hreg hx k)).val = 1 := by
  have hval : (branchResidue (Tk := Tk) b x s hs hreg hx π k 0
      (logFormsBasisOne T b x s hs hreg hx k)).val = exteriorPower.ιMulti Tk 0 Fin.elim0 :=
    Subtype.ext <| by
      rw [coe_branchResidue_eq_semilinearContraction, coe_exteriorPowerLogFormsEquiv_symm_basisOne]
      simp [ExteriorAlgebra.semilinearContraction_ι, resPairHom, resPairVal,
        ExteriorAlgebra.ιMulti_apply]
  rw [hval, exteriorPower.zeroEquiv_ιMulti]

/-- The branch residue of `dx_j / x_j` or `dx_j` vanishes for every `j ≠ k`. -/
@[simp]
theorem branchResidue_logFormsBasisOne_of_ne {j : ι} (hjk : j ≠ k) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k 0 (logFormsBasisOne T b x s hs hreg hx j) = 0 :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchResidue_eq_semilinearContraction, coe_exteriorPowerLogFormsEquiv_symm_basisOne]
    simp [ExteriorAlgebra.semilinearContraction_ι, resPairHom, resPairVal, hjk]

private theorem branchRestrict_basis_eq [LinearOrder ι] {n : ℕ} (I : Set.powersetCard ι n) :
    branchRestrict (Tk := Tk) b x s hs hreg hx π k n (logFormsBasis T b x s hs hreg hx n I) =
      targetBasisForm (Tk := Tk) x s π k I :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchRestrict_eq_resRestrict, coe_exteriorPowerLogFormsEquiv_symm_basis T,
      ← coe_targetBasisForm_eq_resRestrict (Tk := Tk) b x s hs hreg hx π k I]

/-- Any basis form containing the `k`-th basis one-form vanishes under `branchRestrict`. -/
@[simp]
theorem branchRestrict_logFormsBasis_of_mem [LinearOrder ι] {n : ℕ}
    {I : Set.powersetCard ι n} (hkI : k ∈ I.val) :
    branchRestrict (Tk := Tk) b x s hs hreg hx π k n
      (logFormsBasis T b x s hs hreg hx n I) = 0 := by
  rw [branchRestrict_basis_eq, targetBasisForm_of_mem _ _ _ _ hkI]

/-- The restriction of a basis form avoiding the branch is the ordered product of the
restricted coordinate differentials, with their logarithmic factors. -/
theorem coe_branchRestrict_logFormsBasis_of_notMem [LinearOrder ι] {n : ℕ}
    {J : Set.powersetCard ι n} (hkJ : k ∉ J.val) :
    ((branchRestrict (Tk := Tk) b x s hs hreg hx π k n
      (logFormsBasis T b x s hs hreg hx n J) : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      (∏ i ∈ J.val, logBasisFactor Tk (fun i ↦ π (x i)) (s.erase k) i) •
        (List.ofFn fun m ↦ ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
          (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m)))))).prod := by
  rw [branchRestrict_basis_eq, coe_targetBasisForm_of_notMem _ _ _ _ J hkJ]

/-- Value of `branchResidue` on a normal-crossings logarithmic basis vector. -/
theorem branchResidue_logFormsBasis [LinearOrder ι] {n : ℕ} (I : Set.powersetCard ι (n + 1)) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx (n + 1) I) =
      if hkI : k ∈ I.val then
        TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
          branchRestrict (Tk := Tk) b x s hs hreg hx π k n
            (logFormsBasis T b x s hs hreg hx n (Set.powersetCard.eraseOfMem I hkI))
      else 0 :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchResidue_eq_semilinearContraction, coe_exteriorPowerLogFormsEquiv_symm_basis T]
    simp only [branchRestrict_basis_eq]
    exact (targetBasisForm_contraction (T := T) (Tk := Tk) b x s hs hreg hx π k I).symm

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
      coe_exteriorPowerLogFormsEquiv_symm_basisOne]

/-- `Res_k (e_k ∧ β) = β|_k` for any form factoring as `e_k ∧ β` inside
`ExteriorAlgebra T Ω[T⁄A]`, where `e_k` is the `k`-th logarithmic basis one-form. -/
theorem branchResidue_of_coe_eq_basisOne_mul {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) (n + 1)) (β : logForms A R T (∏ i ∈ s, x i) n)
    (hη : ((η : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
      ((logFormsBasisOne T b x s hs hreg hx k : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A])) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k n η =
      branchRestrict (Tk := Tk) b x s hs hreg hx π k n β := by
  obtain ⟨ξ, hξ, hξsymm⟩ :=
    exists_logFormsWedge_basisOne_left b x s hs hreg hx k β
  have hηξ : η = ξ := Subtype.ext (Subtype.ext (hη.trans hξ.symm))
  rw [hηξ]
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_branchResidue_eq_semilinearContraction, hξsymm,
    ExteriorAlgebra.semilinearContraction_ι_mul]
  simp only [resPairHom, Module.Basis.semilinearMapEquivFun_symm_apply_basis, resPairVal,
    ↓reduceIte,
    targetOne, map_zero, zero_mul, sub_zero, one_smul, coe_branchRestrict_eq_resRestrict,
    resRestrictHom]

/-- Graded Leibniz rule for `branchResidue` inside `ExteriorAlgebra Tk Ω[Tk⁄A]`. -/
theorem coe_branchResidue_logFormsWedge {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) (p + 1)) (β : logForms A R T (∏ i ∈ s, x i) (q + 1)) :
    ((branchResidue (Tk := Tk) b x s hs hreg hx π k ((p + 1) + q)
        (logFormsWedge T b x s hs hreg hx (p + 1) (q + 1) α β) :
          Forms A Tk ((p + 1) + q)) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      (-1 : ℤ) ^ (p + 1) •
        (((branchRestrict (Tk := Tk) b x s hs hreg hx π k (p + 1) α : Forms A Tk (p + 1)) :
            ExteriorAlgebra Tk Ω[Tk⁄A]) *
          ((branchResidue (Tk := Tk) b x s hs hreg hx π k q β : Forms A Tk q) :
            ExteriorAlgebra Tk Ω[Tk⁄A])) +
        ((branchResidue (Tk := Tk) b x s hs hreg hx π k p α : Forms A Tk p) :
            ExteriorAlgebra Tk Ω[Tk⁄A]) *
          ((branchRestrict (Tk := Tk) b x s hs hreg hx π k (q + 1) β : Forms A Tk (q + 1)) :
            ExteriorAlgebra Tk Ω[Tk⁄A]) := by
  -- Normalize the wedge degree from `(p + 1) + (q + 1)` to `((p + 1) + q) + 1`.
  rw [coe_branchResidue_eq_semilinearContraction,
    show ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (p + 1 + q + 1)).symm
      (logFormsWedge T b x s hs hreg hx (p + 1) (q + 1) α β)).val =
      ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (p + 1)).symm α).val *
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (q + 1)).symm β).val from
      coe_exteriorPowerLogFormsEquiv_symm_logFormsWedge b x s hs hreg hx α β,
    ExteriorAlgebra.semilinearContraction_mul]
  rw [← resRestrictHom_def,
    ← coe_branchRestrict_eq_resRestrict, ← coe_branchRestrict_eq_resRestrict,
    ← coe_branchResidue_eq_semilinearContraction, ← coe_branchResidue_eq_semilinearContraction,
    TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower
      (branchRestrict (Tk := Tk) b x s hs hreg hx π k (p + 1) α).val.property,
    smul_mul_assoc]
  norm_cast

/-- `Res_k (α ∧ e_k) = (-1)^p • α|_k` for the `k`-th logarithmic basis one-form `e_k`. -/
@[simp]
theorem branchResidue_logFormsWedge_basisOne_right (p : ℕ)
    (α : logForms A R T (∏ i ∈ s, x i) p) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k p
      (logFormsWedge T b x s hs hreg hx p 1 α (logFormsBasisOne T b x s hs hreg hx k)) =
      (-1 : ℤ) ^ p • branchRestrict (Tk := Tk) b x s hs hreg hx π k p α :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchResidue_eq_semilinearContraction,
      coe_exteriorPowerLogFormsEquiv_symm_logFormsWedge,
      coe_exteriorPowerLogFormsEquiv_symm_basisOne,
      ExteriorAlgebra.semilinearContraction_mul, ExteriorAlgebra.semilinearContraction_ι,
      ExteriorAlgebra.semilinearMap_ι]
    rw [← resRestrictHom_def, ← coe_branchRestrict_eq_resRestrict,
      TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower
        (branchRestrict (Tk := Tk) b x s hs hreg hx π k p α).val.property]
    simp only [resPairHom, LinearMap.comp_apply, LinearMap.snd_apply,
      Module.Basis.semilinearMapEquivFun_symm_apply_basis, resPairVal, ↓reduceIte, targetOne,
      map_zero, mul_zero, add_zero, map_one, mul_one, Submodule.coe_smul_of_tower]
    norm_cast

/-- `logD` vanishes on the `branchRestrict` image of every basis form. -/
@[simp]
theorem logD_branchRestrict_logFormsBasis [LinearOrder ι] {n : ℕ} (I : Set.powersetCard ι n) :
    logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n
      (branchRestrict (Tk := Tk) b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx n I)) = 0 := by
  rw [branchRestrict_basis_eq, logD_targetBasisForm]

/-- `logD` vanishes on the `branchResidue` image of every basis form. -/
@[simp]
theorem logD_branchResidue_logFormsBasis [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι (n + 1)) :
    logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n
      (branchResidue (Tk := Tk) b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx (n + 1) I)) = 0 := by
  rw [branchResidue_logFormsBasis]; split_ifs with hkI
  · rw [Units.smul_def, map_zsmul (logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n),
      logD_branchRestrict_logFormsBasis, smul_zero]
  · exact map_zero _

/-! ### Compatibility with pullback, exterior derivative, and branch equations -/

private theorem pullback_basis_as_logForms [LinearOrder ι]
    {n : ℕ} (I : Set.powersetCard ι n) :
    (⟨pullback (IsScalarTower.toAlgHom A R T) n (b.exteriorPower n I),
      pullback_mem_logForms _ n _⟩ : logForms A R T (∏ i ∈ s, x i) n) =
      (∏ i ∈ I.val ∩ s, x i) • logFormsBasis T b x s hs hreg hx n I := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower]
  -- The two intersections use different decidable equality instances but have the same elements.
  convert pullback_exteriorPower_basis_eq_smul_logFormsBasis (T := T) b x s hs hreg hx I using 2
  congr 1
  ext i
  simp only [Finset.mem_inter]

private theorem coe_branchRestrict_pullback_basis [LinearOrder ι] (hxk : π (x k) = 0)
    {n : ℕ} (I : Set.powersetCard ι n) :
    (branchRestrict (Tk := Tk) b x s hs hreg hx π k n
      ⟨pullback (IsScalarTower.toAlgHom A R T) n (b.exteriorPower n I),
        pullback_mem_logForms _ n _⟩).val =
      pullback (IsScalarTower.toAlgHom A Q Tk) n (pullback π n (b.exteriorPower n I)) := by
  apply Subtype.ext
  rw [pullback_basis_as_logForms b x s hs hreg hx I, map_smulₛₗ, RingHom.coe_coe,
    Submodule.coe_smul_of_tower, branchRestrict_basis_eq, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, pullback_ιMulti, pullback_ιMulti]
  by_cases hkI : k ∈ I.val
  · rw [targetBasisForm_of_mem _ _ _ _ hkI, ZeroMemClass.coe_zero, smul_zero,
      ZeroMemClass.coe_zero, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    symm; exact List.prod_eq_zero <| by
      simp only [List.mem_ofFn]
      obtain ⟨m, hget⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I k).mpr hkI
      refine ⟨m, ?_⟩
      simp only [Function.comp_apply, hget]
      rw [← hs k, mapSemilinear_D, hxk, map_zero, map_zero, map_zero]
  · rw [Submodule.coe_smul_of_tower, ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk),
      coe_targetBasisForm_of_notMem (Tk := Tk) x s π k I hkI, smul_smul]
    have heq : I.val ∩ s = I.val ∩ s.erase k := by
      ext i; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hi, his⟩ ↦ ⟨hi, fun h ↦ hkI (h ▸ hi), his⟩, fun ⟨hi, _, his⟩ ↦ ⟨hi, his⟩⟩
    rw [heq, map_prod, prod_mul_logBasisFactor (T := Tk) (fun i ↦ π (x i)) (s.erase k) I.val,
      one_smul,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    congr 2; funext m; simp only [Function.comp_apply]
    rw [← hs, mapSemilinear_D, mapSemilinear_D, IsScalarTower.coe_toAlgHom']

omit [DecidableEq ι] in
private noncomputable def pullbackLogForms (n : ℕ) :
    Forms A R n →ₗ[R] logForms A R T (∏ i ∈ s, x i) n :=
  (pullbackTowerLinear A R T n).codRestrict _ fun ω ↦ by
    rw [pullbackTowerLinear_apply]
    exact pullback_mem_logForms _ n ω

omit [DecidableEq ι] [IsLocalization.Away (∏ i ∈ s, x i) T] in
private theorem pullbackLogForms_apply {n : ℕ} (ω : Forms A R n) :
    pullbackLogForms (T := T) x s n ω =
      ⟨pullback (IsScalarTower.toAlgHom A R T) n ω, pullback_mem_logForms _ n ω⟩ := by
  apply Subtype.ext
  rw [pullbackLogForms, LinearMap.codRestrict_apply, pullbackTowerLinear_apply]

/-- On regular forms pulled back from `R`, `branchRestrict` agrees with pullback along `π`
whenever `π (x k) = 0`. -/
theorem coe_branchRestrict_pullback (hxk : π (x k) = 0) {n : ℕ}
    (ω : Forms A R n) :
    (branchRestrict (Tk := Tk) b x s hs hreg hx π k n
      ⟨pullback (IsScalarTower.toAlgHom A R T) n ω, pullback_mem_logForms _ n ω⟩).val =
      pullback (IsScalarTower.toAlgHom A Q Tk) n (pullback π n ω) := by
  let : LinearOrder ι := coordinateOrder ι
  have he : (logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n).subtype ∘ₛₗ
      (branchRestrict (Tk := Tk) b x s hs hreg hx π k n ∘ₛₗ pullbackLogForms (T := T) x s n) =
        pullbackTowerLinear A Q Tk n ∘ₛₗ pullback π n := by
    apply (b.exteriorPower n).ext
    intro I
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, pullbackLogForms_apply,
      pullbackTowerLinear_apply] using
        coe_branchRestrict_pullback_basis (Tk := Tk) b x s hs hreg hx π k hxk I
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, pullbackLogForms_apply,
    pullbackTowerLinear_apply] using DFunLike.congr_fun he ω

/-- `branchResidue` vanishes on every regular `(n + 1)`-form pulled back from `R` whenever
`k ∈ s` and `π (x k) = 0`. -/
@[simp]
theorem branchResidue_pullback (hk : k ∈ s) (hxk : π (x k) = 0) {n : ℕ}
    (ω : Forms A R (n + 1)) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k n
      ⟨pullback (IsScalarTower.toAlgHom A R T) (n + 1) ω,
        pullback_mem_logForms _ (n + 1) ω⟩ = 0 := by
  let : LinearOrder ι := coordinateOrder ι
  have he : branchResidue (Tk := Tk) b x s hs hreg hx π k n ∘ₛₗ
      pullbackLogForms (T := T) x s (n + 1) = 0 := by
    apply (b.exteriorPower (n + 1)).ext
    intro I
    simp only [LinearMap.comp_apply, pullbackLogForms_apply, LinearMap.zero_apply]
    rw [pullback_basis_as_logForms b x s hs hreg hx I, map_smulₛₗ, RingHom.coe_coe,
      branchResidue_logFormsBasis]
    split_ifs with hkI
    · rw [map_prod, Finset.prod_eq_zero (Finset.mem_inter.mpr ⟨hkI, hk⟩) hxk, zero_smul]
    · exact smul_zero _
  simpa only [LinearMap.comp_apply, pullbackLogForms_apply, LinearMap.zero_apply] using
    DFunLike.congr_fun he ω

/-- The residue of a wedge of positive-degree forms vanishes when both residues vanish. -/
theorem branchResidue_logFormsWedge_eq_zero {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) (p + 1)) (β : logForms A R T (∏ i ∈ s, x i) (q + 1))
    (hα : branchResidue (Tk := Tk) b x s hs hreg hx π k p α = 0)
    (hβ : branchResidue (Tk := Tk) b x s hs hreg hx π k q β = 0) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k ((p + 1) + q)
      (logFormsWedge T b x s hs hreg hx (p + 1) (q + 1) α β) = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_branchResidue_logFormsWedge, hα, hβ]
  simp

private theorem branchResidue_mul_eq_zero_of_res_eq_zero {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) 1) (β : logForms A R T (∏ i ∈ s, x i) (n + 1))
    (hα : branchResidue (Tk := Tk) b x s hs hreg hx π k 0 α = 0)
    (hβ : branchResidue (Tk := Tk) b x s hs hreg hx π k n β = 0) :
    ∃ ω : logForms A R T (∏ i ∈ s, x i) (n + 2),
      ((ω : Forms A T (n + 2)) : ExteriorAlgebra T Ω[T⁄A]) =
        ((α : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
          ((β : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) ∧
      branchResidue (Tk := Tk) b x s hs hreg hx π k (n + 1) ω = 0 := by
  let P (m : ℕ) := ∃ ω : logForms A R T (∏ i ∈ s, x i) (m + 1),
    ((ω : Forms A T (m + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
      ((α : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) ∧
    branchResidue (Tk := Tk) b x s hs hreg hx π k m ω = 0
  have hw : P (1 + n) :=
    ⟨_, coe_logFormsWedge b x s hs hreg hx 1 (n + 1) α β,
      branchResidue_logFormsWedge_eq_zero b x s hs hreg hx π k α β hα hβ⟩
  rw [Nat.one_add] at hw
  exact hw

/-- For a branch equation `t = u · x_k` (`u : Rˣ`) with `k ∈ s` and `π (x k) = 0`,
and logarithmic forms `β, γ` with vanishing residue along `k` in positive degrees,
`Res_k (dt/t ∧ β + γ) = β|_k`. -/
theorem branchResidue_dlogForm_unit_mul_wedge_add (hk : k ∈ s) (hxk : π (x k) = 0) (u : Rˣ)
    {n : ℕ} (η γ : logForms A R T (∏ i ∈ s, x i) (n + 1))
    (β : logForms A R T (∏ i ∈ s, x i) n)
    (hη : ((η : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
      (dlogForm A T (Units.map (algebraMap R T).toMonoidHom u *
          (IsLocalization.Away.isUnit_of_dvd (S := T) (∏ i ∈ s, x i)
            (Finset.dvd_prod_of_mem x hk)).unit) : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) +
        ((γ : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]))
    (hβ : ∀ (m : ℕ) (e : n = m + 1),
      branchResidue (Tk := Tk) b x s hs hreg hx π k m (e ▸ β) = 0)
    (hγ : branchResidue (Tk := Tk) b x s hs hreg hx π k n γ = 0) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k n η =
      branchRestrict (Tk := Tk) b x s hs hreg hx π k n β := by
  let α : logForms A R T (∏ i ∈ s, x i) 1 :=
    ⟨pullback (IsScalarTower.toAlgHom A R T) 1 (dlogForm A R u), pullback_mem_logForms _ 1 _⟩
  have hex : ∃ ω : logForms A R T (∏ i ∈ s, x i) (n + 1),
      ((ω : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
        ((α : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
          ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) ∧
      branchResidue (Tk := Tk) b x s hs hreg hx π k n ω = 0 := by
    cases n with
    | zero =>
      obtain ⟨δ, hδ⟩ := (mem_logForms_zero_iff b x s hs hreg hx β.val).mp β.property
      let θ : Forms A R (1 + 0) :=
        GradedMonoid.GMul.mul (A := fun i ↦ Forms A R i) (dlogForm A R u) δ
      refine ⟨_, ?_, branchResidue_pullback (Tk := Tk) b x s hs hreg hx π k hk hxk θ⟩
      rw [← hδ]
      exact congrArg Subtype.val
        (pullback_wedge (IsScalarTower.toAlgHom A R T) (dlogForm A R u) δ)
    | succ m =>
      exact branchResidue_mul_eq_zero_of_res_eq_zero b x s hs hreg hx π k α β
        (branchResidue_pullback (Tk := Tk) b x s hs hreg hx π k hk hxk (dlogForm A R u))
        (hβ m rfl)
  obtain ⟨ω, hωcoe, hωres⟩ := hex
  obtain ⟨ζ, hζcoe, _⟩ :=
    exists_logFormsWedge_basisOne_left b x s hs hreg hx k β
  have hη_eq : η = ω + ζ + γ := Subtype.ext <| Subtype.ext <| by
    rw [hη, dlogForm_mul, Submodule.coe_add, add_mul,
      ← coe_logFormsBasisOne_of_mem b x s hs hreg hx hk]
    have hαcoe : ((α : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) =
        (dlogForm A T (Units.map (algebraMap R T).toMonoidHom u) : ExteriorAlgebra T Ω[T⁄A]) := by
      simp [α, pullback_dlogForm]
    rw [← hαcoe, ← hωcoe, ← hζcoe]
    simp only [Submodule.coe_add, add_assoc]
  rw [hη_eq, map_add, map_add, hωres, hγ, zero_add, add_zero,
    branchResidue_of_coe_eq_basisOne_mul b x s hs hreg hx π k ζ β hζcoe]

end Core

end TauCeti.DeRham
