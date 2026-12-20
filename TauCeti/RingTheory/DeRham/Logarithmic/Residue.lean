/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.RingTheory.DeRham.Logarithmic.Basic

import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Contraction
import TauCeti.RingTheory.Kaehler.MapSemilinear
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Branch residues on affine logarithmic differential forms

In normal crossings coordinates `x : ι → R` with `f = ∏ i ∈ s, x i`, `T = R[1/f]`, a chosen branch
`k ∈ s`, a quotient algebra `π : R →ₐ[A] Q`, and a localization `Tk = Q[1/∏ j ∈ s.erase k, π (x j)]`,
this file constructs the branch restriction `TauCeti.DeRham.branchRestrict` and the Poincaré branch
residue `TauCeti.DeRham.branchResidue` on logarithmic differential forms:

* `branchRestrict` kills `dx_k / x_k`, sends `dx_j / x_j` (`j ∈ s.erase k`) to
  `d(π x_j) / π x_j`, and sends `dx_j` (`j ∉ s`) to `d(π x_j)`.
* `branchResidue` is the `(π : R →+* Q)`-semilinear map `Ωⁿ⁺¹(log D) → Ωⁿ_Q(log D')` extracting
  the left coefficient of `dx_k / x_k`, via `ExteriorAlgebra.semilinearContraction` on
  `⋀[R]ⁿ⁺¹ Ω¹(log D) ≃ₗ[R] Ωⁿ⁺¹(log D)`.

## Main results

* `TauCeti.DeRham.branchResidue_of_coe_eq_basisOne_mul` and
  `TauCeti.DeRham.branchResidue_dlogForm_unit_mul_wedge_add`: for a branch equation
  `t = u · x_k` (`u : Rˣ`) and forms `β, γ` with vanishing residue along `k`,
  `Res_k (dt/t ∧ β + γ) = β|_F`.
* `TauCeti.DeRham.coe_branchRestrict_pullback` and `TauCeti.DeRham.branchResidue_pullback`:
  when `k ∈ s` and `π (x_k) = 0`, `branchRestrict` agrees with pullback along `π` on regular
  forms and `branchResidue` vanishes on regular forms.
* `TauCeti.DeRham.logD_branchRestrict_logFormsBasis` and
  `TauCeti.DeRham.logD_branchResidue_logFormsBasis`: `branchRestrict` and `branchResidue` of
  every basis form are closed under `logD`.

## References

* P. Deligne, *Théorie de Hodge II*, Publ. Math. IHÉS 40 (1971), (3.1.5) and (3.1.5.2).
* K. Saito, *Theory of logarithmic differential forms and logarithmic vector fields*,
  J. Fac. Sci. Univ. Tokyo Sect. IA Math. 27 (1980), §1.
-/

public section

namespace TauCeti.DeRham

open _root_.KaehlerDifferential _root_.exteriorPower

private noncomputable abbrev coordOrd (ι : Type*) : LinearOrder ι :=
  IsWellOrder.linearOrder WellOrderingRel

private theorem list_prod_ofFn_smul {S E : Type*} [CommSemiring S] [Semiring E] [Algebra S E]
    {n : ℕ} (c : Fin n → S) (v : Fin n → E) :
    (List.ofFn fun m ↦ c m • v m).prod = (∏ m, c m) • (List.ofFn v).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

private theorem list_prod_map_ι_mem_exteriorPower {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] (l : List M) : (l.map (ExteriorAlgebra.ι S)).prod ∈ ⋀[S]^l.length M := by
  induction l with
  | nil => simp [ExteriorAlgebra.exteriorPower]
  | cons m ms ih =>
    simpa [ExteriorAlgebra.exteriorPower, pow_succ'] using
      Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) ih

private theorem list_getElem_sort_eq_orderEmbOfFin {ι : Type*} [LinearOrder ι] {n : ℕ}
    (J : Set.powersetCard ι n) {m : ℕ} (hm : m < n) :
    J.val.sort[m]'(by simpa [Set.powersetCard.card_eq J] using hm) =
      Set.powersetCard.ofFinEmbEquiv.symm J ⟨m, hm⟩ := by
  simp only [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact (Finset.orderEmbOfFin_apply J.val (Set.powersetCard.card_eq J) ⟨m, hm⟩).symm

private theorem ι_mul_prod_sort {S M ι : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [DecidableEq ι] [LinearOrder ι] (v : ι → M) (k : ι) (t : Finset ι) (hkt : k ∉ t) :
    ExteriorAlgebra.ι S (v k) * ((t.sort.map v).map (ExteriorAlgebra.ι S)).prod =
      TauCeti.ExteriorAlgebra.basisEraseSign k (insert k t) •
        (((insert k t).sort.map v).map (ExteriorAlgebra.ι S)).prod := by
  let f : (ι →₀ S) →ₗ[S] M := Finsupp.linearCombination S v
  have h := congrArg (ExteriorAlgebra.map f)
    (TauCeti.ExteriorAlgebra.ι_mul_basis (Finsupp.basisSingleOne : Module.Basis ι S (ι →₀ S)) k t)
  simp only [ite_eq_right hkt, map_mul, map_zsmul_unit,
    Module.Basis.exteriorAlgebra_eq_prod_map_sort, map_list_prod, List.map_map,
    Function.comp_def, ExteriorAlgebra.map_apply_ι, f, Finsupp.coe_basisSingleOne,
    Finsupp.linearCombination_single, one_smul] at h
  simp only [List.map_map, Function.comp_def]
  convert h using 3
  · ext; simp
  · congr 2; ext; simp

/-! ### Target generators along an erased divisor -/

section EraseDefs

variable {A R Q Tk : Type*} [CommRing A] [CommRing R] [CommRing Q] [CommRing Tk]
  [Algebra A R] [Algebra A Q] [Algebra Q Tk]
  {ι : Type*} [DecidableEq ι] (x : ι → R) (s : Finset ι) (π : R →ₐ[A] Q) (k : ι)
  [IsLocalization.Away (∏ j ∈ s.erase k, π (x j)) Tk]

private noncomputable def eraseUnit {j : ι} (hj : j ∈ s.erase k) : Tkˣ :=
  (IsLocalization.Away.isUnit_of_dvd (S := Tk) (∏ i ∈ s.erase k, π (x i))
    (Finset.dvd_prod_of_mem (fun i ↦ π (x i)) hj)).unit

private theorem coe_eraseUnit {j : ι} (hj : j ∈ s.erase k) :
    ((eraseUnit (Tk := Tk) x s π k hj : Tkˣ) : Tk) = algebraMap Q Tk (π (x j)) :=
  (IsLocalization.Away.isUnit_of_dvd (S := Tk) (∏ i ∈ s.erase k, π (x i))
    (Finset.dvd_prod_of_mem (fun i ↦ π (x i)) hj)).unit_spec

private noncomputable def eraseCoeff (i : ι) : Tk :=
  if h2 : i ∈ s.erase k then (((eraseUnit (Tk := Tk) x s π k h2)⁻¹ : Tkˣ) : Tk) else 1

private theorem eraseCoeff_prod_cancel (J : Finset ι) :
    algebraMap Q Tk (∏ j ∈ J ∩ s.erase k, π (x j)) *
      ∏ i ∈ J, eraseCoeff (Tk := Tk) x s π k i = 1 := by
  have hsub : ∏ i ∈ J ∩ s.erase k, eraseCoeff (Tk := Tk) x s π k i =
      ∏ i ∈ J, eraseCoeff (Tk := Tk) x s π k i :=
    Finset.prod_subset Finset.inter_subset_left fun i hi hni ↦ by
      simp [eraseCoeff, show i ∉ s.erase k from fun h ↦ hni (Finset.mem_inter.mpr ⟨hi, h⟩)]
  rw [← hsub, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i hi ↦ by
    rw [eraseCoeff, dite_eq_left (Finset.mem_inter.mp hi).2,
      ← coe_eraseUnit (Tk := Tk) x s π k (Finset.mem_inter.mp hi).2]
    exact Units.mul_inv _

variable [Algebra A Tk] [IsScalarTower A Q Tk]

private noncomputable def targetOne (i : ι) : Ω[Tk⁄A] :=
  if i = k then 0 else eraseCoeff (Tk := Tk) x s π k i • D A Tk (algebraMap Q Tk (π (x i)))

private noncomputable def resPairVal (i : ι) : Tk × Ω[Tk⁄A] :=
  (if i = k then 1 else 0, targetOne (Tk := Tk) x s π k i)

omit [IsScalarTower A Q Tk] in
private theorem extDeriv_ι_targetOne (i : ι) :
    KaehlerDeRham.extDeriv A Tk (ExteriorAlgebra.ι Tk (targetOne (Tk := Tk) x s π k i)) = 0 := by
  rw [targetOne]; by_cases h1 : i = k
  · simp [h1]
  · rw [ite_eq_right h1, eraseCoeff]; by_cases h2 : i ∈ s.erase k
    · rw [dite_eq_left h2, map_smul, ← coe_eraseUnit (Tk := Tk) x s π k h2]
      exact KaehlerDeRham.extDeriv_units_inv_smul_ι_D _
    · rw [dite_eq_right h2, one_smul]; exact KaehlerDeRham.extDeriv_ι_D _

omit [IsScalarTower A Q Tk] in
private theorem targetBasisForm_prod_eq_of_notMem [LinearOrder ι] {n : ℕ}
    (J : Set.powersetCard ι n) (hkJ : k ∉ J.val) :
    ((J.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk)).prod =
      (∏ i ∈ J.val, eraseCoeff (Tk := Tk) x s π k i) •
        (List.ofFn fun m ↦ ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
          (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m)))))).prod := by
  have hlist : (J.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk) =
      List.ofFn fun m : Fin n ↦
        eraseCoeff (Tk := Tk) x s π k (Set.powersetCard.ofFinEmbEquiv.symm J m) •
          ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
            (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m))))) :=
    List.ext_getElem (by simp [Set.powersetCard.card_eq J]) fun m _ hm2 ↦ by
      have hm : m < n := by rwa [List.length_ofFn] at hm2
      have hsort := list_getElem_sort_eq_orderEmbOfFin J hm
      have hne : Set.powersetCard.ofFinEmbEquiv.symm J ⟨m, hm⟩ ≠ k := fun h ↦
        hkJ (h ▸ hsort ▸ (Finset.mem_sort _).mp (List.getElem_mem _))
      simp only [List.getElem_map, List.getElem_ofFn, hsort, targetOne, ite_eq_right hne, map_smul]
  rw [hlist, list_prod_ofFn_smul, Set.powersetCard.prod_comp_ofFinEmbEquiv_symm J]

private theorem targetBasisForm_mem_logForms [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    let z := ((J.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk)).prod
    ∃ hz : z ∈ ⋀[Tk]^n Ω[Tk⁄A],
      (⟨z, hz⟩ : Forms A Tk n) ∈ logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n := by
  have hz : ((J.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk)).prod ∈
      ⋀[Tk]^n Ω[Tk⁄A] := by
    have hm := list_prod_map_ι_mem_exteriorPower (S := Tk)
      (J.val.sort.map (targetOne (Tk := Tk) x s π k))
    rwa [List.length_map, Finset.length_sort, Set.powersetCard.card_eq J] at hm
  refine ⟨hz, ?_⟩
  by_cases hkJ : k ∈ J.val
  · have h0 : ((J.val.sort.map (targetOne (Tk := Tk) x s π k)).map
        (ExteriorAlgebra.ι Tk)).prod = 0 := List.prod_eq_zero <| by
      simp only [List.mem_map]; exact ⟨_, ⟨k, (Finset.mem_sort _).mpr hkJ, rfl⟩, by simp [targetOne]⟩
    exact (show (⟨_, hz⟩ : Forms A Tk n) = 0 from Subtype.ext h0) ▸ Submodule.zero_mem _
  · let e := Set.powersetCard.ofFinEmbEquiv.symm J
    have hmul : (∏ j ∈ s.erase k, π (x j)) • (⟨_, hz⟩ : Forms A Tk n) =
        pullback (IsScalarTower.toAlgHom A Q Tk) n ((∏ j ∈ s.erase k \ J.val, π (x j)) •
          exteriorPower.ιMulti Q n (fun m ↦ D A Q (π (x (e m))))) := Subtype.ext <| by
      have hsplit : ∏ j ∈ s.erase k, π (x j) =
          (∏ j ∈ J.val ∩ s.erase k, π (x j)) * ∏ j ∈ s.erase k \ J.val, π (x j) := by
        rw [Finset.inter_comm]
        exact (Finset.prod_inter_mul_prod_sdiff (s.erase k) J.val (fun j ↦ π (x j))).symm
      rw [Submodule.coe_smul_of_tower, ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk),
        pullback_toAlgHom_smul, pullback_ιMulti, Submodule.coe_smul_of_tower,
        exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
        ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk)]
      dsimp only
      rw [targetBasisForm_prod_eq_of_notMem (Tk := Tk) x s π k J hkJ, smul_smul, hsplit, map_mul,
        mul_assoc, mul_comm (algebraMap Q Tk (∏ j ∈ s.erase k \ J.val, π (x j))), ← mul_assoc,
        eraseCoeff_prod_cancel (Tk := Tk) x s π k J.val, one_mul]
      simp only [Function.comp_apply, mapSemilinear_D, IsScalarTower.coe_toAlgHom']; rfl
    have hd : d A Tk n ⟨_, hz⟩ = 0 := Subtype.ext <| by
      rw [coe_d, ZeroMemClass.coe_zero]
      refine (KaehlerDeRham.isDGAlgebra A Tk).mem_cycles.mp (Subalgebra.list_prod_mem _ fun v hv ↦ ?_)
      obtain ⟨_, ⟨i, _, rfl⟩, rfl⟩ := by simpa only [List.mem_map] using hv
      exact (IsDGAlgebra.mem_cycles _).mpr (extDeriv_ι_targetOne (Tk := Tk) x s π k i)
    rw [mem_logForms_iff]; exact ⟨⟨_, hmul.symm⟩, ⟨0, by rw [hd, smul_zero, map_zero]⟩⟩

private noncomputable def targetBasisForm [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  let h := targetBasisForm_mem_logForms (Tk := Tk) x s π k J; ⟨⟨_, h.1⟩, h.2⟩

private theorem coe_targetBasisForm_of_notMem [LinearOrder ι] {n : ℕ}
    (J : Set.powersetCard ι n) (hkJ : k ∉ J.val) :
    ((targetBasisForm (Tk := Tk) x s π k J : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      (∏ i ∈ J.val, eraseCoeff (Tk := Tk) x s π k i) •
        (List.ofFn fun m ↦ ExteriorAlgebra.ι Tk (D A Tk (algebraMap Q Tk
          (π (x (Set.powersetCard.ofFinEmbEquiv.symm J m)))))).prod :=
  targetBasisForm_prod_eq_of_notMem (Tk := Tk) x s π k J hkJ

private theorem targetBasisForm_of_mem [LinearOrder ι] {n : ℕ}
    {J : Set.powersetCard ι n} (hkJ : k ∈ J.val) :
    targetBasisForm (Tk := Tk) x s π k J = 0 := Subtype.ext <| Subtype.ext <|
  List.prod_eq_zero <| by
    simp only [List.mem_map]; exact ⟨_, ⟨k, (Finset.mem_sort _).mpr hkJ, rfl⟩, by simp [targetOne]⟩

private theorem logD_targetBasisForm [LinearOrder ι] {n : ℕ} (J : Set.powersetCard ι n) :
    logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n (targetBasisForm (Tk := Tk) x s π k J) = 0 :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_logD, coe_d, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
    refine (KaehlerDeRham.isDGAlgebra A Tk).mem_cycles.mp (Subalgebra.list_prod_mem _ fun v hv ↦ ?_)
    obtain ⟨_, ⟨i, _, rfl⟩, rfl⟩ := by simpa only [List.mem_map] using hv
    exact (IsDGAlgebra.mem_cycles _).mpr (extDeriv_ι_targetOne (Tk := Tk) x s π k i)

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

/-- **Restriction of logarithmic forms to a branch** `k` along `π : R →ₐ[A] Q`: sends
`dx_k / x_k` to `0`, `dx_j / x_j` (`j ∈ s.erase k`) to `d(π x_j) / π x_j`, and `dx_j` (`j ∉ s`)
to `d(π x_j)`. -/
noncomputable def branchRestrict (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) n →ₛₗ[(π : R →+* Q)]
      logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  letI : LinearOrder ι := coordOrd ι
  ((logFormsBasis T b x s hs hreg hx n).semilinearMapEquivFun A (π : R →+* Q)).symm
    (targetBasisForm (Tk := Tk) x s π k)

/-- **Poincaré branch residue** `Res_k : Ωⁿ⁺¹(log D) → Ωⁿ_Q(log D')` along a branch `k` via
`π : R →ₐ[A] Q`, taking the left coefficient of `dx_k / x_k` (`dt/t ∧ β + γ ↦ β|_F`). -/
noncomputable def branchResidue (n : ℕ) :
    logForms A R T (∏ i ∈ s, x i) (n + 1) →ₛₗ[(π : R →+* Q)]
      logForms A Q Tk (∏ j ∈ s.erase k, π (x j)) n :=
  letI : LinearOrder ι := coordOrd ι
  ((logFormsBasis T b x s hs hreg hx (n + 1)).semilinearMapEquivFun A (π : R →+* Q)).symm
    fun I ↦ if hkI : k ∈ I.val then
      TauCeti.ExteriorAlgebra.basisEraseSign k I.val •
        targetBasisForm (Tk := Tk) x s π k (Set.powersetCard.eraseOfMem I hkI)
    else 0

omit [Algebra A Q] [Algebra A Tk] [Algebra Q Tk] [IsScalarTower A Q Tk]
  [DecidableEq ι] π k [IsLocalization.Away (∏ j ∈ s.erase k, π (x j)) Tk] in
variable (T) in
private theorem symm_equiv_basis [LinearOrder ι] {m : ℕ} (I : Set.powersetCard ι m) :
    ((exteriorPowerLogFormsEquiv T b x s hs hreg hx m).symm
        (logFormsBasis T b x s hs hreg hx m I)).val =
      ((I.val.sort.map (logFormsBasisOne T b x s hs hreg hx)).map (ExteriorAlgebra.ι R)).prod := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm I
  have hval : (exteriorPowerLogFormsEquiv T b x s hs hreg hx m).symm
      (logFormsBasis T b x s hs hreg hx m I) =
      exteriorPower.ιMulti R m (fun j ↦ logFormsBasisOne T b x s hs hreg hx (e j)) :=
    (exteriorPowerLogFormsEquiv T b x s hs hreg hx m).injective <| by
      rw [LinearEquiv.apply_symm_apply]
      exact (exteriorPowerLogFormsEquiv_ιMulti_family b x s hs hreg hx I).symm
  rw [hval, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
  congr 1
  refine List.ext_getElem (by simp [Set.powersetCard.card_eq I]) fun j hj1 _ ↦ ?_
  have hj : j < m := by rwa [List.length_ofFn] at hj1
  simp [e, list_getElem_sort_eq_orderEmbOfFin I hj]

private theorem coe_targetBasisForm_eq_resRestrict [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι n) :
    ((targetBasisForm (Tk := Tk) x s π k I : Forms A Tk n) : ExteriorAlgebra Tk Ω[Tk⁄A]) =
      resRestrictHom T (Tk := Tk) b x s hs hreg hx π k
        (((I.val.sort.map (logFormsBasisOne T b x s hs hreg hx)).map
          (ExteriorAlgebra.ι R)).prod) := by
  rw [map_list_prod]
  change ((I.val.sort.map (targetOne (Tk := Tk) x s π k)).map (ExteriorAlgebra.ι Tk)).prod = _
  congr 1; simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left fun i _ ↦
    (resRestrictHom_ι_basisOne (Tk := Tk) b x s hs hreg hx π k i).symm

private theorem coe_branchRestrict_eq_resRestrict {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) n) :
    ((branchRestrict (Tk := Tk) b x s hs hreg hx π k n η : Forms A Tk n) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      resRestrictHom T (Tk := Tk) b x s hs hreg hx π k
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm η).val := by
  let : LinearOrder ι := coordOrd ι
  let B := logFormsBasis T b x s hs hreg hx n
  rw [← B.linearCombination_repr η, Finsupp.linearCombination_apply, Finsupp.sum,
    branchRestrict, map_sum, Submodule.coe_sum, Submodule.coe_sum, map_sum,
    Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [map_smulₛₗ, RingHom.coe_coe, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    Module.Basis.semilinearMapEquivFun_symm_apply_basis,
    coe_targetBasisForm_eq_resRestrict (T := T) (Tk := Tk) b x s hs hreg hx π k I, map_smul,
    Submodule.coe_smul_of_tower, resRestrictHom_smul (T := T), symm_equiv_basis T]

private theorem coe_branchResidue_eq_semilinearContraction {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) (n + 1)) :
    ((branchResidue (Tk := Tk) b x s hs hreg hx π k n η : Forms A Tk n) :
      ExteriorAlgebra Tk Ω[Tk⁄A]) =
      ExteriorAlgebra.semilinearContraction (resPairHom T (Tk := Tk) b x s hs hreg hx π k)
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 1)).symm η).val := by
  let : LinearOrder ι := coordOrd ι
  let B := logFormsBasis T b x s hs hreg hx (n + 1)
  rw [← B.linearCombination_repr η, Finsupp.linearCombination_apply, Finsupp.sum,
    branchResidue, map_sum, Submodule.coe_sum, Submodule.coe_sum, map_sum,
    Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [map_smulₛₗ, RingHom.coe_coe, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    Module.Basis.semilinearMapEquivFun_symm_apply_basis, map_smul,
    Submodule.coe_smul_of_tower, map_smulₛₗ, RingHom.comp_apply, RingHom.coe_coe,
    IsScalarTower.algebraMap_smul, symm_equiv_basis T]
  congr 1; split_ifs with hkI
  · have hmul := ι_mul_prod_sort (S := R) (logFormsBasisOne T b x s hs hreg hx) k (I.val.erase k)
      (Finset.notMem_erase k I.val)
    rw [Finset.insert_erase hkI] at hmul
    have hsign := congrArg (TauCeti.ExteriorAlgebra.basisEraseSign k I.val • ·) hmul
    simp only [smul_smul, ← sq, Int.units_sq, one_smul] at hsign
    rw [← hsign, map_zsmul_unit, ExteriorAlgebra.semilinearContraction_ι_mul]
    simp only [resPairHom, Module.Basis.semilinearMapEquivFun_symm_apply_basis, resPairVal,
      ↓reduceIte, targetOne, map_zero, zero_mul, sub_zero, one_smul, Units.smul_def,
      Submodule.coe_smul_of_tower, coe_targetBasisForm_eq_resRestrict
      (T := T) (Tk := Tk) b x s hs hreg hx π k (Set.powersetCard.eraseOfMem I hkI),
      Set.powersetCard.val_eraseOfMem]
    rfl
  · rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
      resContract_prod_of_notMem (Tk := Tk) b x s hs hreg hx π k
        (fun h ↦ hkI ((Finset.mem_sort _).mp h))]

omit [Algebra A Q] [Algebra A Tk] [Algebra Q Tk] [IsScalarTower A Q Tk]
  [DecidableEq ι] π k [IsLocalization.Away (∏ j ∈ s.erase k, π (x j)) Tk] in
private theorem symm_equiv_basisOne (i : ι) :
    ((exteriorPowerLogFormsEquiv T b x s hs hreg hx 1).symm
        (logFormsBasisOne T b x s hs hreg hx i)).val =
      ExteriorAlgebra.ι R (logFormsBasisOne T b x s hs hreg hx i) := by
  have hval : (exteriorPowerLogFormsEquiv T b x s hs hreg hx 1).symm
      (logFormsBasisOne T b x s hs hreg hx i) =
      exteriorPower.ιMulti R 1 (fun _ ↦ logFormsBasisOne T b x s hs hreg hx i) :=
    (exteriorPowerLogFormsEquiv T b x s hs hreg hx 1).injective <| Subtype.ext <| Subtype.ext <| by
      rw [LinearEquiv.apply_symm_apply, coe_exteriorPowerLogFormsEquiv_ιMulti]
      simp
  rw [hval, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]; simp

omit [Algebra A Q] [Algebra A Tk] [Algebra Q Tk] [IsScalarTower A Q Tk]
  [DecidableEq ι] π k [IsLocalization.Away (∏ j ∈ s.erase k, π (x j)) Tk] in
private theorem symm_equiv_wedge {p q : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) p) (β : logForms A R T (∏ i ∈ s, x i) q) :
    ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (p + q)).symm
        (logFormsWedge T b x s hs hreg hx p q α β)).val =
      ((exteriorPowerLogFormsEquiv T b x s hs hreg hx p).symm α).val *
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx q).symm β).val := by
  let e := exteriorPowerLogFormsEquiv T b x s hs hreg hx
  have hval : (e (p + q)).symm (logFormsWedge T b x s hs hreg hx p q α β) =
      exteriorPower.wedge R _ p q ((e p).symm α) ((e q).symm β) :=
    (e (p + q)).injective <| Subtype.ext <| Subtype.ext <| by
      rw [LinearEquiv.apply_symm_apply, coe_logFormsWedge]
      exact (coe_exteriorPowerLogFormsEquiv_wedge b x s hs hreg hx
        ((e p).symm α) ((e q).symm β)).trans (by simp [e]) |>.symm
  exact (congrArg Subtype.val hval).trans (exteriorPower.coe_wedge _ _)

/-- `branchRestrict` annihilates `dx_k / x_k`. -/
@[simp]
theorem branchRestrict_logFormsBasisOne_self :
    branchRestrict (Tk := Tk) b x s hs hreg hx π k 1 (logFormsBasisOne T b x s hs hreg hx k) = 0 :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchRestrict_eq_resRestrict, symm_equiv_basisOne, resRestrictHom_ι_basisOne]
    simp [targetOne]

/-- On `dx_j / x_j` for `j ∈ s.erase k`, `branchRestrict` produces `d(π x_j) / π x_j`. -/
theorem coe_branchRestrict_logFormsBasisOne_of_mem {j : ι} (hj : j ∈ s.erase k) :
    (branchRestrict (Tk := Tk) b x s hs hreg hx π k 1 (logFormsBasisOne T b x s hs hreg hx j) :
      Forms A Tk 1) =
      dlogForm A Tk (IsLocalization.Away.isUnit_of_dvd (S := Tk) (∏ i ∈ s.erase k, π (x i))
        (Finset.dvd_prod_of_mem (fun i ↦ π (x i)) hj)).unit :=
  Subtype.ext <| by
    rw [coe_branchRestrict_eq_resRestrict, symm_equiv_basisOne, resRestrictHom_ι_basisOne,
      targetOne, ite_eq_right (Finset.ne_of_mem_erase hj), eraseCoeff, dite_eq_left hj,
      coe_dlogForm, map_smul, eraseUnit, IsUnit.unit_spec]

/-- On `dx_j` for `j ∉ s`, `branchRestrict` produces `d(π x_j)`. -/
theorem coe_branchRestrict_logFormsBasisOne_of_notMem {j : ι} (hj : j ∉ s) (hjk : j ≠ k) :
    (branchRestrict (Tk := Tk) b x s hs hreg hx π k 1 (logFormsBasisOne T b x s hs hreg hx j) :
      Forms A Tk 1) =
      pullback (IsScalarTower.toAlgHom A Q Tk) 1
        (exteriorPower.ιMulti Q 1 fun _ ↦ D A Q (π (x j))) :=
  Subtype.ext <| by
    have hne : j ∉ s.erase k := fun h ↦ hj (Finset.erase_subset _ _ h)
    rw [coe_branchRestrict_eq_resRestrict, symm_equiv_basisOne, resRestrictHom_ι_basisOne,
      targetOne, ite_eq_right hjk, eraseCoeff, dite_eq_right hne, one_smul,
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
  rw [coe_branchRestrict_eq_resRestrict, symm_equiv_wedge, map_mul,
    coe_branchRestrict_eq_resRestrict, coe_branchRestrict_eq_resRestrict]

/-- `branchRestrict` sends a regular `0`-form `pullback r` to `π r`. -/
@[simp]
theorem zeroEquiv_branchRestrict_pullback_zero (ω : Forms A R 0) :
    exteriorPower.zeroEquiv Tk Ω[Tk⁄A]
      (branchRestrict (Tk := Tk) b x s hs hreg hx π k 0
        ⟨pullback (IsScalarTower.toAlgHom A R T) 0 ω, pullback_mem_logForms _ 0 ω⟩).val =
      algebraMap Q Tk (π (exteriorPower.zeroEquiv R Ω[R⁄A] ω)) := by
  let : LinearOrder ι := coordOrd ι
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
      rw [this, exteriorPower.zeroEquiv_ιMulti, mul_one]; rfl
  rw [hω, map_smulₛₗ, RingHom.coe_coe, Submodule.coe_smul_of_tower,
    branchRestrict, Module.Basis.semilinearMapEquivFun_symm_apply_basis,
    ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk), map_smul, smul_eq_mul]
  have hT : (targetBasisForm (Tk := Tk) x s π k I0 : Forms A Tk 0) =
      exteriorPower.ιMulti Tk 0 Fin.elim0 :=
    Subtype.ext (by simp [targetBasisForm, I0])
  rw [hT, exteriorPower.zeroEquiv_ιMulti, mul_one]

/-- The branch residue of `dx_k / x_k` is `1`. -/
@[simp]
theorem zeroEquiv_branchResidue_logFormsBasisOne_self :
    exteriorPower.zeroEquiv Tk Ω[Tk⁄A]
      (branchResidue (Tk := Tk) b x s hs hreg hx π k 0
        (logFormsBasisOne T b x s hs hreg hx k)).val = 1 := by
  have hval : (branchResidue (Tk := Tk) b x s hs hreg hx π k 0
      (logFormsBasisOne T b x s hs hreg hx k)).val = exteriorPower.ιMulti Tk 0 Fin.elim0 :=
    Subtype.ext <| by
      rw [coe_branchResidue_eq_semilinearContraction, symm_equiv_basisOne]
      simp [ExteriorAlgebra.semilinearContraction_ι, resPairHom, resPairVal,
        ExteriorAlgebra.ιMulti_apply]
  rw [hval, exteriorPower.zeroEquiv_ιMulti]

/-- The branch residue of `dx_j / x_j` or `dx_j` vanishes for every `j ≠ k`. -/
@[simp]
theorem branchResidue_logFormsBasisOne_of_ne {j : ι} (hjk : j ≠ k) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k 0 (logFormsBasisOne T b x s hs hreg hx j) = 0 :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchResidue_eq_semilinearContraction, symm_equiv_basisOne]
    simp [ExteriorAlgebra.semilinearContraction_ι, resPairHom, resPairVal, hjk]

private theorem branchRestrict_basis_eq [LinearOrder ι] {n : ℕ} (I : Set.powersetCard ι n) :
    branchRestrict (Tk := Tk) b x s hs hreg hx π k n (logFormsBasis T b x s hs hreg hx n I) =
      targetBasisForm (Tk := Tk) x s π k I :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchRestrict_eq_resRestrict, symm_equiv_basis T,
      ← coe_targetBasisForm_eq_resRestrict (Tk := Tk) b x s hs hreg hx π k I]

/-- Any basis form containing `dx_k / x_k` vanishes under `branchRestrict`. -/
theorem branchRestrict_logFormsBasis_of_mem [LinearOrder ι] {n : ℕ}
    {I : Set.powersetCard ι n} (hkI : k ∈ I.val) :
    branchRestrict (Tk := Tk) b x s hs hreg hx π k n (logFormsBasis T b x s hs hreg hx n I) = 0 := by
  rw [branchRestrict_basis_eq, targetBasisForm_of_mem _ _ _ _ hkI]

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
    rw [coe_branchResidue_eq_semilinearContraction, symm_equiv_basis T]
    split_ifs with hkI
    · have hmul := ι_mul_prod_sort (S := R) (logFormsBasisOne T b x s hs hreg hx) k (I.val.erase k)
        (Finset.notMem_erase k I.val)
      rw [Finset.insert_erase hkI] at hmul
      have hsign := congrArg (TauCeti.ExteriorAlgebra.basisEraseSign k I.val • ·) hmul
      simp only [smul_smul, ← sq, Int.units_sq, one_smul] at hsign
      rw [← hsign, map_zsmul_unit, ExteriorAlgebra.semilinearContraction_ι_mul]
      change (TauCeti.ExteriorAlgebra.basisEraseSign k I.val : ℤ) •
        (((resPairHom T (Tk := Tk) b x s hs hreg hx π k) (logFormsBasisOne T b x s hs hreg hx k)).1 •
          resRestrictHom T (Tk := Tk) b x s hs hreg hx π k _ -
          ExteriorAlgebra.ι Tk _ * _) = _
      rw [resContract_prod_of_notMem (Tk := Tk) b x s hs hreg hx π k
          (fun h ↦ Finset.notMem_erase k I.val ((Finset.mem_sort _).mp h)),
        mul_zero, sub_zero]
      simp only [resPairHom, Module.Basis.semilinearMapEquivFun_symm_apply_basis, resPairVal,
        ↓reduceIte, one_smul, Units.smul_def, Submodule.coe_smul_of_tower, branchRestrict_basis_eq]
      rw [← Set.powersetCard.val_eraseOfMem (hi := hkI),
        ← coe_targetBasisForm_eq_resRestrict (T := T) (Tk := Tk) b x s hs hreg hx π k]
    · rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
        resContract_prod_of_notMem (Tk := Tk) b x s hs hreg hx π k
          (fun h ↦ hkI ((Finset.mem_sort _).mp h))]

omit [Algebra A Q] [Algebra A Tk] [Algebra Q Tk] [IsScalarTower A Q Tk]
  [DecidableEq ι] π k [IsLocalization.Away (∏ j ∈ s.erase k, π (x j)) Tk] in
private theorem coe_logFormsBasis_eq_prod_one [LinearOrder ι] {m : ℕ}
    (J : Set.powersetCard ι m) :
    ((logFormsBasis T b x s hs hreg hx m J : Forms A T m) : ExteriorAlgebra T Ω[T⁄A]) =
      ((J.val.sort.map (fun i ↦
          exteriorPower.oneEquiv T Ω[T⁄A] (logFormsBasisOne T b x s hs hreg hx i).val)).map
        (ExteriorAlgebra.ι T)).prod := by
  rw [← exteriorPowerLogFormsEquiv_ιMulti_family b x s hs hreg hx J,
    exteriorPower.ιMulti_family, coe_exteriorPowerLogFormsEquiv_ιMulti]
  congr 1; refine List.ext_getElem (by simp [Set.powersetCard.card_eq J]) fun j hj1 _ ↦ ?_
  have hj : j < m := by rwa [List.length_ofFn] at hj1
  simp [exteriorPower.ι_oneEquiv, list_getElem_sort_eq_orderEmbOfFin J hj]

omit [Algebra A Q] [Algebra A Tk] [Algebra Q Tk] [IsScalarTower A Q Tk]
  [DecidableEq ι] π k [IsLocalization.Away (∏ j ∈ s.erase k, π (x j)) Tk] in
private theorem exists_basisOne_mul_basis [LinearOrder ι] {n : ℕ} (j : ι)
    (I : Set.powersetCard ι n) :
    ∃ ξ : logForms A R T (∏ i ∈ s, x i) (n + 1),
      ((ξ : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
        ((logFormsBasisOne T b x s hs hreg hx j : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
          ((logFormsBasis T b x s hs hreg hx n I : Forms A T n) : ExteriorAlgebra T Ω[T⁄A]) ∧
      ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 1)).symm ξ).val =
        ExteriorAlgebra.ι R (logFormsBasisOne T b x s hs hreg hx j) *
          ((exteriorPowerLogFormsEquiv T b x s hs hreg hx n).symm
            (logFormsBasis T b x s hs hreg hx n I)).val := by
  let v : ι → Ω[T⁄A] := fun i ↦
    exteriorPower.oneEquiv T Ω[T⁄A] (logFormsBasisOne T b x s hs hreg hx i).val
  have hv : ∀ i, ExteriorAlgebra.ι T (v i) =
      ((logFormsBasisOne T b x s hs hreg hx i : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) :=
    fun i ↦ by simp [v, exteriorPower.ι_oneEquiv]
  by_cases hjI : j ∈ I.val
  · refine ⟨0, ?_, ?_⟩
    · have h := congrArg (TauCeti.ExteriorAlgebra.basisEraseSign j I.val • ·)
        (ι_mul_prod_sort (S := T) v j (I.val.erase j) (Finset.notMem_erase j I.val))
      simp only [Finset.insert_erase hjI, smul_smul, ← sq, Int.units_sq, one_smul] at h
      rw [ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, ← hv j, coe_logFormsBasis_eq_prod_one,
        ← h, Units.smul_def, mul_smul_comm, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul,
        smul_zero]
    · have h := congrArg (TauCeti.ExteriorAlgebra.basisEraseSign j I.val • ·)
        (ι_mul_prod_sort (S := R) (logFormsBasisOne T b x s hs hreg hx) j (I.val.erase j)
          (Finset.notMem_erase j I.val))
      simp only [Finset.insert_erase hjI, smul_smul, ← sq, Int.units_sq, one_smul] at h
      rw [map_zero, ZeroMemClass.coe_zero, symm_equiv_basis T, ← h, Units.smul_def, mul_smul_comm,
        ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
  · let K : Set.powersetCard ι (n + 1) :=
      ⟨insert j I.val, by
        change (insert j I.val).card = n + 1
        rw [Finset.card_insert_of_notMem hjI, Set.powersetCard.card_eq I]⟩
    refine ⟨TauCeti.ExteriorAlgebra.basisEraseSign j K.val •
      logFormsBasis T b x s hs hreg hx (n + 1) K, ?_, ?_⟩
    · rw [Units.smul_def, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
        ← Units.smul_def, coe_logFormsBasis_eq_prod_one, ← hv j, coe_logFormsBasis_eq_prod_one,
        ι_mul_prod_sort (S := T) v j I.val hjI]
    · have hmul := ι_mul_prod_sort (S := R) (logFormsBasisOne T b x s hs hreg hx) j I.val hjI
      rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign j K.val) with h | h
      · rw [h, one_smul, symm_equiv_basis T, symm_equiv_basis T]
        rw [show TauCeti.ExteriorAlgebra.basisEraseSign j (insert j I.val) = 1 from h,
          one_smul] at hmul; exact hmul.symm
      · have hneg : (-1 : ℤ) • logFormsBasis T b x s hs hreg hx (n + 1) K =
            (-1 : R) • logFormsBasis T b x s hs hreg hx (n + 1) K := by ext; simp
        rw [Units.smul_def, h, Units.val_neg, Units.val_one, hneg, map_smul,
          Submodule.coe_smul_of_tower, symm_equiv_basis T, symm_equiv_basis T, neg_one_smul R]
        rw [show TauCeti.ExteriorAlgebra.basisEraseSign j (insert j I.val) = -1 from h,
          Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul ℤ] at hmul; exact hmul.symm

/-- `Res_k (dx_k / x_k ∧ β) = β|_k` for any logarithmic `(n + 1)`-form factoring as
`dx_k / x_k ∧ β` inside `ExteriorAlgebra T Ω[T⁄A]`. -/
theorem branchResidue_of_coe_eq_basisOne_mul {n : ℕ}
    (η : logForms A R T (∏ i ∈ s, x i) (n + 1)) (β : logForms A R T (∏ i ∈ s, x i) n)
    (hη : ((η : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) =
      ((logFormsBasisOne T b x s hs hreg hx k : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T n) : ExteriorAlgebra T Ω[T⁄A])) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k n η =
      branchRestrict (Tk := Tk) b x s hs hreg hx π k n β := by
  let : LinearOrder ι := coordOrd ι
  let B := logFormsBasis T b x s hs hreg hx n
  choose ξ hξcoe hξsymm using fun J : Set.powersetCard ι n ↦
    exists_basisOne_mul_basis (T := T) b x s hs hreg hx k J
  have hβ : β = ∑ J ∈ (B.repr β).support, B.repr β J • B J := (B.linearCombination_repr β).symm
  have hsum : η = ∑ J ∈ (B.repr β).support, B.repr β J • ξ J :=
    Subtype.ext <| Subtype.ext <| by
      rw [hη]; conv_lhs => rw [hβ]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ ↦ by
        rw [hξcoe J, ← IsScalarTower.algebraMap_smul (R := R) (A := T),
          ← IsScalarTower.algebraMap_smul (R := R) (A := T), mul_smul_comm]
  rw [hsum, map_sum]; conv_rhs => rw [hβ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [map_smulₛₗ, map_smulₛₗ]; congr 1
  apply Subtype.ext; apply Subtype.ext
  rw [coe_branchResidue_eq_semilinearContraction, hξsymm J,
    ExteriorAlgebra.semilinearContraction_ι_mul]
  simp only [resPairHom, Module.Basis.semilinearMapEquivFun_symm_apply_basis, resPairVal, ↓reduceIte,
    targetOne, map_zero, zero_mul, sub_zero, one_smul, coe_branchRestrict_eq_resRestrict,
    resRestrictHom]; rfl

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
  rw [coe_branchResidue_eq_semilinearContraction,
    show ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (p + 1 + q + 1)).symm
      (logFormsWedge T b x s hs hreg hx (p + 1) (q + 1) α β)).val =
      ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (p + 1)).symm α).val *
        ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (q + 1)).symm β).val from
      symm_equiv_wedge b x s hs hreg hx α β,
    ExteriorAlgebra.semilinearContraction_mul]
  change CliffordAlgebra.involute (resRestrictHom T (Tk := Tk) b x s hs hreg hx π k _) * _ +
      _ * resRestrictHom T (Tk := Tk) b x s hs hreg hx π k _ = _
  rw [← coe_branchRestrict_eq_resRestrict, ← coe_branchRestrict_eq_resRestrict,
    ← coe_branchResidue_eq_semilinearContraction, ← coe_branchResidue_eq_semilinearContraction,
    TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower
      (branchRestrict (Tk := Tk) b x s hs hreg hx π k (p + 1) α).val.property,
    smul_mul_assoc]
  norm_cast

/-- `Res_k (α ∧ dx_k / x_k) = (-1)^p • α|_k`. -/
theorem branchResidue_logFormsWedge_basisOne_right (p : ℕ)
    (α : logForms A R T (∏ i ∈ s, x i) p) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k p
      (logFormsWedge T b x s hs hreg hx p 1 α (logFormsBasisOne T b x s hs hreg hx k)) =
      (-1 : ℤ) ^ p • branchRestrict (Tk := Tk) b x s hs hreg hx π k p α :=
  Subtype.ext <| Subtype.ext <| by
    rw [coe_branchResidue_eq_semilinearContraction, symm_equiv_wedge, symm_equiv_basisOne,
      ExteriorAlgebra.semilinearContraction_mul, ExteriorAlgebra.semilinearContraction_ι,
      ExteriorAlgebra.semilinearMap_ι]
    change CliffordAlgebra.involute (resRestrictHom T (Tk := Tk) b x s hs hreg hx π k _) * _ +
        _ * ExteriorAlgebra.ι Tk _ = _
    rw [← coe_branchRestrict_eq_resRestrict,
      TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower
        (branchRestrict (Tk := Tk) b x s hs hreg hx π k p α).val.property]
    simp only [resPairHom, LinearMap.comp_apply, LinearMap.snd_apply,
      Module.Basis.semilinearMapEquivFun_symm_apply_basis, resPairVal, ↓reduceIte, targetOne,
      map_zero, mul_zero, add_zero, map_one, mul_one, Submodule.coe_smul_of_tower]
    norm_cast

/-- `branchRestrict` of every basis form is closed under `logD`. -/
@[simp]
theorem logD_branchRestrict_logFormsBasis [LinearOrder ι] {n : ℕ} (I : Set.powersetCard ι n) :
    logD A Q Tk (∏ j ∈ s.erase k, π (x j)) n
      (branchRestrict (Tk := Tk) b x s hs hreg hx π k n
        (logFormsBasis T b x s hs hreg hx n I)) = 0 := by
  rw [branchRestrict_basis_eq, logD_targetBasisForm]

/-- `branchResidue` of every basis form is closed under `logD`. -/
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

omit [Algebra A Q] [Algebra A Tk] [Algebra Q Tk] [IsScalarTower A Q Tk]
  π k [IsLocalization.Away (∏ j ∈ s.erase k, π (x j)) Tk] in
private theorem pullback_exteriorPower_basis_eq [LinearOrder ι] {n : ℕ}
    (I : Set.powersetCard ι n) :
    pullback (IsScalarTower.toAlgHom A R T) n (b.exteriorPower n I) =
      (∏ i ∈ I.val ∩ s, x i) • (logFormsBasis T b x s hs hreg hx n I).val := by
  have hu : IsUnit (algebraMap R T (∏ i ∈ s \ I.val, x i)) :=
    IsLocalization.Away.isUnit_of_dvd (S := T) (∏ i ∈ s, x i)
      (Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset)
  apply hu.smul_left_cancel.mp
  have hsplit : ∏ i ∈ s, x i = (∏ i ∈ s \ I.val, x i) * ∏ i ∈ I.val ∩ s, x i := by
    rw [mul_comm, Finset.inter_comm]
    exact (Finset.prod_inter_mul_prod_sdiff s I.val x).symm
  simp only [IsScalarTower.algebraMap_smul (R := R) (A := T)]
  rw [smul_smul, ← hsplit, prod_smul_coe_logFormsBasis, pullback_toAlgHom_smul]
  congr 1; congr 1; ext; simp

private theorem coe_branchRestrict_pullback_basis [LinearOrder ι] (hk : k ∈ s) (hxk : π (x k) = 0)
    {n : ℕ} (I : Set.powersetCard ι n) :
    (branchRestrict (Tk := Tk) b x s hs hreg hx π k n
      ⟨pullback (IsScalarTower.toAlgHom A R T) n (b.exteriorPower n I),
        pullback_mem_logForms _ n _⟩).val =
      pullback (IsScalarTower.toAlgHom A Q Tk) n (pullback π n (b.exteriorPower n I)) := by
  apply Subtype.ext
  have hL : (⟨pullback (IsScalarTower.toAlgHom A R T) n (b.exteriorPower n I),
      pullback_mem_logForms _ n _⟩ : logForms A R T (∏ i ∈ s, x i) n) =
      (∏ i ∈ I.val ∩ s, x i) • logFormsBasis T b x s hs hreg hx n I :=
    Subtype.ext (pullback_exteriorPower_basis_eq b x s hs hreg hx I)
  rw [hL, map_smulₛₗ, RingHom.coe_coe, Submodule.coe_smul_of_tower,
    branchRestrict_basis_eq, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    pullback_ιMulti, pullback_ιMulti]
  by_cases hkI : k ∈ I.val
  · rw [map_prod, Finset.prod_eq_zero (Finset.mem_inter.mpr ⟨hkI, hk⟩) hxk, zero_smul,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    symm; exact List.prod_eq_zero <| by
      simp only [List.mem_ofFn]
      obtain ⟨m, hm, hget⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hkI)
      have hm' : m < n := by rwa [Finset.length_sort, Set.powersetCard.card_eq I] at hm
      refine ⟨⟨m, hm'⟩, ?_⟩
      simp only [Function.comp_apply, ← list_getElem_sort_eq_orderEmbOfFin I hm', hget]
      rw [← hs k, mapSemilinear_D, hxk, map_zero, map_zero, map_zero]
  · rw [Submodule.coe_smul_of_tower, ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk),
      coe_targetBasisForm_of_notMem (Tk := Tk) x s π k I hkI, smul_smul]
    have heq : I.val ∩ s = I.val ∩ s.erase k := by
      ext i; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hi, his⟩ ↦ ⟨hi, fun h ↦ hkI (h ▸ hi), his⟩, fun ⟨hi, _, his⟩ ↦ ⟨hi, his⟩⟩
    rw [heq, map_prod, eraseCoeff_prod_cancel (Tk := Tk) x s π k I.val, one_smul,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    congr 2; funext m; simp only [Function.comp_apply]
    rw [← hs, mapSemilinear_D, mapSemilinear_D, IsScalarTower.coe_toAlgHom']

/-- On regular forms pulled back from `R`, `branchRestrict` agrees with pullback along `π`
whenever `k ∈ s` and `π (x k) = 0`. -/
theorem coe_branchRestrict_pullback (hk : k ∈ s) (hxk : π (x k) = 0) {n : ℕ}
    (ω : Forms A R n) :
    (branchRestrict (Tk := Tk) b x s hs hreg hx π k n
      ⟨pullback (IsScalarTower.toAlgHom A R T) n ω, pullback_mem_logForms _ n ω⟩).val =
      pullback (IsScalarTower.toAlgHom A Q Tk) n (pullback π n ω) := by
  let : LinearOrder ι := coordOrd ι
  let B := b.exteriorPower n
  have hω : ω = ∑ I ∈ (B.repr ω).support, B.repr ω I • B I := (B.linearCombination_repr ω).symm
  conv_lhs => rw [hω]
  conv_rhs => rw [hω]
  have hpull_sum : (⟨pullback (IsScalarTower.toAlgHom A R T) n
      (∑ I ∈ (B.repr ω).support, B.repr ω I • B I), pullback_mem_logForms _ n _⟩ :
      logForms A R T (∏ i ∈ s, x i) n) =
      ∑ I ∈ (B.repr ω).support, B.repr ω I •
        ⟨pullback (IsScalarTower.toAlgHom A R T) n (B I), pullback_mem_logForms _ n (B I)⟩ :=
    Subtype.ext (by simp [map_sum])
  rw [hpull_sum, map_sum, Submodule.coe_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun I _ ↦ by
    rw [map_smulₛₗ, RingHom.coe_coe, Submodule.coe_smul_of_tower,
      coe_branchRestrict_pullback_basis b x s hs hreg hx π k hk hxk I,
      map_smulₛₗ, RingHom.coe_coe, pullback_toAlgHom_smul]

/-- `branchResidue` vanishes on every regular `(n + 1)`-form pulled back from `R` whenever
`k ∈ s` and `π (x k) = 0`. -/
@[simp]
theorem branchResidue_pullback (hk : k ∈ s) (hxk : π (x k) = 0) {n : ℕ}
    (ω : Forms A R (n + 1)) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k n
      ⟨pullback (IsScalarTower.toAlgHom A R T) (n + 1) ω, pullback_mem_logForms _ (n + 1) ω⟩ = 0 := by
  let : LinearOrder ι := coordOrd ι
  let B := b.exteriorPower (n + 1)
  have hω : ω = ∑ I ∈ (B.repr ω).support, B.repr ω I • B I := (B.linearCombination_repr ω).symm
  have hpull_sum : (⟨pullback (IsScalarTower.toAlgHom A R T) (n + 1) ω,
      pullback_mem_logForms _ (n + 1) ω⟩ : logForms A R T (∏ i ∈ s, x i) (n + 1)) =
      ∑ I ∈ (B.repr ω).support, (B.repr ω I * ∏ i ∈ I.val ∩ s, x i) •
        logFormsBasis T b x s hs hreg hx (n + 1) I := Subtype.ext <| by
    conv_lhs => rw [hω]
    simp only [map_sum, pullback_toAlgHom_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [pullback_exteriorPower_basis_eq b x s hs hreg hx I, mul_smul]
  rw [hpull_sum, map_sum]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  rw [map_smulₛₗ, RingHom.coe_coe, branchResidue_logFormsBasis]
  split_ifs with hkI
  · rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_inter.mpr ⟨hkI, hk⟩) hxk,
      mul_zero, zero_smul]
  · exact smul_zero _

private theorem algebraMap_pi_repr_basisOne_eq_zero
    (α : logForms A R T (∏ i ∈ s, x i) 1)
    (hα : branchResidue (Tk := Tk) b x s hs hreg hx π k 0 α = 0) :
    algebraMap Q Tk (π ((logFormsBasisOne T b x s hs hreg hx).repr α k)) = 0 := by
  let b₁ := logFormsBasisOne T b x s hs hreg hx
  have h0 := congrArg (fun z ↦ exteriorPower.zeroEquiv Tk Ω[Tk⁄A] z.val) hα
  rw [ZeroMemClass.coe_zero, map_zero] at h0
  by_cases hmem : k ∈ (b₁.repr α).support
  · conv_lhs at h0 => rw [(b₁.linearCombination_repr α).symm, Finsupp.linearCombination_apply,
      Finsupp.sum]
    rw [map_sum, Finset.sum_eq_single k (fun j _ hjk ↦ by
        rw [map_smulₛₗ, branchResidue_logFormsBasisOne_of_ne _ _ _ _ _ _ _ _ hjk, smul_zero])
        (fun h ↦ (h hmem).elim),
      map_smulₛₗ, RingHom.coe_coe, Submodule.coe_smul_of_tower,
      ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk), map_smul,
      zeroEquiv_branchResidue_logFormsBasisOne_self, smul_eq_mul, mul_one] at h0
    exact h0
  · rw [Finsupp.notMem_support_iff.mp hmem, map_zero, map_zero]

private theorem branchResidue_mul_eq_zero_of_res_eq_zero {n : ℕ}
    (α : logForms A R T (∏ i ∈ s, x i) 1) (β : logForms A R T (∏ i ∈ s, x i) (n + 1))
    (hα : branchResidue (Tk := Tk) b x s hs hreg hx π k 0 α = 0)
    (hβ : branchResidue (Tk := Tk) b x s hs hreg hx π k n β = 0) :
    ∃ ω : logForms A R T (∏ i ∈ s, x i) (n + 2),
      ((ω : Forms A T (n + 2)) : ExteriorAlgebra T Ω[T⁄A]) =
        ((α : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
          ((β : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) ∧
      branchResidue (Tk := Tk) b x s hs hreg hx π k (n + 1) ω = 0 := by
  let : LinearOrder ι := coordOrd ι
  let b₁ := logFormsBasisOne T b x s hs hreg hx
  let B := logFormsBasis T b x s hs hreg hx (n + 1)
  have hck := algebraMap_pi_repr_basisOne_eq_zero b x s hs hreg hx π k α hα
  choose ξ hξcoe hξsymm using fun j I ↦ exists_basisOne_mul_basis (T := T) b x s hs hreg hx j I
  refine ⟨∑ j ∈ (b₁.repr α).support, b₁.repr α j • ∑ I ∈ (B.repr β).support, B.repr β I • ξ j I,
    ?_, ?_⟩
  · conv_rhs => rw [(b₁.linearCombination_repr α).symm, (B.linearCombination_repr β).symm]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun I _ ↦ by
      rw [hξcoe, ← IsScalarTower.algebraMap_smul (R := R) (A := T),
        ← IsScalarTower.algebraMap_smul (R := R) (A := T), smul_mul_assoc, mul_smul_comm]; rfl
  · rw [map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smulₛₗ, RingHom.coe_coe]; apply Subtype.ext; apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      ← IsScalarTower.algebraMap_smul (R := Q) (A := Tk),
      coe_branchResidue_eq_semilinearContraction, map_sum, Submodule.coe_sum, map_sum,
      ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
    by_cases hjk : j = k
    · subst hjk; rw [hck, zero_smul]
    · have : ∑ I ∈ (B.repr β).support,
          ExteriorAlgebra.semilinearContraction (resPairHom T (Tk := Tk) b x s hs hreg hx π k)
            ((exteriorPowerLogFormsEquiv T b x s hs hreg hx (n + 2)).symm
              (B.repr β I • ξ j I)).val =
          -(ExteriorAlgebra.ι Tk (targetOne (Tk := Tk) x s π k j) *
            ((branchResidue (Tk := Tk) b x s hs hreg hx π k n β : Forms A Tk n) :
              ExteriorAlgebra Tk Ω[Tk⁄A])) := by
        rw [coe_branchResidue_eq_semilinearContraction]
        conv_rhs => rw [(B.linearCombination_repr β).symm]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Submodule.coe_sum,
          Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun I _ ↦ by
          rw [map_smul, Submodule.coe_smul_of_tower, hξsymm j I, map_smulₛₗ,
            ExteriorAlgebra.semilinearContraction_ι_mul, map_smulₛₗ]
          simp [resPairHom, resPairVal, hjk]; rfl
      rw [this, hβ, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, mul_zero, neg_zero, smul_zero]

/-- For a branch equation `t = u · x_k` (`u : Rˣ`) and logarithmic forms `β, γ` with vanishing
residue along `k`, `Res_k (dt/t ∧ β + γ) = β|_k`. -/
theorem branchResidue_dlogForm_unit_mul_wedge_add (hk : k ∈ s) (hxk : π (x k) = 0) (u : Rˣ)
    {n : ℕ} (η γ : logForms A R T (∏ i ∈ s, x i) (n + 2))
    (β : logForms A R T (∏ i ∈ s, x i) (n + 1))
    (hη : ((η : Forms A T (n + 2)) : ExteriorAlgebra T Ω[T⁄A]) =
      (dlogForm A T (Units.map (algebraMap R T).toMonoidHom u *
          (IsLocalization.Away.isUnit_of_dvd (S := T) (∏ i ∈ s, x i)
            (Finset.dvd_prod_of_mem x hk)).unit) : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) +
        ((γ : Forms A T (n + 2)) : ExteriorAlgebra T Ω[T⁄A]))
    (hβ : branchResidue (Tk := Tk) b x s hs hreg hx π k n β = 0)
    (hγ : branchResidue (Tk := Tk) b x s hs hreg hx π k (n + 1) γ = 0) :
    branchResidue (Tk := Tk) b x s hs hreg hx π k (n + 1) η =
      branchRestrict (Tk := Tk) b x s hs hreg hx π k (n + 1) β := by
  let : LinearOrder ι := coordOrd ι
  let B := logFormsBasis T b x s hs hreg hx (n + 1)
  let α : logForms A R T (∏ i ∈ s, x i) 1 :=
    ⟨pullback (IsScalarTower.toAlgHom A R T) 1 (dlogForm A R u), pullback_mem_logForms _ 1 _⟩
  obtain ⟨ω, hωcoe, hωres⟩ := branchResidue_mul_eq_zero_of_res_eq_zero b x s hs hreg hx π k α β
    (branchResidue_pullback (Tk := Tk) b x s hs hreg hx π k hk hxk (dlogForm A R u)) hβ
  choose ξ hξcoe _ using fun I ↦ exists_basisOne_mul_basis (T := T) b x s hs hreg hx k I
  let ζ := ∑ I ∈ (B.repr β).support, B.repr β I • ξ I
  have hζcoe : ((ζ : Forms A T (n + 2)) : ExteriorAlgebra T Ω[T⁄A]) =
      ((logFormsBasisOne T b x s hs hreg hx k : Forms A T 1) : ExteriorAlgebra T Ω[T⁄A]) *
        ((β : Forms A T (n + 1)) : ExteriorAlgebra T Ω[T⁄A]) := by
    conv_rhs => rw [(B.linearCombination_repr β).symm]
    simp only [ζ, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [hξcoe, ← IsScalarTower.algebraMap_smul (R := R) (A := T),
        ← IsScalarTower.algebraMap_smul (R := R) (A := T), mul_smul_comm]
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
