/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal

/-!
# The lift of a point mass after scaling by a generator

Let `R` be a Dedekind domain with fraction field `K`, `S` a set of places, `N ≠ 0` an ideal and `t`
a finite idele with `t Ô = N Ô` and `t_v = 1` at the places `v ∉ S`. For `w ∈ Ôⁱ`, the lift
`TauCeti.integralBoxResidueLift S N` of the point mass at the residue of `w` modulo `N Ô`, taken at
a vector `x′` that agrees with `t x` above `S`, is the indicator of the box `B_S` at
`x - e_S (t⁻¹ w)`, where `e_S` is the indicator of `S`
(`TauCeti.integralBoxResidueLift_single_eq_indicator`): the vector `t x` lies in the box with
residue `w` exactly when `x - t⁻¹ w` is integral above `S`.

## Main results

* `TauCeti.integralBoxResidueLift_single_eq_indicator`: the lift of a point mass at a vector
  scaled by a generator is the indicator of a translate of the box.

## Attribution

The computation is that behind `New.Modulus.exists_pairWeil_vacTranslate` in
`src/Lib/Weil/DualPair/Flip.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped nonZeroDivisors

namespace TauCeti

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- At a place `v ∈ S`, a vector `x′` that agrees with `t x` at the places of `S` has entries
`t_v x_v`. -/
private theorem apply_eq_mul_apply_of_projectPlaces_eq {S : Set (HeightOneSpectrum R)}
    {t : 𝔸ᶠ[R, K]} {x x' : ι → FiniteAdeleRing R K}
    (hx : projectPlaces S x' = projectPlaces S (t • x)) {v : HeightOneSpectrum R} (hv : v ∈ S)
    (i : ι) : x' i v = t v * x i v := by
  simpa [projectPlaces_apply, hv] using congrFun (congrArg (fun y ↦ fun i ↦ y i v) hx) i

/-- `(t⁻¹)_v t_v = 1` for a finite idele `t`. -/
private theorem inv_apply_mul_apply (t : 𝔸ᶠ[R, K]ˣ) (v : HeightOneSpectrum R) :
    (↑t⁻¹ : 𝔸ᶠ[R, K]) v * (t : 𝔸ᶠ[R, K]) v = 1 := by
  rw [← FiniteAdeleRing.mul_apply, Units.inv_mul, FiniteAdeleRing.one_apply]

/-- Let `t` be a finite idele generating the nonzero ideal `N`, with `t_v = 1` at the places
`v ∉ S`, and `w ∈ Ôⁱ`. If `x′` lies in the box `B_S` and agrees with `t x` at the places of `S`,
then the residue of `x′` modulo `N` is that of `w` exactly when `x - e_S (t⁻¹ w)` lies in `B_S`. -/
theorem integralBoxResidue_eq_mk_comp_iff_sub_mem_integralBox [Finite ι]
    {S : Set (HeightOneSpectrum R)} {N : Ideal R} (hN : N ≠ ⊥) {t : 𝔸ᶠ[R, K]ˣ}
    (ht : toFractionalIdeal t = FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
    (ht1 : ∀ v ∉ S, (t : 𝔸ᶠ[R, K]) v = 1) (w : ι → integralAdeles R K)
    {x x' : ι → FiniteAdeleRing R K}
    (hx : projectPlaces S x' = projectPlaces S ((t : 𝔸ᶠ[R, K]) • x)) (hB : x' ∈ integralBox S) :
    integralBoxResidue S N ⟨x', hB⟩ = Ideal.Quotient.mk _ ∘ w ↔
      (x - projectPlaces S fun i ↦ (↑t⁻¹ : 𝔸ᶠ[R, K]) * (w i : 𝔸ᶠ[R, K])) ∈ integralBox S := by
  classical
  rw [mem_integralBox_iff_forall_mem, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [integralBoxResidue_apply, Function.comp_apply, Ideal.Quotient.eq,
    ← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hN, mem_finiteAdelicIdeal_iff t ht,
    mem_integralAdeles]
  simp only [AddSubgroupClass.coe_sub]
  -- at `v ∈ S` the entry is `t⁻¹ (t x - w) = x - t⁻¹ w`; off `S` it is `-w`, which is integral
  have hval (v : HeightOneSpectrum R) :
      ((↑t⁻¹ : 𝔸ᶠ[R, K]) * (projectPlaces S x' i - (w i : 𝔸ᶠ[R, K]))) v =
        if v ∈ S then x i v - (↑t⁻¹ : 𝔸ᶠ[R, K]) v * (w i : 𝔸ᶠ[R, K]) v
        else -(w i : 𝔸ᶠ[R, K]) v := by
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv, FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply,
        projectPlaces_apply, ite_eq_left hv, apply_eq_mul_apply_of_projectPlaces_eq hx hv i]
      linear_combination (x i v) * inv_apply_mul_apply t v
    · have h1 : (↑t⁻¹ : 𝔸ᶠ[R, K]) v = 1 := by
        simp [ht1 v hv]
      rw [ite_eq_right hv, FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply,
        projectPlaces_apply, ite_eq_right hv, h1, one_mul, zero_sub]
  simp only [hval]
  refine ⟨fun h v hv ↦ by simpa [projectPlaces_apply, hv] using h v, fun h v ↦ ?_⟩
  by_cases hv : v ∈ S
  · simpa [projectPlaces_apply, hv] using h v hv
  · simpa [hv] using neg_mem (mem_integralAdeles.mp (w i).property v)

/-- **The lift of a point mass after scaling.** Let `t` be a finite idele generating the nonzero
ideal `N`, with `t_v = 1` at the places `v ∉ S`, and `w ∈ Ôⁱ`. If `x′` agrees with `t x` at the
places of `S`, then the lift of the point mass at the residue of `w` takes at `x′` the value of the
indicator of the box `B_S` at `x - e_S (t⁻¹ w)`: the vector `t x` lies in the box with residue
`w` exactly when `x - t⁻¹ w` is integral at the places of `S`. -/
theorem integralBoxResidueLift_single_eq_indicator [Finite ι]
    {S : Set (HeightOneSpectrum R)}
    {N : Ideal R} (hN : N ≠ ⊥) {t : 𝔸ᶠ[R, K]ˣ}
    (ht : toFractionalIdeal t = FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
    (ht1 : ∀ v ∉ S, (t : 𝔸ᶠ[R, K]) v = 1)
    [DecidableEq (ι → integralAdeles R K ⧸ completedIdeal K N)] (w : ι → integralAdeles R K)
    {x x' : ι → FiniteAdeleRing R K}
    (hx : projectPlaces S x' = projectPlaces S ((t : 𝔸ᶠ[R, K]) • x)) :
    integralBoxResidueLift S N (Pi.single (Ideal.Quotient.mk _ ∘ w) 1) x' =
      (integralBox (K := K) (ι := ι) S : Set (ι → FiniteAdeleRing R K)).indicator (fun _ ↦ 1)
        (x - projectPlaces S fun i ↦
          (↑t⁻¹ : 𝔸ᶠ[R, K]) * (w i : 𝔸ᶠ[R, K])) := by
  classical
  by_cases hB : x' ∈ integralBox S
  · rw [integralBoxResidueLift_of_mem S N _ hB]
    have hres := integralBoxResidue_eq_mk_comp_iff_sub_mem_integralBox hN ht ht1 w hx hB
    by_cases hT : (x - projectPlaces S fun i ↦
        (↑t⁻¹ : 𝔸ᶠ[R, K]) * (w i : 𝔸ᶠ[R, K])) ∈ integralBox S
    · rw [Set.indicator_apply, ite_eq_left (SetLike.mem_coe.mpr hT), hres.mpr hT, Pi.single_eq_same]
    · rw [Set.indicator_apply, ite_eq_right (fun h ↦ hT (SetLike.mem_coe.mp h)),
        Pi.single_eq_of_ne (fun h ↦ hT (hres.mp h))]
  · rw [integralBoxResidueLift_of_notMem S N _ hB]
    -- if the target were in the box, `t x` would be integral at `S`
    refine (Set.indicator_of_notMem (fun hT ↦ hB ?_) _).symm
    replace hT := SetLike.mem_coe.mp hT
    rw [mem_integralBox_iff_forall_mem] at hT ⊢
    intro i v hv
    have h := hT i v hv
    simp only [Pi.sub_apply, FiniteAdeleRing.sub_apply, projectPlaces_apply, hv, ite_true,
      FiniteAdeleRing.mul_apply] at h
    rw [apply_eq_mul_apply_of_projectPlaces_eq hx hv i]
    have hw := mem_integralAdeles.mp (w i).property v
    have htv := mem_integralAdeles.mp (coe_mem_integralAdeles_of_toFractionalIdeal_eq hN ht) v
    convert add_mem (mul_mem htv h) hw using 1
    linear_combination (w i : 𝔸ᶠ[R, K]) v * inv_apply_mul_apply t v

end TauCeti
