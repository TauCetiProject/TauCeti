/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.NoetherNormalization.Cone
import TauCeti.RingTheory.Ideal.MinimalPrime.Colon
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Generic-point cone Noether normalization

* `Ideal.exists_generic_isNoetherNormalization`: over an infinite field `k`, a tuple `w₀ : ι → A`
  not wholly in a prime ideal `P` of a reduced Noetherian `k`-algebra `A` admits a minimal prime
  `q ≤ P`, `β : A`, an injective `κ : Localization.Away β →ₐ[k] q.ResidueField`, and a
  unit-rescaled `w` with `∑ i, Λ 0 i • w i = 1`, `IsNoetherNormalization k Λ (κ ∘ w)`, and
  `LiesOnCone k (κ ∘ w) (algebraMap A q.ResidueField ∘ w₀)`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
  Anthropic, PBC), file `src/Lib/Cohomology/PointClass/LinearIndependence.lean`
  (`New.Variety.exists_generic_chart`).
-/

public section

namespace Ideal

open TauCeti

/-- Over an infinite field `k`, for a reduced Noetherian `k`-algebra `A`, a prime `P`, and a tuple
`w₀ : ι → A` not wholly in `P`, there exist a minimal prime `q ≤ P`, `β : A`, an injective
`κ : Localization.Away β →ₐ[k] q.ResidueField`, `Λ`, and a unit `u` such that `w = u⁻¹ • w₀` is
normalized by `Λ 0` (`∑ i, Λ 0 i • w i = 1`), `κ ∘ w` is a cone Noether normalization via `Λ`, the
residue image of `w₀` lies on the cone of `κ ∘ w`, and `κ` restricts to the residue map on `A`. -/
theorem exists_generic_isNoetherNormalization {k A ι : Type*} [Field k] [Infinite k] [CommRing A]
    [Algebra k A] [IsNoetherianRing A] [IsReduced A] [Fintype ι] (P : Ideal A) [P.IsPrime]
    {w₀ : ι → A} (hw₀ : ∃ i : ι, w₀ i ∉ P) :
    ∃ (q : Ideal A) (hq : q ∈ minimalPrimes A),
      have : q.IsPrime := hq.isPrime
      ∃ (β : A) (κ : Localization.Away β →ₐ[k] q.ResidueField)
        (n : ℕ) (Λ : Fin (n + 1) → ι → k) (u : (Localization.Away β)ˣ),
        q ≤ P ∧ Function.Injective κ ∧
        κ.comp (IsScalarTower.toAlgHom k A (Localization.Away β)) =
          IsScalarTower.toAlgHom k A q.ResidueField ∧
        (let w : ι → Localization.Away β := fun i ↦ ↑u⁻¹ * algebraMap A (Localization.Away β) (w₀ i)
         (∑ i, Λ 0 i • w i = 1) ∧ IsNoetherNormalization k Λ (κ ∘ w) ∧
         LiesOnCone k (κ ∘ w) (fun i ↦ algebraMap A q.ResidueField (w₀ i))) := by
  obtain ⟨q, hq_min, γ, hqP, _, hψ_iff, hψγ⟩ := P.exists_minimalPrime_residueField_colon
  have : q.IsPrime := hq_min.isPrime
  let ψ : A →ₐ[k] q.ResidueField := IsScalarTower.toAlgHom k A q.ResidueField
  have hψ_iff' : ∀ x : A, ψ.toRingHom x = 0 ↔ x * γ = 0 := fun x ↦ by
    simpa [ψ, AlgHom.coe_toRingHom, IsScalarTower.coe_toAlgHom'] using hψ_iff x
  have hψγ' : ψ γ ≠ 0 := by simpa [ψ, IsScalarTower.coe_toAlgHom'] using hψγ
  obtain ⟨i₀, hi₀⟩ := hw₀
  have hψw₀_ne : (fun i : ι ↦ ψ (w₀ i)) ≠ 0 := fun hzero ↦ hi₀ <| hqP <| by
    rw [← Ideal.ker_algebraMap_residueField q, RingHom.mem_ker]
    simpa [ψ, IsScalarTower.coe_toAlgHom'] using congrFun hzero i₀
  obtain ⟨n, Λ, hΛ₀, hΛ⟩ := exists_isNoetherNormalization (k := k) hψw₀_ne
  let c : A := ∑ i, Λ 0 i • w₀ i
  have hψc : ψ c ≠ 0 := by simpa [c, map_sum, map_smul] using hΛ₀
  let β : A := γ * c
  have hunit_β : IsUnit (ψ β) := by rw [map_mul]; exact (mul_ne_zero hψγ' hψc).isUnit
  have hunit_β_ring : IsUnit (ψ.toRingHom β) := by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]; exact hunit_β
  let κ : Localization.Away β →ₐ[k] q.ResidueField :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away β) (f := ψ) β hunit_β
  have hκ_comp : κ.comp (IsScalarTower.toAlgHom k A (Localization.Away β)) = ψ := by
    ext x
    simp [κ, IsLocalization.Away.lift_eq]
  have hκ_inj : Function.Injective κ := by
    simpa only [κ, IsLocalization.Away.coe_liftAlgHom] using
      IsLocalization.Away.lift_injective_of_mul_eq_zero (S := Localization.Away β) ψ.toRingHom
        (fun x ↦ (hψ_iff' x).mp) hunit_β_ring
  have hβ_unit : IsUnit (algebraMap A (Localization.Away β) (γ * c)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away β) β
  have hc_unit : IsUnit (algebraMap A (Localization.Away β) c) :=
    isUnit_of_mul_isUnit_right (x := algebraMap A (Localization.Away β) γ) (by rwa [← map_mul])
  let u : (Localization.Away β)ˣ := hc_unit.unit
  have hκ_u : IsUnit (κ (u⁻¹ : (Localization.Away β)ˣ)) := u⁻¹.isUnit.map κ
  have hκw_eq : (fun i ↦ κ (↑u⁻¹ * algebraMap A (Localization.Away β) (w₀ i))) =
      κ (u⁻¹ : (Localization.Away β)ˣ) • fun i ↦ ψ (w₀ i) := by
    ext i; rw [map_mul, Pi.smul_apply, smul_eq_mul]; congr 1; exact AlgHom.congr_fun hκ_comp (w₀ i)
  refine ⟨q, hq_min, β, κ, n, Λ, u, hqP, hκ_inj, hκ_comp, ?_, ?_, ?_⟩
  · have hsum : ∑ i, Λ 0 i • (↑u⁻¹ * algebraMap A (Localization.Away β) (w₀ i)) =
        ↑u⁻¹ * IsScalarTower.toAlgHom k A (Localization.Away β) c := by
      simp [c, map_sum, map_smul, Finset.mul_sum]
    rw [hsum, IsScalarTower.coe_toAlgHom', ← hc_unit.unit_spec]
    exact u.inv_mul
  · rw [Function.comp_def, hκw_eq]; exact hΛ _ hκ_u.ne_zero
  · rw [Function.comp_def, hκw_eq]; exact (liesOnCone_smul_left_iff hκ_u).mpr (liesOnCone_refl _)

end Ideal
