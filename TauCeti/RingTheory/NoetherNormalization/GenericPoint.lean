/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.NoetherNormalization.Cone.Basic
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite
import TauCeti.RingTheory.Localization.Defs

/-!
# Cone Noether normalization at a generic point

Let `A` be a reduced algebra over an infinite field `k` with finitely many minimal primes (for
instance a reduced Noetherian `k`-algebra), and let `q` be a minimal prime of `A`, the generic point
of an irreducible component of `Spec A`. A tuple `w₀ : ι → A` not wholly in `q` becomes a cone
Noether normalization at that generic point after inverting one element: there are `β : A`, an
injective chart `κ : A_β →ₐ[k] κ(q)` into the residue field of `q` that restricts to the residue
map on `A`, linear forms `Λ` over `k`, and a unit rescaling `w` of `w₀` in `A_β` with
`∑ i, Λ 0 i • w i = 1`, such that `κ ∘ w` is a cone Noether normalization by `Λ` on which the
residue image of `w₀` lies (`Ideal.exists_generic_isNoetherNormalization`).

The element `β` is `γ * c`, where `γ ∉ q` kills `q`
(`Ideal.exists_notMem_forall_mul_eq_zero_of_mem_minimalPrimes`) and `c = ∑ i, Λ 0 i • w₀ i`; the
chart is injective because `γ * c` annihilates the kernel of the residue map
(`IsLocalization.lift_injective_of_mul_eq_zero`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
  Anthropic, PBC), file `src/Lib/Cohomology/PointClass/LinearIndependence.lean`
  (`New.Variety.exists_generic_chart`), through the closed TauCetiProject/TauCeti#52226 by
  weiwensangsang.
-/

public section

namespace Ideal

open TauCeti

/-- **Cone Noether normalization at a generic point.** Let `A` be a reduced algebra over an
infinite field `k` with finitely many minimal primes, `q` a minimal prime of `A`, and `w₀ : ι → A`
a tuple not wholly in `q`. Then there are `β : A`, an injective `κ : A_β →ₐ[k] κ(q)` restricting
to the residue map on `A`, linear forms `Λ`, and `w : ι → A_β` equal to `w₀` up to a unit of `A_β`,
such that `∑ i, Λ 0 i • w i = 1`, `κ ∘ w` is a cone Noether normalization by `Λ`, and the residue
image of `w₀` lies on the cone of `κ ∘ w`. -/
theorem exists_generic_isNoetherNormalization {k A ι : Type*} [Field k] [Infinite k] [CommRing A]
    [Algebra k A] [IsReduced A] [Fintype ι] (hfin : (minimalPrimes A).Finite) (q : Ideal A)
    [q.IsPrime] (hq : q ∈ minimalPrimes A) {w₀ : ι → A} (hw₀ : ∃ i, w₀ i ∉ q) :
    ∃ (β : A) (κ : Localization.Away β →ₐ[k] q.ResidueField) (n : ℕ) (Λ : Fin (n + 1) → ι → k)
      (w : ι → Localization.Away β), Function.Injective κ ∧
      (∀ a, κ (algebraMap A _ a) = algebraMap A q.ResidueField a) ∧
      (∃ u : (Localization.Away β)ˣ, ∀ i, algebraMap A _ (w₀ i) = u * w i) ∧
      ∑ i, Λ 0 i • w i = 1 ∧ IsNoetherNormalization k Λ (κ ∘ w) ∧
      LiesOnCone k (κ ∘ w) (fun i ↦ algebraMap A q.ResidueField (w₀ i)) := by
  obtain ⟨γ, hγq, hγ⟩ := exists_notMem_forall_mul_eq_zero_of_mem_minimalPrimes hfin hq
  let ψ : A →ₐ[k] q.ResidueField := IsScalarTower.toAlgHom k A q.ResidueField
  -- `ψ` is the residue map, whose kernel is `q`
  have hker (x : A) : ψ x = 0 ↔ x ∈ q := by
    rw [IsScalarTower.coe_toAlgHom', ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
  obtain ⟨i₀, hi₀⟩ := hw₀
  have hne : (fun i ↦ ψ (w₀ i)) ≠ 0 := fun h0 ↦ hi₀ ((hker _).mp (congrFun h0 i₀))
  obtain ⟨n, Λ, hΛ₀, hΛ⟩ := exists_isNoetherNormalization (k := k) hne
  let c : A := ∑ i, Λ 0 i • w₀ i
  have hψc : ψ c ≠ 0 := by simpa [c, map_sum, map_smul] using hΛ₀
  have hβ : IsUnit (ψ (γ * c)) := by
    rw [map_mul]; exact (mul_ne_zero (fun h ↦ hγq ((hker γ).mp h)) hψc).isUnit
  let κ : Localization.Away (γ * c) →ₐ[k] q.ResidueField :=
    IsLocalization.Away.liftAlgHom (γ * c) hβ
  have hκ (a : A) : κ (algebraMap A _ a) = ψ a := IsLocalization.Away.lift_eq _ hβ a
  have hκ_inj : Function.Injective κ := by
    rw [IsLocalization.Away.coe_liftAlgHom]
    -- `Away.lift` is by definition the lift out of the localization at the powers of `γ * c`
    exact IsLocalization.lift_injective_of_mul_eq_zero _ (Submonoid.mem_powers (γ * c))
      fun x hx ↦ by rw [mul_right_comm, hγ x ((hker x).mp hx), zero_mul]
  have hc_unit : IsUnit (algebraMap A (Localization.Away (γ * c)) c) :=
    isUnit_of_mul_isUnit_right (x := algebraMap A _ γ)
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (γ * c))
  let u : (Localization.Away (γ * c))ˣ := hc_unit.unit
  let w : ι → Localization.Away (γ * c) := fun i ↦ ↑u⁻¹ * algebraMap A _ (w₀ i)
  have hκ_u : IsUnit (κ (u⁻¹ : (Localization.Away (γ * c))ˣ)) := u⁻¹.isUnit.map κ
  have hκw : κ ∘ w = κ (u⁻¹ : (Localization.Away (γ * c))ˣ) • fun i ↦ ψ (w₀ i) := by
    ext i; simp only [Function.comp_apply, w, map_mul, hκ, Pi.smul_apply, smul_eq_mul]
  refine ⟨γ * c, κ, n, Λ, w, hκ_inj, hκ, ⟨u, fun i ↦ (u.mul_inv_cancel_left _).symm⟩, ?_, ?_, ?_⟩
  · have hsum : ∑ i, Λ 0 i • w i = ↑u⁻¹ * algebraMap A _ c := by
      simp only [w, c, map_sum, Algebra.smul_def, map_mul, Finset.mul_sum,
        IsScalarTower.algebraMap_apply k A (Localization.Away (γ * c))]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    rw [hsum, ← hc_unit.unit_spec]
    exact u.inv_mul
  · rw [hκw]; exact hΛ _ hκ_u.ne_zero
  · rw [hκw]; exact (liesOnCone_smul_left_iff hκ_u).mpr (liesOnCone_refl _)

end Ideal
