/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.RingTheory.LaurentSeries.Substitution.Coordinate

import TauCeti.RingTheory.HahnSeries.Addition

/-!
# Coordinate substitution and the `X`-adic topology

Over a commutative ring `R`, the substitution automorphism `TauCeti.LaurentSeries.substAlgEquiv φ`
of a formal coordinate `φ = X v`, with `v` a unit power series, sends `Xᵃ p` to `Xᵃ (vᵃ p(φ))`,
with `vᵃ p(φ)` again a power series. Hence it preserves every lattice `Xᵃ R⟦X⟧` of Laurent
series, in particular the power series (`a = 0`), and so does its inverse, the substitution of
`φ⁻¹`. As these lattices form a basis of neighbourhoods of zero for the `X`-adic topology on
`R⸨X⸩ = HahnModule ℤ R R`, with the coefficients discrete, each substitution is continuous for
this topology.

## Main results

* `TauCeti.LaurentSeries.substAlgEquiv_mem_lattice_iff`: `σ_φ f ∈ Xᵃ R⟦X⟧ ↔ f ∈ Xᵃ R⟦X⟧`.
* `TauCeti.LaurentSeries.substAlgEquiv_single_mem_lattice`: `φⁿ ∈ Xⁿ R⟦X⟧`.
* `TauCeti.LaurentSeries.coeff_substAlgEquiv_single_self`: the leading coefficient of `φⁿ` is the
  `n`-th power of the linear coefficient of `φ`.
* `TauCeti.LaurentSeries.image_substAlgEquiv_lattice`: `σ_φ` maps `Xᵃ R⟦X⟧` onto itself.
* `TauCeti.LaurentSeries.coeff_substAlgEquiv_eq_sum_Ico`: the coefficients of `σ_φ f` are finite
  sums over the coefficients of `f`.
* `TauCeti.LaurentSeries.continuous_substAlgEquiv`: `σ_φ` is continuous for the `X`-adic topology.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries Filter

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R]

/-- Substitution of a formal coordinate preserves and reflects every lattice `Xᵃ R⟦X⟧`. For
`a = 0`: a Laurent series is a power series exactly when its substitution is. -/
theorem substAlgEquiv_mem_lattice_iff (φ : FormalCoordinate R) {a : ℤ} {f : R⸨X⸩} :
    substAlgEquiv φ f ∈ lattice R R a ↔ f ∈ lattice R R a := by
  have key (φ : FormalCoordinate R) {f : R⸨X⸩} (hf : f ∈ lattice R R a) :
      substAlgEquiv φ f ∈ lattice R R a := by
    obtain ⟨v, hv⟩ := φ.exists_unit_toPowerSeries_eq_X_mul
    obtain ⟨p, rfl⟩ := mem_lattice_iff_exists.mp hf
    rw [map_mul, substAlgEquiv_single_of_eq_X_mul φ hv, substAlgEquiv_coe, mul_assoc,
      ← PowerSeries.coe_mul]
    exact mem_lattice_iff_exists.mpr ⟨_, rfl⟩
  refine ⟨fun h ↦ ?_, key φ⟩
  simpa [← substAlgEquiv_symm] using key φ⁻¹ h

/-- Substituting a formal coordinate in the monomial `r Xⁿ` gives a series of order at least `n`. -/
theorem substAlgEquiv_single_mem_lattice (φ : FormalCoordinate R) (n : ℤ) (r : R) :
    substAlgEquiv φ (single n r) ∈ lattice R R n :=
  (substAlgEquiv_mem_lattice_iff φ).2 (single_mem_lattice le_rfl _)

/-- The leading coefficient of `a φⁿ`, for every integer `n`, is `a` times the `n`-th power of the
linear coefficient of `φ`. -/
@[simp]
theorem coeff_substAlgEquiv_single_self (φ : FormalCoordinate R) (n : ℤ) (a : R) :
    (substAlgEquiv φ (single n a)).coeff n = a * ((φ.linearCoeff ^ n : Rˣ) : R) := by
  have h := coeff_single_mul_add (r := a) (a := 0) (b := n)
    (x := (((φ.unitsEquiv ^ n : R⟦X⟧ˣ) : R⟦X⟧) : R⸨X⸩))
  rw [zero_add, ← Nat.cast_zero, _root_.LaurentSeries.coeff_coe_powerSeries] at h
  rw [substAlgEquiv_single_of_eq_X_mul φ φ.X_mul_val_unitsEquiv.symm,
    ← φ.units_map_constantCoeff_unitsEquiv, ← MonoidHom.map_zpow, h]
  simp [-map_zpow]

/-- **Coefficients of a substitution as finite sums.** If `f` has order at least `M` and `n < N`,
the coefficient of `Xⁿ` in `f (φ)` is the sum over `M ≤ j < N` of the coefficients of `Xⁿ` in
`f_j φʲ`. -/
theorem coeff_substAlgEquiv_eq_sum_Ico (φ : FormalCoordinate R) {f : R⸨X⸩} {M N n : ℤ}
    (hf : f ∈ lattice R R M) (hn : n < N) :
    (substAlgEquiv φ f).coeff n =
      ∑ j ∈ Finset.Ico M N, f.coeff j * (substAlgEquiv φ (single j 1)).coeff n := by
  have h := mem_lattice_iff.1 ((substAlgEquiv_mem_lattice_iff φ).2
    (sub_sum_single_mem_lattice hf N)) n hn
  rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at h
  rw [h, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_eq_mul, ← HahnSeries.coeff_smul, ← map_smul, ← hahnSeries_single_smul, smul_eq_mul,
    mul_one]

/-- Substitution of a formal coordinate maps the lattice `Xᵃ R⟦X⟧` onto itself. -/
theorem image_substAlgEquiv_lattice (φ : FormalCoordinate R) (a : ℤ) :
    substAlgEquiv φ '' (lattice R R a : Set R⸨X⸩) = lattice R R a := by
  ext f
  rw [← AlgEquiv.coe_toEquiv, Equiv.image_eq_preimage_symm]
  simp [substAlgEquiv_mem_lattice_iff]

/-- Substitution of a formal coordinate is continuous for the `X`-adic topology on
`R⸨X⸩ = HahnModule ℤ R R`, in which the lattices `Xᵃ R⟦X⟧` form a basis of neighbourhoods of
zero. Its inverse, the substitution of `φ⁻¹`, is continuous too, so `σ_φ` is a homeomorphism. -/
theorem continuous_substAlgEquiv (φ : FormalCoordinate R) :
    Continuous fun f : _root_.HahnModule ℤ R R ↦
      _root_.HahnModule.of R (substAlgEquiv φ ((_root_.HahnModule.of R).symm f)) := by
  let F : _root_.HahnModule ℤ R R →+ _root_.HahnModule ℤ R R :=
    { toFun := fun f ↦ _root_.HahnModule.of R (substAlgEquiv φ ((_root_.HahnModule.of R).symm f))
      map_zero' := by simp
      map_add' := fun f g ↦ by simp }
  refine continuous_of_continuousAt_zero F ?_
  rw [ContinuousAt, map_zero]
  refine ((HahnModule.hasBasis_nhds_zero_lattice R R).tendsto_iff
    (HahnModule.hasBasis_nhds_zero_lattice R R)).mpr fun a _ ↦ ⟨a, trivial, fun f hf ↦ ?_⟩
  rw [SetLike.mem_coe, ← Equiv.apply_symm_apply (_root_.HahnModule.of R) f,
    HahnModule.of_mem_lattice_iff] at hf
  simpa [F] using (substAlgEquiv_mem_lattice_iff φ).mpr hf

end TauCeti.LaurentSeries
