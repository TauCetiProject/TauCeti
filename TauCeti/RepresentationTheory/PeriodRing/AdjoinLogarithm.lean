/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.Algebra.Polynomial.Taylor
public import TauCeti.RepresentationTheory.PeriodRing.Regular
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Adjoining a logarithm to a period field

Let `B` be a field of characteristic zero on which `G` acts, and let `A = B[ℓ]` be a polynomial
ring over `B` with an action of `G` extending that on `B` and satisfying `g ℓ = ℓ + c(g)` for
some `c : G → B`; then `c` is an additive cocycle, and `ℓ` splits it over `A`. If `c` is not
already a coboundary in `B`, then adjoining `ℓ` creates no new invariants, even among fractions,
and every element of `A` spanning a stable line lies in `B`. So `A` is a regular period ring with
the same field of invariants as `B`
(`TauCeti.IsRegularPeriodRing.of_bijective_aeval`).

The example of interest is Fontaine's ring `B_pdR = B_dR[log t]` of almost de Rham periods, where
`c` is the logarithm of the cyclotomic character.

The ring `A` is presented by an element `ℓ` such that evaluation `B[X] → A` at `ℓ` is bijective,
rather than as `B[X]` itself, which already carries the action of `G` on coefficients.

## Main results

* `TauCeti.smul_aeval_eq_aeval_taylor`: `g` acts on `f(ℓ)` through the action on the coefficients
  of `f` followed by the translation `X ↦ X + c(g)`.
* `TauCeti.IsRegularPeriodRing.of_bijective_aeval`: `B[ℓ]` is a regular period ring.

## References

* J.-M. Fontaine, *Arithmétique des représentations galoisiennes p-adiques*, Astérisque 295
  (2004), §§3–4.
-/

public section

open Polynomial

namespace TauCeti

section Action

variable {G B A : Type*} [Monoid G] [CommRing B] [MulSemiringAction G B] [CommRing A]
  [Algebra B A] [MulSemiringAction G A] [SMulDistribClass G B A]

/-- If `g ℓ = ℓ + r`, then `g` acts on a polynomial expression `f(ℓ)` through its action on the
coefficients of `f` followed by the translation `X ↦ X + r`. -/
theorem smul_aeval_eq_aeval_taylor {ℓ : A} {g : G} {r : B} (h : g • ℓ = ℓ + algebraMap B A r)
    (f : B[X]) : g • aeval ℓ f = aeval ℓ (taylor r (g • f)) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  | monomial n b =>
    simp [smul_monomial, taylor_monomial, aeval_monomial, smul_mul', smul_pow', h,
      algebraMap.smul']

end Action

section Field

variable {G B : Type*} [Monoid G] [Field B] [CharZero B] [MulSemiringAction G B] {c : G → B}

/-- If `c` is not a coboundary, a nonzero polynomial dividing all its transforms under the action of
`g` on coefficients followed by the translation `X ↦ X + c g` is constant. -/
private theorem natDegree_eq_zero_of_forall_dvd_taylor_smul (hc : ∀ b : B, ¬∀ g, g • b - b = c g)
    {f : B[X]} (hf : f ≠ 0) (h : ∀ g, f ∣ taylor (c g) (g • f)) : f.natDegree = 0 := by
  by_contra hdeg
  have hn : (f.natDegree : B) ≠ 0 := Nat.cast_ne_zero.mpr hdeg
  have hlead : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  -- The two top coefficients exhibit `c` as the coboundary of `-aₙ₋₁ / (n aₙ)`.
  refine hc (-(f.nextCoeff / (f.natDegree * f.leadingCoeff))) fun g ↦ ?_
  have hdvd := h g
  rw [smul_eq_map] at hdvd
  -- Both polynomials have the same degree, so they differ by a nonzero constant `r`.
  obtain ⟨u, hu⟩ := associated_of_dvd_of_natDegree_le hdvd
    (by rwa [Ne, taylor_eq_zero, Polynomial.map_eq_zero]) (by rw [natDegree_taylor, natDegree_map])
  obtain ⟨r, hr, hru⟩ := isUnit_iff.mp u.isUnit
  rw [← hru] at hu
  have hr0 : r ≠ 0 := hr.ne_zero
  have htop : f.leadingCoeff * r = g • f.leadingCoeff := by
    simpa [leadingCoeff_taylor, leadingCoeff_map] using congrArg leadingCoeff hu
  have hnext : f.nextCoeff * r = g • f.nextCoeff + f.natDegree * (f.leadingCoeff * r) * c g := by
    have := congrArg nextCoeff hu
    rwa [nextCoeff_mul_C, nextCoeff_taylor, nextCoeff_map_eq, natDegree_map, leadingCoeff_map,
      MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply, ← htop] at this
  have hquot : g • (f.nextCoeff / (f.natDegree * f.leadingCoeff)) =
      g • f.nextCoeff / (f.natDegree * (f.leadingCoeff * r)) := by
    rw [htop]
    simp only [← MulSemiringAction.toRingHom_apply, map_div₀, map_mul, map_natCast]
  rw [smul_neg, hquot]
  field_simp
  linear_combination hnext

variable {A : Type*} [CommRing A] [Algebra B A] [MulSemiringAction G A] [SMulDistribClass G B A]

/-- If `c` is not a coboundary, a nonzero element of `A = B[ℓ]` dividing all its translates lies
in `B`. -/
private theorem exists_algebraMap_eq_of_forall_dvd_smul {ℓ : A}
    (hℓ : Function.Bijective (aeval ℓ : B[X] →ₐ[B] A))
    (hsmul : ∀ g : G, g • ℓ = ℓ + algebraMap B A (c g)) (hc : ∀ b : B, ¬∀ g, g • b - b = c g)
    {a : A} (ha : a ≠ 0) (hdvd : ∀ g : G, a ∣ g • a) : ∃ b : B, b ≠ 0 ∧ algebraMap B A b = a := by
  obtain ⟨f, rfl⟩ := hℓ.2 a
  have hf : f ≠ 0 := by rintro rfl; exact ha (map_zero _)
  have hdeg := natDegree_eq_zero_of_forall_dvd_taylor_smul hc hf fun g ↦ by
    have := hdvd g
    rw [smul_aeval_eq_aeval_taylor (hsmul g)] at this
    exact (map_dvd_iff (AlgEquiv.ofBijective _ hℓ)).mp this
  obtain ⟨b, rfl⟩ := natDegree_eq_zero.mp hdeg
  exact ⟨b, fun h0 ↦ hf (by rw [h0, C_0]), (aeval_C ℓ b).symm⟩

end Field

/-- **Adjoining a logarithm to a period field.** Let `B` be a field of characteristic zero with an
action of `G` whose invariants lie in `E`, and let `A = B[ℓ]` be a polynomial ring with an action
of `G` extending that on `B`, such that `g ℓ = ℓ + c(g)` with `c(g) ∈ B`. If `c` is not a
coboundary in `B`, then `A` is a regular period ring with field of invariants `E`.

That `B` is a field is the hypothesis `IsField B`, since Fontaine's `B_dR` is constructed as a
commutative ring. -/
theorem IsRegularPeriodRing.of_bijective_aeval {F E G B A : Type*} [Field F] [Field E] [Monoid G]
    [CommRing B] [CharZero B] [CommRing A] [Algebra F A] [Algebra E B] [Algebra B A] [Algebra E A]
    [IsScalarTower E B A] [MulSemiringAction G B] [MulSemiringAction G A] [SMulDistribClass G B A]
    (hB : IsField B) {c : G → B} {ℓ : A}
    (hℓ : Function.Bijective (aeval ℓ : B[X] →ₐ[B] A))
    (hsmul : ∀ g : G, g • ℓ = ℓ + algebraMap B A (c g)) (hc : ∀ b : B, ¬∀ g, g • b - b = c g)
    (hE : ∀ b : B, (∀ g : G, g • b = b) → ∃ e : E, algebraMap E B e = b) :
    IsRegularPeriodRing F E G A := by
  let : Field B := hB.toField
  have hdom : IsDomain A := (AlgEquiv.ofBijective _ hℓ).symm.toMulEquiv.isDomain B[X]
  refine ⟨hdom, fun x y hy hxy ↦ ?_, fun a ha hline ↦ ?_⟩
  · -- Write `x / y` in lowest terms; the denominator divides its translates, so it lies in `B`.
    have : UniqueFactorizationMonoid A :=
      (AlgEquiv.ofBijective _ hℓ).toMulEquiv.uniqueFactorizationMonoid inferInstance
    obtain ⟨x', y', d, hrel, rfl, rfl⟩ :=
      UniqueFactorizationMonoid.exists_reduced_factors' x y hy
    have hd : d ≠ 0 := left_ne_zero_of_mul hy
    have hgd (g : G) : g • d ≠ 0 := fun h ↦ hd <| by
      obtain ⟨f, rfl⟩ := hℓ.2 d
      rw [smul_aeval_eq_aeval_taylor (hsmul g), map_eq_zero_iff _ hℓ.1, taylor_eq_zero,
        smul_eq_map, Polynomial.map_eq_zero] at h
      rw [h, map_zero]
    have hred (g : G) : (g • x') * y' = x' * (g • y') := by
      refine mul_left_cancel₀ (mul_ne_zero (hgd g) hd) ?_
      have := hxy g
      simp only [smul_mul'] at this
      linear_combination this
    obtain ⟨b, hb, rfl⟩ := exists_algebraMap_eq_of_forall_dvd_smul hℓ hsmul hc
      (right_ne_zero_of_mul hy) fun g ↦
        hrel.symm.dvd_of_dvd_mul_left ⟨g • x', by rw [← hred g, mul_comm]⟩
    have hb' : algebraMap B A b⁻¹ * algebraMap B A b = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hb, map_one]
    -- The fraction `x / y` is now the invariant element `x' b⁻¹` of `A`, which also lies in `B`.
    obtain rfl | hx := eq_or_ne x' 0
    · exact ⟨0, by simp⟩
    have hfix (g : G) : g • (x' * algebraMap B A b⁻¹) = x' * algebraMap B A b⁻¹ := by
      have hgb : g • algebraMap B A b⁻¹ * g • algebraMap B A b = 1 := by
        rw [← smul_mul', hb', smul_one]
      rw [smul_mul']
      linear_combination (g • algebraMap B A b⁻¹ * algebraMap B A b⁻¹) * hred g -
        (g • x' * g • algebraMap B A b⁻¹) * hb' + (x' * algebraMap B A b⁻¹) * hgb
    obtain ⟨r, -, hr⟩ := exists_algebraMap_eq_of_forall_dvd_smul hℓ hsmul hc
      (mul_ne_zero hx (left_ne_zero_of_mul_eq_one hb')) fun g ↦ (hfix g).symm.dvd
    obtain ⟨e, rfl⟩ := hE r fun g ↦ (algebraMap B A).injective <| by
      rw [algebraMap.smul', hr, hfix]
    refine ⟨e, ?_⟩
    rw [IsScalarTower.algebraMap_apply E B A, hr]
    linear_combination (d * x') * hb'
  · obtain ⟨b, hb, rfl⟩ := exists_algebraMap_eq_of_forall_dvd_smul hℓ hsmul hc ha fun g ↦ by
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hline g)
      exact ⟨algebraMap F A r, by rw [← hr, Algebra.smul_def, mul_comm]⟩
    exact hb.isUnit.map (algebraMap B A)

end TauCeti
