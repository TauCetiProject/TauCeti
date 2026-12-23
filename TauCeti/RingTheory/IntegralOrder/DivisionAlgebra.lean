/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.Algebra.Quaternion.Integral
public import TauCeti.RingTheory.IntegralOrder.Maximal
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Quaternion.ReducedTrace
import TauCeti.LinearAlgebra.Matrix.Charpoly.IsIntegral
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.Flat.ResidueBasis
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The maximal order of a division algebra over a complete discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K`, and let `D` be a finite-dimensional
division algebra over `K`. The algebra `D` need not be central, and it is given as a `K`-algebra
without zero divisors.

If `R` is henselian, the elements of `D` that are integral over `R` form a subring `O`, the
*valuation ring* of `D`: for each nonzero `x`, one of `x` and `x⁻¹` lies in `O`. The subring `O` is
`{x | N(x) ∈ R}`, where `N(x)` is the determinant of left multiplication by `x`, and it is stable
under conjugation by `Dˣ`. If `R` is complete, `O` is a finitely generated `R`-module, so it is an
`R`-order, and it is the unique maximal `R`-order of `D`. For a quaternion algebra `O` consists of
the elements whose reduced norm lies in `R`.

The residue field is arbitrary and no separability is assumed, so the trace form of `D` may vanish.
The proof uses in its place that `O` is a separated flat `R`-module of finite rank. Completeness is
used only for the finiteness.

## Main definitions

* `TauCeti.IntegralOrder.integralElements R K D`: the `R`-subalgebra of the elements of `D` that are
  integral over `R`.

## Main results

* `TauCeti.IntegralOrder.isIntegral_or_isIntegral_of_mul_eq_one`: of two inverse elements of `D` one
  is integral.
* `TauCeti.IntegralOrder.isIntegral_iff_isIntegral_norm`: `x` is integral iff `N(x)` is.
* `TauCeti.IntegralOrder.le_integralElements_iff_isIntegral`: `integralElements R K D` is the
  largest subalgebra of `D` that is integral over `R`.
* `TauCeti.IntegralOrder.IsOrder.le_integralElements`: it contains every order.
* `TauCeti.IntegralOrder.units_conj_mem_integralElements_iff`: `integralElements R K D` is stable
  under conjugation.
* `TauCeti.IntegralOrder.isMaximalOrder_iff_eq_integralElements`: over a complete discrete valuation
  ring, `integralElements R K D` is the unique maximal order.
* `TauCeti.QuaternionAlgebra.isIntegral_iff_normForm_mem_range`: an element of a quaternion division
  algebra is integral iff its reduced norm lies in `R`.
* `TauCeti.QuaternionAlgebra.isMaximalOrder_iff_forall_mem_iff`: the unique maximal order of a
  quaternion division algebra is `{x | nrd(x) ∈ R}`.

## References

* J. Voight, *Quaternion algebras*, §13.3.
* I. Reiner, *Maximal orders*, §12.
-/

public section

open IsLocalRing Module

namespace TauCeti.IntegralOrder

section Henselian

variable {R : Type*} (K : Type*) {D : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianRing R (maximalIdeal R)] [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring D] [IsDomain D] [Algebra K D] [Algebra R D] [IsScalarTower R K D] [FiniteDimensional K D]

include K

omit [FiniteDimensional K D] in
open scoped IsMulCommutative in
/-- **The valuation property.** Let `D` be an algebraic division algebra over the fraction field `K`
of a henselian discrete valuation ring `R`, not necessarily of finite dimension. If `x * y = 1` in
`D`, then `x` or `y` is integral over `R`. -/
theorem isIntegral_or_isIntegral_of_mul_eq_one [Algebra.IsAlgebraic K D] {x y : D} (h : x * y = 1) :
    IsIntegral R x ∨ IsIntegral R y := by
  -- `L = K[x]` is a finite field extension of `K`, and its integral closure of `R` is a
  -- valuation ring
  let L := Algebra.adjoin K {x}
  have : FiniteDimensional K L :=
    .of_fg (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral.fg_adjoin_singleton
  let : Field L := fieldOfFiniteDimensional K L
  have : IsScalarTower R K L :=
    .of_algebraMap_eq fun r ↦ Subtype.ext (IsScalarTower.algebraMap_apply R K D r)
  have := integralClosure.isDiscreteValuationRing R K L
  have : IsFractionRing (integralClosure R L) L :=
    integralClosure.isFractionRing_of_finite_extension K L
  have key (z : L) (hz : IsLocalization.IsInteger (integralClosure R L) z) :
      IsIntegral R (z : D) := by
    obtain ⟨a, rfl⟩ := hz
    exact ((mem_integralClosure_iff R L).1 a.property).map (L.val.restrictScalars R)
  let z : L := ⟨x, Algebra.self_mem_adjoin_singleton K x⟩
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hz : z ≠ 0 := fun h0 ↦ hx (congrArg Subtype.val h0)
  have hy : ((z⁻¹ : L) : D) = y :=
    mul_left_cancel₀ hx ((congrArg Subtype.val (mul_inv_cancel₀ hz)).trans h.symm)
  exact (ValuationRing.isInteger_or_isInteger (integralClosure R L) z).imp (key z)
    fun h' ↦ hy ▸ key _ h'

/-- **Integrality by the norm.** An element `x` of a finite-dimensional division algebra over the
fraction field of a henselian discrete valuation ring `R` is integral over `R` exactly when the
determinant of left multiplication by `x` is. -/
theorem isIntegral_iff_isIntegral_norm {x : D} :
    IsIntegral R x ↔ IsIntegral R (Algebra.norm K x) := by
  classical
  let b := Module.finBasis K D
  let f := (Algebra.leftMulMatrix b).restrictScalars R
  have hf (z : D) : IsIntegral R (Algebra.leftMulMatrix b z) ↔ IsIntegral R z :=
    isIntegral_algHom_iff f (Algebra.leftMulMatrix_injective b)
  rw [Algebra.norm_eq_matrix_det b]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [Matrix.det_eq_sign_charpoly_coeff]
    exact (isIntegral_one.neg.pow _).mul (Matrix.isIntegral_charpoly_coeff _ ((hf x).2 hx) 0)
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact isIntegral_zero
    obtain ⟨u, rfl⟩ := FiniteDimensional.isUnit K hx0
    refine (isIntegral_or_isIntegral_of_mul_eq_one K u.mul_inv).elim id fun hu ↦ ?_
    -- the matrix of `u` is the inverse of the integral matrix of `u⁻¹`, and its determinant is
    -- integral
    have hinv : (Algebra.leftMulMatrix b (↑u⁻¹ : D))⁻¹ = Algebra.leftMulMatrix b (u : D) :=
      Matrix.inv_eq_left_inv (by rw [← map_mul, u.mul_inv, map_one])
    rw [← hf, ← hinv]
    exact Matrix.isIntegral_inv_of_isIntegral_charpoly_coeff _
      (Matrix.isIntegral_charpoly_coeff _ ((hf _).2 hu)) (hinv ▸ hx)

/-- The product of two integral elements of `D` is integral, since the norm is multiplicative. -/
private theorem isIntegral_mul {x y : D} (hx : IsIntegral R x) (hy : IsIntegral R y) :
    IsIntegral R (x * y) := by
  rw [isIntegral_iff_isIntegral_norm K] at hx hy ⊢
  exact map_mul (Algebra.norm K) x y ▸ hx.mul hy

/-- If `u` and `u⁻¹ * y` are integral, so is `u + y = u * (1 + u⁻¹ * y)`. -/
private theorem isIntegral_units_add {u : Dˣ} {y : D} (hu : IsIntegral R (u : D))
    (h : IsIntegral R (↑u⁻¹ * y)) : IsIntegral R (u + y) := by
  have hy : (u : D) + y = u * (1 + ↑u⁻¹ * y) := by rw [mul_add, mul_one, u.mul_inv_cancel_left]
  -- `1 + w` lies in the finitely generated algebra `R[w]`
  generalize (↑u⁻¹ * y : D) = w at h hy
  have h1 : IsIntegral R (1 + w) :=
    IsIntegral.of_mem_of_fg (Algebra.adjoin R {w}) h.fg_adjoin_singleton (1 + w)
      (add_mem (one_mem _) (Algebra.self_mem_adjoin_singleton R w))
  rw [hy]
  exact isIntegral_mul K hu h1

/-- The sum of two integral elements of `D` is integral. -/
private theorem isIntegral_add {x y : D} (hx : IsIntegral R x) (hy : IsIntegral R y) :
    IsIntegral R (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rwa [zero_add]
  rcases eq_or_ne y 0 with rfl | hy0
  · rwa [add_zero]
  obtain ⟨u, rfl⟩ := FiniteDimensional.isUnit K hx0
  obtain ⟨v, rfl⟩ := FiniteDimensional.isUnit K hy0
  have h : (↑u⁻¹ * v : D) * (↑v⁻¹ * u) = 1 := by simp [mul_assoc]
  rcases isIntegral_or_isIntegral_of_mul_eq_one (R := R) K h with h | h
  · exact isIntegral_units_add K hx h
  · exact add_comm (v : D) u ▸ isIntegral_units_add K hy h

variable (R D)

/-- The elements of a finite-dimensional division algebra `D` over the fraction field `K` of a
henselian discrete valuation ring `R` that are integral over `R`, as an `R`-subalgebra. This is the
valuation ring of `D`. For commutative `D` it is `integralClosure R D`. -/
def integralElements : Subalgebra R D where
  carrier := {x | IsIntegral R x}
  mul_mem' := isIntegral_mul K
  add_mem' := isIntegral_add K
  algebraMap_mem' _ := isIntegral_algebraMap

variable {R D}

@[simp]
theorem mem_integralElements {x : D} : x ∈ integralElements R K D ↔ IsIntegral R x :=
  Iff.rfl

/-- **The largest integral subalgebra.** A subalgebra of `D` lies in `integralElements R K D`
exactly when it is integral over `R`. -/
theorem le_integralElements_iff_isIntegral {S : Subalgebra R D} :
    S ≤ integralElements R K D ↔ Algebra.IsIntegral R S :=
  ⟨fun h ↦ ⟨fun x ↦ (isIntegral_algHom_iff S.val Subtype.val_injective).1 (h x.property)⟩,
    fun h x hx ↦ (h.isIntegral ⟨x, hx⟩).map S.val⟩

variable {K} in
/-- Every `R`-order of `D` lies in the valuation ring of `D`. -/
theorem IsOrder.le_integralElements {Λ : Subalgebra R D} (h : IsOrder K Λ) :
    Λ ≤ integralElements R K D :=
  have := h.finite
  (le_integralElements_iff_isIntegral K).2 (.of_finite R Λ)

/-- **The valuation ring is stable under conjugation**: every unit of `D` normalizes it. -/
theorem units_conj_mem_integralElements_iff (u : Dˣ) {x : D} :
    ↑u * x * ↑u⁻¹ ∈ integralElements R K D ↔ x ∈ integralElements R K D := by
  simpa only [mem_integralElements, MulSemiringAction.toAlgEquiv_apply, ConjAct.units_smul_def,
    ConjAct.ofConjAct_toConjAct] using
    isIntegral_algEquiv (MulSemiringAction.toAlgEquiv R D (ConjAct.toConjAct u)) (x := x)

/-- The integral elements of `D` span `D` over `K`. -/
theorem span_integralElements_eq_top :
    Submodule.span K (integralElements R K D : Set D) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨c, hc, hcx⟩ := ((IsAlgebraic.of_finite K x).restrictScalars R).exists_integral_multiple
  have hc' : algebraMap R K c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hc
  rw [← inv_smul_smul₀ hc' x, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hcx)

/-- The valuation ring of `D` is separated for the topology of the maximal ideal of `R`. -/
instance isHausdorff_integralElements :
    IsHausdorff (maximalIdeal R) (integralElements R K D) := by
  refine ⟨fun x hx ↦ by_contra fun hx0 ↦ ?_⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨u, hu⟩ := FiniteDimensional.isUnit K (x := (x : D)) fun h ↦ hx0 (Subtype.ext h)
  obtain ⟨c, hc0, hc⟩ :=
    ((IsAlgebraic.of_finite K (↑u⁻¹ : D)).restrictScalars R).exists_integral_multiple
  -- if `x = ϖ ^ n z`, then `c / ϖ ^ n = (c x⁻¹) z` is integral, so `ϖ ^ n` divides `c`
  have key (n : ℕ) : c ∈ maximalIdeal R ^ n := by
    have h := SModEq.zero.mp (hx n)
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at h
    obtain ⟨z, -, hz⟩ := h
    have hp : algebraMap R K (ϖ ^ n) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (pow_ne_zero n hϖ.ne_zero)
    have hzu : (z : D) = (algebraMap R K (ϖ ^ n))⁻¹ • (u : D) := by
      rw [eq_inv_smul_iff₀ hp, algebraMap_smul, hu]
      exact congrArg Subtype.val hz
    have hcz : algebraMap K D (algebraMap R K c / algebraMap R K (ϖ ^ n)) =
        c • (↑u⁻¹ : D) * z := by
      rw [hzu, ← algebraMap_smul K c, smul_mul_smul_comm, u.inv_mul, div_eq_mul_inv,
        Algebra.algebraMap_eq_smul_one]
    have hint : IsIntegral R (algebraMap R K c / algebraMap R K (ϖ ^ n)) := by
      rw [← isIntegral_algebraMap_iff (B := D), hcz]
      exact (integralElements R K D).mul_mem hc z.property
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact dvd_of_isIntegral_div (pow_ne_zero n hϖ.ne_zero) hint
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) Ideal.IsPrime.ne_top'
  exact hc0 (by simpa [hbot] using Ideal.mem_iInf.2 key)

end Henselian

section Complete

variable {R : Type*} (K : Type*) {D : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring D] [IsDomain D] [Algebra K D] [Algebra R D] [IsScalarTower R K D] [FiniteDimensional K D]

/-- **The valuation ring is finite over a complete discrete valuation ring.** No separability is
assumed. -/
instance finite_integralElements : Module.Finite R (integralElements R K D) := by
  have : IsTorsionFree R D := .trans_faithfulSMul R K D
  have : IsTorsionFree R (integralElements R K D) :=
    inferInstanceAs (IsTorsionFree R (Subalgebra.toSubmodule (integralElements R K D)))
  refine Flat.finite_of_rank_lt_aleph0 <|
    (Submodule.rank_le (Subalgebra.toSubmodule (integralElements R K D))).trans_lt ?_
  rw [← IsFractionRing.rank_right_eq R K D]
  exact rank_lt_aleph0 K D

/-- The valuation ring of a finite-dimensional division algebra over the fraction field of a
complete discrete valuation ring is an order. -/
theorem isOrder_integralElements : IsOrder K (integralElements R K D) :=
  isOrder_iff.2 ⟨inferInstance, span_integralElements_eq_top K⟩

/-- **The unique maximal order of a division algebra.** Let `R` be a complete discrete valuation
ring with fraction field `K`, and let `D` be a finite-dimensional division algebra over `K`. Then
the elements of `D` that are integral over `R` form a maximal `R`-order, and it is the only one. -/
theorem isMaximalOrder_iff_eq_integralElements {Λ : Subalgebra R D} :
    IsMaximalOrder K Λ ↔ Λ = integralElements R K D :=
  maximal_iff_eq (isOrder_integralElements K) fun _ hΓ ↦ hΓ.le_integralElements

end Complete

end TauCeti.IntegralOrder

namespace TauCeti.QuaternionAlgebra

open _root_.QuaternionAlgebra IntegralOrder

open scoped Quaternion

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {c₁ c₂ c₃ : K} [IsDomain ℍ[K,c₁,c₂,c₃]]
  [alg : Algebra R ℍ[K,c₁,c₂,c₃]] [tower : @IsScalarTower R K ℍ[K,c₁,c₂,c₃] _ _ alg.toSMul]

/-- **Integrality by the reduced norm.** Over a henselian discrete valuation ring `R`, an element of
a quaternion division algebra is integral exactly when its reduced norm lies in `R`. The residue
characteristic may be `2`. The `R`-algebra structure may be any one compatible with the `K`-algebra
structure. -/
theorem isIntegral_iff_normForm_mem_range [HenselianRing R (maximalIdeal R)]
    {x : ℍ[K,c₁,c₂,c₃]} : IsIntegral R x ↔ normForm c₁ c₂ c₃ x ∈ (algebraMap R K).range := by
  refine ⟨fun h ↦ (isIntegral_iff_mem_range.1 h).2, fun ⟨r, hr⟩ ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact isIntegral_zero
  obtain ⟨u, rfl⟩ := FiniteDimensional.isUnit K hx
  refine (isIntegral_or_isIntegral_of_mul_eq_one K u.mul_inv).elim id fun hu ↦ ?_
  -- `u = nrd(u) star(u⁻¹)`, and `star(u⁻¹)` has the reduced trace and norm of `u⁻¹`
  have hstar : IsIntegral R (star (↑u⁻¹ : ℍ[K,c₁,c₂,c₃])) := by
    rw [isIntegral_iff_mem_range, ← reducedTrace_apply] at hu ⊢
    rwa [reducedTrace_star, normForm_star]
  have h : (u : ℍ[K,c₁,c₂,c₃]) =
      (normForm c₁ c₂ c₃ u : ℍ[K,c₁,c₂,c₃]) * star (↑u⁻¹ : ℍ[K,c₁,c₂,c₃]) := by
    rw [← self_mul_star, mul_assoc, ← star_mul]
    simp
  have hr' : (normForm c₁ c₂ c₃ u : ℍ[K,c₁,c₂,c₃]) = algebraMap R ℍ[K,c₁,c₂,c₃] r := by
    rw [IsScalarTower.algebraMap_apply R K ℍ[K,c₁,c₂,c₃], hr, coe_algebraMap]
  rw [h, hr']
  exact IntegralOrder.isIntegral_mul K isIntegral_algebraMap hstar

/-- **The unique maximal order of a quaternion division algebra.** Over a complete discrete
valuation ring `R`, a subalgebra of a quaternion division algebra is a maximal `R`-order exactly
when it is `{x | nrd(x) ∈ R}`. The `R`-algebra structure may be any one compatible with the
`K`-algebra structure. -/
theorem isMaximalOrder_iff_forall_mem_iff [IsAdicComplete (maximalIdeal R) R]
    {Λ : Subalgebra R ℍ[K,c₁,c₂,c₃]} :
    IsMaximalOrder K Λ ↔ ∀ x, x ∈ Λ ↔ normForm c₁ c₂ c₃ x ∈ (algebraMap R K).range := by
  simp only [isMaximalOrder_iff_eq_integralElements, SetLike.ext_iff, mem_integralElements,
    isIntegral_iff_normForm_mem_range]

end TauCeti.QuaternionAlgebra
