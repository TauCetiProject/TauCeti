/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Twist
public import TauCeti.RingTheory.QCalculus.Framing.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Coordinate scalings without division by `q - 1`

Let `E` be a commutative algebra over a ring `D` with an element `q`. A *modified `q`-framing* of
`E` consists of coordinates `x_s ∈ E` and commuting automorphisms `γ_s`, where `γ_s` multiplies
`x_s` by `q` and fixes the other coordinates, such that `x_s` is a nonzerodivisor which divides
`γ_s f - f` for every `f`. The *modified `q`-derivatives*

`D_s f = (γ_s f - f) / x_s`

then satisfy `D_s (x_s ^ n) = (q ^ n - 1) x_s ^ (n - 1)`. In a `q`-framing (`TauCeti.QFraming`)
the difference `γ_s f - f` is divisible by `(q - 1) x_s`, and `D_s = (q - 1) ∇_s` for the
`q`-derivative `∇_s`. The weaker condition is the right one near the roots of unity other than `1`:
there `γ_s` is not the identity modulo `q - 1`, but the operators `D_s` still exist.

The operators `D_s` commute, so they have a Koszul complex. If the coordinates are units, it is
isomorphic to the Koszul complex of the operators `γ_s - 1`, through multiplication of the
coefficient of `J` by `∏_{s ∈ J} x_s`.

## Main definitions and results

* `TauCeti.ModifiedQFraming`: modified `q`-framings.
* `TauCeti.ModifiedQFraming.deriv`: the modified `q`-derivatives `D_s`, with the twisted Leibniz
  rule `TauCeti.ModifiedQFraming.deriv_mul`.
* `TauCeti.ModifiedQFraming.koszulComplex`: the Koszul complex of the `D_s`.
* `TauCeti.ModifiedQFraming.koszulComplexIsoOfIsUnit`: the comparison with the Koszul complex of
  the `γ_s - 1` for invertible coordinates.
* `TauCeti.QFraming.toModified`: the modified `q`-framing underlying a `q`-framing.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Example 3.12, pp. 25–26.
-/

public section

noncomputable section

open scoped nonZeroDivisors

namespace TauCeti

/-- A **modified `q`-framing** of a commutative `D`-algebra `E`: coordinates `x_s` and commuting
`D`-algebra automorphisms `γ_s` with `γ_s x_s = q x_s` and `γ_s x_t = x_t` for `t ≠ s`, such that
`x_s` is a nonzerodivisor of `E` dividing `γ_s f - f` for every `f`. -/
@[ext]
structure ModifiedQFraming (ι : Type*) {D : Type*} (E : Type*) [CommRing D] [CommRing E]
    [Algebra D E] (q : D) where
  /-- The coordinates `x_s`. -/
  coord : ι → E
  /-- The automorphism `γ_s`, scaling the coordinate `x_s` by `q`. -/
  gamma : ι → E ≃ₐ[D] E
  /-- The automorphisms `γ_s` commute. -/
  gamma_comm (s t : ι) (f : E) : gamma s (gamma t f) = gamma t (gamma s f)
  /-- `γ_s` multiplies the coordinate `x_s` by `q`. -/
  gamma_coord_self (s : ι) : gamma s (coord s) = q • coord s
  /-- `γ_s` fixes the coordinates other than `x_s`. -/
  gamma_coord_of_ne {s t : ι} (h : t ≠ s) : gamma s (coord t) = coord t
  /-- The coordinate `x_s` is a nonzerodivisor. -/
  coord_mem_nonZeroDivisors (s : ι) : coord s ∈ E⁰
  /-- The coordinate `x_s` divides `γ_s f - f`. -/
  coord_dvd (s : ι) (f : E) : coord s ∣ gamma s f - f

namespace ModifiedQFraming

variable {ι D E : Type*} [CommRing D] [CommRing E] [Algebra D E] {q : D}
  (F : ModifiedQFraming ι E q)

attribute [simp] gamma_coord_self gamma_coord_of_ne

/-- Multiplication by the coordinate `x_s` can be cancelled. -/
theorem coord_mul_left_cancel {s : ι} {f g : E} (h : F.coord s * f = F.coord s * g) : f = g :=
  (mul_cancel_left_mem_nonZeroDivisors (F.coord_mem_nonZeroDivisors s)).1 h

/-- The **modified `q`-derivative** `D_s f = (γ_s f - f) / x_s` in the direction of the coordinate
`x_s`. It is characterized by `x_s D_s f = γ_s f - f`
(`TauCeti.ModifiedQFraming.deriv_eq_iff`). -/
def deriv (s : ι) : E →ₗ[D] E :=
  ((F.gamma s).toLinearMap - .id).codRestrictOfInjective (.mulLeft D (F.coord s))
    (fun _ _ ↦ F.coord_mul_left_cancel) fun f ↦ (F.coord_dvd s f).imp fun _ ↦ Eq.symm

/-- The defining equation `x_s D_s f = γ_s f - f` of the modified `q`-derivative. -/
theorem coord_mul_deriv (s : ι) (f : E) : F.coord s * F.deriv s f = F.gamma s f - f :=
  LinearMap.codRestrictOfInjective_comp_apply _ (.mulLeft D (F.coord s)) _ _ f

/-- The modified `q`-derivative is characterized by `x_s D_s f = γ_s f - f`. -/
theorem deriv_eq_iff {s : ι} {f g : E} : F.deriv s f = g ↔ F.coord s * g = F.gamma s f - f :=
  ⟨fun h ↦ h ▸ F.coord_mul_deriv s f,
    fun h ↦ F.coord_mul_left_cancel ((F.coord_mul_deriv s f).trans h.symm)⟩

/-- The modified `q`-derivatives vanish exactly on the elements fixed by the automorphism. -/
theorem deriv_eq_zero_iff {s : ι} {f : E} : F.deriv s f = 0 ↔ F.gamma s f = f := by
  rw [deriv_eq_iff, mul_zero, eq_comm, sub_eq_zero]

/-- The modified `q`-derivatives vanish on the coefficient ring. -/
@[simp]
theorem deriv_algebraMap (s : ι) (d : D) : F.deriv s (algebraMap D E d) = 0 :=
  F.deriv_eq_zero_iff.2 ((F.gamma s).commutes d)

/-- The modified `q`-derivatives vanish at `1`. -/
@[simp]
theorem deriv_one (s : ι) : F.deriv s 1 = 0 :=
  F.deriv_eq_zero_iff.2 (map_one _)

/-- `D_s x_t = 0` for `t ≠ s`. -/
@[simp]
theorem deriv_coord_of_ne {s t : ι} (h : t ≠ s) : F.deriv s (F.coord t) = 0 :=
  F.deriv_eq_zero_iff.2 (F.gamma_coord_of_ne h)

/-- **The twisted Leibniz rule** `D_s (f g) = D_s f * g + γ_s f * D_s g`. -/
theorem deriv_mul (s : ι) (f g : E) :
    F.deriv s (f * g) = F.deriv s f * g + F.gamma s f * F.deriv s g := by
  rw [deriv_eq_iff, map_mul]
  linear_combination g * F.coord_mul_deriv s f + F.gamma s f * F.coord_mul_deriv s g

/-- `D_s (x_s ^ n) = (q ^ n - 1) x_s ^ (n - 1)`. There is no denominator `q - 1`. -/
@[simp]
theorem deriv_coord_pow (s : ι) (n : ℕ) :
    F.deriv s (F.coord s ^ n) = (q ^ n - 1) • F.coord s ^ (n - 1) := by
  rw [deriv_eq_iff]
  cases n with
  | zero => simp
  | succ n =>
    rw [map_pow, gamma_coord_self, smul_pow, mul_smul_comm, Nat.add_sub_cancel, ← pow_succ',
      sub_smul, one_smul]

/-- `D_s x_s = q - 1`. -/
@[simp]
theorem deriv_coord_self (s : ι) : F.deriv s (F.coord s) = algebraMap D E (q - 1) := by
  simpa [Algebra.algebraMap_eq_smul_one] using F.deriv_coord_pow s 1

/-- For `t ≠ s`, the operator `D_s` commutes with the automorphism `γ_t`. -/
theorem deriv_gamma_of_ne {s t : ι} (h : t ≠ s) (f : E) :
    F.deriv s (F.gamma t f) = F.gamma t (F.deriv s f) := by
  rw [deriv_eq_iff, F.gamma_comm s t, ← map_sub, ← coord_mul_deriv, map_mul,
    F.gamma_coord_of_ne h.symm]

/-- The modified `q`-derivatives commute. -/
theorem deriv_comm (s t : ι) (f : E) : F.deriv s (F.deriv t f) = F.deriv t (F.deriv s f) := by
  obtain rfl | h := eq_or_ne t s
  · rfl
  -- `γ_s` fixes `x_t`, so `x_t D_s D_t f = D_s (γ_t f - f)`.
  refine Eq.symm (F.deriv_eq_iff.2 ?_)
  rw [← F.deriv_gamma_of_ne h, ← map_sub, ← coord_mul_deriv, deriv_mul, F.deriv_coord_of_ne h,
    F.gamma_coord_of_ne h, zero_mul, zero_add]

/-- The modified `q`-derivatives are a commuting family of endomorphisms. -/
theorem pairwise_commute_deriv : Pairwise fun s t ↦ Commute (F.deriv s) (F.deriv t) :=
  fun s t _ ↦ LinearMap.ext (F.deriv_comm s t)

/-- The operators `γ_s - 1` are a commuting family of endomorphisms. -/
theorem pairwise_commute_gamma_sub_one : Pairwise fun s t ↦
    Commute ((F.gamma s).toLinearMap - 1 : Module.End D E) ((F.gamma t).toLinearMap - 1) :=
  fun s t _ ↦ ((show Commute (F.gamma s).toLinearMap (F.gamma t).toLinearMap from
    LinearMap.ext (F.gamma_comm s t)).sub_left (.one_left _)).sub_right (.one_right _)

section Koszul

/-- Multiplication by an invertible coordinate, as an automorphism of the `D`-module `E`. -/
private def coordUnit (hu : ∀ s, IsUnit (F.coord s)) (s : ι) : (Module.End D E)ˣ :=
  Units.map (Algebra.lmul D E : E →* Module.End D E) (hu s).unit

private theorem val_coordUnit (hu : ∀ s, IsUnit (F.coord s)) (s : ι) :
    (F.coordUnit hu s : Module.End D E) = Algebra.lmul D E (F.coord s) :=
  rfl

private theorem pairwise_commute_coordUnit (hu : ∀ s, IsUnit (F.coord s)) :
    Pairwise (Function.onFun Commute (F.coordUnit hu)) :=
  fun _ _ _ ↦ (Commute.all _ _).map (Units.map (Algebra.lmul D E : E →* Module.End D E))

private theorem pairwise_commute_coordUnit_deriv (hu : ∀ s, IsUnit (F.coord s)) :
    Pairwise fun s t ↦ Commute (F.coordUnit hu s : Module.End D E) (F.deriv t) :=
  fun s t h ↦ LinearMap.ext fun f ↦ by
    simp [val_coordUnit, deriv_mul, F.deriv_coord_of_ne h, F.gamma_coord_of_ne h]

private theorem gamma_sub_one_eq_coordUnit_mul (hu : ∀ s, IsUnit (F.coord s)) (s : ι) :
    ((F.gamma s).toLinearMap - 1 : Module.End D E) = F.coordUnit hu s * F.deriv s :=
  LinearMap.ext fun f ↦ by simp [val_coordUnit, coord_mul_deriv]

variable [LinearOrder ι]

/-- The **Koszul complex of the modified `q`-derivatives** `D_s` on `E`. -/
abbrev koszulComplex : CochainComplex (ModuleCat D) ℤ :=
  koszulCochainComplex F.deriv F.pairwise_commute_deriv

/-- **Invertible coordinates.** If the coordinates are units, for instance on a Laurent torus, the
Koszul complex of the operators `D_s` is isomorphic to that of the operators `γ_s - 1`. The
isomorphism multiplies the coefficient of `J` by `∏_{s ∈ J} x_s`
(`TauCeti.ModifiedQFraming.koszulComplexIsoOfIsUnit_hom_f_val`). -/
def koszulComplexIsoOfIsUnit (hu : ∀ s, IsUnit (F.coord s)) :
    F.koszulComplex ≅ koszulCochainComplex
      (fun s ↦ ((F.gamma s).toLinearMap - 1 : Module.End D E)) F.pairwise_commute_gamma_sub_one :=
  koszulCochainComplexTwistIso (F.coordUnit hu) (F.pairwise_commute_coordUnit hu) _ _
    (F.pairwise_commute_coordUnit_deriv hu) (F.gamma_sub_one_eq_coordUnit_mul hu)

/-- The comparison `TauCeti.ModifiedQFraming.koszulComplexIsoOfIsUnit` multiplies the coefficient of
`J` by the product of the coordinates in `J`. -/
@[simp]
theorem koszulComplexIsoOfIsUnit_hom_f_val (hu : ∀ s, IsUnit (F.coord s)) (n : ℤ)
    (ω : F.koszulComplex.X n) (J : Finset ι) :
    Subtype.val ((F.koszulComplexIsoOfIsUnit hu).hom.f n ω) J =
      (∏ s ∈ J, F.coord s) * Subtype.val ω J := by
  refine (congrFun (koszulCochainComplexTwistIso_hom_f_val _ (F.pairwise_commute_coordUnit hu) _ _
    _ _ n ω) J).trans ?_
  have h := Finset.map_noncommProd J F.coord (fun _ _ _ _ _ ↦ .all _ _) (Algebra.lmul D E)
  rw [Finset.noncommProd_eq_prod] at h
  rw [coe_koszulCochainTwistEquiv, koszulCochainTwist_apply]
  exact (LinearMap.congr_fun h _).symm

end Koszul

end ModifiedQFraming

namespace QFraming

variable {ι D E : Type*} [CommRing D] [CommRing E] [Algebra D E] {q : D} (F : QFraming ι E q)

/-- The modified `q`-framing underlying a `q`-framing, with the same coordinates and
automorphisms. -/
def toModified : ModifiedQFraming ι E q where
  __ := F
  coord_mem_nonZeroDivisors s := by
    have h := F.smul_coord_mem_nonZeroDivisors s
    rw [Algebra.smul_def] at h
    exact (mul_mem_nonZeroDivisors.1 h).2
  coord_dvd s f := (Dvd.intro_left _ (Algebra.smul_def _ _).symm).trans (F.smul_coord_dvd s f)

/-- The coordinates are unchanged. -/
@[simp]
theorem toModified_coord (s : ι) : F.toModified.coord s = F.coord s :=
  (rfl)

/-- The automorphisms are unchanged. -/
@[simp]
theorem toModified_gamma (s : ι) : F.toModified.gamma s = F.gamma s :=
  (rfl)

/-- The modified `q`-derivatives of a `q`-framing are `q - 1` times its `q`-derivatives. -/
@[simp]
theorem toModified_deriv (s : ι) : F.toModified.deriv s = (q - 1) • F.qDeriv s :=
  LinearMap.ext fun f ↦ F.toModified.deriv_eq_iff.2 <| by
    rw [toModified_coord, toModified_gamma, LinearMap.smul_apply, mul_smul_comm, ← smul_mul_assoc,
      smul_coord_mul_qDeriv]

end QFraming

end TauCeti
