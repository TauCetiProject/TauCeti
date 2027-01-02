/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Distinguished
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Basic
public import TauCeti.RingTheory.WittVector.Ramified.LubinTate.WittLift
public import TauCeti.RingTheory.FormalGroup.LubinTate.RamifiedHondaLogarithm.Basic
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.UniversalCover
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The divisor of a section of `O(1)` on relative period annuli

Let `A` be a perfect `O`-algebra with `π = 0`, where `O` is a local ring with finite residue field
of cardinality `q` and regular uniformizer `π`, let `f` be a power-multiplicative ring seminorm on
`A`, and let `B_[r,s]` be the ring of functions on the relative period annulus with exponents in
`[r, s]` (`TauCeti.RamifiedWittVector.IntervalRing`). The solutions of `φ(b) = π b` are the global
sections of `O(1)` on the relative Fargues–Fontaine curve. The Teichmüller series
`Θ(y) = ∑ᵢ πⁱ [y ^ (q⁻ⁱ)]` for `f(y) < 1` are such solutions
(`TauCeti.RamifiedWittVector.teichmullerSeries_mem_frobeniusEigenspace`). They are all of them if
`A` is complete for `f` (`TauCeti.RamifiedWittVector.surjOn_teichmullerSeries`), and `y` is unique
if `f` is a norm (`TauCeti.RamifiedWittVector.teichmullerSeries_injOn`).

Let `y` be a unit of `A` with `0 < f(y) < 1` at which `f` is multiplicative. This file computes the
divisor of `Θ(y)` near one exponent `ρ`: on annuli with exponents strictly between `ρ / q` and `q ρ`
it is the divisor of a distinguished element `ξ` of exponent `ρ`. The functions on the divisor of
`ξ` form the untilt defined by `ξ`, under the conditions on `A⁺` in
`TauCeti.RamifiedWittVector.IsDistinguishedAt.isLocalizationAway_quotientToIntervalRingQuotient`.

Let `g` be the Lubin–Tate series with logarithm `ℓ = ∑ X ^ qⁿ / πⁿ`, let `A⁺` be a subalgebra of
`{f ≤ 1}`, and let `ε : O⟦X⟧ → A⁺` be a homomorphism with `ε(X) = y`, for example the evaluation at
`y` if `A⁺` is complete. The lift of `ε` to `W(A⁺)` for the Frobenius lift `X ↦ g` provides
`u = λ(X)` and the distinguished element `ξ` with `φ(u) = u ξ` and `ξ₀ = y ^ (q - 1)`
(`TauCeti.IsLubinTateSeries.distinguishedElement`). Let `ρ` be the exponent of `ξ`, which means that
`f(y) ^ ((q - 1) ρ)` is the value `c` of `π`.

* `Θ(y) = ℓ(u)`. Both sides solve `φ(b) = π b`, and their difference is bounded on all annuli. Here
  `A⁺` can be any `O`-algebra whose image in `A` lies in `{f ≤ 1}`.
* `u` is invertible for exponents smaller than `q ρ`. This is clear for exponents close to zero,
  and `φ(u) = u ξ` extends it, since `ξ` is invertible away from the exponent `ρ`.
* `Θ(y)` is a unit times `u` for exponents larger than `ρ`: for exponents at least `q ρ` the norm of
  `u` is smaller than `c`, where `ℓ(u)` is a unit times `u`, and `φ` extends this to all exponents
  larger than `ρ`.
* By `φ` once more, `Θ(y)` is a unit times `u ξ` for exponents larger than `ρ / q`. So for exponents
  strictly between `ρ / q` and `q ρ` it is a unit times `ξ`.

The Frobenius translates of these annuli cover all exponents, and `Θ(y)` is an eigenvector of `φ`.
So one expects that the whole divisor of `Θ(y)` consists of the Frobenius translates of the divisor
of `ξ`. This global statement is not formalized here.

## Main results

* `TauCeti.RamifiedWittVector.isDistinguishedAt_distinguishedElement_iff`: the exponent of `ξ`.
* `TauCeti.RamifiedWittVector.teichmullerSeries_eq_ramifiedHondaLog`: `Θ(y) = ℓ(u)`.
* `TauCeti.RamifiedWittVector.associated_teichmullerSeries_distinguishedElement`: `Θ(y)` is a unit
  times `ξ` for exponents strictly between `ρ / q` and `q ρ`.
* `TauCeti.RamifiedWittVector.isUnit_teichmullerSeries`: `Θ(y)` is a unit for exponents strictly
  between `ρ / q` and `ρ`.
* `TauCeti.RamifiedWittVector.exists_isDistinguishedAt_associated_teichmullerSeries`: the same
  statement in terms of `y`, if `A⁺` is complete.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Propositions II.2.3 and II.2.4, pp. 60–61. The proof here uses neither the curve nor the
  perfectoid field obtained from `E` by adjoining the torsion of the Lubin–Tate formal group.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s ρ : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1}
  {hr : 0 < r} {hs : 0 < s} {g : PowerSeries O}

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-- The interval ring with the given positive exponents. -/
local notation "B[" hr ", " hs "]" => IntervalRing hpow hπ hc hr hs

/-- The Teichmüller series in the interval ring. -/
local notation "Θ[" hr ", " hs "]" => teichmullerSeries hpow hπ hc hr hs

/-- Multiplication by `q` preserves positive exponents. -/
local notation "q*" hr:max =>
  mul_pos (Iff.mpr Nat.cast_pos (Nat.card_pos (α := ResidueField O))) hr

/-! ### The function `u` and its logarithm

Here `ε` has values in an arbitrary `O`-algebra `R` whose image in `A` lies in `{f ≤ 1}`, and `y` is
the image of `ε(X)` in `A`. -/

section Logarithm

variable {R : Type*} [CommRing R] [Algebra O R] [Algebra R A] [IsScalarTower O R A]
  (hR : ∀ a, f (algebraMap R A a) ≤ 1) (ε : PowerSeries O →ₐ[O] R)

/-- The map from integral Witt vectors to the interval ring. -/
local notation "ι[" hr ", " hs "]" => toIntervalRing hpow hπ hc hr hs hR

section Variable

variable (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)

/-- The relation `φ(u) = u ξ` for functions on annuli. -/
theorem intervalRingFrobenius_wittLift_X :
    intervalRingFrobenius hpow hπ hc hr hs (ι[q*hr, q*hs] (hg.wittLift ε .X)) =
      ι[hr, hs] (hg.wittLift ε .X) * ι[hr, hs] (hg.distinguishedElement ε) := by
  rw [intervalRingFrobenius_toIntervalRing, hg.frobenius_wittLift_X, map_mul]

/-- If `f(y) < 1`, then `‖u‖ < 1` on every annulus. -/
theorem norm_toIntervalRing_wittLift_X_lt_one (hy : f (algebraMap R A (ε .X)) < 1) :
    ‖ι[hr, hs] (hg.wittLift ε .X)‖ < 1 := by
  refine (norm_toIntervalRing_le_max ..).trans_lt (max_lt hc.2 ?_)
  rw [toIntervalRing_teichmuller, hg.coeff_zero_wittLift]
  exact norm_teichmuller_intervalRing_lt_one hpow hπ hc hr hs hy

end Variable

variable (hlog : HasRamifiedHondaLog π (Nat.card (ResidueField O)) g)

/-- The series `g` is a Lubin–Tate series. -/
local notation "hg₀" => hlog.isLubinTateSeries_natCard_residueField Fact.out Fact.out

/-- The logarithm of `u` is a solution of `φ(b) = π b`. -/
theorem intervalRingFrobenius_ramifiedHondaLog_wittLift_X (hy : f (algebraMap R A (ε .X)) < 1) :
    intervalRingFrobenius hpow hπ hc hr hs
        ((intervalRingUniformizer hpow hπ hc (q*hr) (q*hs)).ramifiedHondaLog q
          (ι[q*hr, q*hs] (IsLubinTateSeries.wittLift hg₀ ε .X))) =
      algebraMap O B[hr, hs] π * (intervalRingUniformizer hpow hπ hc hr hs).ramifiedHondaLog q
        (ι[hr, hs] (IsLubinTateSeries.wittLift hg₀ ε .X)) := by
  have hg : IsLubinTateSeries π q g := hg₀
  let φ : B[q*hr, q*hs] →+* B[hr, hs] := intervalRingFrobenius hpow hπ hc hr hs
  have hφ (b : B[q*hr, q*hs]) : φ b = intervalRingFrobenius hpow hπ hc hr hs b := by
    simp only [φ, RingHom.coe_coe]
  have hunif : Units.map (φ : B[q*hr, q*hs] →* B[hr, hs])
      (intervalRingUniformizer hpow hπ hc _ _) = intervalRingUniformizer hpow hπ hc hr hs :=
    Units.ext (by simp [coe_intervalRingUniformizer, hφ])
  -- `φ(ℓ(u)) = ℓ(φ(u)) = ℓ(λ(g))`, and `ℓ(λ(g)) = π ℓ(λ(X))`.
  have hmap := Units.map_ramifiedHondaLog (φ := φ) continuous_intervalRingFrobenius
    (Units.summable_ramifiedHondaLog (intervalRingUniformizer hpow hπ hc _ _)
      (Finite.one_lt_card (α := ResidueField O))
      (norm_toIntervalRing_wittLift_X_lt_one (hr := q*hr) (hs := q*hs) hR ε hg hy))
  rw [hunif, hφ, hφ, intervalRingFrobenius_toIntervalRing, hg.frobenius_wittLift,
    PowerSeries.subst_X hg.hasSubst] at hmap
  rw [hmap, ← coe_intervalRingUniformizer]
  simpa only [AlgHom.comp_apply] using hlog.ramifiedHondaLog_algHom_apply (B := B[hr, hs])
    (coe_intervalRingUniformizer hpow hπ hc hr hs).symm Finite.one_lt_card
    (κ := (ι[hr, hs]).comp (hg.wittLift ε))
    (fun p ↦ by rw [AlgHom.comp_apply]; exact norm_toIntervalRing_le_one ..)
    (by rw [AlgHom.comp_apply]; exact norm_toIntervalRing_wittLift_X_lt_one hR ε hg hy)

variable [PerfectRing A (Nat.card (ResidueField O))] in
/-- **The Teichmüller series is the logarithm of `u`**: `Θ(y) = ℓ(u)` for `f(y) < 1`, where
`ℓ(b) = ∑ₙ π⁻ⁿ b ^ qⁿ` is the logarithm of the formal group of `g`. -/
theorem teichmullerSeries_eq_ramifiedHondaLog (hy : f (algebraMap R A (ε .X)) < 1) :
    Θ[hr, hs] (algebraMap R A (ε .X)) =
      (intervalRingUniformizer hpow hπ hc hr hs).ramifiedHondaLog q
        (ι[hr, hs] (IsLubinTateSeries.wittLift hg₀ ε .X)) := by
  have hg : IsLubinTateSeries π q g := hg₀
  have hmem : π ∈ maximalIdeal O :=
    (Fact.out : maximalIdeal O = Ideal.span {π}) ▸ Ideal.mem_span_singleton_self π
  -- Both sides satisfy `φ(b) = π b`, and their difference has norm at most `c` on all annuli.
  refine sub_eq_zero.1 <| eq_zero_of_forall_norm_le_of_intervalRingFrobenius_eq (C := c) hmem
    (b := fun hr hs ↦ Θ[hr, hs] (algebraMap R A (ε .X)) -
      (intervalRingUniformizer hpow hπ hc hr hs).ramifiedHondaLog q
        (ι[hr, hs] (hg.wittLift ε .X))) (fun {r s} hr hs ↦ ?_) (fun {r s} hr hs ↦ ?_) hr hs
  · refine (IsUltrametricDist.norm_sub_le_max_norm_sub _ _ _).trans
      (max_le (hpow.norm_teichmullerSeries_sub_ramifiedHondaLog_le hπ hc hr hs _) ?_)
    refine Units.norm_ramifiedHondaLog_sub_ramifiedHondaLog_le (fun b ↦ ?_) Finite.one_lt_card
      ?_ (.all _ _) (norm_toIntervalRing_wittLift_X_lt_one hR ε hg hy) ?_ ?_
    · rw [coe_intervalRingUniformizer, norm_algebraMap_self_mul_intervalRing]
    · obtain ⟨d, hd⟩ := dvd_natCard_residueField (Fact.out : maximalIdeal O = Ideal.span {π}).le
      rw [← map_natCast (algebraMap O B[hr, hs]), hd, map_mul,
        norm_algebraMap_self_mul_intervalRing]
      exact mul_le_of_le_one_right hc.1.le (norm_algebraMap_intervalRing_le_one d)
    · rw [teichmullerMonomial_zero_left]
      exact norm_teichmuller_intervalRing_lt_one hpow hπ hc hr hs hy
    · rw [teichmullerMonomial_zero_left, ← toIntervalRing_teichmuller hpow hπ hc hr hs hR]
      simpa only [hg.coeff_zero_wittLift] using
        norm_toIntervalRing_sub_teichmuller_coeff_zero_le hpow hπ hc hr hs hR (hg.wittLift ε .X)
  · rw [map_sub, intervalRingFrobenius_teichmullerSeries, mul_sub,
      intervalRingFrobenius_ramifiedHondaLog_wittLift_X hR ε hlog hy]

end Logarithm

/-! ### The zeros of the function `u` -/

variable {A' : Subalgebra O A} (hA' : ∀ a : A', f (algebraMap A' A a) ≤ 1)

/-- The map from integral Witt vectors to the interval ring. -/
local notation "ι[" hr ", " hs "]" => toIntervalRing hpow hπ hc hr hs hA'

section Variable

variable (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (ε : PowerSeries O →ₐ[O] A')

/-- **The exponent of `ξ`.** The distinguished element attached to `ε` has exponent `ρ` exactly when
`y = ε(X)` is a unit of `A` at which `f` is multiplicative, and `f(y) ^ ((q - 1) ρ) = c`. -/
theorem isDistinguishedAt_distinguishedElement_iff (hpow : IsPowMul f)
    (hπ : algebraMap O A π = 0) :
    IsDistinguishedAt f c ρ (hg.distinguishedElement ε) ↔
      IsUnit (ε .X : A) ∧ (∀ a, f ((ε .X : A) * a) = f (ε .X : A) * f a) ∧
        f (ε .X : A) ^ ((q - 1 : ℕ) * ρ) = c := by
  have hq : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Finite.one_lt_card
  have h₀ : ((hg.distinguishedElement ε).coeff 0 : A) = (ε .X : A) ^ (q - 1) := by
    rw [hg.coeff_zero_distinguishedElement ε (Subtype.ext (by simpa using hπ)),
      Subalgebra.coe_pow]
  have hfp : f ((ε .X : A) ^ (q - 1)) = f (ε .X : A) ^ (q - 1) :=
    hpow _ (Nat.one_le_iff_ne_zero.2 hq)
  have hρ : f ((ε .X : A) ^ (q - 1)) ^ ρ = f (ε .X : A) ^ ((q - 1 : ℕ) * ρ) := by
    rw [hfp, Real.rpow_natCast_mul (apply_nonneg f _)]
  refine ⟨fun h ↦ ⟨(isUnit_pow_iff hq).1 (h₀ ▸ h.isUnit_coeff_zero),
    hpow.map_mul_of_forall_map_pow_mul hq fun a ↦ h₀ ▸ h.map_coeff_zero_mul a, ?_⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨hg.isDistinguished_distinguishedElement ε, ?_, fun a ↦ ?_, ?_⟩⟩
  · rw [← hρ, ← h₀, h.map_coeff_zero_rpow]
  · exact h₀ ▸ h₁.pow _
  · rw [h₀, pow_mul_apply_eq_pow_mul f h₂, hfp]
  · rw [h₀, hρ, h₃]

variable {ε}

/-- **The function `u` has no zeros for exponents smaller than `q ρ`.** -/
theorem isUnit_toIntervalRing_wittLift_X (h : IsDistinguishedAt f c ρ (hg.distinguishedElement ε))
    (hrρ : r < q * ρ) (hsρ : s < q * ρ) : IsUnit (ι[hr, hs] (hg.wittLift ε .X)) := by
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.2 Finite.one_lt_card
  have hρ := h.exponent_pos (apply_nonneg f _)
    (by simpa using hA' ((hg.distinguishedElement ε).coeff 0)) hc
  -- The function is invertible if the exponents are smaller than some `R > 0`.
  obtain ⟨R, hR, hlt⟩ := exists_pos_forall_isUnit_toIntervalRing hpow hπ hc hA'
    (x := hg.wittLift ε .X) (by
      rw [hg.coeff_zero_wittLift, Subalgebra.algebraMap_apply]
      exact ((isDistinguishedAt_distinguishedElement_iff hg ε hpow hπ).1 h).1)
  -- Apply the Frobenius repeatedly to enlarge this range up to `q ρ`.
  have key (n : ℕ) : ∀ {r s : ℝ} (hr : 0 < r) (hs : 0 < s), r < (q : ℝ) ^ n * R →
      s < (q : ℝ) ^ n * R → r < q * ρ → s < q * ρ → IsUnit (ι[hr, hs] (hg.wittLift ε .X)) := by
    induction n with
    | zero =>
      intro r s hr hs h₁ h₂ _ _
      rw [pow_zero, one_mul] at h₁ h₂
      exact hlt hr hs h₁ h₂
    | succ n ih =>
      intro r s hr hs h₁ h₂ h₃ h₄
      have hq₀ := one_pos.trans hq
      obtain ⟨r, rfl⟩ : ∃ r', q * r' = r := ⟨r / q, mul_div_cancel₀ r hq₀.ne'⟩
      obtain ⟨s, rfl⟩ : ∃ s', q * s' = s := ⟨s / q, mul_div_cancel₀ s hq₀.ne'⟩
      have hr' := pos_of_mul_pos_right hr hq₀.le
      have hs' := pos_of_mul_pos_right hs hq₀.le
      rw [pow_succ', mul_assoc, mul_lt_mul_iff_right₀ hq₀] at h₁ h₂
      rw [mul_lt_mul_iff_right₀ hq₀] at h₃ h₄
      have hρq : ρ < q * ρ := lt_mul_of_one_lt_left hρ hq
      rw [← isUnit_map_iff (intervalRingFrobeniusEquiv hpow hπ hc hr' hs'),
        intervalRingFrobeniusEquiv_apply, intervalRingFrobenius_wittLift_X]
      exact (ih hr' hs' h₁ h₂ (h₃.trans hρq) (h₄.trans hρq)).mul
        (h.isUnit_toIntervalRing hpow hπ hc hr' hs' hA'
          fun hmem ↦ (max_lt h₃ h₄).not_ge hmem.2)
  obtain ⟨n, hn⟩ := exists_lt_pow_mul hq hR (max r s)
  exact key n hr hs ((le_max_left _ _).trans_lt hn) ((le_max_right _ _).trans_lt hn) hrρ hsρ

/-- If `ξ` has some exponent, then `f(y) < 1`. -/
theorem IsDistinguishedAt.apply_X_lt_one (h : IsDistinguishedAt f c ρ (hg.distinguishedElement ε))
    (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
    (hA' : ∀ a : A', f (algebraMap A' A a) ≤ 1) : f (ε .X : A) < 1 := by
  have hρ := h.exponent_pos (apply_nonneg f _)
    (by simpa using hA' ((hg.distinguishedElement ε).coeff 0)) hc
  by_contra! hlt
  refine hc.2.not_ge ?_
  rw [← ((isDistinguishedAt_distinguishedElement_iff hg ε hpow hπ).1 h).2.2]
  exact Real.one_le_rpow hlt (by positivity)

/-- On annuli with exponents at least `q ρ`, the norm of `u` is smaller than the value `c` of
`π`. -/
theorem norm_toIntervalRing_wittLift_X_lt (h : IsDistinguishedAt f c ρ (hg.distinguishedElement ε))
    (hrρ : q * ρ ≤ r) (hsρ : q * ρ ≤ s) : ‖ι[hr, hs] (hg.wittLift ε .X)‖ < c := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 Nat.card_pos
  have hρ := h.exponent_pos (apply_nonneg f _)
    (by simpa using hA' ((hg.distinguishedElement ε).coeff 0)) hc
  obtain ⟨r, rfl⟩ : ∃ r', q * r' = r := ⟨r / q, mul_div_cancel₀ r hq.ne'⟩
  obtain ⟨s, rfl⟩ : ∃ s', q * s' = s := ⟨s / q, mul_div_cancel₀ s hq.ne'⟩
  have hr' := pos_of_mul_pos_right hr hq.le
  have hs' := pos_of_mul_pos_right hs hq.le
  rw [mul_le_mul_iff_right₀ hq] at hrρ hsρ
  have h₀ := h.map_coeff_zero_pos (apply_nonneg f _) hc.1 hρ.ne'
  have h₁ := (h.map_coeff_zero_lt_one hc.2 hρ.le).le
  have hξ : ‖ι[hr', hs'] (hg.distinguishedElement ε)‖ ≤ c := by
    refine (norm_toIntervalRing_le_max ..).trans (max_le le_rfl ?_)
    rw [toIntervalRing_teichmuller, Subalgebra.algebraMap_apply, norm_teichmuller_intervalRing]
    conv_rhs => rw [← h.map_coeff_zero_rpow]
    exact max_le (Real.rpow_le_rpow_of_exponent_ge h₀ h₁ hrρ)
      (Real.rpow_le_rpow_of_exponent_ge h₀ h₁ hsρ)
  rw [← norm_intervalRingFrobenius (hr := hr') (hs := hs'), intervalRingFrobenius_wittLift_X]
  refine (norm_mul_le _ _).trans_lt ?_
  exact (mul_le_mul_of_nonneg_left hξ (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left hc.1
    (norm_toIntervalRing_wittLift_X_lt_one hA' ε hg
      (by simpa using h.apply_X_lt_one hg hpow hπ hc hA')))

end Variable

/-! ### The divisor of the Teichmüller series -/

variable [PerfectRing A (Nat.card (ResidueField O))]
  (hlog : HasRamifiedHondaLog π (Nat.card (ResidueField O)) g) (ε : PowerSeries O →ₐ[O] A')

/-- The series `g` is a Lubin–Tate series. -/
local notation "hg₀" => hlog.isLubinTateSeries_natCard_residueField Fact.out Fact.out

/-- If `Θ(y)` is a unit times `u` for the exponents `q r` and `q s`, then it is a unit times `u ξ`
for the exponents `r` and `s`. -/
private theorem associated_of_frobenius {r s : ℝ} {hr : 0 < r} {hs : 0 < s}
    (h : Associated (Θ[q*hr, q*hs] (ε .X : A))
      (ι[q*hr, q*hs] (IsLubinTateSeries.wittLift hg₀ ε .X))) :
    Associated (Θ[hr, hs] (ε .X : A)) (ι[hr, hs] (IsLubinTateSeries.wittLift hg₀ ε .X) *
      ι[hr, hs] (IsLubinTateSeries.distinguishedElement hg₀ ε)) := by
  have h' := h.map (intervalRingFrobenius hpow hπ hc hr hs)
  rw [intervalRingFrobenius_teichmullerSeries, intervalRingFrobenius_wittLift_X,
    ← coe_intervalRingUniformizer] at h'
  exact (associated_unit_mul_right _ _ (Units.isUnit _)).trans h'

variable {ε}

/-- On annuli with exponents larger than `ρ`, the series `Θ(y)` is a unit times `u`. -/
theorem associated_teichmullerSeries_wittLift_X
    (h : IsDistinguishedAt f c ρ (IsLubinTateSeries.distinguishedElement hg₀ ε))
    (hρr : ρ < r) (hρs : ρ < s) :
    Associated (Θ[hr, hs] (ε .X : A)) (ι[hr, hs] (IsLubinTateSeries.wittLift hg₀ ε .X)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 Nat.card_pos
  have h' : Associated (Θ[q*hr, q*hs] (ε .X : A))
      (ι[q*hr, q*hs] (IsLubinTateSeries.wittLift hg₀ ε .X)) := by
    rw [← Subalgebra.algebraMap_apply, teichmullerSeries_eq_ramifiedHondaLog hA' ε hlog
      (by simpa using h.apply_X_lt_one _ hpow hπ hc hA')]
    refine Units.associated_ramifiedHondaLog hc.2.le (fun b ↦ ?_) Finite.one_lt_card
      (norm_toIntervalRing_wittLift_X_lt hA' _ h (by gcongr) (by gcongr))
    rw [coe_intervalRingUniformizer, norm_algebraMap_self_mul_intervalRing]
  exact (associated_of_frobenius hA' hlog ε h').trans (associated_mul_unit_left _ _
    (h.isUnit_toIntervalRing hpow hπ hc hr hs hA' fun hmem ↦ (lt_min hρr hρs).not_ge hmem.1))

/-- **The divisor of `Θ(y)` is the divisor of the distinguished element `ξ`** on annuli with
exponents strictly between `ρ / q` and `q ρ`, where `ρ` is the exponent of `ξ`. In particular this
holds on the fundamental annulus with exponents in `[r, q r]` for `r < ρ < q r`. -/
theorem associated_teichmullerSeries_distinguishedElement
    (h : IsDistinguishedAt f c ρ (IsLubinTateSeries.distinguishedElement hg₀ ε))
    (hρr : ρ < q * r) (hρs : ρ < q * s) (hrρ : r < q * ρ) (hsρ : s < q * ρ) :
    Associated (Θ[hr, hs] (ε .X : A))
      (ι[hr, hs] (IsLubinTateSeries.distinguishedElement hg₀ ε)) :=
  (associated_of_frobenius hA' hlog ε (associated_teichmullerSeries_wittLift_X hA' hlog h
    hρr hρs)).trans (associated_unit_mul_left _ _
      (isUnit_toIntervalRing_wittLift_X hA' _ h hrρ hsρ))

include hA' in
/-- The series `Θ(y)` has no zeros for exponents strictly between `ρ / q` and `ρ`. -/
theorem isUnit_teichmullerSeries
    (h : IsDistinguishedAt f c ρ (IsLubinTateSeries.distinguishedElement hg₀ ε))
    (hρr : ρ < q * r) (hρs : ρ < q * s) (hrρ : r < ρ) (hsρ : s < ρ) :
    IsUnit (Θ[hr, hs] (ε .X : A)) := by
  have hρq : ρ < q * ρ :=
    lt_mul_of_one_lt_left (hr.trans hrρ) (Nat.one_lt_cast.2 Finite.one_lt_card)
  exact (associated_teichmullerSeries_distinguishedElement hA' hlog h hρr hρs (hrρ.trans hρq)
    (hsρ.trans hρq)).symm.isUnit
      (h.isUnit_toIntervalRing hpow hπ hc hr hs hA' fun hmem ↦ (max_lt hrρ hsρ).not_ge hmem.2)

omit hlog in
/-- **The divisor of `Θ(y)` is that of a distinguished element.** Let `A⁺ ⊆ {f ≤ 1}` be complete and
Hausdorff for the topology of `f`, and let `y ∈ A⁺` be a unit of `A` at which `f` is multiplicative.
If `f(y) ^ ((q - 1) ρ)` is the value `c` of `π`, then there is a distinguished element `ξ` of
`W(A⁺)` of exponent `ρ` such that `Θ(y)` is a unit times `ξ` on all annuli with exponents strictly
between `ρ / q` and `q ρ`. -/
theorem exists_isDistinguishedAt_associated_teichmullerSeries [UniformSpace A]
    [IsUniformAddGroup A'] [CompleteSpace A'] [T2Space A']
    (hf : (𝓝 (0 : A)).HasBasis (fun δ : ℝ ↦ 0 < δ) fun δ ↦ {a | f a < δ}) {y : A'}
    (hy : IsUnit (y : A)) (hmul : ∀ a, f (y * a) = f y * f a)
    (hρ : f (y : A) ^ ((q - 1 : ℕ) * ρ) = c) :
    ∃ ξ : W A', IsDistinguishedAt f c ρ ξ ∧ ∀ {r s : ℝ} (hr : 0 < r) (hs : 0 < s),
      ρ < q * r → ρ < q * s → r < q * ρ → s < q * ρ →
        Associated (Θ[hr, hs] (y : A)) (ι[hr, hs] ξ) := by
  have hA₁ : ∀ a ∈ A', f a ≤ 1 := fun a ha ↦ by simpa using hA' ⟨a, ha⟩
  have hy₁ : f (y : A) < 1 := (hA₁ _ y.property).lt_of_ne fun h ↦
    hc.2.ne' (by rw [← hρ, h, Real.one_rpow])
  have : IsLinearTopology A' A' := hpow.isLinearTopology_of_forall_mem_apply_le_one hf hA₁
  have : IsTopologicalRing A' := IsLinearTopology.isTopologicalRing
  let _ : UniformSpace O := ⊥
  let _ : ContinuousSMul O A' := DiscreteTopology.instContinuousSMul O A'
  have hlog := hasRamifiedHondaLog_ramifiedHondaSeries
    (dvd_natCard_residueField (Fact.out : maximalIdeal O = Ideal.span {π}).le) Fact.out
  have hev : PowerSeries.HasEval y :=
    (hpow.isTopologicallyNilpotent_subtype_iff_apply_lt_one hf).2 hy₁
  let ε : PowerSeries O →ₐ[O] A' := PowerSeries.aeval hev
  have hX : ε .X = y := PowerSeries.aeval_X hev
  have h := (isDistinguishedAt_distinguishedElement_iff
    (hlog.isLubinTateSeries_natCard_residueField Fact.out Fact.out) ε hpow hπ).2
      (by rw [hX]; exact ⟨hy, hmul, hρ⟩)
  refine ⟨_, h, fun hr hs h₁ h₂ h₃ h₄ ↦ ?_⟩
  simpa only [hX] using associated_teichmullerSeries_distinguishedElement (hpow := hpow)
    (hπ := hπ) (hc := hc) (hr := hr) (hs := hs) hA' hlog h h₁ h₂ h₃ h₄

end TauCeti.RamifiedWittVector
