/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.CyclotomicPowerSeries
public import TauCeti.RingTheory.Robba.Log
public import TauCeti.RingTheory.Robba.Substitution
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.Robba.Frobenius

/-!
# The cyclotomic operators `φ` and `γ_a` on the Robba ring

Let `K` be a complete ultrametric extension of `ℚ_p`, for instance `W(k)[1/p]` for a perfect field
`k` of characteristic `p`. In the variable `π = [ε] - 1` of `p`-adic Hodge theory, written `t` here,
the Robba ring of `K` is the ring `B†_rig`, whose modules with commuting actions of the two families
of operators constructed here are the `(φ, Γ)`-modules over the Robba ring.

* For a unit `a` of `ℤ_p`, `γ_a(f)(t) = f((1 + t)^a - 1)`
  (`TauCeti.RobbaRing.cyclotomicGamma`). This is an action of `ℤ_pˣ`, the image of the cyclotomic
  character, by automorphisms of `K`-algebras. It preserves the Gauss norm of every radius
  `0 < ρ < 1`, hence every annulus.
* For an isometric endomorphism `σ` of `K`, such as the Witt vector Frobenius,
  `φ(f)(t) = f^σ((1 + t)^p - 1)` (`TauCeti.RobbaRing.cyclotomicFrobenius`), where `f^σ` applies `σ`
  to the coefficients. It changes radii: `|φ(f)|_ρ = |f|_(ρ^p)` as soon as `‖p‖ < ρ^(p - 1)`. So `φ`
  maps the series on `r < |t| < 1` to the series on `s < |t| < 1` if `r ≤ s^p` and `‖p‖ ≤ s^(p-1)`.
  The second condition keeps the annulus away from the zeros of `(1 + t)^p - 1`: these are the
  `ζ - 1` for `ζ^p = 1`, and `‖ζ - 1‖^(p-1) = ‖p‖` if `ζ ≠ 1`.

Both operators preserve the bounded and the integral Robba rings, commute with each other, and
restrict on power series to the operators `TauCeti.cyclotomicSubst` and
`TauCeti.cyclotomicFrobenius`.

## Main definitions

* `TauCeti.RobbaRing.cyclotomicParameter K a`: the series `(1 + t)^a - 1`, for `a` in `ℤ_p`.
* `TauCeti.RobbaRing.cyclotomicGamma K`: the action `a ↦ γ_a` of `ℤ_pˣ` on the Robba ring.
* `TauCeti.RobbaRing.cyclotomicFrobenius p σ hσ`: the `σ`-semilinear Frobenius `φ`.

## Main results

* `TauCeti.RobbaRing.laurentGaussNorm_cyclotomicGamma`,
  `TauCeti.RobbaRing.cyclotomicGamma_mem_annulus_iff`: `γ_a` preserves Gauss norms and annuli.
* `TauCeti.RobbaRing.laurentGaussNorm_cyclotomicFrobenius`,
  `TauCeti.RobbaRing.cyclotomicFrobenius_mem_annulus`: the effect of `φ` on Gauss norms and annuli.
* `TauCeti.RobbaRing.cyclotomicFrobenius_injective`: `φ` is injective.
* `TauCeti.RobbaRing.cyclotomicFrobenius_cyclotomicGamma`: `φ ∘ γ_a = γ_a ∘ φ`.
* `TauCeti.RobbaRing.cyclotomicGamma_log`, `TauCeti.RobbaRing.cyclotomicFrobenius_log`: on
  Fontaine's period, `γ_a(log (1 + t)) = a log (1 + t)` and `φ(log (1 + t)) = p log (1 + t)`.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois representations*, §4.3.
* L. Berger, *Équations différentielles p-adiques et (φ, N)-modules filtrés*, Astérisque 319
  (2008), §I.2.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Example 4.3.2.
-/

public section

open Filter Topology
open scoped PowerSeries

namespace TauCeti

namespace RobbaRing

open IsConvolutionRing

variable {p : ℕ} [Fact p.Prime] (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedAlgebra ℚ_[p] K] [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]

/-! ### The series `(1 + t)^a - 1` -/

section Parameter

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem norm_choose_smul_one (a : ℤ_[p]) (n : ℕ) :
    ‖(Ring.choose a n • 1 : K)‖ = ‖Ring.choose a n‖ := by
  rw [← Algebra.algebraMap_eq_smul_one, PadicInt.norm_algebraMap]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem binomialSeries_sub_one_mem (a : ℤ_[p]) :
    PowerSeries.binomialSeries K a - 1 ∈ PowerSeries.OnOpenDisc.subring K 1 :=
  sub_mem (PowerSeries.OnOpenDisc.mem_subring.2 <| PowerSeries.onOpenDisc_of_bddAbove_norm_coeff
    ⟨1, Set.forall_mem_range.2 fun n ↦ by
      rw [PowerSeries.binomialSeries_coeff, norm_choose_smul_one]
      exact PadicInt.norm_le_one _⟩) (one_mem _)

/-- The element `(1 + t)^a - 1 = ∑_{n ≥ 1} (a choose n) tⁿ` of the Robba ring, for `a` in `ℤ_p`. -/
noncomputable def cyclotomicParameter (a : ℤ_[p]) : RobbaRing K :=
  ofOnOpenDisc K ⟨PowerSeries.binomialSeries K a - 1, binomialSeries_sub_one_mem K a⟩

/-- The coefficient of `tⁿ` in `(1 + t)^a - 1` is `a choose n` for `n ≥ 1`. -/
theorem coe_cyclotomicParameter_natCast (a : ℤ_[p]) {n : ℕ} (hn : n ≠ 0) :
    (cyclotomicParameter K a : ℤ → K) n = Ring.choose a n • 1 := by
  simp [cyclotomicParameter, PowerSeries.coeff_one, hn]

/-- The series `(1 + t)^a - 1` has no terms of nonpositive degree. -/
theorem coe_cyclotomicParameter_of_nonpos (a : ℤ_[p]) {n : ℤ} (hn : n ≤ 0) :
    (cyclotomicParameter K a : ℤ → K) n = 0 := by
  obtain hn | rfl := hn.lt_or_eq
  · exact coe_ofOnOpenDisc_of_neg K _ hn
  · exact (coe_ofOnOpenDisc_natCast K _ 0).trans (by simp)

/-- For a natural number `n`, the series `(1 + t)^n - 1` is the polynomial of that name. -/
theorem cyclotomicParameter_natCast (n : ℕ) :
    cyclotomicParameter K (n : ℤ_[p]) = (1 + monomial 1 1) ^ n - 1 := by
  rw [cyclotomicParameter, one_add_monomial_eq_ofOnOpenDisc, ← map_pow, ← map_one (ofOnOpenDisc K),
    ← map_sub]
  exact congrArg _ (Subtype.ext (by simp))

@[simp]
theorem cyclotomicParameter_one : cyclotomicParameter K (1 : ℤ_[p]) = monomial 1 1 := by
  simpa using cyclotomicParameter_natCast (p := p) K 1

/-- If `a` is a unit of `ℤ_p`, then the linear term of `(1 + t)^a - 1` is dominant on every circle
of radius `0 < ρ < 1`. -/
theorem hasDominantTerm_cyclotomicParameter (a : ℤ_[p]ˣ) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    HasDominantTerm ρ ((1 : ℕ) : ℤ) (cyclotomicParameter K (a : ℤ_[p]) : ℤ → K) := by
  have h1 : ‖(cyclotomicParameter K (a : ℤ_[p]) : ℤ → K) ((1 : ℕ) : ℤ)‖ = 1 := by
    rw [coe_cyclotomicParameter_natCast K _ one_ne_zero, norm_choose_smul_one,
      Ring.choose_one_right, PadicInt.norm_units]
  refine .of_forall_le (C := ρ ^ 2) (mem_annularCoeff.1 (mem_annulus.1
    (ofOnOpenDisc_mem_annulus K _ 0)) ρ hρ hρ hρ₁) ?_ (by positivity) fun n hn ↦ ?_
  · rw [h1, one_mul, zpow_natCast]
    exact pow_lt_pow_right_of_lt_one₀ hρ hρ₁ one_lt_two
  · obtain hn₀ | hn₀ := le_or_gt n 0
    · rw [coe_cyclotomicParameter_of_nonpos K _ hn₀, norm_zero, zero_mul]
      positivity
    · lift n to ℕ using hn₀.le
      rw [coe_cyclotomicParameter_natCast K _ (by omega), norm_choose_smul_one, zpow_natCast]
      exact (mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)).trans
        (pow_le_pow_of_le_one hρ.le hρ₁.le (by omega))

/-- If `a` is a unit of `ℤ_p`, then `(1 + t)^a - 1` is a substitution parameter of degree one. -/
theorem isSubstParameter_cyclotomicParameter (a : ℤ_[p]ˣ) :
    IsSubstParameter 1 (cyclotomicParameter K (a : ℤ_[p])) where
  pos := one_pos
  norm_coeff := by
    rw [coe_cyclotomicParameter_natCast K _ one_ne_zero, norm_choose_smul_one,
      Ring.choose_one_right, PadicInt.norm_units]
  eventually_hasDominantTerm := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
    exact hasDominantTerm_cyclotomicParameter K a hρ.1 hρ.2

omit [NormedAlgebra ℚ_[p] K] [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] in
private theorem coe_one_add_monomial_pow_sub_one_self :
    (((1 + monomial 1 1) ^ p - 1 : RobbaRing K) : ℤ → K) p = 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp [Pi.single_eq_of_ne hp]

omit [NormedAlgebra ℚ_[p] K] [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] in
/-- The term `t^p` of `(1 + t)^p - 1` is dominant on the circles of radius `0 < ρ < 1` with
`‖p‖ < ρ^(p - 1)`. -/
theorem hasDominantTerm_one_add_monomial_pow_sub_one {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hpρ : ‖(p : K)‖ < ρ ^ (p - 1)) :
    HasDominantTerm ρ p (((1 + monomial 1 1) ^ p - 1 : RobbaRing K) : ℤ → K) := by
  have hp : p.Prime := Fact.out
  have hmem : ((1 + monomial 1 1) ^ p - 1 : RobbaRing K) ∈ annulus K 0 :=
    sub_mem (pow_mem (add_mem (one_mem _) (monomial_mem_annulus 0 1 1)) p) (one_mem _)
  refine ⟨mem_annularCoeff.1 (mem_annulus.1 hmem) ρ hρ hρ hρ₁, ?_⟩
  rw [coe_one_add_monomial_pow_sub_one_self, norm_one, one_mul, ← coe_monomial (S := robbaCoeff K),
    ← Submodule.coe_sub, laurentGaussNorm_one_add_monomial_pow_sub_one_sub_monomial K hp hρ hρ₁.le,
    zpow_natCast, ← pow_sub_one_mul hp.ne_zero]
  exact mul_lt_mul_of_pos_right hpρ hρ

omit [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] in
variable (p) in
/-- The series `(1 + t)^p - 1` is a substitution parameter of degree `p`. -/
theorem isSubstParameter_one_add_monomial_pow_sub_one :
    IsSubstParameter p ((1 + monomial 1 1) ^ p - 1 : RobbaRing K) where
  pos := (Fact.out : p.Prime).pos
  norm_coeff := by rw [coe_one_add_monomial_pow_sub_one_self, norm_one]
  eventually_hasDominantTerm := by
    have hlim : Tendsto (fun ρ : ℝ ↦ ρ ^ (p - 1)) (𝓝[<] 1) (𝓝 1) :=
      ((continuous_pow (p - 1)).tendsto' 1 1 (one_pow _)).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
      hlim.eventually (lt_mem_nhds (norm_natCast_p_lt_one (p := p) (K := K)))] with ρ hρ hpρ
    exact hasDominantTerm_one_add_monomial_pow_sub_one K hρ.1 hρ.2 hpρ

end Parameter

/-! ### The operators `γ_a` -/

section Gamma

/-- For a power series `f` on the open unit disc, `f((1 + X)^a - 1)` converges there too. -/
private theorem cyclotomicSubst_mem {a : ℤ_[p]} {q : ℕ}
    (h : IsSubstParameter q (cyclotomicParameter K a)) (f : PowerSeries.OnOpenDisc.subring K 1) :
    cyclotomicSubst K a (f : K⟦X⟧) ∈ PowerSeries.OnOpenDisc.subring K 1 := by
  rw [cyclotomicSubst_apply]
  exact PowerSeries.OnOpenDisc.mem_subring.2 (onOpenDisc_subst h (by simp) f)

private theorem subst_cyclotomicParameter_ofOnOpenDisc {a : ℤ_[p]} {q : ℕ}
    (h : IsSubstParameter q (cyclotomicParameter K a)) (f : PowerSeries.OnOpenDisc.subring K 1) :
    subst h (ofOnOpenDisc K f) =
      ofOnOpenDisc K ⟨cyclotomicSubst K a (f : K⟦X⟧), cyclotomicSubst_mem K h f⟩ :=
  (subst_ofOnOpenDisc h (by simp) f).trans <|
    congrArg _ (Subtype.ext (cyclotomicSubst_apply _ _).symm)

/-- Substituting `(1 + t)^a - 1` in `(1 + t)^b - 1` gives `(1 + t)^(a b) - 1`. -/
private theorem subst_cyclotomicParameter {a : ℤ_[p]} {q : ℕ}
    (h : IsSubstParameter q (cyclotomicParameter K a)) (b : ℤ_[p]) :
    subst h (cyclotomicParameter K b) = cyclotomicParameter K (a * b) :=
  (subst_cyclotomicParameter_ofOnOpenDisc K h _).trans <|
    congrArg _ (Subtype.ext (by simp))

/-- Substituting `(1 + t)^a - 1` in `log (1 + t)` gives `a log (1 + t)`. -/
private theorem subst_cyclotomicParameter_log [CharZero K] {a : ℤ_[p]} {q : ℕ}
    (h : IsSubstParameter q (cyclotomicParameter K a)) :
    subst h (log K) = algebraMap ℤ_[p] K a • log K := by
  rw [log_def, subst_cyclotomicParameter_ofOnOpenDisc, ← map_smul]
  refine congrArg _ (Subtype.ext ?_)
  simp only [cyclotomicSubst_apply, ← PowerSeries.logOf_eq, PowerSeries.logOf_binomialSeries]
  exact (algebraMap_smul K a (PowerSeries.log K)).symm

/-- **The operators `γ_a` on the Robba ring**: the action of `ℤ_pˣ` by the automorphisms of
`K`-algebras `γ_a(f)(t) = f((1 + t)^a - 1)`. -/
noncomputable def cyclotomicGamma : ℤ_[p]ˣ →* (RobbaRing K ≃ₐ[K] RobbaRing K) :=
  (AlgEquiv.algHomUnitsEquiv K (RobbaRing K)).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun a := subst (isSubstParameter_cyclotomicParameter K a)
      map_one' := subst_eq_id _ (by simp)
      map_mul' a b := (subst_comp_subst_of_eq _ _ _ (by
        rw [subst_cyclotomicParameter, Units.val_mul])).symm }

private theorem cyclotomicGamma_eq_subst (a : ℤ_[p]ˣ) (f : RobbaRing K) :
    cyclotomicGamma K a f = subst (isSubstParameter_cyclotomicParameter K a) f :=
  (rfl)

/-- `γ_a((1 + t)^b - 1) = (1 + t)^(a b) - 1`. -/
@[simp]
theorem cyclotomicGamma_cyclotomicParameter (a : ℤ_[p]ˣ) (b : ℤ_[p]) :
    cyclotomicGamma K a (cyclotomicParameter K b) = cyclotomicParameter K ((a : ℤ_[p]) * b) :=
  subst_cyclotomicParameter K (isSubstParameter_cyclotomicParameter K a) b

/-- `γ_a(t) = (1 + t)^a - 1`. -/
@[simp]
theorem cyclotomicGamma_monomial_one_one (a : ℤ_[p]ˣ) :
    cyclotomicGamma K a (monomial 1 1) = cyclotomicParameter K (a : ℤ_[p]) :=
  subst_monomial_one_one _

variable {K} in
/-- For a power series `f` on the open unit disc and a unit `a`, the series `f((1 + X)^a - 1)`
converges there too. -/
theorem _root_.TauCeti.onOpenDisc_cyclotomicSubst (a : ℤ_[p]ˣ)
    (f : PowerSeries.OnOpenDisc.subring K 1) :
    PowerSeries.OnOpenDisc 1 (cyclotomicSubst K (a : ℤ_[p]) (f : K⟦X⟧)) :=
  PowerSeries.OnOpenDisc.mem_subring.1
    (cyclotomicSubst_mem K (isSubstParameter_cyclotomicParameter K a) f)

/-- On power series on the open unit disc, `γ_a` is `TauCeti.cyclotomicSubst`. -/
theorem cyclotomicGamma_ofOnOpenDisc (a : ℤ_[p]ˣ) (f : PowerSeries.OnOpenDisc.subring K 1) :
    cyclotomicGamma K a (ofOnOpenDisc K f) =
      ofOnOpenDisc K ⟨cyclotomicSubst K (a : ℤ_[p]) (f : K⟦X⟧),
        PowerSeries.OnOpenDisc.mem_subring.2 (onOpenDisc_cyclotomicSubst a f)⟩ :=
  subst_cyclotomicParameter_ofOnOpenDisc K (isSubstParameter_cyclotomicParameter K a) f

/-- **`γ_a` multiplies the period `log (1 + t)` by `a`.** -/
@[simp]
theorem cyclotomicGamma_log [CharZero K] (a : ℤ_[p]ˣ) :
    cyclotomicGamma K a (log K) = algebraMap ℤ_[p] K a • log K :=
  subst_cyclotomicParameter_log K (isSubstParameter_cyclotomicParameter K a)

variable {K}

/-- `γ_a` preserves convergence on every circle of radius `0 < ρ < 1`. -/
theorem laurentConvergesAt_cyclotomicGamma_iff (a : ℤ_[p]ˣ) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {f : RobbaRing K} :
    LaurentConvergesAt ρ (cyclotomicGamma K a f : ℤ → K) ↔ LaurentConvergesAt ρ (f : ℤ → K) := by
  have key (b : ℤ_[p]ˣ) {g : RobbaRing K} (hg : LaurentConvergesAt ρ (g : ℤ → K)) :
      LaurentConvergesAt ρ (cyclotomicGamma K b g : ℤ → K) :=
    laurentConvergesAt_subst (isSubstParameter_cyclotomicParameter K b)
      (fun _ h₀ _ h₁ ↦ hasDominantTerm_cyclotomicParameter K b h₀ h₁) hρ hρ hρ₁ (by rwa [pow_one])
  refine ⟨fun h ↦ ?_, key a⟩
  simpa [← AlgEquiv.mul_apply, ← map_mul] using key a⁻¹ h

/-- **`γ_a` preserves the Gauss norms** of all radii `0 < ρ < 1`. -/
theorem laurentGaussNorm_cyclotomicGamma (a : ℤ_[p]ˣ) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {f : RobbaRing K} (hf : LaurentConvergesAt ρ (f : ℤ → K)) :
    laurentGaussNorm ρ (cyclotomicGamma K a f : ℤ → K) = laurentGaussNorm ρ (f : ℤ → K) := by
  simpa [cyclotomicGamma_eq_subst] using
    laurentGaussNorm_subst (isSubstParameter_cyclotomicParameter K a)
      (fun _ h₀ _ h₁ ↦ hasDominantTerm_cyclotomicParameter K a h₀ h₁) hρ hρ hρ₁
      (f := f) (by rwa [pow_one])

/-- `γ_a` preserves the series on each annulus `r < |t| < 1`. -/
theorem cyclotomicGamma_mem_annulus_iff (a : ℤ_[p]ˣ) {r : ℝ} {f : RobbaRing K} :
    cyclotomicGamma K a f ∈ annulus K r ↔ f ∈ annulus K r := by
  simp only [mem_annulus, mem_annularCoeff]
  exact forall₂_congr fun ρ hρ ↦ forall₂_congr fun _ hρ₁ ↦
    laurentConvergesAt_cyclotomicGamma_iff a hρ hρ₁

/-- `γ_a` preserves the bounded Robba ring. -/
theorem cyclotomicGamma_mem_bounded_iff (a : ℤ_[p]ˣ) {f : RobbaRing K} :
    cyclotomicGamma K a f ∈ bounded K ↔ f ∈ bounded K := by
  refine ⟨fun h ↦ ?_, subst_mem_bounded (isSubstParameter_cyclotomicParameter K a)⟩
  have := subst_mem_bounded (isSubstParameter_cyclotomicParameter K a⁻¹) h
  simpa [← cyclotomicGamma_eq_subst, ← AlgEquiv.mul_apply, ← map_mul] using this

/-- `γ_a` preserves the integral Robba ring. -/
theorem cyclotomicGamma_mem_integral_iff (a : ℤ_[p]ˣ) {f : RobbaRing K} :
    cyclotomicGamma K a f ∈ integral (robbaCoeff K) ↔ f ∈ integral (robbaCoeff K) := by
  refine ⟨fun h ↦ ?_, subst_mem_integral (isSubstParameter_cyclotomicParameter K a)⟩
  have := subst_mem_integral (isSubstParameter_cyclotomicParameter K a⁻¹) h
  simpa only [← cyclotomicGamma_eq_subst, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    AlgEquiv.one_apply] using this

end Gamma

/-! ### The Frobenius -/

section Frobenius

variable {K}

section

omit [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]

variable (p) in
/-- **The cyclotomic Frobenius of the Robba ring** `φ(f)(t) = f^σ((1 + t)^p - 1)`, for an isometric
endomorphism `σ` of `K`: apply `σ` to the coefficients, then substitute `(1 + t)^p - 1` for `t`. -/
noncomputable def cyclotomicFrobenius (σ : K →+* K) (hσ : Isometry σ) :
    RobbaRing K →+* RobbaRing K :=
  (subst (isSubstParameter_one_add_monomial_pow_sub_one p K)).toRingHom.comp (map σ hσ)

variable {σ : K →+* K} (hσ : Isometry σ)

private theorem cyclotomicFrobenius_eq_subst (f : RobbaRing K) :
    cyclotomicFrobenius p σ hσ f =
      subst (isSubstParameter_one_add_monomial_pow_sub_one p K) (map σ hσ f) :=
  (rfl)

/-- `φ(t) = (1 + t)^p - 1`. -/
@[simp]
theorem cyclotomicFrobenius_monomial_one_one :
    cyclotomicFrobenius p σ hσ (monomial 1 1) = (1 + monomial 1 1) ^ p - 1 := by
  rw [cyclotomicFrobenius_eq_subst, map_monomial, map_one, subst_monomial_one_one]

/-- `φ` acts on constants as `σ`. -/
@[simp]
theorem cyclotomicFrobenius_algebraMap (c : K) :
    cyclotomicFrobenius p σ hσ (algebraMap K (RobbaRing K) c) =
      algebraMap K (RobbaRing K) (σ c) := by
  rw [cyclotomicFrobenius_eq_subst, map_algebraMap, AlgHom.commutes]

/-- `φ` is `σ`-semilinear. -/
@[simp]
theorem cyclotomicFrobenius_smul (c : K) (f : RobbaRing K) :
    cyclotomicFrobenius p σ hσ (c • f) = σ c • cyclotomicFrobenius p σ hσ f := by
  rw [cyclotomicFrobenius_eq_subst, RobbaRing.map_smul, _root_.map_smul,
    cyclotomicFrobenius_eq_subst]

/-- **`φ` is injective.** -/
theorem cyclotomicFrobenius_injective :
    Function.Injective (cyclotomicFrobenius (p := p) σ hσ) :=
  (subst_injective _).comp (map_injective hσ)

/-- **The effect of `φ` on Gauss norms**: `|φ(f)|_ρ = |f|_(ρ^p)` if `‖p‖ < ρ^(p - 1)`. -/
theorem laurentGaussNorm_cyclotomicFrobenius {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hpρ : ‖(p : K)‖ < ρ ^ (p - 1)) {f : RobbaRing K}
    (hf : LaurentConvergesAt (ρ ^ p) (f : ℤ → K)) :
    laurentGaussNorm ρ (cyclotomicFrobenius p σ hσ f : ℤ → K) =
      laurentGaussNorm (ρ ^ p) (f : ℤ → K) := by
  -- The condition `‖p‖ < ρ^(p - 1)` persists on a slightly larger annulus.
  obtain ⟨s, hps, hs⟩ := ((((continuous_pow (p - 1)).tendsto ρ).mono_left
    nhdsWithin_le_nhds).eventually (lt_mem_nhds hpρ) |>.and (Ioo_mem_nhdsLT hρ)).exists
  rw [cyclotomicFrobenius_eq_subst]
  exact (laurentGaussNorm_subst _ (fun _ h₀ hsρ' h₁ ↦
    hasDominantTerm_one_add_monomial_pow_sub_one K h₀ h₁ <|
      hps.trans_le (pow_le_pow_left₀ hs.1.le hsρ'.le _)) hρ hs.2 hρ₁
    ((laurentConvergesAt_map_iff hσ).2 hf)).trans (laurentGaussNorm_map hσ _ _)

/-- **The effect of `φ` on annuli**: `φ` maps the series on `r < |t| < 1` to the series on
`s < |t| < 1` if `r ≤ s^p` and `‖p‖ ≤ s^(p - 1)`. -/
theorem cyclotomicFrobenius_mem_annulus {r s : ℝ} (hs : 0 ≤ s) (hrs : r ≤ s ^ p)
    (hps : ‖(p : K)‖ ≤ s ^ (p - 1)) {f : RobbaRing K} (hf : f ∈ annulus K r) :
    cyclotomicFrobenius p σ hσ f ∈ annulus K s :=
  subst_mem_annulus _ (fun _ hρ hsρ hρ₁ ↦ hasDominantTerm_one_add_monomial_pow_sub_one K hρ hρ₁ <|
    hps.trans_lt <| pow_lt_pow_left₀ hsρ hs
      (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)) hs hrs ((map_mem_annulus_iff hσ).2 hf)

/-- `φ` preserves the bounded Robba ring. -/
theorem cyclotomicFrobenius_mem_bounded {f : RobbaRing K} (hf : f ∈ bounded K) :
    cyclotomicFrobenius p σ hσ f ∈ bounded K :=
  subst_mem_bounded _ ((map_mem_bounded_iff hσ).2 hf)

/-- `φ` preserves the integral Robba ring. -/
theorem cyclotomicFrobenius_mem_integral {f : RobbaRing K} (hf : f ∈ integral (robbaCoeff K)) :
    cyclotomicFrobenius p σ hσ f ∈ integral (robbaCoeff K) :=
  subst_mem_integral _ ((map_mem_integral_iff hσ).2 hf)

/-- On bounded series, `φ` preserves the supremum norm of the coefficients. -/
theorem laurentGaussNorm_one_cyclotomicFrobenius {f : RobbaRing K} (hf : f ∈ bounded K) :
    laurentGaussNorm 1 (cyclotomicFrobenius p σ hσ f : ℤ → K) =
      laurentGaussNorm 1 (f : ℤ → K) := by
  rw [cyclotomicFrobenius_eq_subst, laurentGaussNorm_one_subst _ ((map_mem_bounded_iff hσ).2 hf),
    laurentGaussNorm_map]

end

/-- Coefficient maps which are `ℤ_p`-linear fix the series `(1 + t)^a - 1`. -/
@[simp]
theorem map_cyclotomicParameter {σ : K →ₐ[ℤ_[p]] K} (hσ : Isometry (σ : K →+* K)) (a : ℤ_[p]) :
    map (σ : K →+* K) hσ (cyclotomicParameter K a) = cyclotomicParameter K a :=
  IsConvolutionRing.ext fun n ↦ by
    obtain hn | hn := le_or_gt n 0
    · simp [coe_cyclotomicParameter_of_nonpos K a hn]
    · lift n to ℕ using hn.le
      simp [coe_cyclotomicParameter_natCast K a (by omega : n ≠ 0)]

/-- The Frobenius in terms of `(1 + t)^p - 1` as a member of the family `(1 + t)^a - 1`. -/
private theorem exists_cyclotomicFrobenius_eq_subst :
    ∃ h : IsSubstParameter p (cyclotomicParameter K (p : ℤ_[p])),
      ∀ {σ : K →+* K} (hσ : Isometry σ) (f : RobbaRing K),
        cyclotomicFrobenius p σ hσ f = subst h (map σ hσ f) := by
  rw [cyclotomicParameter_natCast]
  exact ⟨isSubstParameter_one_add_monomial_pow_sub_one p K, fun hσ ↦
    cyclotomicFrobenius_eq_subst hσ⟩

/-- `φ((1 + t)^a - 1) = (1 + t)^(p a) - 1`. -/
@[simp]
theorem cyclotomicFrobenius_cyclotomicParameter {σ : K →ₐ[ℤ_[p]] K}
    (hσ : Isometry (σ : K →+* K)) (a : ℤ_[p]) :
    cyclotomicFrobenius p (σ : K →+* K) hσ (cyclotomicParameter K a) =
      cyclotomicParameter K ((p : ℤ_[p]) * a) := by
  obtain ⟨h, hφ⟩ := exists_cyclotomicFrobenius_eq_subst (p := p) (K := K)
  rw [hφ, map_cyclotomicParameter, subst_cyclotomicParameter]

/-- **`φ` commutes with `γ_a`**, if `σ` is `ℤ_p`-linear. -/
theorem cyclotomicFrobenius_cyclotomicGamma {σ : K →ₐ[ℤ_[p]] K} (hσ : Isometry (σ : K →+* K))
    (a : ℤ_[p]ˣ) (f : RobbaRing K) :
    cyclotomicFrobenius p (σ : K →+* K) hσ (cyclotomicGamma K a f) =
      cyclotomicGamma K a (cyclotomicFrobenius p (σ : K →+* K) hσ f) := by
  obtain ⟨h, hφ⟩ := exists_cyclotomicFrobenius_eq_subst (p := p) (K := K)
  have ha := isSubstParameter_cyclotomicParameter K a
  rw [hφ, hφ, cyclotomicGamma_eq_subst, cyclotomicGamma_eq_subst, map_subst hσ ha]
  refine DFunLike.congr_fun (subst_comp_subst_eq_of_eq h (ha.map hσ) ha h ?_) _
  rw [map_cyclotomicParameter, subst_cyclotomicParameter, subst_cyclotomicParameter, mul_comm]

/-- For a power series `f` on the open unit disc, the series `f^σ((1 + X)^p - 1)` converges there
too. -/
theorem _root_.TauCeti.onOpenDisc_cyclotomicFrobenius {σ : K →ₐ[ℤ_[p]] K}
    (hσ : Isometry (σ : K →+* K)) (f : PowerSeries.OnOpenDisc.subring K 1) :
    PowerSeries.OnOpenDisc 1 (_root_.TauCeti.cyclotomicFrobenius p σ (f : K⟦X⟧)) := by
  obtain ⟨h, -⟩ := exists_cyclotomicFrobenius_eq_subst (p := p) (K := K)
  rw [cyclotomicFrobenius_eq_cyclotomicSubst, ← PowerSeries.OnOpenDisc.coe_mapHom (σ : K →+* K)
    (C := 1) (fun x ↦ by rw [one_mul, hσ.norm_map_of_map_zero (map_zero _)])]
  exact PowerSeries.OnOpenDisc.mem_subring.1 (cyclotomicSubst_mem K h _)

/-- On power series on the open unit disc, `φ` is `TauCeti.cyclotomicFrobenius`. -/
theorem cyclotomicFrobenius_ofOnOpenDisc {σ : K →ₐ[ℤ_[p]] K} (hσ : Isometry (σ : K →+* K))
    (f : PowerSeries.OnOpenDisc.subring K 1) :
    cyclotomicFrobenius p (σ : K →+* K) hσ (ofOnOpenDisc K f) =
      ofOnOpenDisc K ⟨_root_.TauCeti.cyclotomicFrobenius p σ (f : K⟦X⟧),
        PowerSeries.OnOpenDisc.mem_subring.2 (onOpenDisc_cyclotomicFrobenius hσ f)⟩ := by
  obtain ⟨h, hφ⟩ := exists_cyclotomicFrobenius_eq_subst (p := p) (K := K)
  rw [hφ, map_ofOnOpenDisc, subst_cyclotomicParameter_ofOnOpenDisc]
  exact congrArg _ (Subtype.ext (by
    simp only [PowerSeries.OnOpenDisc.coe_mapHom, cyclotomicFrobenius_eq_cyclotomicSubst]))

/-- **`φ` multiplies the period `log (1 + t)` by `p`.** -/
@[simp]
theorem cyclotomicFrobenius_log [CharZero K] {σ : K →+* K} (hσ : Isometry σ) :
    cyclotomicFrobenius p σ hσ (log K) = (p : K) • log K := by
  obtain ⟨h, hφ⟩ := exists_cyclotomicFrobenius_eq_subst (p := p) (K := K)
  have hlog : map σ hσ (log K) = log K := IsConvolutionRing.ext fun n ↦ by
    obtain hn | hn := le_or_gt n 0
    · simp [coe_log_of_nonpos K hn]
    · lift n to ℕ using hn.le
      simp
  rw [hφ, hlog, subst_cyclotomicParameter_log, map_natCast]

end Frobenius

end RobbaRing

end TauCeti
