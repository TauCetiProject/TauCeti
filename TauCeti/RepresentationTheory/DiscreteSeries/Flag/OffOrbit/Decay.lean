/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Algebra.MonoidAlgebra.CharEval.TorusCharacter
public import TauCeti.RepresentationTheory.DiscreteSeries.Flag.OffOrbit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Analysis.Asymptotics.LaurentCoeffVanishing
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor
import TauCeti.Analysis.Matrix.UnitaryGroup.PrincipalMinor.DiagonalConj
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact

/-!
# The off-orbit integral at positive diagonal matrices

Let `ε` be a sign vector, `J = diag ε`, and `l = 2λ` a discrete series parameter. The off-orbit
integral `TauCeti.DiscreteSeries.offOrbitIntegral ε l A` is the integral of
`m_{-(λ - ρ)}(uᴴ J u) / m_{-(λ + ρ)}(uᴴ A u)` over the unitary matrices `u` outside the open orbit
`U(ε) B` of the flags of `l`. This file shows that it is small at `A = diag d` when the entries of
`d` are positive, increase with `l` and have large successive ratios.

The reason is that a unitary matrix with no nonzero entry between indices of opposite signs lies in
`U(ε)`. By compactness, every unitary matrix outside the open orbit has an entry between opposite
signs of absolute value at least some `r₀ > 0`. If the entries `λ + ρ` at opposite signs are `h`
apart and `r * d a ≤ d c` for `l a < l c`, the denominator `m_{-(λ + ρ)}(uᴴ diag(d) u)` exceeds its
value at `u = 1` by a factor of at least `((r - 1) * r₀ ^ 2) ^ h`, and the numerator is at most `1`.

A Laurent polynomial identity `P = Q * offOrbitIntegral ε l` on the part of the compact torus near
`ε` continues analytically to the points `ε * d` with `d > 0`. The bound then forces the
coefficients of `P` of low level to vanish.

## Main results

* `TauCeti.DiscreteSeries.exists_pos_forall_notMem_openFlagOrbit`: a unitary matrix outside the open
  orbit has an entry between opposite signs that is not small.
* `TauCeti.DiscreteSeries.exists_norm_offOrbitIntegral_diagonal_le`: the bound for the off-orbit
  integral at `diag d`.
* `TauCeti.DiscreteSeries.addMonoidAlgebraLift_eq_mul_offOrbitIntegral_of_pos`: the analytic
  continuation from the compact torus to the points `ε * d`.
* `TauCeti.DiscreteSeries.coeff_eq_zero_of_eq_mul_offOrbitIntegral`: the coefficients of low level
  vanish.

## Provenance

Adapted from `New.Orbital.exists_entry_large_outside_orbit`,
`New.Orbital.exists_norm_offOrbitIntegral_le`, `New.Orbital.eq_mul_offOrbitIntegral_of_pos` and
`New.Orbital.coeff_eq_zero_of_low_level` in
`src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
entries of `d` are powers of `1 / 2`; here `d` is any positive vector and the constant does not
depend on it.
-/

public section

open MeasureTheory Matrix Set Filter
open scoped ComplexOrder Topology

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The bound -/

/-- A unitary matrix without nonzero entries between indices of opposite signs lies in the open
orbit. -/
private theorem mem_openFlagOrbit_of_forall_eq_zero {ε : n → ℤˣ} (o : n → ℤ)
    {u : Matrix.unitaryGroup n ℂ} (hu : ∀ i j, ε i ≠ ε j → (u : Matrix n n ℂ) i j = 0) :
    (u : Matrix n n ℂ) ∈ openFlagOrbit ε o := by
  have hmem : Unitary.toUnits u ∈ Fock.unitaryGroup ε := Fock.maxCompact_le_unitaryGroup ε
    (Fock.mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.2
      ⟨u.property, Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 hu⟩)
  simpa using coe_mul_mem_openFlagOrbit hmem (one_mem (blockTriangularGroup ℂ o))

/-- **Unitary matrices outside the open orbit.** There is `r > 0`, depending on the signs `ε` and
the order `o`, such that every unitary matrix `u` outside the open orbit `U(ε) B` has an entry
`u i j` with `ε i ≠ ε j` and `r ≤ ‖u i j‖`. -/
theorem exists_pos_forall_notMem_openFlagOrbit (ε : n → ℤˣ) (o : n → ℤ) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : Matrix.unitaryGroup n ℂ, (u : Matrix n n ℂ) ∉ openFlagOrbit ε o →
      ∃ i j, ε i ≠ ε j ∧ r ≤ ‖(u : Matrix n n ℂ) i j‖ := by
  -- `Z u` consists of the entries of `u` between opposite signs, with the maximum norm.
  let Z (u : Matrix.unitaryGroup n ℂ) (p : n × n) : ℂ :=
    if ε p.1 ≠ ε p.2 then (u : Matrix n n ℂ) p.1 p.2 else 0
  have hZ : Continuous Z := continuous_pi fun p ↦ by
    by_cases hp : ε p.1 = ε p.2
    · simpa [Z, hp] using continuous_const
    · simpa [Z, hp] using continuous_subtypeVal.matrix_elem p.1 p.2
  have hcompact : IsCompact {u : Matrix.unitaryGroup n ℂ | (u : Matrix n n ℂ) ∈
      openFlagOrbit ε o}ᶜ :=
    ((isOpen_openFlagOrbit ε o).preimage continuous_subtypeVal).isClosed_compl.isCompact
  obtain ⟨r, hr, h⟩ := hcompact.exists_forall_le' (f := fun u ↦ ‖Z u‖) hZ.norm.continuousOn
    (a := 0) fun u hu ↦ norm_pos_iff.2 fun h0 ↦ hu <|
      mem_openFlagOrbit_of_forall_eq_zero o fun i j hij ↦ by
        simpa [Z, hij] using congrFun h0 (i, j)
  refine ⟨r, hr, fun u hu ↦ ?_⟩
  by_contra! hsmall
  refine (h u hu).not_gt ((pi_norm_lt_iff hr).2 fun p ↦ ?_)
  by_cases hp : ε p.1 = ε p.2
  · simpa [Z, hp] using hr
  · simpa [Z, hp] using hsmall p.1 p.2 hp

/-- The denominator of the off-orbit integral at `diag d` gains a factor `((r - 1) * r₀ ^ 2) ^ h`
from an entry of `u` between opposite signs of absolute value at least `r₀`. -/
private theorem le_norm_principalMinorProd_neg_paramAddRho {l : n → ℤ} {h : ℕ}
    {u : Matrix n n ℂ} (hu : u ∈ Matrix.unitaryGroup n ℂ) {i j : n}
    (hij : (h : ℤ) ≤ |paramAddRho l i - paramAddRho l j|) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hle : r₀ ≤ ‖u i j‖) {d : n → ℝ} (hd : ∀ a, 0 < d a) {r : ℝ} (hr : 1 ≤ r)
    (hdr : ∀ a c, l a < l c → r * d a ≤ d c) :
    (∏ a, d a ^ paramAddRho l a)⁻¹ * ((r - 1) * r₀ ^ 2) ^ h ≤
      ‖(uᴴ * diagonal (fun a ↦ (d a : ℂ)) * u).principalMinorProd (-paramAddRho l)‖ := by
  have hr1 : 0 ≤ r - 1 := sub_nonneg.2 hr
  have hexp : h ≤ ((-paramAddRho l) i - (-paramAddRho l) j).natAbs := by
    rw [Int.abs_eq_natAbs] at hij
    simp only [Pi.neg_apply]
    omega
  have hgain : ((r - 1) * r₀ ^ 2) ^ h ≤ (1 + (r - 1) * ‖u i j‖ ^ 2) ^
      ((-paramAddRho l) i - (-paramAddRho l) j).natAbs := by
    have hentry : (r - 1) * r₀ ^ 2 ≤ 1 + (r - 1) * ‖u i j‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ hle 2) hr1).trans
        (le_add_of_nonneg_left zero_le_one)
    exact (pow_le_pow_left₀ (by positivity) hentry h).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hexp)
  have hprod : ∏ a, d a ^ (-paramAddRho l) a = (∏ a, d a ^ paramAddRho l a)⁻¹ := by
    simp [_root_.zpow_neg]
  rw [← hprod]
  have h0 : 0 ≤ ∏ a, d a ^ (-paramAddRho l) a := Finset.prod_nonneg fun a _ ↦ (zpow_pos (hd a) _).le
  exact (mul_le_mul_of_nonneg_left hgain h0).trans
    (prod_zpow_mul_pow_le_norm_principalMinorProd_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup
      hu hd (w := -paramAddRho l) hr
      (fun a c hac ↦ hdr a c ((paramAddRho_lt_iff l a c).1 (neg_lt_neg_iff.1 hac))) i j)

/-- **The off-orbit integral at a positive diagonal matrix.** Let `l = 2λ` and suppose that the
entries of `λ + ρ` at indices of opposite signs are at least `h` apart, as for a parameter of gap
`h`. There is a constant `C` such that, for all positive `d` and all `r > 1` with `r * d a ≤ d c`
whenever `l a < l c`, the off-orbit integral at `diag d` is at most
`C * (∏ a, d a ^ (λ + ρ) a) / (r - 1) ^ h`. -/
theorem exists_norm_offOrbitIntegral_diagonal_le {ε : n → ℤˣ} {l : n → ℤ} {h : ℕ}
    (hgap : ∀ i j, ε i ≠ ε j → (h : ℤ) ≤ |paramAddRho l i - paramAddRho l j|) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : n → ℝ) (r : ℝ), (∀ a, 0 < d a) → 1 < r →
      (∀ a c, l a < l c → r * d a ≤ d c) →
        ‖offOrbitIntegral ε l (diagonal fun a ↦ (d a : ℂ))‖ ≤
          C * (∏ a, d a ^ paramAddRho l a) / (r - 1) ^ h := by
  obtain ⟨r₀, hr₀, hentry⟩ := exists_pos_forall_notMem_openFlagOrbit ε l
  refine ⟨((r₀ ^ 2) ^ h)⁻¹, by positivity, fun d r hd hr hdr ↦ ?_⟩
  have : 0 < r - 1 := sub_pos.2 hr
  have hprod : 0 < ∏ a, d a ^ paramAddRho l a := Finset.prod_pos fun a _ ↦ zpow_pos (hd a) _
  rw [offOrbitIntegral_def]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun u hu ↦ ?_).trans
    (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  obtain ⟨i, j, hij, hle⟩ := hentry u hu
  -- The numerator is a product of minors of a unitary matrix.
  have hnum : ‖((u : Matrix n n ℂ)ᴴ * Fock.signMatrix ε * u).principalMinorProd
      (-lowestKType (1 : n → ℤˣ) l)‖ ≤ 1 :=
    norm_principalMinorProd_le_one_of_mem_unitaryGroup
      (mul_mem (mul_mem (Unitary.star_mem u.property) Fock.signMatrix_mem_unitary) u.property) _
  rw [norm_div]
  calc _ ≤ 1 / ((∏ a, d a ^ paramAddRho l a)⁻¹ * ((r - 1) * r₀ ^ 2) ^ h) :=
        div_le_div₀ zero_le_one hnum (by positivity)
          (le_norm_principalMinorProd_neg_paramAddRho u.property (hgap i j hij) hr₀.le hle hd hr.le
            hdr)
    _ = _ := by
        rw [mul_pow]
        field_simp

/-- The bound at `d a = 2 ^ (-(s * o a + e a))`, for `o` strictly reversing the order of `l` and
`s → ∞`: the off-orbit integral is `O(2 ^ (-(s * (o ⬝ᵥ (λ + ρ) + h))))`. -/
private theorem exists_norm_offOrbitIntegral_two_zpow_le {ε : n → ℤˣ} {l : n → ℤ} {h : ℕ}
    (hgap : ∀ i j, ε i ≠ ε j → (h : ℤ) ≤ |paramAddRho l i - paramAddRho l j|)
    {o : n → ℤ} (ho : ∀ i j, l i < l j → o j < o i) (e : n → ℤ) :
    ∃ c : ℝ, ∀ᶠ s : ℕ in atTop,
      ‖offOrbitIntegral ε l (diagonal fun a ↦ (((2 : ℝ) ^ (-(s * o a + e a)) : ℝ) : ℂ))‖ ≤
        c * 2 ^ (-(s * (o ⬝ᵥ paramAddRho l + h))) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_offOrbitIntegral_diagonal_le hgap
  -- The ratios of successive entries of `d` are at least `2 ^ (s - M)`.
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ p : n × n, e p.2 - e p.1 ≤ M := Finite.exists_le _
  refine ⟨C * 2 ^ (-(e ⬝ᵥ paramAddRho l)) * (2 ^ (M + 1)) ^ h, ?_⟩
  filter_upwards [eventually_gt_atTop M.toNat] with s hs
  have hsM : M < s := Int.lt_of_toNat_lt hs
  have hr : (1 : ℝ) < 2 ^ (s - M) := one_lt_zpow₀ one_lt_two (sub_pos.2 hsM)
  have hratio (a c : n) (hac : l a < l c) :
      (2 : ℝ) ^ (s - M) * 2 ^ (-(s * o a + e a)) ≤ 2 ^ (-(s * o c + e c)) := by
    rw [← zpow_add₀ two_ne_zero]
    refine zpow_le_zpow_right₀ one_le_two ?_
    have h1 : (s : ℤ) * (o c + 1) ≤ s * o a := by gcongr; exact ho a c hac
    linarith [hM (a, c)]
  have hhalf : (2 : ℝ) ^ (s - M - 1) ≤ 2 ^ (s - M) - 1 := by
    have h2 : (2 : ℝ) ^ (s - M) = 2 ^ (s - M - 1) * 2 := by
      rw [← zpow_add_one₀ two_ne_zero, sub_add_cancel]
    have h3 : (1 : ℝ) ≤ 2 ^ (s - M - 1) := one_le_zpow₀ one_le_two (by omega)
    linarith
  have hprod : ∏ a, ((2 : ℝ) ^ (-(s * o a + e a))) ^ paramAddRho l a =
      2 ^ (-(s * (o ⬝ᵥ paramAddRho l))) * 2 ^ (-(e ⬝ᵥ paramAddRho l)) := by
    simp only [← _root_.zpow_mul, ← zpow_add₀ (two_ne_zero' ℝ), dotProduct]
    rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (isUnit_iff_ne_zero.2 two_ne_zero)]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  refine (hbound _ _ (fun a ↦ zpow_pos two_pos _) hr hratio).trans ?_
  rw [hprod]
  calc _ ≤ C * (2 ^ (-(s * (o ⬝ᵥ paramAddRho l))) * 2 ^ (-(e ⬝ᵥ paramAddRho l))) /
        (2 ^ (s - M - 1)) ^ h := by gcongr
    _ = _ := by
        rw [div_eq_iff (by positivity)]
        simp only [← zpow_natCast, ← _root_.zpow_mul, mul_assoc, ← zpow_add₀ (two_ne_zero' ℝ)]
        congr 2
        ring

/-! ### Laurent polynomials that are multiples of the off-orbit integral -/

section Laurent

variable {ε : n → ℤˣ} {l : n → ℤ} {P Q : AddMonoidAlgebra ℂ (n → ℤ)}
  (hPQ : ∀ x : n → Circle,
    (Fock.signMatrix ε * diagonal fun a ↦ (x a : ℂ)).IsStrictlyAccretive →
      (Pi.basisFun ℤ n).addMonoidAlgebraLift (fun a ↦ Circle.toUnits (x a)) P =
        (Pi.basisFun ℤ n).addMonoidAlgebraLift (fun a ↦ Circle.toUnits (x a)) Q *
          offOrbitIntegral ε l (Fock.signMatrix ε * diagonal fun a ↦ (x a : ℂ)))

/-- The point with coordinates `ε a * exp (w * t a)`, for `w : ℂ` and real `t a`. It lies on the
compact torus for imaginary `w`, and is the product of `ε` and a positive vector for real `w`. -/
private noncomputable def expPoint (ε : n → ℤˣ) (t : n → ℝ) (w : ℂ) (a : n) : ℂˣ :=
  Units.map (Int.castRingHom ℂ).toMonoidHom (ε a) * Units.mk0 (Complex.exp (w * t a))
    (Complex.exp_ne_zero _)

omit [Fintype n] [DecidableEq n] in
private theorem coe_expPoint (ε : n → ℤˣ) (t : n → ℝ) (w : ℂ) (a : n) :
    (expPoint ε t w a : ℂ) = ((ε a : ℤ) : ℂ) * Complex.exp (w * t a) := by
  simp [expPoint]

omit [Fintype n] [DecidableEq n] in
private theorem analyticAt_addMonoidAlgebraLift_expPoint [Finite n] (t : n → ℝ)
    (R : AddMonoidAlgebra ℂ (n → ℤ)) (w : ℂ) :
    AnalyticAt ℂ (fun w ↦ (Pi.basisFun ℤ n).addMonoidAlgebraLift (expPoint ε t w) R) w := by
  have := Fintype.ofFinite n
  simp only [Module.Basis.addMonoidAlgebraLift_basisFun_apply, Finsupp.sum, torusCharacter_def,
    Units.coe_prod, Units.val_zpow_eq_zpow_val]
  refine Finset.analyticAt_fun_sum _ fun γ _ ↦ analyticAt_const.mul <|
    Finset.analyticAt_fun_prod _ fun a _ ↦ AnalyticAt.fun_zpow ?_ (Units.ne_zero _)
  simp only [coe_expPoint]
  fun_prop

private theorem signMatrix_mul_diagonal_expPoint (t : n → ℝ) (w : ℂ) :
    Fock.signMatrix ε * diagonal (fun a ↦ (expPoint ε t w a : ℂ)) =
      diagonal fun a ↦ Complex.exp (w * t a) := by
  rw [Fock.signMatrix_eq_diagonal, diagonal_mul_diagonal]
  congr 1
  funext a
  rw [coe_expPoint, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]

include hPQ

/-- For small real `θ ≠ 0`, the identity `P = Q * offOrbitIntegral ε l` holds at the point of the
compact torus with coordinates `ε a * exp (i θ t a)`. -/
private theorem eventually_eq_mul_offOrbitIntegral_expPoint (t : n → ℝ) :
    ∀ᶠ θ : ℝ in 𝓝 0,
      (Pi.basisFun ℤ n).addMonoidAlgebraLift (expPoint ε t (θ * Complex.I)) P =
        (Pi.basisFun ℤ n).addMonoidAlgebraLift (expPoint ε t (θ * Complex.I)) Q *
          offOrbitIntegral ε l (diagonal fun a ↦ Complex.exp (θ * Complex.I * t a)) := by
  have hcont : Continuous fun θ : ℝ ↦
      (diagonal fun a ↦ Complex.exp (θ * Complex.I * t a) : Matrix n n ℂ) := by fun_prop
  have h0 : (diagonal fun a ↦ Complex.exp (((0 : ℝ) : ℂ) * Complex.I * t a) :
      Matrix n n ℂ).IsStrictlyAccretive := by
    simpa using PosDef.one.isStrictlyAccretive
  filter_upwards [hcont.continuousAt.eventually h0.eventually_nhds] with θ hθ
  let x (a : n) : Circle := ⟨((ε a : ℤ) : ℂ) * Complex.exp (θ * Complex.I * t a), by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_mul, show (θ * Complex.I * t a : ℂ) =
      ((θ * t a : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rcases Int.units_eq_one_or (ε a) with h | h <;> simp [h]⟩
  have hx : (fun a ↦ Circle.toUnits (x a)) = expPoint ε t (θ * Complex.I) :=
    funext fun a ↦ Units.ext (by rw [coe_expPoint]; rfl)
  have hdiag : Fock.signMatrix ε * diagonal (fun a ↦ (x a : ℂ)) =
      diagonal fun a ↦ Complex.exp (θ * Complex.I * t a) := by
    rw [← signMatrix_mul_diagonal_expPoint (ε := ε)]
    simp only [coe_expPoint, x]
  have h := hPQ x (by rwa [hdiag])
  rwa [hx, hdiag] at h

/-- **Analytic continuation from the compact torus.** Let `P` and `Q` be Laurent polynomials with
`P(x) = Q(x) * offOrbitIntegral ε l (J * diag x)` at all points `x` of the compact torus with
`J * diag x` strictly accretive, for `J = diag ε`. Then for every positive vector `d` the identity
holds at the point `u = ε * d`, where `J * diag u = diag d`. -/
theorem addMonoidAlgebraLift_eq_mul_offOrbitIntegral_of_pos {d : n → ℝ} (hd : ∀ a, 0 < d a)
    {u : n → ℂˣ} (hu : ∀ a, (u a : ℂ) = ((ε a : ℤ) : ℂ) * d a) :
    (Pi.basisFun ℤ n).addMonoidAlgebraLift u P =
      (Pi.basisFun ℤ n).addMonoidAlgebraLift u Q *
        offOrbitIntegral ε l (diagonal fun a ↦ (d a : ℂ)) := by
  let t (a : n) : ℝ := Real.log (d a)
  let F (w : ℂ) : ℂ := (Pi.basisFun ℤ n).addMonoidAlgebraLift (expPoint ε t w) P
  let G (w : ℂ) : ℂ := (Pi.basisFun ℤ n).addMonoidAlgebraLift (expPoint ε t w) Q *
    offOrbitIntegral ε l (diagonal fun a ↦ Complex.exp (w * t a))
  have hexp (w : ℝ) (a : n) : Complex.exp (w * t a) = ((Real.exp (w * t a) : ℝ) : ℂ) := by
    push_cast
    rfl
  -- Both sides are analytic along the real line, where `diag (exp (w t))` is positive definite.
  have hF : AnalyticOnNhd ℂ F (range ((↑) : ℝ → ℂ)) := fun w _ ↦
    analyticAt_addMonoidAlgebraLift_expPoint t P w
  have hG : AnalyticOnNhd ℂ G (range ((↑) : ℝ → ℂ)) := by
    rintro _ ⟨w, rfl⟩
    refine (analyticAt_addMonoidAlgebraLift_expPoint t Q _).mul
      (analyticAt_offOrbitIntegral ε l (fun a c ↦ ?_) ?_)
    · by_cases hac : a = c
      · subst hac
        simp only [diagonal_apply_eq]
        fun_prop
      · simpa [diagonal_apply_ne _ hac] using analyticAt_const
    · simp only [hexp]
      exact (PosDef.diagonal fun a ↦ by exact_mod_cast Real.exp_pos _).isStrictlyAccretive
  -- They agree at the points `i θ` for small real `θ`.
  have hI : Tendsto (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun θ hθ ↦ ?_⟩
    · have : Continuous fun θ : ℝ ↦ (θ : ℂ) * Complex.I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · simpa using hθ
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = G w := hI.frequently
    ((eventually_eq_mul_offOrbitIntegral_expPoint hPQ t).filter_mono nhdsWithin_le_nhds).frequently
  have h1 : F ((1 : ℝ) : ℂ) = G ((1 : ℝ) : ℂ) := hF.eqOn_of_preconnected_of_frequently_eq hG
    (isPreconnected_range Complex.continuous_ofReal) ⟨0, Complex.ofReal_zero⟩ hfreq ⟨1, rfl⟩
  have hd1 (a : n) : Complex.exp (((1 : ℝ) : ℂ) * t a) = d a := by
    rw [hexp, one_mul, Real.exp_log (hd a)]
  have hu1 : expPoint ε t ((1 : ℝ) : ℂ) = u :=
    funext fun a ↦ Units.ext (by rw [coe_expPoint, hd1, hu])
  simpa only [F, G, hu1, hd1] using h1

/-- **Vanishing of coefficients of low level.** Let `l = 2λ`, let the entries of `λ + ρ` at indices
of opposite signs be at least `h` apart, and let `P` and `Q` be Laurent polynomials with
`P(x) = Q(x) * offOrbitIntegral ε l (J * diag x)` at the points `x` of the compact torus with
`J * diag x` strictly accretive. Let `o` strictly reverse the order of `l`. If
`o ⬝ᵥ γ < o ⬝ᵥ (λ + ρ) + h + o ⬝ᵥ β` for all exponents `β` of `Q`, then the coefficient of `x ^ γ`
in `P` is zero. -/
theorem coeff_eq_zero_of_eq_mul_offOrbitIntegral {h : ℕ}
    (hgap : ∀ i j, ε i ≠ ε j → (h : ℤ) ≤ |paramAddRho l i - paramAddRho l j|)
    {o : n → ℤ} (ho : ∀ i j, l i < l j → o j < o i) {γ : n → ℤ}
    (hγ : ∀ β ∈ Q.coeff.support, o ⬝ᵥ γ < o ⬝ᵥ paramAddRho l + h + o ⬝ᵥ β) : P.coeff γ = 0 := by
  let b : ℂˣ := Units.mk0 2 two_ne_zero
  let v (a : n) : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom (ε a)
  have hray (s : ℕ) (e : n → ℤ) (a : n) : (rayPoint b v o s e a : ℂ) =
      ((ε a : ℤ) : ℂ) * ((2 : ℝ) ^ (-(s * o a + e a)) : ℝ) := by
    simp [rayPoint_apply, b, v]
  have hdiag (s : ℕ) (e : n → ℤ) :
      Fock.signMatrix ε * diagonal (fun a ↦ (rayPoint b v o s e a : ℂ)) =
        diagonal fun a ↦ (((2 : ℝ) ^ (-(s * o a + e a)) : ℝ) : ℂ) := by
    rw [Fock.signMatrix_eq_diagonal, diagonal_mul_diagonal]
    congr 1
    funext a
    rw [hray, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
  refine coeff_eq_zero_of_addMonoidAlgebraLift_rayPoint_eq_mul (b := b) (u := v) (Q := Q) (o := o)
    (f := fun y ↦ offOrbitIntegral ε l (Fock.signMatrix ε * diagonal fun a ↦ (y a : ℂ)))
    (by simp [b]) (fun e ↦ .of_forall fun s ↦ ?_) (fun e ↦ ?_) hγ
  · rw [hdiag]
    exact addMonoidAlgebraLift_eq_mul_offOrbitIntegral_of_pos hPQ (fun a ↦ zpow_pos two_pos _)
      (hray s e)
  · have hnorm : ‖(b : ℂ)‖ = 2 := by simp [b]
    simpa only [hdiag, hnorm] using exists_norm_offOrbitIntegral_two_zpow_le hgap ho e

end Laurent

end TauCeti.DiscreteSeries
