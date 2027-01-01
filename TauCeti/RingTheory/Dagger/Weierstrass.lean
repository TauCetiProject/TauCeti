/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.Distinguished
public import TauCeti.RingTheory.Dagger.OptionSeries
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Division
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.Algebra.GroupWithZero.Irreducible
import TauCeti.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.RingTheory.Ideal.KrullIntersection
import TauCeti.RingTheory.Ideal.Quotient.Integral
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Multivariable overconvergent Weierstrass division

Let `K` be a complete ultrametric normed field, except where noted below. A series in `K⟨X, Y⟩†`,
with `Y = X none`, which is distinguished of degree `s` in `Y` at unit radius and has a unit
coefficient in degree `s`, can be divided into every overconvergent series with remainder. The
quotient is overconvergent in all variables and the remainder is a polynomial in `Y` of
degree less than `s`, with coefficients in `K⟨X⟩†`. The decomposition is unique, and the quotient
`q` and the coefficients of the remainder `r` are bounded by the dividend `f`: `‖q‖ ‖g‖ ≤ ‖f‖`
and `‖r.coeff i‖ ≤ ‖f‖`.
Uniqueness, and the statements deduced from it alone (the comparison of divisibility, descent of
irreducibility, and the implication from primality in `K⟨X, Y⟩†` to primality in `K⟨X⟩†[Y]`), need
only that `K` is an ultrametric normed commutative ring with multiplicative norm. All other results,
including existence, the norm bounds, the quotient identification, the converse direction of
primality and the integral-quotient results, assume that `K` is a complete ultrametric normed
field.

Existence uses unequal radii: first select `1 < ρ ≤ r` preserving distinguishedness, then
apply fixed-radius division over the Banach ring `K{X/ρ}` at radius `r` in `Y`. The quotient
is restricted at these polyradii, hence overconvergent. Uniqueness is checked in the
unit-radius Tate algebra. These are the division statements used in the ideal theory of
Monsky–Washnitzer algebras.

For a distinguished monic polynomial `ω ∈ K⟨X⟩†[Y]`, evaluated at `Y` by
`washnitzerAlgebra.polynomialToOption`, uniqueness of division shows that divisibility by `ω` is
the same in `K⟨X⟩†[Y]` and in `K⟨X, Y⟩†`, and existence shows that every series is congruent to
a polynomial modulo `ω`. Together these identify `K⟨X⟩†[Y] ⧸ (ω)` with `K⟨X, Y⟩† ⧸ (ω)`
(`washnitzerAlgebra.polynomialQuotientEquiv`), so that adjoining a root of a monic polynomial
to `K⟨X⟩†` is presented by one more overconvergent variable. Hence also irreducibility of `ω`
descends from `K⟨X, Y⟩†` to `K⟨X⟩†[Y]`, and `ω` is prime in one ring iff it is prime in the other.

Dividing one variable at a time by its minimal polynomial over `K`, a polynomial with constant
coefficients and hence distinguished at unit radius, shows that every quotient of `K⟨X⟩†` in
finitely many variables which is integral over `K` is spanned by the images of polynomials
(`TauCeti.Dagger.washnitzerAlgebra.surjective_mkₐ_comp_ofMvPolynomial`). Consequently two
algebra homomorphisms from `K⟨X⟩†` into an algebra integral over `K` that agree on the variables
are equal (`TauCeti.Dagger.washnitzerAlgebra.algHom_ext_of_isIntegral`). By Krull intersection,
the same holds for any noetherian `K`-algebra whose residue fields at maximal ideals are integral
over `K` (`TauCeti.Dagger.washnitzerAlgebra.algHom_ext_of_forall_isMaximal_isIntegral`).

## Main results

* `TauCeti.Dagger.washnitzerAlgebra.existsUnique_mul_add_eq_of_isDistinguished`: unique division
  with remainder, `q * g + r(Y) = f`, with the quotient and remainder bundled as a unique pair.
* `TauCeti.Dagger.washnitzerAlgebra.exists_mul_add_eq_of_isDistinguished`: existence of the
  division, as `q * g + r(Y) = f` in `K⟨X, Y⟩†`.
* `TauCeti.Dagger.washnitzerAlgebra.exists_mul_add_eq_and_norm_le_of_isDistinguished`: existence
  with the norm bounds on the quotient and the remainder.
* `TauCeti.Dagger.washnitzerAlgebra.eq_and_eq_of_mul_add_eq_mul_add_of_isDistinguished`:
  uniqueness, which needs neither completeness nor a unit distinguished coefficient.
* `TauCeti.Dagger.washnitzerAlgebra.exists_mul_add_polynomialToOption_eq`: division by an
  evaluated monic distinguished polynomial.
* `TauCeti.Dagger.washnitzerAlgebra.polynomialQuotientEquiv`: the identification of
  `K⟨X⟩†[Y] ⧸ (ω)` with `K⟨X, Y⟩† ⧸ (ω)`.
* `TauCeti.Dagger.washnitzerAlgebra.polynomialToOption_dvd_iff`,
  `TauCeti.Dagger.washnitzerAlgebra.irreducible_of_irreducible_polynomialToOption` and
  `TauCeti.Dagger.washnitzerAlgebra.prime_polynomialToOption_iff`: comparison of divisibility,
  irreducibility and primality.
* `TauCeti.Dagger.washnitzerAlgebra.surjective_mkₐ_comp_ofMvPolynomial` and
  `TauCeti.Dagger.washnitzerAlgebra.algHom_ext_of_isIntegral`: the integral-quotient results.

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §1.3(i).
* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, §5.2.1, Theorem 2.

The fixed-radius division is `TauCeti.PowerSeries.IsMulDistinguished.exists_mul_add_eq`;
the radius selection is `TauCeti.Dagger.exists_isDistinguished_isUnit_of_isDistinguished_one`.
The polynomial comparisons follow their Tate-algebra counterparts
`TauCeti.PowerSeries.IsDistinguished.polynomialToRestricted_dvd_iff` and
`TauCeti.PowerSeries.IsDistinguished.polynomialQuotientEquiv`.
-/

public section

namespace TauCeti.Dagger

open _root_.MvPowerSeries
open TauCeti.MvPowerSeries (isRestricted_of_le)
open washnitzerAlgebra (optionSeries toTate)

section UniquenessOverRing

variable {σ K : Type*} [NormedCommRing K] [IsUltrametricDist K] [NormMulClass K]

local notation "W" => washnitzerAlgebra σ K
local notation "W'" => washnitzerAlgebra (Option σ) K
local notation "Tate" => IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ))

namespace washnitzerAlgebra

/-- **Uniqueness in overconvergent Weierstrass division.** If `g` is distinguished of degree `s`
in the separated variable at unit radius and `q * g + r(Y) = q' * g + r'(Y)` in `K⟨X, Y⟩†`, with
polynomial remainders `r, r' ∈ K⟨X⟩†[Y]` of degree less than `s`, then `q = q'` and `r = r'`.
Neither completeness nor a unit distinguished coefficient is needed. -/
theorem eq_and_eq_of_mul_add_eq_mul_add_of_isDistinguished {g q q' : W'} {s : ℕ}
    (hg : PowerSeries.IsDistinguished 1 s
      (restrictedOptionEquiv (toTate _ K g) : PowerSeries Tate))
    {r r' : Polynomial W} (hr : r.degree < (s : WithBot ℕ))
    (hr' : r'.degree < (s : WithBot ℕ))
    (h : q * g + polynomialToOption r = q' * g + polynomialToOption r') : q = q' ∧ r = r' := by
  -- Test the equation in the unit-radius Tate algebra.
  have hmap := congrArg (fun x ↦ PowerSeries.map (toTate σ K : W →+* Tate) (optionSeries x)) h
  simp only [map_add, map_mul, optionSeries_polynomialToOption, map_toTate_optionSeries] at hmap
  have hz (p : Polynomial W) (hp : p.degree < (s : WithBot ℕ)) (m : ℕ) (hm : s ≤ m) :
      PowerSeries.coeff m (PowerSeries.map (toTate σ K : W →+* Tate) (p : PowerSeries W)) = 0 := by
    simp [Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast hm))]
  obtain ⟨hqq, -⟩ := hg.eq_and_eq_of_mul_add_eq_mul_add zero_lt_one
    (fun _ ↦ norm_mul _ _) (restrictedOptionEquiv (toTate _ K q)).property
    (restrictedOptionEquiv (toTate _ K q')).property (hz r hr) (hz r' hr') hmap
  obtain rfl : q = q' := toTate_injective (restrictedOptionEquiv.injective (Subtype.ext hqq))
  exact ⟨rfl, polynomialToOption_injective (add_left_cancel h)⟩

variable {s : ℕ} {ω : Polynomial (washnitzerAlgebra σ K)}

/-- Divisibility of polynomials by a distinguished monic polynomial `ω` is unchanged on passing
to `K⟨X, Y⟩†`. This holds without assuming `K` complete. -/
theorem polynomialToOption_dvd_iff
    (hω : PowerSeries.IsDistinguished 1 s (ω.map (toTate σ K).toRingHom : PowerSeries Tate))
    (hm : ω.IsMonicOfDegree s) (p : Polynomial W) :
    polynomialToOption ω ∣ polynomialToOption p ↔ ω ∣ p := by
  have : Nontrivial Tate := nontrivial_of_ne _ _ hω.coeff_ne_zero
  have : Nontrivial W := (toTate σ K).domain_nontrivial
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ map_dvd _ h⟩
  have hg : PowerSeries.IsDistinguished 1 s
      (restrictedOptionEquiv (toTate _ K (polynomialToOption ω)) : PowerSeries Tate) := by
    rwa [restrictedOptionEquiv_toTate_polynomialToOption]
  have hdeg : (p %ₘ ω).degree < (s : WithBot ℕ) := hm.degree_modByMonic_lt p
  -- Compare `p = a * ω` in `W'` with the polynomial division `p = (p /ₘ ω) * ω + p %ₘ ω`.
  have heq : a * polynomialToOption ω + polynomialToOption 0 =
      polynomialToOption (p /ₘ ω) * polynomialToOption ω + polynomialToOption (p %ₘ ω) := by
    simpa [ha, mul_comm, add_comm] using
      congrArg polynomialToOption (Polynomial.modByMonic_add_div p ω).symm
  have hzero := (eq_and_eq_of_mul_add_eq_mul_add_of_isDistinguished hg
    (by simp [Polynomial.degree_zero]) hdeg heq).2
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hm.monic).mp hzero.symm

/-- A distinguished monic polynomial which is irreducible in `K⟨X, Y⟩†` is irreducible in
`K⟨X⟩†[Y]`. -/
theorem irreducible_of_irreducible_polynomialToOption
    (hω : PowerSeries.IsDistinguished 1 s (ω.map (toTate σ K).toRingHom : PowerSeries Tate))
    (hm : ω.IsMonicOfDegree s) (h : Irreducible (polynomialToOption ω)) : Irreducible ω := by
  have : Nontrivial Tate := nontrivial_of_ne _ _ hω.coeff_ne_zero
  have : Nontrivial W := (toTate σ K).domain_nontrivial
  exact h.of_map_of_dvd fun p _ ↦ (polynomialToOption_dvd_iff hω hm p).mp

/-- If a distinguished monic polynomial is prime in `K⟨X, Y⟩†`, it is prime in `K⟨X⟩†[Y]`. This
holds without assuming `K` complete. -/
theorem prime_of_prime_polynomialToOption
    (hω : PowerSeries.IsDistinguished 1 s (ω.map (toTate σ K).toRingHom : PowerSeries Tate))
    (hm : ω.IsMonicOfDegree s) (h : Prime (polynomialToOption ω)) : Prime ω := by
  have hdvd := polynomialToOption_dvd_iff hω hm
  refine ⟨fun h0 ↦ h.ne_zero (by simp [h0]), fun hu ↦ h.not_isUnit (hu.map _), fun a b hab ↦ ?_⟩
  simpa only [← hdvd] using
    h.dvd_or_dvd (by simpa only [map_mul] using map_dvd polynomialToOption hab)

end washnitzerAlgebra

end UniquenessOverRing

variable {σ K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "W" => washnitzerAlgebra σ K
local notation "W'" => washnitzerAlgebra (Option σ) K
local notation "Tate" => IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ))

/-- Transport fixed-radius division to the overconvergent algebra: `g` is restricted at radius
`r`, and its iterated series `G`, with coefficients restricted at radius `ρ`, is distinguished at
radius `r` with unit distinguished coefficient. -/
private theorem exists_mul_add_eq_series_of_isRestricted {ρ r : ℝ} [Fact (0 < ρ)] (hρ : 1 < ρ)
    (hρr : ρ ≤ r) {g : W'} {s : ℕ}
    (hgr : IsRestricted (fun _ ↦ r) (g : MvPowerSeries (Option σ) K))
    {G : PowerSeries (IsRestricted.subring (R := K) (fun _ : σ ↦ ρ))}
    (hG : ∀ m, (↑(PowerSeries.coeff m G) : MvPowerSeries σ K) =
      PowerSeries.coeff m (optionEquivLeft σ K (g : MvPowerSeries (Option σ) K)))
    (hd : PowerSeries.IsDistinguished r s G) (hu : IsUnit (PowerSeries.coeff s G))
    (f : W') (hf : IsRestricted (fun _ ↦ r) (f : MvPowerSeries (Option σ) K)) :
    ∃ (q : W') (R : PowerSeries W),
      (∀ m, s ≤ m → PowerSeries.coeff m R = 0) ∧
        optionSeries q * optionSeries g + R = optionSeries f := by
  -- The split polyradius: `r` in the separated variable and `ρ` in the others. Its coefficient
  -- polyradius `fun i ↦ c (some i)` reduces to `fun _ ↦ ρ` by unfolding `splitRadius`.
  let c : Option σ → ℝ := splitRadius r ρ
  let _ : ∀ i, Fact (0 < c i) := fun i ↦ ⟨splitRadius_pos Fact.out hρr i⟩
  let fC : IsRestricted.subring (R := K) c :=
    ⟨f, isRestricted_of_le hf (fun i ↦ (Fact.out : 0 < c i).le) (splitRadius_le hρr)⟩
  have hGmap : PowerSeries.map (IsRestricted.subring (R := K) (fun _ : σ ↦ ρ)).subtype G =
      optionEquivLeft σ K (g : MvPowerSeries (Option σ) K) := PowerSeries.ext hG
  -- Divide at the fixed radius `r` over the Banach ring of radius-`ρ` series.
  obtain ⟨Q, R, hQ, hR, hQR⟩ := (PowerSeries.isMulDistinguished_iff_isUnit.mpr
    ⟨hd, hu⟩).exists_mul_add_eq (zero_lt_one.trans (hρ.trans_le hρr))
    (isRestricted_of_map_subtype_eq_optionEquivLeft hρr hgr hGmap)
        (restrictedOptionEquiv fC).property
  -- Pull `Q` and `R` back to the overconvergent algebras and compare formal series.
  let φ : IsRestricted.subring (R := K) (fun _ : σ ↦ ρ) →+* W :=
    (washnitzerAlgebra.ofRestricted hρ fun _ ↦ le_rfl).toRingHom
  refine ⟨washnitzerAlgebra.ofRestricted hρ (le_splitRadius hρr)
    ((restrictedOptionEquiv (c := c)).symm ⟨Q, hQ⟩), PowerSeries.map φ R,
    fun m hm ↦ by simp [hR m hm], washnitzerAlgebra.map_val_injective ?_⟩
  have hRw : PowerSeries.map ((washnitzerAlgebra σ K).val : W →+* MvPowerSeries σ K)
      (PowerSeries.map φ R) =
        PowerSeries.map (IsRestricted.subring (R := K) (fun _ : σ ↦ ρ)).subtype R :=
    PowerSeries.ext fun m ↦ by simp [φ]
  have h := congrArg (PowerSeries.map (IsRestricted.subring (R := K) (fun _ : σ ↦ ρ)).subtype) hQR
  -- `RingHom.map_add` and `RingHom.map_mul`: the generic `map_add` searches `AddHomClass` slowly.
  rw [RingHom.map_add, RingHom.map_mul, hGmap, map_subtype_restrictedOptionEquiv fC] at h
  simp only [RingHom.map_add, RingHom.map_mul, washnitzerAlgebra.map_val_optionSeries, hRw,
    washnitzerAlgebra.coe_ofRestricted, coe_restrictedOptionEquiv_symm, AlgEquiv.apply_symm_apply]
  linear_combination h

private theorem exists_mul_add_eq_series {g : W'} {s : ℕ}
    (hg : PowerSeries.IsDistinguished 1 s
      (restrictedOptionEquiv (toTate _ K g) : PowerSeries Tate))
    (hu : IsUnit (PowerSeries.coeff s
      (restrictedOptionEquiv (toTate _ K g) : PowerSeries Tate))) (f : W') :
    ∃ (q : W') (r : PowerSeries W),
      (∀ m, s ≤ m → PowerSeries.coeff m r = 0) ∧
        optionSeries q * optionSeries g + r = optionSeries f := by
  obtain ⟨ρ₀, hρ₀, hf⟩ := mem_washnitzerAlgebra.mp f.property
  obtain ⟨ρ, hρpos, r, hρ, hρr, hr₀, hgr, G, hG, hd, huG⟩ :=
    exists_isDistinguished_isUnit_of_isDistinguished_one hg hu hρ₀
  exact exists_mul_add_eq_series_of_isRestricted hρ hρr hgr hG hd huG f
    (isRestricted_of_le hf (fun _ ↦ (zero_lt_one.trans (hρ.trans_le hρr)).le) fun _ ↦ hr₀)

namespace washnitzerAlgebra

/-- **Overconvergent Weierstrass division.** If `g` is distinguished of degree `s` at unit
radius with unit distinguished coefficient, then every overconvergent dividend `f` has an
overconvergent quotient `q` and a polynomial remainder `r` over the smaller overconvergent
algebra, of degree less than `s` in the separated variable, with `q * g + r(Y) = f` in
`K⟨X, Y⟩†`. -/
theorem exists_mul_add_eq_of_isDistinguished {g : W'} {s : ℕ}
    (hg : PowerSeries.IsDistinguished 1 s
      (restrictedOptionEquiv (toTate _ K g) : PowerSeries Tate))
    (hu : IsUnit (PowerSeries.coeff s
      (restrictedOptionEquiv (toTate _ K g) : PowerSeries Tate))) (f : W') :
    ∃ (q : W') (r : Polynomial W), r.degree < (s : WithBot ℕ) ∧
      q * g + polynomialToOption r = f := by
  obtain ⟨q, r, hr, hqr⟩ := exists_mul_add_eq_series hg hu f
  refine ⟨q, r.trunc s, PowerSeries.degree_trunc_lt _ _, optionSeries_injective ?_⟩
  rwa [map_add, map_mul, optionSeries_polynomialToOption,
    PowerSeries.coe_trunc_eq_self_of_coeff_eq_zero hr]

/-- **Norm bounds in overconvergent Weierstrass division.** Under the hypotheses of
`exists_mul_add_eq_of_isDistinguished`, the division `q * g + r(Y) = f` satisfies
`‖q‖ ‖g‖ ≤ ‖f‖`, and every coefficient of the remainder `r` has Gauss norm at most `‖f‖`. -/
theorem exists_mul_add_eq_and_norm_le_of_isDistinguished {g : W'} {s : ℕ}
    (hg : PowerSeries.IsDistinguished 1 s
      (restrictedOptionEquiv (toTate _ K g) : PowerSeries Tate))
    (hu : IsUnit (PowerSeries.coeff s
      (restrictedOptionEquiv (toTate _ K g) : PowerSeries Tate))) (f : W') :
    ∃ (q : W') (r : Polynomial W), r.degree < (s : WithBot ℕ) ∧
      q * g + polynomialToOption r = f ∧ ‖q‖ * ‖g‖ ≤ ‖f‖ ∧ ∀ i, ‖r.coeff i‖ ≤ ‖f‖ := by
  obtain ⟨q, r, hr, hf⟩ := exists_mul_add_eq_of_isDistinguished hg hu f
  -- Map the division into the Tate algebra and apply the norm identity there.
  set φ := (toTate σ K : W →+* Tate)
  have hrφ : ∀ m, s ≤ m → ((r.map φ : Polynomial Tate) : PowerSeries Tate).coeff m = 0 :=
    fun m hm ↦ by
      rw [Polynomial.coeff_coe, Polynomial.coeff_map,
        Polynomial.coeff_eq_zero_of_degree_lt (hr.trans_le (by exact_mod_cast hm)), map_zero]
  have hmap : PowerSeries.map φ (optionSeries f) =
      PowerSeries.map φ (optionSeries q) * PowerSeries.map φ (optionSeries g) + r.map φ := by
    rw [← hf]
    simp [Polynomial.polynomial_map_coe]
  have hnorm := hg.gaussNorm_mul_add_eq_max one_pos (fun x ↦ norm_mul _ _)
    (restrictedOptionEquiv (toTate _ K q)).property hrφ
  rw [← map_toTate_optionSeries, ← map_toTate_optionSeries,
    ← hmap, ← norm_eq_gaussNorm_map_optionSeries,
    ← norm_eq_gaussNorm_map_optionSeries,
    ← norm_eq_gaussNorm_map_optionSeries] at hnorm
  refine ⟨q, r, hr, hf, (le_max_left _ _).trans hnorm.ge, fun i ↦ ?_⟩
  have hle := PowerSeries.le_gaussNorm norm 1 _
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted
      (TauCeti.PowerSeries.isRestricted_of_forall_coeff_eq_zero hrφ)) i
  rw [one_pow, mul_one, Polynomial.coeff_coe, Polynomial.coeff_map] at hle
  exact (norm_toTate (r.coeff i)).symm.trans_le
    (hle.trans ((le_max_right _ _).trans hnorm.ge))

/-- **Unique overconvergent Weierstrass division.** Under the hypotheses of
`exists_mul_add_eq_of_isDistinguished`, the overconvergent quotient `q` and the polynomial
remainder `r ∈ K⟨X⟩†[Y]` of degree less than `s` with `q * g + r(Y) = f` are unique, bundled as a
unique pair. No characteristic or nontrivial-norm assumption is required. Existence is
`exists_mul_add_eq_of_isDistinguished` and uniqueness is
`eq_and_eq_of_mul_add_eq_mul_add_of_isDistinguished`. -/
theorem existsUnique_mul_add_eq_of_isDistinguished {g : W'} {s : ℕ}
    (hg : PowerSeries.IsDistinguished 1 s
      (restrictedOptionEquiv (toTate _ K g) : PowerSeries Tate))
    (hu : IsUnit (PowerSeries.coeff s
      (restrictedOptionEquiv (toTate _ K g) : PowerSeries Tate))) (f : W') :
    ∃! p : W' × Polynomial W, p.2.degree < (s : WithBot ℕ) ∧
      p.1 * g + polynomialToOption p.2 = f := by
  obtain ⟨q, r, hr, hqr⟩ := exists_mul_add_eq_of_isDistinguished hg hu f
  refine ⟨(q, r), ⟨hr, hqr⟩, fun p ⟨hp, he⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := eq_and_eq_of_mul_add_eq_mul_add_of_isDistinguished hg hp hr
    (he.trans hqr.symm)
  exact Prod.ext h1 h2

section Polynomial

variable {s : ℕ} {ω : Polynomial (washnitzerAlgebra σ K)}

/-- Every overconvergent series is congruent modulo a distinguished monic polynomial `ω` to a
polynomial in `Y` of degree less than that of `ω`, with coefficients in `K⟨X⟩†`. -/
theorem exists_mul_add_polynomialToOption_eq
    (hω : PowerSeries.IsDistinguished 1 s (ω.map (toTate σ K).toRingHom : PowerSeries Tate))
    (hm : ω.IsMonicOfDegree s) (f : W') :
    ∃ (q : W') (r : Polynomial W), r.degree < (s : WithBot ℕ) ∧
      q * polynomialToOption ω + polynomialToOption r = f := by
  have hg : PowerSeries.IsDistinguished 1 s
      (restrictedOptionEquiv (toTate _ K (polynomialToOption ω)) : PowerSeries Tate) := by
    rwa [restrictedOptionEquiv_toTate_polynomialToOption]
  have hu : IsUnit (PowerSeries.coeff s
      (restrictedOptionEquiv (toTate _ K (polynomialToOption ω)) : PowerSeries Tate)) := by
    simp [restrictedOptionEquiv_toTate_polynomialToOption, Polynomial.coeff_coe,
      ← hm.natDegree_eq, hm.monic.coeff_natDegree]
  exact exists_mul_add_eq_of_isDistinguished hg hu f

omit [CompleteSpace K] in
/-- Evaluating a polynomial at `Y` and passing to a quotient of `K⟨X, Y⟩†` is evaluation at the
class of `Y`, with coefficients mapped through `washnitzerAlgebra.optionC`. -/
private theorem mk_polynomialToOption (I : Ideal W') (p : Polynomial W) :
    Ideal.Quotient.mk I (polynomialToOption p) =
      p.eval₂ ((Ideal.Quotient.mkₐ K I).comp optionC : W →ₐ[K] W' ⧸ I)
        (Ideal.Quotient.mk I (X (Option σ) K none)) := by
  have h : (Ideal.Quotient.mk I).comp polynomialToOption =
      Polynomial.eval₂RingHom ((Ideal.Quotient.mkₐ K I).comp optionC : W →ₐ[K] W' ⧸ I).toRingHom
        (Ideal.Quotient.mk I (X (Option σ) K none)) :=
    Polynomial.ringHom_ext (fun a ↦ by simp) (by simp)
  exact RingHom.congr_fun h p

omit [CompleteSpace K] in
variable (ω) in
/-- Evaluation at the class of `Y`, from `K⟨X⟩†[Y] ⧸ (ω)` to `K⟨X, Y⟩† ⧸ (ω)`. -/
private noncomputable def polynomialQuotientHom :
    AdjoinRoot ω →ₐ[K] W' ⧸ Ideal.span {polynomialToOption ω} :=
  AdjoinRoot.liftAlgHom ω ((Ideal.Quotient.mkₐ K _).comp optionC)
    (Ideal.Quotient.mk _ (X (Option σ) K none)) (by
      rw [← mk_polynomialToOption, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl)

omit [CompleteSpace K] in
private theorem polynomialQuotientHom_mk (p : Polynomial W) :
    polynomialQuotientHom ω (AdjoinRoot.mk ω p) =
      Ideal.Quotient.mk _ (polynomialToOption p) := by
  rw [polynomialQuotientHom, AdjoinRoot.liftAlgHom_mk, mk_polynomialToOption]

/-- **Quotients by a distinguished monic polynomial.** Evaluation at `Y` identifies
`K⟨X⟩†[Y] ⧸ (ω)` with `K⟨X, Y⟩† ⧸ (ω)` for a distinguished monic polynomial `ω`. Its inverse
sends the class of a series to the class of its Weierstrass remainder. -/
noncomputable def polynomialQuotientEquiv
    (hω : PowerSeries.IsDistinguished 1 s (ω.map (toTate σ K).toRingHom : PowerSeries Tate))
    (hm : ω.IsMonicOfDegree s) :
    AdjoinRoot ω ≃ₐ[K] W' ⧸ Ideal.span {polynomialToOption ω} := by
  refine AlgEquiv.ofBijective (polynomialQuotientHom ω)
    ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [polynomialQuotientHom_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      polynomialToOption_dvd_iff hω hm] at hx
    exact AdjoinRoot.mk_eq_zero.mpr hx
  · -- Represent a class by the Weierstrass remainder of a series modulo `ω`.
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, r, -, rfl⟩ := exists_mul_add_polynomialToOption_eq hω hm f
    refine ⟨AdjoinRoot.mk ω r, ?_⟩
    rw [polynomialQuotientHom_mk, Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr ⟨-q, by ring⟩

/-- The quotient comparison sends the class of a polynomial to the class of its evaluation
at `Y`. -/
@[simp]
theorem polynomialQuotientEquiv_mk
    (hω : PowerSeries.IsDistinguished 1 s (ω.map (toTate σ K).toRingHom : PowerSeries Tate))
    (hm : ω.IsMonicOfDegree s) (p : Polynomial W) :
    polynomialQuotientEquiv hω hm (AdjoinRoot.mk ω p) =
      Ideal.Quotient.mk _ (polynomialToOption p) := by
  -- `rw [AlgEquiv.ofBijective_apply]` fails on the unfolded target, which is not type-correct
  -- at the transparency `rw` uses for instances, so the lemma is applied by `exact`.
  rw [polynomialQuotientEquiv]
  exact (AlgEquiv.ofBijective_apply _ _ _).trans (polynomialQuotientHom_mk p)

/-- A distinguished monic polynomial is prime in `K⟨X⟩†[Y]` iff it is prime in `K⟨X, Y⟩†`. -/
theorem prime_polynomialToOption_iff
    (hω : PowerSeries.IsDistinguished 1 s (ω.map (toTate σ K).toRingHom : PowerSeries Tate))
    (hm : ω.IsMonicOfDegree s) : Prime (polynomialToOption ω) ↔ Prime ω := by
  have hdvd := polynomialToOption_dvd_iff hω hm
  refine ⟨prime_of_prime_polynomialToOption hω hm, fun h ↦ ⟨fun h0 ↦ h.ne_zero
    (polynomialToOption_injective (by simp [h0])), fun hu ↦ h.not_isUnit ?_, fun a b hab ↦ ?_⟩⟩
  · -- A unit `polynomialToOption ω` divides `polynomialToOption 1`, so `ω` divides `1`.
    exact isUnit_of_dvd_one ((hdvd 1).mp (by simpa using hu.dvd))
  · -- Reduce `a` and `b` to polynomial remainders modulo `ω`.
    obtain ⟨qa, ra, -, rfl⟩ := exists_mul_add_polynomialToOption_eq hω hm a
    obtain ⟨qb, rb, -, rfl⟩ := exists_mul_add_polynomialToOption_eq hω hm b
    have hr : ω ∣ ra * rb := by
      rw [← hdvd, map_mul]
      have hexp : (qa * polynomialToOption ω + polynomialToOption ra) *
          (qb * polynomialToOption ω + polynomialToOption rb) = polynomialToOption ω *
            (qa * qb * polynomialToOption ω + qa * polynomialToOption rb +
              qb * polynomialToOption ra) + polynomialToOption ra * polynomialToOption rb := by
        ring
      rw [hexp] at hab
      exact (dvd_add_right (dvd_mul_right _ _)).mp hab
    rcases h.dvd_or_dvd hr with ha | hb
    · exact Or.inl ((dvd_add_right (dvd_mul_left _ qa)).mpr ((hdvd ra).mpr ha))
    · exact Or.inr ((dvd_add_right (dvd_mul_left _ qb)).mpr ((hdvd rb).mpr hb))

end Polynomial

section IntegralQuotient

/-- The statement of `surjective_mkₐ_comp_ofMvPolynomial` for the variables `σ`. -/
private abbrev PolynomialsSurject (σ : Type*) : Prop :=
  ∀ (I : Ideal (washnitzerAlgebra σ K)) [Algebra.IsIntegral K (washnitzerAlgebra σ K ⧸ I)],
    Function.Surjective ((Ideal.Quotient.mkₐ K I).comp (ofMvPolynomial σ K))

omit [CompleteSpace K] in
/-- If polynomials surject onto integral quotients in the variables `σ`, and the `K`-algebra map
`φ : K⟨X_σ⟩† → K⟨X_τ⟩†` renames polynomials along `g : σ → τ`, then the image under `φ` of every
`a ∈ K⟨X_σ⟩†` in an integral quotient of `K⟨X_τ⟩†` is the class of a polynomial. -/
private theorem mk_apply_mem_range_of_polynomialsSurject {σ τ : Type*}
    (h : PolynomialsSurject (K := K) σ)
    (φ : washnitzerAlgebra σ K →ₐ[K] washnitzerAlgebra τ K) (g : σ → τ)
    (hφ : ∀ p, φ (ofMvPolynomial σ K p) = ofMvPolynomial τ K (MvPolynomial.rename g p))
    (I : Ideal (washnitzerAlgebra τ K)) [Algebra.IsIntegral K (washnitzerAlgebra τ K ⧸ I)]
    (a : washnitzerAlgebra σ K) :
    Ideal.Quotient.mk I (φ a) ∈ ((Ideal.Quotient.mkₐ K I).comp (ofMvPolynomial τ K)).range := by
  let J := I.comap (φ : washnitzerAlgebra σ K →+* washnitzerAlgebra τ K)
  have : Algebra.IsIntegral K (washnitzerAlgebra σ K ⧸ J) :=
    Algebra.IsIntegral.of_injective (Ideal.quotientMapₐ I φ le_rfl) Ideal.quotientMap_injective
  obtain ⟨p, hp⟩ := h J (Ideal.Quotient.mk J a)
  refine ⟨MvPolynomial.rename g p, ?_⟩
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, J,
    Ideal.mem_comap, RingHom.coe_coe] at hp
  refine Ideal.Quotient.eq.mpr ?_
  rw [RingHom.coe_coe]
  rwa [map_sub, hφ] at hp

omit [CompleteSpace K] in
private theorem polynomialsSurject_of_equiv {σ τ : Type*} (e : σ ≃ τ)
    (h : PolynomialsSurject (K := K) σ) : PolynomialsSurject (K := K) τ := by
  intro I _ x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨p, hp⟩ := mk_apply_mem_range_of_polynomialsSurject h
    (renameAlgEquiv (R := K) e).toAlgHom e (renameAlgEquiv_ofMvPolynomial e) I
    ((renameAlgEquiv e).symm f)
  exact ⟨p, by simpa using hp⟩

omit [CompleteSpace K] in
private theorem polynomialsSurject_of_isEmpty {σ : Type*} [IsEmpty σ] :
    PolynomialsSurject (K := K) σ := by
  intro I _ x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨r, rfl⟩ := algebraMap_surjective (R := K) f
  exact ⟨algebraMap K _ r, by simp⟩

omit [CompleteSpace K] in
/-- A nonzero polynomial with coefficients in `K`, viewed in the separated variable `Y`, is
distinguished at the unit radius, with a unit coefficient in its distinguished degree. -/
private theorem exists_isDistinguished_polynomialToOption_map {Q : Polynomial K}
    (hQ : Q ≠ 0) : ∃ s : ℕ,
      PowerSeries.IsDistinguished 1 s (restrictedOptionEquiv
        (toTate _ K (polynomialToOption (Q.map (algebraMap K W)))) : PowerSeries Tate) ∧
      IsUnit (PowerSeries.coeff s (restrictedOptionEquiv
        (toTate _ K (polynomialToOption (Q.map (algebraMap K W)))) :
          PowerSeries Tate)) := by
  obtain ⟨s, hs⟩ := PowerSeries.exists_isDistinguished zero_lt_one
    (PowerSeries.isRestricted_polynomial Q) (by simpa [Polynomial.coe_eq_zero_iff] using hQ)
  have hmap : (restrictedOptionEquiv (toTate _ K (polynomialToOption
      (Q.map (algebraMap K W)))) : PowerSeries Tate) =
      PowerSeries.map (algebraMap K Tate) (Q : PowerSeries K) := by
    rw [restrictedOptionEquiv_toTate_polynomialToOption, Polynomial.map_map,
      ← Polynomial.polynomial_map_coe]
    congr 2
    exact (toTate σ K).comp_algebraMap
  rw [hmap]
  refine ⟨s, hs.map _ (norm_algebraMap_isRestrictedSubring (c := fun _ : σ ↦ (1 : ℝ))), ?_⟩
  rw [PowerSeries.coeff_map]
  exact (isUnit_iff_ne_zero.mpr hs.coeff_ne_zero).map _

omit [CompleteSpace K] in
/-- The minimal polynomial of `Y` modulo `I`, evaluated at `Y`, lies in `I`. -/
private theorem polynomialToOption_map_minpoly_mem (I : Ideal W') :
    polynomialToOption
      ((minpoly K (Ideal.Quotient.mk I (X (Option σ) K none))).map (algebraMap K W)) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, mk_polynomialToOption, Polynomial.eval₂_map,
    AlgHom.comp_algebraMap, ← Polynomial.aeval_def, minpoly.aeval]

/-- The inductive step: Weierstrass division by the minimal polynomial of `Y = X none`. -/
private theorem polynomialsSurject_option (ih : PolynomialsSurject (K := K) σ) :
    PolynomialsSurject (K := K) (Option σ) := by
  intro I _
  -- The minimal polynomial `Q` of `Y` modulo `I`, evaluated at `Y`, lies in `I`.
  set Q := minpoly K (Ideal.Quotient.mk I (X (Option σ) K none))
  have hQ0 : Q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  set ω : Polynomial W := Q.map (algebraMap K W)
  have hωI : polynomialToOption ω ∈ I := polynomialToOption_map_minpoly_mem I
  obtain ⟨s, hg, hu⟩ := exists_isDistinguished_polynomialToOption_map (σ := σ) hQ0
  -- The coefficients of a remainder have polynomial representatives modulo `I ∩ W`.
  let S := ((Ideal.Quotient.mkₐ K I).comp (ofMvPolynomial (Option σ) K)).range
  have hC (a : W) : Ideal.Quotient.mk I (optionC a) ∈ S :=
    mk_apply_mem_range_of_polynomialsSurject ih optionC some optionC_ofMvPolynomial I a
  have hY : Ideal.Quotient.mk I (X (Option σ) K none) ∈ S := ⟨MvPolynomial.X none, by simp⟩
  let ψ : Polynomial W →+* W' ⧸ I :=
    (Ideal.Quotient.mk I).comp polynomialToOption
  have hr (r : Polynomial W) : ψ r ∈ S := by
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [ψ.map_add]; exact S.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ψ.map_mul, ψ.map_pow]
      simp only [ψ, RingHom.comp_apply, polynomialToOption_C, polynomialToOption_X]
      exact S.mul_mem (hC a) (S.pow_mem hY n)
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, r, -, hf⟩ := exists_mul_add_eq_of_isDistinguished hg hu f
  have hfr : Ideal.Quotient.mk I f = ψ r := by
    rw [← hf, (Ideal.Quotient.mk I).map_add, (Ideal.Quotient.mk I).map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hωI, mul_zero, zero_add]
    rfl
  exact hfr ▸ (AlgHom.mem_range _).mp (hr r)

/-- **Polynomials surject onto integral quotients.** If a quotient of the Monsky–Washnitzer
algebra in finitely many variables is integral over `K`, for instance finite-dimensional, then
every class has a polynomial representative. -/
theorem surjective_mkₐ_comp_ofMvPolynomial {σ : Type*} [Finite σ]
    (I : Ideal (washnitzerAlgebra σ K)) [Algebra.IsIntegral K (washnitzerAlgebra σ K ⧸ I)] :
    Function.Surjective ((Ideal.Quotient.mkₐ K I).comp (ofMvPolynomial σ K)) :=
  Finite.induction_empty_option (P := PolynomialsSurject (K := K))
    polynomialsSurject_of_equiv polynomialsSurject_of_isEmpty polynomialsSurject_option σ I

/-- **Homomorphisms into integral algebras are determined by the variables.** Two `K`-algebra
homomorphisms from the Monsky–Washnitzer algebra in finitely many variables into a `K`-algebra
integral over `K`, for instance a finite-dimensional one, agree as soon as they agree on every
variable. No continuity is assumed. -/
theorem algHom_ext_of_isIntegral {σ : Type*} [Finite σ] {B : Type*} [CommRing B] [Algebra K B]
    [Algebra.IsIntegral K B] {φ ψ : washnitzerAlgebra σ K →ₐ[K] B}
    (h : ∀ i, φ (X σ K i) = ψ (X σ K i)) : φ = ψ := by
  -- Both maps factor through the quotient by `ker φ ∩ ker ψ`, which embeds in `B × B`; there
  -- every class has a polynomial representative, on which the two maps agree.
  set I := RingHom.ker (φ.prod ψ : washnitzerAlgebra σ K →+* B × B)
  have : Algebra.IsIntegral K (washnitzerAlgebra σ K ⧸ I) :=
    Algebra.IsIntegral.of_injective (Ideal.kerLiftAlg (φ.prod ψ)) (Ideal.kerLiftAlg_injective _)
  have hpoly : φ.comp (ofMvPolynomial σ K) = ψ.comp (ofMvPolynomial σ K) :=
    MvPolynomial.algHom_ext fun i ↦ by simpa using h i
  ext f
  obtain ⟨p, hp⟩ := surjective_mkₐ_comp_ofMvPolynomial I (Ideal.Quotient.mk I f)
  have hfp : (φ.prod ψ) (f - ofMvPolynomial σ K p) = 0 :=
    Ideal.Quotient.eq.mp (by simpa using hp.symm)
  simp only [map_sub, AlgHom.prod_apply, Prod.mk_sub_mk, Prod.mk_eq_zero, sub_eq_zero] at hfp
  rw [hfp.1, hfp.2]
  exact AlgHom.congr_fun hpoly p

/-- **Homomorphisms separated by integral maximal quotients are determined by the variables.** If
`R` is a noetherian `K`-algebra whose residue fields `R ⧸ m` at maximal ideals are integral over
`K`, then two `K`-algebra homomorphisms from the Monsky–Washnitzer algebra in finitely many
variables into `R` agreeing on every coordinate variable are equal. No continuity or norm on `R` is
assumed. -/
theorem algHom_ext_of_forall_isMaximal_isIntegral {σ : Type*} [Finite σ]
    {R : Type*} [CommRing R] [Algebra K R] [IsNoetherianRing R]
    (hint : ∀ (m : Ideal R) [m.IsMaximal], Algebra.IsIntegral K (R ⧸ m))
    {φ ψ : washnitzerAlgebra σ K →ₐ[K] R} (h : ∀ i, φ (X σ K i) = ψ (X σ K i)) :
    φ = ψ := by
  ext f
  suffices φ f - ψ f ∈ (⊥ : Ideal R) from sub_eq_zero.mp this
  rw [← Ideal.iInf_isMaximal_pow_eq_bot]
  simp only [Ideal.mem_iInf]
  intro m hm k _
  have : Algebra.IsIntegral K (R ⧸ m) := @hint m hm
  have : Algebra.IsIntegral K (R ⧸ m ^ k) :=
    ⟨fun y ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact isIntegral_quotient_pow_of_isIntegral_quotient (Algebra.IsIntegral.isIntegral _) k⟩
  let q := Ideal.Quotient.mkₐ K (m ^ k)
  have hq : q.comp φ = q.comp ψ := algHom_ext_of_isIntegral fun i ↦ by simp [h i]
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (by simpa [q, map_sub] using sub_eq_zero.mpr (AlgHom.congr_fun hq f))

end IntegralQuotient

end washnitzerAlgebra

end TauCeti.Dagger
