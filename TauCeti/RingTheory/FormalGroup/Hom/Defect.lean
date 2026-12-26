/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Hom.Basic
public import TauCeti.RingTheory.FormalGroup.NSMul.Basic
public import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Basic
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.FormalGroup.Obstruction
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Homomorphisms of formal group laws modulo a degree

Let `F` and `G` be formal group laws over a commutative ring `R`. The homomorphism defect
`Φ(X, Y) = g(F(X, Y)) - G(g(X), g(Y))` (`FormalGroup.homDefect`) of a power series `g` with zero
constant term vanishes exactly when `g` is a homomorphism from `F` to `G`. When `Φ` has order at
least `n`, the series `g` is a homomorphism up to terms of degree `n`. This file builds such
approximate homomorphisms degree by degree, following Lazard's proof that formal group laws over
a separably closed field are classified by their height.

Suppose that `F` and `G` are commutative and that `Φ` vanishes below degree `n`. Then the
degree-`n` part of `Φ` is `r C_n` for the Lazard cocycle `C_n = ((X + Y)ⁿ - Xⁿ - Yⁿ) / d_n`
(`FormalGroup.exists_homogeneousComponent_homDefect_eq_smul_lazardCocycle`).

* If `d_n` is a unit in `R`, replacing `g` by `g - r d_n⁻¹ Xⁿ` makes the defect vanish below
  degree `n + 1` (`FormalGroup.exists_succ_le_order_homDefect_sub_smul_X_pow`). This applies to
  every `n` that is not a power of `p` when `p = 0` in `R`.
* If `p` is a prime with `p = 0` in `R` and `n = pᵏ`, the coefficient `r` is the
  coefficient of `Xⁿ` in `[p]_G(g(X)) - g([p]_F(X))`
  (`FormalGroup.homogeneousComponent_homDefect_eq_smul_lazardCocycle`).
  For `g = X + ⋯`, if `[p]_F` and `[p]_G` have order at least `n` and the same coefficient of `Xⁿ`,
  then `r = 0` (`FormalGroup.succ_le_order_homDefect_of_coeff_nsmulSeries_eq`).

Starting from `g = X`, these two steps reach every degree below `N` when the `p`-series of `F`
and `G` have order at least `N`: then some `g = X + ⋯` is a homomorphism from `F` to `G` up to
terms of degree `N` (`FormalGroup.exists_le_order_homDefect_of_le_order_nsmulSeries`). If
`N = pʰ` and the `p`-series also have the same coefficient of `X^(pʰ)`, they reach degree `pʰ` as
well
(`FormalGroup.exists_le_order_homDefect_of_coeff_nsmulSeries_eq`). Over a field of
characteristic `p` this applies to two formal group laws of height `h` whose `p`-series have the
same leading coefficient. In the degrees `pᵏ` with `k > h` the obstruction no longer vanishes
automatically; over a separably closed field it is removed by solving an Artin–Schreier type
equation. Those degrees are not treated in this file.

## Main results

* `FormalGroup.le_order_homDefect_sub_smul_X_pow`,
  `FormalGroup.homogeneousComponent_homDefect_sub_smul_X_pow`: subtracting `c Xⁿ` from `g`
  subtracts `c ((X + Y)ⁿ - Xⁿ - Yⁿ)` from the degree-`n` part of the defect.
* `FormalGroup.exists_succ_le_order_homDefect_sub_smul_X_pow`: in a degree `n` with `d_n` a unit,
  the defect can be removed by subtracting a multiple of `Xⁿ`.
* `FormalGroup.succ_le_order_homDefect_of_coeff_nsmulSeries_eq`: in a degree `pᵏ` where both
  `p`-series have order at least `pᵏ` and the same coefficient of `X^(pᵏ)`, the defect of
  `g = X + ⋯` vanishes automatically.
* `FormalGroup.exists_le_order_homDefect_of_le_order_nsmulSeries`: commutative formal group laws
  whose `p`-series have order at least `N` are strictly isomorphic below degree `N`.
* `FormalGroup.exists_le_order_homDefect_of_coeff_nsmulSeries_eq`: commutative formal group laws
  whose `p`-series have order at least `pʰ` and the same coefficient of `X^(pʰ)` are strictly
  isomorphic up to degree `pʰ`.

## References

* M. Lazard, *Sur les groupes de Lie formels à un paramètre*, Bull. Soc. Math. France 83 (1955).
* A. Fröhlich, *Formal Groups*, Lecture Notes in Mathematics 74 (1968).
* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, Appendix A2.2.
-/

public section

namespace FormalGroup

open MvPowerSeries

variable {R : Type*} [CommRing R]

section Leading

variable {F G : FormalGroup R}

/-- If the homomorphism defect of `g` vanishes below degree `n`, so does that of `g - c Xⁿ`. -/
theorem le_order_homDefect_sub_smul_X_pow {n : ℕ} {g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) (hn : n ≤ (homDefect F G g).order) (c : R) :
    (n : ℕ∞) ≤ (homDefect F G (g - c • PowerSeries.X ^ n)).order := by
  rw [← sub_add_cancel (homDefect F G (g - c • PowerSeries.X ^ n)) (homDefect F G g)]
  refine le_order_add (le_order_homDefect_sub hg ?_) hn
  rw [sub_sub_cancel_left, PowerSeries.order_neg]
  exact PowerSeries.nat_le_order _ _ fun i hi ↦ by simp [PowerSeries.coeff_X_pow, hi.ne]

/-- **Correcting the leading defect.** For `n ≠ 0`, subtracting `c Xⁿ` from `g` subtracts
`c ((X + Y)ⁿ - Xⁿ - Yⁿ)` from the degree-`n` part of the homomorphism defect. -/
theorem homogeneousComponent_homDefect_sub_smul_X_pow {n : ℕ} (hn₀ : n ≠ 0)
    {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) (c : R) :
    homogeneousComponent n (homDefect F G (g - c • PowerSeries.X ^ n)) =
      homogeneousComponent n (homDefect F G g) -
        ((c • ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ n - MvPolynomial.X 0 ^ n -
          MvPolynomial.X 1 ^ n) : MvPolynomial (Fin 2) R) : MvPowerSeries (Fin 2) R) := by
  have h := homogeneousComponent_homDefect_add_sub (F := F) (G := G) hg hn₀ (-c)
  rw [neg_smul, ← sub_eq_add_neg, map_sub] at h
  rw [eq_add_of_sub_eq h, MvPolynomial.coe_smul, MvPolynomial.coe_smul, neg_smul, neg_add_eq_sub]

end Leading

section Step

variable {F G : FormalGroup R} [F.IsComm] [G.IsComm]

/-- **Correcting the defect in degrees with invertible `d_n`.** Let `F` and `G` be commutative and
let the homomorphism defect of `g` vanish below degree `n`. If `d_n = TauCeti.lazardGcd n` is a
unit in `R`, for instance if `n ≥ 2` is not a power of a prime `p` with `p = 0` in `R`, then for
some `c` the defect of `g - c Xⁿ` vanishes below degree `n + 1`. For `n < 2` this holds with
`c = 0`, by `FormalGroup.two_le_order_homDefect`. -/
theorem exists_succ_le_order_homDefect_sub_smul_X_pow {n : ℕ}
    (hd : IsUnit (TauCeti.lazardGcd n : R)) {g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) (hn : n ≤ (homDefect F G g).order) :
    ∃ c : R, ((n + 1 : ℕ) : ℕ∞) ≤ (homDefect F G (g - c • PowerSeries.X ^ n)).order := by
  obtain hn₂ | hn₂ := lt_or_ge n 2
  · exact ⟨0, by simpa using (Nat.cast_le.mpr hn₂).trans (F.two_le_order_homDefect G hg)⟩
  obtain ⟨r, hr⟩ := exists_homogeneousComponent_homDefect_eq_smul_lazardCocycle hg hn
  -- `r C_n = (r d_n⁻¹) ((X + Y)ⁿ - Xⁿ - Yⁿ)`
  have hc : r • TauCeti.lazardCocycle n R =
      (r * ↑hd.unit⁻¹) • ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ n - MvPolynomial.X 0 ^ n -
        MvPolynomial.X 1 ^ n : MvPolynomial (Fin 2) R) := by
    rw [← TauCeti.lazardGcd_nsmul_lazardCocycle (by omega), ← Nat.cast_smul_eq_nsmul R,
      smul_smul, mul_assoc, hd.val_inv_mul, mul_one]
  refine ⟨_, succ_le_order_of_homogeneousComponent_eq_zero
    (le_order_homDefect_sub_smul_X_pow hg hn (r * ↑hd.unit⁻¹)) ?_⟩
  rw [homogeneousComponent_homDefect_sub_smul_X_pow (by omega) hg, hr, hc, sub_self]

/-- **No defect in degree `pᵏ` when the `p`-series agree.** Let `F` and `G` be commutative and let
the homomorphism defect of `g = X + ⋯` vanish below degree `n = pᵏ`. If the `p`-series of
`F` and `G` both have order at least `n` and the same coefficient of `Xⁿ`, the defect of `g`
vanishes below degree `n + 1`. -/
theorem succ_le_order_homDefect_of_coeff_nsmulSeries_eq {p : ℕ} (hp : p.Prime) {k : ℕ}
    {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0)
    (hg₁ : PowerSeries.coeff 1 g = 1) (hn : ((p ^ k : ℕ) : ℕ∞) ≤ (homDefect F G g).order)
    (hF : ((p ^ k : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order)
    (hG : ((p ^ k : ℕ) : ℕ∞) ≤ (G.nsmulSeries p).order)
    (hFG : PowerSeries.coeff (p ^ k) (F.nsmulSeries p) =
      PowerSeries.coeff (p ^ k) (G.nsmulSeries p)) :
    ((p ^ k + 1 : ℕ) : ℕ∞) ≤ (homDefect F G g).order := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [pow_zero]
    exact F.two_le_order_homDefect G hg
  have hn₀ : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hn₂ : 2 ≤ p ^ k := Nat.one_lt_pow hk hp.one_lt
  -- `p` is the linear coefficient of `[p]_F`, which vanishes
  have hpR : (p : R) = 0 :=
    F.natCast_eq_zero_of_two_le_order_nsmulSeries ((Nat.cast_le.mpr hn₂).trans hF)
  -- since `g = X + ⋯`, the coefficients of `X^(pᵏ)` in `[p]_G(g(X))` and `g([p]_F(X))` are those
  -- of `[p]_G` and `[p]_F`
  have hG' := congrArg (MvPowerSeries.coeff (Finsupp.single () (p ^ k)))
    (PowerSeries.homogeneousComponent_subst_left_eq_C_mul_X_pow hG hg hg₁)
  have hF' := congrArg (MvPowerSeries.coeff (Finsupp.single () (p ^ k)))
    (PowerSeries.homogeneousComponent_subst_right_eq_C_mul_X_pow hn₀ hF hg₁)
  simp only [coeff_homogeneousComponent, Finsupp.degree_single, ↓reduceIte, coeff_C_mul,
    coeff_X_pow, mul_one, Algebra.algebraMap_self, RingHom.id_apply] at hG' hF'
  rw [← PowerSeries.coeff_def Finsupp.single_eq_same] at hG' hF'
  refine succ_le_order_of_homogeneousComponent_eq_zero hn ?_
  rw [homogeneousComponent_homDefect_eq_smul_lazardCocycle hg hp hpR hn, map_sub, hG', hF',
    hFG, sub_self, zero_smul, MvPolynomial.coe_zero]

/-- The inductive step: a normalised `g` whose homomorphism defect vanishes below a degree
`n ≤ N`, where both `p`-series have order at least `N`, can be modified in degree `n` so that
its defect vanishes below degree `n + 1`. The `p`-series need to have the same coefficient of
`X^N` only when `n = N`. -/
private theorem exists_succ_le_order_homDefect {p : ℕ} (hp : p.Prime) {N : ℕ}
    (hF : (N : ℕ∞) ≤ (F.nsmulSeries p).order) (hG : (N : ℕ∞) ≤ (G.nsmulSeries p).order)
    {n : ℕ} (hnN : n ≤ N)
    (hFG : n = N → PowerSeries.coeff N (F.nsmulSeries p) = PowerSeries.coeff N (G.nsmulSeries p))
    {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) (hg₁ : PowerSeries.coeff 1 g = 1)
    (hn : n ≤ (homDefect F G g).order) :
    ∃ g' : PowerSeries R, PowerSeries.constantCoeff g' = 0 ∧ PowerSeries.coeff 1 g' = 1 ∧
      ((n + 1 : ℕ) : ℕ∞) ≤ (homDefect F G g').order := by
  obtain hn₂ | hn₂ := lt_or_ge n 2
  · exact ⟨g, hg, hg₁, (Nat.cast_le.mpr hn₂).trans (F.two_le_order_homDefect G hg)⟩
  by_cases hpow : ∃ k, n = p ^ k
  · -- in degree `pᵏ < N` the defect vanishes, as both coefficients of `X^(pᵏ)` vanish
    obtain ⟨k, rfl⟩ := hpow
    have hle (f : PowerSeries R) (hf : (N : ℕ∞) ≤ f.order) : ((p ^ k : ℕ) : ℕ∞) ≤ f.order :=
      (Nat.cast_le.mpr hnN).trans hf
    have hcoeff : PowerSeries.coeff (p ^ k) (F.nsmulSeries p) =
        PowerSeries.coeff (p ^ k) (G.nsmulSeries p) := by
      rcases hnN.lt_or_eq with hlt | heq
      · have hlt' : ((p ^ k : ℕ) : ℕ∞) < (N : ℕ∞) := Nat.cast_lt.mpr hlt
        rw [PowerSeries.coeff_of_lt_order _ (hlt'.trans_le hF),
          PowerSeries.coeff_of_lt_order _ (hlt'.trans_le hG)]
      · rw [heq]
        exact hFG heq
    exact ⟨g, hg, hg₁, succ_le_order_homDefect_of_coeff_nsmulSeries_eq hp hg hg₁ hn
      (hle _ hF) (hle _ hG) hcoeff⟩
  · -- otherwise `d_n` is prime to `p`, and `p = 0` in `R`, so `d_n` is a unit
    have hpR : (p : R) = 0 :=
      F.natCast_eq_zero_of_two_le_order_nsmulSeries ((Nat.cast_le.mpr (hn₂.trans hnN)).trans hF)
    obtain ⟨c, hc⟩ := exists_succ_le_order_homDefect_sub_smul_X_pow
      (TauCeti.isUnit_lazardGcd hp hpR (by omega) hpow) hg hn
    exact ⟨g - c • PowerSeries.X ^ n, by simp [hg, show n ≠ 0 by omega],
      by simp [hg₁, PowerSeries.coeff_X_pow, show 1 ≠ n by omega], hc⟩

/-- **Formal group laws whose `p`-series vanish below degree `N` are strictly isomorphic below
degree `N`.** Let `p` be a prime and let `F` and `G` be commutative formal group laws over a
commutative ring `R` whose `p`-series both have order at least `N`. Then some power series
`g = X + ⋯` is a homomorphism from `F` to `G` up to terms of degree `N`:
`g(F(X, Y)) - G(g(X), g(Y))` has order at least `N`. -/
theorem exists_le_order_homDefect_of_le_order_nsmulSeries {p : ℕ} (hp : p.Prime) {N : ℕ}
    (hF : (N : ℕ∞) ≤ (F.nsmulSeries p).order) (hG : (N : ℕ∞) ≤ (G.nsmulSeries p).order) :
    ∃ g : PowerSeries R, PowerSeries.constantCoeff g = 0 ∧ PowerSeries.coeff 1 g = 1 ∧
      (N : ℕ∞) ≤ (homDefect F G g).order := by
  -- by induction on `m`, the defect can be made to vanish below each degree `m ≤ N`
  have key : ∀ m ≤ N, ∃ g : PowerSeries R, PowerSeries.constantCoeff g = 0 ∧
      PowerSeries.coeff 1 g = 1 ∧ (m : ℕ∞) ≤ (homDefect F G g).order := by
    intro m
    induction m with
    | zero => exact fun _ ↦ ⟨PowerSeries.X, PowerSeries.constantCoeff_X,
        PowerSeries.coeff_one_X, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨g, hg, hg₁, hgo⟩ := ih (by omega)
      exact exists_succ_le_order_homDefect hp hF hG (by omega) (by omega) hg hg₁ hgo
  exact key N le_rfl

/-- **Formal group laws with matching `p`-series are strictly isomorphic up to degree `pʰ`.**
Let `p` be a prime and let `F` and `G` be commutative formal group laws over a commutative ring
`R` whose `p`-series both have order at least `pʰ` and the same coefficient of `X^(pʰ)`. Then
some power series `g = X + ⋯` is a homomorphism from `F` to `G` up to terms of degree greater
than `pʰ`: `g(F(X, Y)) - G(g(X), g(Y))` has order at least `pʰ + 1`.

Over a field of characteristic `p`, this applies to two formal group laws of height `h` whose
`p`-series have the same leading coefficient. -/
theorem exists_le_order_homDefect_of_coeff_nsmulSeries_eq {p : ℕ} (hp : p.Prime) {h : ℕ}
    (hF : ((p ^ h : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order)
    (hG : ((p ^ h : ℕ) : ℕ∞) ≤ (G.nsmulSeries p).order)
    (hFG : PowerSeries.coeff (p ^ h) (F.nsmulSeries p) =
      PowerSeries.coeff (p ^ h) (G.nsmulSeries p)) :
    ∃ g : PowerSeries R, PowerSeries.constantCoeff g = 0 ∧ PowerSeries.coeff 1 g = 1 ∧
      ((p ^ h + 1 : ℕ) : ℕ∞) ≤ (homDefect F G g).order := by
  -- the defect vanishes below degree `pʰ`, and then in degree `pʰ` too, as the `p`-series agree
  obtain ⟨g, hg, hg₁, hgo⟩ := exists_le_order_homDefect_of_le_order_nsmulSeries hp hF hG
  exact exists_succ_le_order_homDefect hp hF hG le_rfl (fun _ ↦ hFG) hg hg₁ hgo

end Step

end FormalGroup
