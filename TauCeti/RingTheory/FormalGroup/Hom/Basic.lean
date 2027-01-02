/-
Copyright (c) 2026 Wenrong Zou and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FormalGroup.Basic
public import TauCeti.RingTheory.FormalGroup.AddInv
public import TauCeti.RingTheory.MvPowerSeries.Order
public import TauCeti.RingTheory.MvPowerSeries.Substitution
import Mathlib.Algebra.CharP.Lemmas
import TauCeti.RingTheory.FormalGroup.Point.Order
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Subst.Inv

/-!
# Homomorphisms and isomorphisms of formal group laws

A homomorphism is a power series with zero constant term carrying one formal group law to
another. Composition is substitution. An isomorphism carries a specified inverse homomorphism;
it is strict when its linear coefficient is one. These maps act on the native power-series
points, including points with nilpotent, not necessarily zero, constant coefficient.

The homomorphism defect `f(F(X, Y)) - G(f(X), f(Y))` (`FormalGroup.homDefect`) of a power series
`f` measures how far `f` is from a homomorphism: it vanishes exactly for homomorphisms
(`TauCeti.FormalGroupHom.homDefect_toPowerSeries`, `TauCeti.FormalGroupHom.ofHomDefectEqZero`).
At substitutable `x, y` the defect is `f(F(x, y)) - G(f(x), f(y))` (`FormalGroup.subst_homDefect`);
in particular it is `f(F(X, Y)) - G(f(X), f(Y))` (`FormalGroup.homDefect_eq_sub_subst_pair`).
The defect of `X` is the difference `F - G` (`FormalGroup.homDefect_X`), which vanishes below
degree `2` (`FormalGroup.two_le_order_homDefect_X`).
Towards the additive formal group law the defect is linear in `f`
(`FormalGroup.homDefect_𝔾ₐ_add`, `FormalGroup.homDefect_𝔾ₐ_sub`,
`FormalGroup.homDefect_𝔾ₐ_smul`), has constant coefficient `-f(0)`
(`FormalGroup.constantCoeff_homDefect_𝔾ₐ`), is the additivity defect
`f(F(x, y)) - f(x) - f(y)` at any substitutable `x, y` (`FormalGroup.subst_homDefect_𝔾ₐ`), and
vanishes to the order of `f` (`FormalGroup.le_order_homDefect_𝔾ₐ`). If `p` is a prime with
`p = 0` in `R`, the defect of `f ^ (p ^ m)` is the `p ^ m`-th power of the defect of `f`
(`FormalGroup.homDefect_𝔾ₐ_pow_prime_pow`).
Towards an arbitrary formal group law, the defect of a series with zero constant term vanishes
below degree `2` (`FormalGroup.two_le_order_homDefect`), the defects of two such series that
agree below degree `n` agree below degree `n` (`FormalGroup.le_order_homDefect_sub`), and
replacing `f` by `f + c Xⁿ` changes the defect in degree `n` by `c ((X + Y)ⁿ - Xⁿ - Yⁿ)`
(`FormalGroup.homogeneousComponent_homDefect_add_sub`).

Base change along a ring homomorphism `φ : R →+* S` applies `φ` to the coefficients of the
series, commuting with `FormalGroup.homDefect` (`FormalGroup.map_homDefect`):
`TauCeti.FormalGroupHom.map` and `TauCeti.FormalGroupIso.map` carry homomorphisms and
isomorphisms between `F` and `G` to ones between `F.map φ` and `G.map φ`, compatibly with
identities, composition, inverses and strictness. Base change along the identity ring
homomorphism does nothing, and successive base changes agree with base change along the composite.
Conversely, a series whose base changes along a jointly injective family of ring homomorphisms are
homomorphisms is a homomorphism (`TauCeti.FormalGroupHom.ofJointlyInjective`).
A homomorphism whose series becomes `X` after base change forces the two laws to have the same
base change (`TauCeti.FormalGroupHom.map_eq_map_of_map_sub_X_eq_zero`).
`TauCeti.FormalGroupIso.ofEq` identifies equal endpoint laws by the identity coordinate.

The bundles `TauCeti.FormalGroupHom`, `TauCeti.FormalGroupIso`, and
`TauCeti.FormalGroupIso.IsStrict` are adapted from Wenrong Zou's Mathlib PR #38213
(https://github.com/leanprover-community/mathlib4/pull/38213). The action on points here uses
Mathlib's native `FormalGroup.Point` carrier and formal substitution, not evaluation in an
arbitrary topological algebra.
-/

public section

open MvPowerSeries

namespace FormalGroup

variable {R : Type*} [CommRing R] (F G : FormalGroup R)

/-- The **homomorphism defect** `f(F(X, Y)) - G(f(X), f(Y))` of a power series `f` with respect to
formal group laws `F` and `G`. It vanishes exactly when `f` satisfies the homomorphism equation
(`FormalGroup.homDefect_eq_zero_iff`), and its order measures to which degree `f` is a
homomorphism from `F` to `G`. -/
noncomputable def homDefect (f : PowerSeries R) : MvPowerSeries (Fin 2) R :=
  PowerSeries.subst F.toPowerSeries f - subst (fun i ↦ f.toMvPowerSeries i) G.toPowerSeries

/-- Unfold the homomorphism defect. -/
theorem homDefect_def (f : PowerSeries R) :
    F.homDefect G f =
      PowerSeries.subst F.toPowerSeries f - subst (fun i ↦ f.toMvPowerSeries i) G.toPowerSeries :=
  (rfl)

/-- The homomorphism defect vanishes exactly when `f` satisfies the homomorphism equation. -/
theorem homDefect_eq_zero_iff {f : PowerSeries R} :
    F.homDefect G f = 0 ↔
      PowerSeries.subst F.toPowerSeries f = subst (fun i ↦ f.toMvPowerSeries i) G.toPowerSeries :=
  sub_eq_zero

/-- The homomorphism defect at substitutable `x, y` is `g(F(x, y)) - G(g(x), g(y))`. -/
theorem subst_homDefect {σ : Type*} {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0)
    {x y : MvPowerSeries σ R} (hx : PowerSeries.HasSubst x) (hy : PowerSeries.HasSubst y) :
    (homDefect F G g).subst ![x, y] = PowerSeries.subst (F.toPowerSeries.subst ![x, y]) g -
      G.toPowerSeries.subst ![PowerSeries.subst x g, PowerSeries.subst y g] := by
  have hxy := hasSubst_finTwo hx hy
  rw [homDefect_def, subst_sub hxy,
    subst_powerSeriesSubst hxy (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff),
    subst_comp_subst_apply (HasSubst.toMvPowerSeries hg) hxy]
  congr 2
  funext i
  rw [PowerSeries.subst_toMvPowerSeries hxy]
  fin_cases i <;> rfl

/-- The homomorphism defect of `X` is the difference `F - G` of the formal group laws. -/
@[simp]
theorem homDefect_X : F.homDefect G PowerSeries.X = F.toPowerSeries - G.toPowerSeries := by
  simp [homDefect_def, PowerSeries.subst_X (.of_constantCoeff_zero F.zero_constantCoeff),
    PowerSeries.toMvPowerSeries_X, subst_self]

/-- The homomorphism defect of `X`, the difference `F - G`, vanishes below degree `2`. -/
theorem two_le_order_homDefect_X : ((2 : ℕ) : ℕ∞) ≤ (F.homDefect G PowerSeries.X).order := by
  rw [homDefect_X, ← sub_sub_sub_cancel_right _ _ (X 0 + X 1)]
  exact le_order_sub (two_le_order_sub_X_add_X F.zero_constantCoeff F.lin_coeff_X F.lin_coeff_Y)
    (two_le_order_sub_X_add_X G.zero_constantCoeff G.lin_coeff_X G.lin_coeff_Y)

/-- The homomorphism defect towards the additive formal group law is the additivity defect
`f(F(X, Y)) - f(X) - f(Y)`. -/
theorem homDefect_𝔾ₐ {f : PowerSeries R} :
    F.homDefect 𝔾ₐ f = PowerSeries.subst F.toPowerSeries f - PowerSeries.subst (X 0) f -
      PowerSeries.subst (X 1) f := by
  rw [homDefect_def, 𝔾ₐ_toPowerSeries, ← MvPolynomial.coe_X, ← MvPolynomial.coe_X,
    ← MvPolynomial.coe_add, subst_coe]
  simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.coe_X,
    PowerSeries.toMvPowerSeries_eq_subst]
  ring

/-- The homomorphism defect towards the additive formal group law is additive in the series. -/
theorem homDefect_𝔾ₐ_sub {g h : PowerSeries R} :
    F.homDefect 𝔾ₐ (g - h) = F.homDefect 𝔾ₐ g - F.homDefect 𝔾ₐ h := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  rw [F.homDefect_𝔾ₐ, F.homDefect_𝔾ₐ, F.homDefect_𝔾ₐ]
  simp only [PowerSeries.subst_sub hF, PowerSeries.subst_sub (PowerSeries.HasSubst.X _)]
  ring

/-- The homomorphism defect towards the additive formal group law is additive in the series. -/
theorem homDefect_𝔾ₐ_add {g h : PowerSeries R} :
    F.homDefect 𝔾ₐ (g + h) = F.homDefect 𝔾ₐ g + F.homDefect 𝔾ₐ h := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  rw [F.homDefect_𝔾ₐ, F.homDefect_𝔾ₐ, F.homDefect_𝔾ₐ]
  simp only [PowerSeries.subst_add hF, PowerSeries.subst_add (PowerSeries.HasSubst.X _)]
  ring

/-- The homomorphism defect towards the additive formal group law commutes with scalars. -/
theorem homDefect_𝔾ₐ_smul (c : R) (g : PowerSeries R) :
    F.homDefect 𝔾ₐ (c • g) = c • F.homDefect 𝔾ₐ g := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  rw [F.homDefect_𝔾ₐ, F.homDefect_𝔾ₐ, PowerSeries.subst_smul hF,
    PowerSeries.subst_smul (PowerSeries.HasSubst.X _),
    PowerSeries.subst_smul (PowerSeries.HasSubst.X _), smul_sub, smul_sub]

/-- The homomorphism defect towards the additive formal group law, at substitutable `x, y`, is the
additivity defect `g(F(x, y)) - g(x) - g(y)`. Unlike `FormalGroup.subst_homDefect`, this needs no
hypothesis on the constant coefficient of `g`. -/
theorem subst_homDefect_𝔾ₐ {σ : Type*} (g : PowerSeries R) {x y : MvPowerSeries σ R}
    (hx : PowerSeries.HasSubst x) (hy : PowerSeries.HasSubst y) :
    (F.homDefect 𝔾ₐ g).subst ![x, y] = PowerSeries.subst (F.toPowerSeries.subst ![x, y]) g -
      PowerSeries.subst x g - PowerSeries.subst y g := by
  have hxy := hasSubst_finTwo hx hy
  rw [homDefect_𝔾ₐ, subst_sub hxy, subst_sub hxy,
    subst_powerSeriesSubst hxy (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff),
    subst_powerSeriesSubst hxy (PowerSeries.HasSubst.X 0),
    subst_powerSeriesSubst hxy (PowerSeries.HasSubst.X 1), subst_X hxy, subst_X hxy,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The constant coefficient of the homomorphism defect `g(F(X, Y)) - g(X) - g(Y)` towards the
additive formal group law is `-g(0)`. -/
@[simp]
theorem constantCoeff_homDefect_𝔾ₐ (g : PowerSeries R) :
    constantCoeff (F.homDefect 𝔾ₐ g) = -PowerSeries.constantCoeff g := by
  rw [homDefect_𝔾ₐ, map_sub, map_sub,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero F.zero_constantCoeff,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_X 0),
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_X 1)]
  simp

/-- **Frobenius on homomorphism defects.** If `p` is a prime with `p = 0` in `R`, the homomorphism
defect of `g ^ (p ^ m)` towards the additive formal group law is the `p ^ m`-th power of that of
`g`, since `x ↦ x ^ (p ^ m)` is additive. -/
theorem homDefect_𝔾ₐ_pow_prime_pow {p : ℕ} (hp : p.Prime) (hpR : (p : R) = 0)
    (g : PowerSeries R) (m : ℕ) : F.homDefect 𝔾ₐ (g ^ p ^ m) = F.homDefect 𝔾ₐ g ^ p ^ m := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  have hpS : (p : MvPowerSeries (Fin 2) R) = 0 := by
    rw [← map_natCast (MvPowerSeries.C (σ := Fin 2) (R := R)), hpR, map_zero]
  have hfrob (x y : MvPowerSeries (Fin 2) R) : (x + y) ^ p ^ m = x ^ p ^ m + y ^ p ^ m := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp x y m
    rw [hr, hpS]
    ring
  rw [homDefect_𝔾ₐ, homDefect_𝔾ₐ, PowerSeries.subst_pow hF,
    PowerSeries.subst_pow (PowerSeries.HasSubst.X _),
    PowerSeries.subst_pow (PowerSeries.HasSubst.X _)]
  set a := PowerSeries.subst F.toPowerSeries g
  set b := PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) g
  set c := PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) g
  have ha : a ^ p ^ m = (a - b - c) ^ p ^ m + b ^ p ^ m + c ^ p ^ m := by
    rw [← hfrob, ← hfrob]
    congr 1
    ring
  rw [ha]
  ring

/-- The homomorphism defect of `g` towards the additive formal group law vanishes to the order
of `g`. -/
theorem le_order_homDefect_𝔾ₐ {g : PowerSeries R} {n : ℕ} (hg : n ≤ g.order) :
    (n : ℕ∞) ≤ (F.homDefect 𝔾ₐ g).order := by
  have h {x : MvPowerSeries (Fin 2) R} (hx : constantCoeff x = 0) :
      (n : ℕ∞) ≤ (PowerSeries.subst x g).order :=
    hg.trans (PowerSeries.le_order_subst_left hx)
  rw [F.homDefect_𝔾ₐ]
  exact le_order_sub (le_order_sub (h F.zero_constantCoeff) (h (constantCoeff_X 0)))
    (h (constantCoeff_X 1))

section HomDefect

/-- The homomorphism defect of `f`, with `G` evaluated at the pair `(f(X), f(Y))`. -/
theorem homDefect_eq_sub_subst_pair (f : PowerSeries R) :
    F.homDefect G f = PowerSeries.subst F.toPowerSeries f -
      G.toPowerSeries.subst ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) f,
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) f] := by
  rw [homDefect_def]
  congr 2
  funext i
  fin_cases i <;> simp [PowerSeries.toMvPowerSeries_eq_subst]

/-- The homomorphism defect of a series without constant term vanishes below degree `2`: the linear
parts of `f(F(X, Y))` and `G(f(X), f(Y))` are both `f'(0) (X + Y)`. -/
theorem two_le_order_homDefect {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0) :
    ((2 : ℕ) : ℕ∞) ≤ (F.homDefect G f).order := by
  have hX (i : Fin 2) : constantCoeff (PowerSeries.subst (X i : MvPowerSeries (Fin 2) R) f) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) f hf
  -- towards `𝔾ₐ` the defect is linear in `f`, and `f` is `f'(0) X` up to terms of degree `2`
  have hf₂ : ((2 : ℕ) : ℕ∞) ≤ (f - PowerSeries.coeff 1 f • PowerSeries.X).order :=
    PowerSeries.nat_le_order _ _ fun i hi ↦ by interval_cases i <;> simp [hf]
  have hF : ((2 : ℕ) : ℕ∞) ≤ (F.homDefect 𝔾ₐ f).order := by
    rw [← sub_add_cancel f (PowerSeries.coeff 1 f • PowerSeries.X), homDefect_𝔾ₐ_add,
      homDefect_𝔾ₐ_smul]
    exact le_order_add (F.le_order_homDefect_𝔾ₐ hf₂)
      ((F.two_le_order_homDefect_X 𝔾ₐ).trans le_order_smul)
  -- and `G(f(X), f(Y))` is `f(X) + f(Y)` up to terms of degree `2`
  have hG := G.le_order_subst_sub_sub one_ne_zero
    (by simpa using one_le_order_iff_constCoeff_eq_zero.mpr (hX 0)) (hX 1)
  convert le_order_sub hF hG using 2
  rw [homDefect_𝔾ₐ, homDefect_eq_sub_subst_pair]
  ring

variable {F G}

/-- The homomorphism defect of zero vanishes. -/
@[simp]
theorem homDefect_zero : F.homDefect G 0 = 0 := by
  have h₀ : ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) (0 : PowerSeries R),
      PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) (0 : PowerSeries R)] = 0 := by
    funext i
    fin_cases i <;> simp [PowerSeries.subst_zero]
  rw [homDefect_eq_sub_subst_pair, PowerSeries.subst_zero, h₀,
    MvPowerSeries.subst_zero_of_constantCoeff_zero G.zero_constantCoeff, sub_zero]

variable (G) in
/-- The coefficients of `G(x, z) - G(y, w)` in degrees at most `n` are those of
`(x - y) + (z - w)`, when `x - y` and `z - w` have order at least `n`. -/
theorem coeff_subst_sub_subst_of_degree_le {τ : Type*} {x y z w : MvPowerSeries τ R}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) (hz : constantCoeff z = 0)
    (hw : constantCoeff w = 0) {n : ℕ} (hxy : (n : ℕ∞) ≤ (x - y).order)
    (hzw : (n : ℕ∞) ≤ (z - w).order) {e : τ →₀ ℕ} (he : e.degree ≤ n) :
    coeff e (G.toPowerSeries.subst ![x, z] - G.toPowerSeries.subst ![y, w]) =
      coeff e (x - y) + coeff e (z - w) := by
  have ha₀ : ∀ i, constantCoeff (![x, z] i) = 0 := fun i ↦ by fin_cases i; exacts [hx, hz]
  have hb₀ : ∀ i, constantCoeff (![y, w] i) = 0 := fun i ↦ by fin_cases i; exacts [hy, hw]
  rw [MvPowerSeries.coeff_subst_sub_subst_of_degree_le _ ha₀ hb₀
    (fun i ↦ by fin_cases i; exacts [hxy, hzw]) he,
    Fin.sum_univ_two, G.lin_coeff_X, G.lin_coeff_Y, one_smul, one_smul]
  rfl

variable (G) in
/-- The degree-`n` part of `G(x, z) - G(y, w)` is that of `(x - y) + (z - w)`, when `x - y` and
`z - w` have order at least `n`. -/
theorem homogeneousComponent_subst_sub_subst {τ : Type*} {x y z w : MvPowerSeries τ R}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) (hz : constantCoeff z = 0)
    (hw : constantCoeff w = 0) {n : ℕ} (hxy : (n : ℕ∞) ≤ (x - y).order)
    (hzw : (n : ℕ∞) ≤ (z - w).order) :
    homogeneousComponent n (G.toPowerSeries.subst ![x, z] - G.toPowerSeries.subst ![y, w]) =
      homogeneousComponent n (x - y) + homogeneousComponent n (z - w) := by
  ext e
  simp only [map_add, coeff_homogeneousComponent]
  split_ifs with he
  · exact G.coeff_subst_sub_subst_of_degree_le hx hy hz hw hxy hzw he.le
  · rw [_root_.add_zero]

/-- The homomorphism defects of two series agreeing below degree `n` agree below degree `n`. -/
theorem le_order_homDefect_sub {f g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0)
    {n : ℕ} (hfg : (n : ℕ∞) ≤ (f - g).order) :
    (n : ℕ∞) ≤ (F.homDefect G f - F.homDefect G g).order := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hf : PowerSeries.constantCoeff f = 0 := by
    have h := PowerSeries.one_le_order_iff_constCoeff_eq_zero.1
      ((by exact_mod_cast hn : (1 : ℕ∞) ≤ n).trans hfg)
    rwa [map_sub, hg, sub_zero] at h
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  have hX (i : Fin 2) : (n : ℕ∞) ≤ (PowerSeries.subst (X i : MvPowerSeries (Fin 2) R) f -
      PowerSeries.subst (X i) g).order := by
    rw [← PowerSeries.subst_sub (PowerSeries.HasSubst.X i)]
    exact hfg.trans (PowerSeries.le_order_subst_left (constantCoeff_X i))
  have hf₀ (i : Fin 2) : constantCoeff (![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) f,
      PowerSeries.subst (X 1) f] i) = 0 := by
    fin_cases i <;> exact PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X _) f hf
  have hg₀ (i : Fin 2) : constantCoeff (![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) g,
      PowerSeries.subst (X 1) g] i) = 0 := by
    fin_cases i <;> exact PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X _) g hg
  have hG := le_order_subst_sub_subst (H := G.toPowerSeries) (k := 1)
    (one_le_order_iff_constCoeff_eq_zero.mpr G.zero_constantCoeff)
    (hasSubst_of_constantCoeff_zero hf₀) (hasSubst_of_constantCoeff_zero hg₀) hf₀ hg₀
    (n := n) (fun i ↦ by fin_cases i; exacts [hX 0, hX 1])
  rw [Nat.add_sub_cancel] at hG
  have h : F.homDefect G f - F.homDefect G g = PowerSeries.subst F.toPowerSeries (f - g) -
      (G.toPowerSeries.subst ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) f,
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) f] -
      G.toPowerSeries.subst ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) g,
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) g]) := by
    rw [homDefect_eq_sub_subst_pair, homDefect_eq_sub_subst_pair, PowerSeries.subst_sub hF]
    ring
  rw [h]
  exact le_order_sub (hfg.trans (PowerSeries.le_order_subst_left F.zero_constantCoeff)) hG

/-- The lowest-degree part of the change of the homomorphism defect under `f ↦ f + c Xⁿ` is
`c ((X + Y)ⁿ - Xⁿ - Yⁿ)`. -/
theorem homogeneousComponent_homDefect_add_sub {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) {n : ℕ} (hn : n ≠ 0) (c : R) :
    homogeneousComponent n (F.homDefect G (f + c • PowerSeries.X ^ n) - F.homDefect G f) =
      ((c • ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ n - MvPolynomial.X 0 ^ n -
        MvPolynomial.X 1 ^ n) : MvPolynomial (Fin 2) R) : MvPowerSeries (Fin 2) R) := by
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff
  have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
  set g : PowerSeries R := c • PowerSeries.X ^ n
  have hg₀ : PowerSeries.constantCoeff g = 0 := by simp [g, hn]
  have hfg₀ : PowerSeries.constantCoeff (f + g) = 0 := by rw [map_add, hf, hg₀, _root_.add_zero]
  have hgn : (n : ℕ∞) ≤ g.order :=
    PowerSeries.nat_le_order _ _ fun i hi ↦ by simp [g, PowerSeries.coeff_X_pow, hi.ne]
  -- the degree-`n` part of `g(X)` and `g(F(X, Y))`
  have hgX (x : MvPowerSeries (Fin 2) R) (hx₀ : constantCoeff x = 0) :
      homogeneousComponent n (PowerSeries.subst x g) = C c * homogeneousComponent 1 x ^ n := by
    rw [PowerSeries.homogeneousComponent_subst_of_le_order hx₀ hgn]
    simp [g, PowerSeries.coeff_X_pow]
  have hdiff (i : Fin 2) : PowerSeries.subst (X i : MvPowerSeries (Fin 2) R) (f + g) -
      PowerSeries.subst (X i) f = PowerSeries.subst (X i) g := by
    rw [PowerSeries.subst_add (hX i), add_sub_cancel_left]
  have hfX (i : Fin 2) :=
    PowerSeries.constantCoeff_subst_eq_zero (S := R) (constantCoeff_X (R := R) i) _ hf
  have hfgX (i : Fin 2) :=
    PowerSeries.constantCoeff_subst_eq_zero (S := R) (constantCoeff_X (R := R) i) _ hfg₀
  have hgX' (i : Fin 2) : (n : ℕ∞) ≤ (PowerSeries.subst (X i : MvPowerSeries (Fin 2) R) (f + g) -
      PowerSeries.subst (X i) f).order := by
    rw [hdiff]
    exact hgn.trans (PowerSeries.le_order_subst_left (constantCoeff_X _))
  have hG := G.homogeneousComponent_subst_sub_subst (hfgX 0) (hfX 0) (hfgX 1) (hfX 1)
    (hgX' 0) (hgX' 1)
  have h : F.homDefect G (f + g) - F.homDefect G f = PowerSeries.subst F.toPowerSeries g -
      (G.toPowerSeries.subst ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) (f + g),
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) (f + g)] -
      G.toPowerSeries.subst ![PowerSeries.subst (X 0 : MvPowerSeries (Fin 2) R) f,
        PowerSeries.subst (X 1 : MvPowerSeries (Fin 2) R) f]) := by
    rw [homDefect_eq_sub_subst_pair, homDefect_eq_sub_subst_pair, PowerSeries.subst_add hF]
    ring
  rw [h, map_sub, hG, hdiff, hdiff]
  rw [hgX _ F.zero_constantCoeff, hgX _ (constantCoeff_X 0), hgX _ (constantCoeff_X 1),
    homogeneousComponent_one_eq_X_add_X F.lin_coeff_X F.lin_coeff_Y, homogeneousComponent_one_X,
    homogeneousComponent_one_X, MvPolynomial.smul_eq_C_mul,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp only [map_mul, map_sub, map_pow, map_add, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X, MvPolynomial.coe_C]
  ring

end HomDefect

end FormalGroup

namespace TauCeti

variable {R : Type*} [CommRing R] {F G H K : FormalGroup R}

/-- A homomorphism of formal group laws is a series `f` with zero constant term such that
`f(F(X,Y)) = G(f(X),f(Y))`. -/
@[ext]
structure FormalGroupHom (F G : FormalGroup R) where
  /-- The underlying one-variable series. -/
  toPowerSeries : PowerSeries R
  /-- The homomorphism sends the origin to the origin. -/
  zero_constantCoeff : toPowerSeries.constantCoeff = 0
  /-- Compatibility with the formal group laws. -/
  hom : PowerSeries.subst F.toPowerSeries toPowerSeries =
    subst (fun i => toPowerSeries.toMvPowerSeries i) G.toPowerSeries

namespace FormalGroupHom

/-- Transport a homomorphism along an equality of source formal groups. -/
def ofSourceEq {F' : FormalGroup R} (e : F = F') (f : FormalGroupHom F G) :
    FormalGroupHom F' G := e ▸ f

@[simp]
theorem ofSourceEq_toPowerSeries {F' : FormalGroup R} (e : F = F')
    (f : FormalGroupHom F G) : (ofSourceEq e f).toPowerSeries = f.toPowerSeries := by
  subst F'
  rfl

/-- The series of a formal group homomorphism can be substituted. -/
theorem hasSubst (f : FormalGroupHom F G) : PowerSeries.HasSubst f.toPowerSeries :=
  .of_constantCoeff_zero' f.zero_constantCoeff

/-- The homomorphism equation after substituting any admissible coordinate family. -/
theorem hom_subst (f : FormalGroupHom F G) {σ : Type*}
    {a : Fin 2 → MvPowerSeries σ R} (ha : HasSubst a) :
    PowerSeries.subst (subst a F.toPowerSeries) f.toPowerSeries =
      subst (fun i => PowerSeries.subst (a i) f.toPowerSeries) G.toPowerSeries := by
  have h := congrArg (subst a) f.hom
  rw [subst_powerSeriesSubst ha (.of_constantCoeff_zero F.zero_constantCoeff),
    subst_comp_subst_apply (.toMvPowerSeries f.zero_constantCoeff) ha] at h
  simpa only [PowerSeries.subst_toMvPowerSeries ha] using h

/-- The homomorphism equation into the additive formal group is the additivity equation. -/
theorem hom_additive_iff {g : PowerSeries R} :
    (PowerSeries.subst F.toPowerSeries g =
      subst (fun i => g.toMvPowerSeries i) (FormalGroup.𝔾ₐ (R := R)).toPowerSeries) ↔
    PowerSeries.subst F.toPowerSeries g =
      PowerSeries.subst (X 0) g + PowerSeries.subst (X 1) g := by
  rw [FormalGroup.𝔾ₐ_toPowerSeries, ← MvPolynomial.coe_X, ← MvPolynomial.coe_X,
    ← MvPolynomial.coe_add, subst_coe]
  simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.coe_X,
    PowerSeries.toMvPowerSeries_eq_subst]

/-- A power series that is additive along a formal group law has zero constant coefficient:
evaluating the additivity equation at the origin gives `g(0) = g(0) + g(0)`. -/
theorem constantCoeff_eq_zero_of_additive {g : PowerSeries R}
    (h : PowerSeries.subst F.toPowerSeries g =
      PowerSeries.subst (X 0) g + PowerSeries.subst (X 1) g) :
    PowerSeries.constantCoeff g = 0 := by
  have := congrArg MvPowerSeries.constantCoeff h
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero F.zero_constantCoeff, map_add,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp),
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp)] at this
  exact left_eq_add.mp this

/-- A homomorphism of formal group laws has zero homomorphism defect. -/
@[simp]
theorem homDefect_toPowerSeries (f : FormalGroupHom F G) : F.homDefect G f.toPowerSeries = 0 :=
  (FormalGroup.homDefect_eq_zero_iff F G).mpr f.hom

/-- A power series without constant term whose homomorphism defect vanishes, as a homomorphism of
formal group laws. -/
def ofHomDefectEqZero {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 0)
    (h : F.homDefect G f = 0) : FormalGroupHom F G where
  toPowerSeries := f
  zero_constantCoeff := hf
  hom := (FormalGroup.homDefect_eq_zero_iff F G).mp h

@[simp]
theorem ofHomDefectEqZero_toPowerSeries {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (h : F.homDefect G f = 0) :
    (ofHomDefectEqZero hf h).toPowerSeries = f := (rfl)

/-- A substitution inverse of a formal group homomorphism is a homomorphism. -/
noncomputable def ofInverse (f : FormalGroupHom F G) (g : PowerSeries R)
    (hg : g.constantCoeff = 0)
    (hfg : PowerSeries.subst g f.toPowerSeries = PowerSeries.X)
    (hgf : PowerSeries.subst f.toPowerSeries g = PowerSeries.X) : FormalGroupHom G F where
  toPowerSeries := g
  zero_constantCoeff := hg
  hom := by
    have hE := MvPowerSeries.HasSubst.toMvPowerSeries (σ := Fin 2) hg
    have hcoords (i : Fin 2) : PowerSeries.subst (g.toMvPowerSeries i) f.toPowerSeries =
        X i := by
      rw [PowerSeries.toMvPowerSeries_eq_subst,
        ← PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hg)
          (PowerSeries.HasSubst.X i), hfg, PowerSeries.subst_X (PowerSeries.HasSubst.X i)]
    have hF : PowerSeries.HasSubst (subst (fun i : Fin 2 => g.toMvPowerSeries i)
        F.toPowerSeries) := IsNilpotent_subst hE (F.zero_constantCoeff ▸ IsNilpotent.zero)
    have h := congrArg (fun a => PowerSeries.subst a g) (f.hom_subst hE)
    rw [← PowerSeries.subst_comp_subst_apply f.hasSubst hF, hgf,
      PowerSeries.subst_X hF] at h
    simpa only [hcoords, subst_self, id_eq] using h.symm

@[simp]
theorem ofInverse_toPowerSeries (f : FormalGroupHom F G) (g : PowerSeries R)
    (hg : g.constantCoeff = 0) (hfg : PowerSeries.subst g f.toPowerSeries = PowerSeries.X)
    (hgf : PowerSeries.subst f.toPowerSeries g = PowerSeries.X) :
    (f.ofInverse g hg hfg hgf).toPowerSeries = g := (rfl)

/-- The identity homomorphism has underlying series `X`. -/
noncomputable def id (F : FormalGroup R) : FormalGroupHom F F where
  toPowerSeries := PowerSeries.X
  zero_constantCoeff := PowerSeries.constantCoeff_X
  hom := by
    simp [PowerSeries.subst_X (.of_constantCoeff_zero F.zero_constantCoeff),
      PowerSeries.toMvPowerSeries_X, subst_self]

@[simp]
theorem id_toPowerSeries (F : FormalGroup R) : (id F).toPowerSeries = PowerSeries.X := (rfl)

/-- Composition of formal group homomorphisms, with the outer map first. -/
noncomputable def comp (g : FormalGroupHom G H) (f : FormalGroupHom F G) :
    FormalGroupHom F H where
  toPowerSeries := PowerSeries.subst f.toPowerSeries g.toPowerSeries
  zero_constantCoeff := PowerSeries.constantCoeff_subst_eq_zero f.zero_constantCoeff _
    g.zero_constantCoeff
  hom := by
    rw [PowerSeries.subst_comp_subst_apply f.hasSubst
      (.of_constantCoeff_zero F.zero_constantCoeff), f.hom]
    have hf := MvPowerSeries.HasSubst.toMvPowerSeries (σ := Fin 2) f.zero_constantCoeff
    have h := g.hom_subst hf
    rw [h]
    congr 1
    funext i
    simp only [PowerSeries.toMvPowerSeries_eq_subst,
      PowerSeries.subst_comp_subst_apply f.hasSubst (PowerSeries.HasSubst.X i)]

@[simp]
theorem comp_toPowerSeries (g : FormalGroupHom G H) (f : FormalGroupHom F G) :
    (g.comp f).toPowerSeries = PowerSeries.subst f.toPowerSeries g.toPowerSeries := (rfl)

@[simp]
theorem id_comp (f : FormalGroupHom F G) : (id G).comp f = f := by
  ext
  simp [PowerSeries.subst_X f.hasSubst]

@[simp]
theorem comp_id (f : FormalGroupHom F G) : f.comp (id F) = f := by
  ext
  simp [PowerSeries.X_subst]

/-- Composition of formal group homomorphisms is associative. -/
theorem comp_assoc (h : FormalGroupHom H K) (g : FormalGroupHom G H)
    (f : FormalGroupHom F G) : (h.comp g).comp f = h.comp (g.comp f) := by
  ext
  simp only [comp_toPowerSeries, PowerSeries.subst_comp_subst_apply g.hasSubst f.hasSubst]

/-- A left substitution inverse and a right substitution inverse of the same homomorphism agree. -/
theorem eq_of_subst_eq_X (f : FormalGroupHom F G) (g g' : FormalGroupHom G F)
    (hgf : PowerSeries.subst f.toPowerSeries g.toPowerSeries = PowerSeries.X)
    (hfg' : PowerSeries.subst g'.toPowerSeries f.toPowerSeries = PowerSeries.X) : g = g' := by
  apply FormalGroupHom.ext
  calc
    g.toPowerSeries = PowerSeries.subst
        (PowerSeries.subst g'.toPowerSeries f.toPowerSeries) g.toPowerSeries := by
      rw [hfg', PowerSeries.X_subst]
    _ = PowerSeries.subst g'.toPowerSeries
        (PowerSeries.subst f.toPowerSeries g.toPowerSeries) :=
      (PowerSeries.subst_comp_subst_apply f.hasSubst g'.hasSubst _).symm
    _ = g'.toPowerSeries := by rw [hgf, PowerSeries.subst_X g'.hasSubst]

/-- Linear coefficients multiply under composition. -/
theorem coeff_one_comp (g : FormalGroupHom G H) (f : FormalGroupHom F G) :
    PowerSeries.coeff 1 (g.comp f).toPowerSeries =
      PowerSeries.coeff 1 g.toPowerSeries * PowerSeries.coeff 1 f.toPowerSeries := by
  simp only [comp_toPowerSeries, PowerSeries.coeff_one_subst f.zero_constantCoeff,
    Algebra.algebraMap_self_apply]

/-- Apply a homomorphism to a native formal power-series point by substitution. -/
noncomputable def applyPoint (f : FormalGroupHom F G) {σ : Type*} (x : F.Point σ) : G.Point σ :=
  ⟨PowerSeries.subst x.val f.toPowerSeries, by
    simpa only [PowerSeries.coe_substAlgHom] using f.hasSubst.comp x.prop⟩

@[simp]
theorem applyPoint_val (f : FormalGroupHom F G) {σ : Type*} (x : F.Point σ) :
    (f.applyPoint x).val = PowerSeries.subst x.val f.toPowerSeries := (rfl)

/-- Applying `f` to the tautological point `X` of `F` gives the series of `f`. -/
theorem val_applyPoint_tautologicalPoint (f : FormalGroupHom F G) :
    (f.applyPoint F.tautologicalPoint).val = f.toPowerSeries := by
  rw [applyPoint_val, FormalGroup.val_tautologicalPoint, PowerSeries.X_subst]

@[simp]
theorem applyPoint_zero (f : FormalGroupHom F G) {σ : Type*} :
    f.applyPoint (0 : F.Point σ) = 0 := by
  apply Subtype.ext
  simp [PowerSeries.subst_zero_of_constantCoeff_zero f.zero_constantCoeff]

@[simp]
theorem applyPoint_add (f : FormalGroupHom F G) {σ : Type*} (x y : F.Point σ) :
    f.applyPoint (x + y) = f.applyPoint x + f.applyPoint y := by
  apply Subtype.ext
  have hxy : HasSubst ![x.val, y.val] := hasSubst_of_constantCoeff_nilpotent fun i => by
    fin_cases i
    · exact x.prop
    · exact y.prop
  simp only [applyPoint_val, FormalGroup.add_apply]
  convert f.hom_subst hxy using 2
  funext i
  fin_cases i <;> simp

/-- The induced additive map on native power-series points. -/
noncomputable def toAddMonoidHom (f : FormalGroupHom F G) (σ : Type*) :
    F.Point σ →+ G.Point σ where
  toFun := f.applyPoint
  map_zero' := f.applyPoint_zero
  map_add' := f.applyPoint_add

@[simp]
theorem toAddMonoidHom_apply (f : FormalGroupHom F G) {σ : Type*} (x : F.Point σ) :
    f.toAddMonoidHom σ x = f.applyPoint x := (rfl)

@[simp]
theorem id_applyPoint {σ : Type*} (x : F.Point σ) : (id F).applyPoint x = x := by
  apply Subtype.ext
  simp [PowerSeries.subst_X x.prop]

@[simp]
theorem comp_applyPoint (g : FormalGroupHom G H) (f : FormalGroupHom F G) {σ : Type*}
    (x : F.Point σ) : (g.comp f).applyPoint x = g.applyPoint (f.applyPoint x) := by
  apply Subtype.ext
  simp only [applyPoint_val, comp_toPowerSeries,
    PowerSeries.subst_comp_subst_apply f.hasSubst x.prop]

end FormalGroupHom

/-- An isomorphism of formal group laws with specified mutually inverse homomorphisms.
The inverse laws are equations of substitution operators on one-variable power series. -/
structure FormalGroupIso (F G : FormalGroup R) where
  /-- The forward homomorphism. -/
  toHom : FormalGroupHom F G
  /-- The inverse homomorphism. -/
  invHom : FormalGroupHom G F
  /-- Substitution by the forward series followed by the inverse is the identity. -/
  left_inv : PowerSeries.subst invHom.toPowerSeries ∘ PowerSeries.subst toHom.toPowerSeries =
    _root_.id
  /-- Substitution by the inverse series followed by the forward is the identity. -/
  right_inv : PowerSeries.subst toHom.toPowerSeries ∘ PowerSeries.subst invHom.toPowerSeries =
    _root_.id

namespace FormalGroupIso

/-- Construct an isomorphism from the two series substitution identities. -/
noncomputable def ofSubstEqX (f : FormalGroupHom F G) (g : FormalGroupHom G F)
    (hfg : PowerSeries.subst g.toPowerSeries f.toPowerSeries = PowerSeries.X)
    (hgf : PowerSeries.subst f.toPowerSeries g.toPowerSeries = PowerSeries.X) :
    FormalGroupIso F G where
  toHom := f
  invHom := g
  left_inv := by
    funext a
    simp only [Function.comp_apply, PowerSeries.subst_comp_subst_apply f.hasSubst g.hasSubst,
      hfg, PowerSeries.X_subst, id_eq]
  right_inv := by
    funext a
    simp only [Function.comp_apply, PowerSeries.subst_comp_subst_apply g.hasSubst f.hasSubst,
      hgf, PowerSeries.X_subst, id_eq]

@[simp]
theorem ofSubstEqX_toHom (f : FormalGroupHom F G) (g : FormalGroupHom G F)
    (hfg : PowerSeries.subst g.toPowerSeries f.toPowerSeries = PowerSeries.X)
    (hgf : PowerSeries.subst f.toPowerSeries g.toPowerSeries = PowerSeries.X) :
    (ofSubstEqX f g hfg hgf).toHom = f := (rfl)

@[simp]
theorem ofSubstEqX_invHom (f : FormalGroupHom F G) (g : FormalGroupHom G F)
    (hfg : PowerSeries.subst g.toPowerSeries f.toPowerSeries = PowerSeries.X)
    (hgf : PowerSeries.subst f.toPowerSeries g.toPowerSeries = PowerSeries.X) :
    (ofSubstEqX f g hfg hgf).invHom = g := (rfl)

/-- The forward series evaluated at the inverse series is `X`. -/
@[simp]
theorem subst_invHom_toHom (f : FormalGroupIso F G) :
    PowerSeries.subst f.invHom.toPowerSeries f.toHom.toPowerSeries = PowerSeries.X := by
  have h := congrFun f.left_inv PowerSeries.X
  simpa [PowerSeries.subst_X f.toHom.hasSubst] using h

/-- The inverse series evaluated at the forward series is `X`. -/
@[simp]
theorem subst_toHom_invHom (f : FormalGroupIso F G) :
    PowerSeries.subst f.toHom.toPowerSeries f.invHom.toPowerSeries = PowerSeries.X := by
  have h := congrFun f.right_inv PowerSeries.X
  simpa [PowerSeries.subst_X f.invHom.hasSubst] using h

/-- The linear coefficient of a formal group isomorphism is a unit. -/
theorem isUnit_coeff_one (f : FormalGroupIso F G) :
    IsUnit (PowerSeries.coeff 1 f.toHom.toPowerSeries) :=
  PowerSeries.isUnit_coeff_one_of_subst_eq_X f.toHom.hasSubst f.subst_toHom_invHom

/-- Over a nontrivial ring, the forward series of an isomorphism is nonzero: its linear
coefficient is invertible. -/
theorem toHom_toPowerSeries_ne_zero [Nontrivial R] (f : FormalGroupIso F G) :
    f.toHom.toPowerSeries ≠ 0 := by
  intro h0
  have h := congrArg (PowerSeries.coeff 1) f.subst_invHom_toHom
  simp [h0] at h

/-- A formal group isomorphism is determined by its forward homomorphism. -/
@[ext]
theorem ext {f g : FormalGroupIso F G} (h : f.toHom = g.toHom) : f = g := by
  have hinv : f.invHom = g.invHom :=
    FormalGroupHom.eq_of_subst_eq_X f.toHom f.invHom g.invHom
      f.subst_toHom_invHom (by rw [h]; exact g.subst_invHom_toHom)
  cases f
  cases g
  cases h
  cases hinv
  rfl

/-- A strict isomorphism has linear coefficient one. -/
class IsStrict (f : FormalGroupIso F G) : Prop where
  /-- The forward coordinate is tangent to the identity. -/
  coeff_one : PowerSeries.coeff 1 f.toHom.toPowerSeries = 1

/-- Reverse a formal group isomorphism. -/
def symm (f : FormalGroupIso F G) : FormalGroupIso G F where
  toHom := f.invHom
  invHom := f.toHom
  left_inv := f.right_inv
  right_inv := f.left_inv

@[simp]
theorem symm_toHom (f : FormalGroupIso F G) : f.symm.toHom = f.invHom := (rfl)

@[simp]
theorem symm_invHom (f : FormalGroupIso F G) : f.symm.invHom = f.toHom := (rfl)

@[simp]
theorem symm_symm (f : FormalGroupIso F G) : f.symm.symm = f := by
  ext
  rfl

/-- The identity formal group isomorphism. -/
noncomputable def refl (F : FormalGroup R) : FormalGroupIso F F :=
  .ofSubstEqX (.id F) (.id F) (by simp [PowerSeries.X_subst])
    (by simp [PowerSeries.X_subst])

@[simp]
theorem refl_toHom (F : FormalGroup R) : (refl F).toHom = FormalGroupHom.id F := (rfl)

@[simp]
theorem refl_invHom (F : FormalGroup R) : (refl F).invHom = FormalGroupHom.id F := (rfl)

/-- Equal formal group laws are isomorphic by the identity coordinate. -/
noncomputable def ofEq (h : F = G) : FormalGroupIso F G := h ▸ refl F

/-- Transport along reflexivity is the identity formal group isomorphism. -/
@[simp]
theorem ofEq_rfl : ofEq (rfl : F = F) = refl F := by rfl

/-- The forward series of the isomorphism induced by equality is `X`. -/
@[simp]
theorem ofEq_toHom_toPowerSeries (h : F = G) : (ofEq h).toHom.toPowerSeries = PowerSeries.X := by
  cases h
  rw [ofEq_rfl, refl_toHom, FormalGroupHom.id_toPowerSeries]

/-- The inverse series of the isomorphism induced by equality is `X`. -/
@[simp]
theorem ofEq_invHom_toPowerSeries (h : F = G) : (ofEq h).invHom.toPowerSeries = PowerSeries.X := by
  cases h
  rw [ofEq_rfl, refl_invHom, FormalGroupHom.id_toPowerSeries]

/-- Reversing the isomorphism induced by equality reverses the equality. -/
@[simp]
theorem ofEq_symm (h : F = G) : (ofEq h).symm = ofEq h.symm := by
  apply ext
  apply FormalGroupHom.ext
  simp only [symm_toHom, ofEq_invHom_toPowerSeries, ofEq_toHom_toPowerSeries]

/-- The inverse followed by the forward map is the identity homomorphism. -/
@[simp]
theorem toHom_comp_invHom (f : FormalGroupIso F G) :
    f.toHom.comp f.invHom = FormalGroupHom.id G := by
  apply FormalGroupHom.ext
  exact f.subst_invHom_toHom

/-- The forward map followed by the inverse is the identity homomorphism. -/
@[simp]
theorem invHom_comp_toHom (f : FormalGroupIso F G) :
    f.invHom.comp f.toHom = FormalGroupHom.id F := by
  apply FormalGroupHom.ext
  exact f.subst_toHom_invHom

/-- Compose formal group isomorphisms, applying the first argument first. -/
noncomputable def trans (f : FormalGroupIso F G) (g : FormalGroupIso G H) :
    FormalGroupIso F H :=
  .ofSubstEqX (g.toHom.comp f.toHom) (f.invHom.comp g.invHom)
    (by
      rw [← FormalGroupHom.comp_toPowerSeries, ← FormalGroupHom.comp_assoc,
        FormalGroupHom.comp_assoc g.toHom,
        toHom_comp_invHom, FormalGroupHom.comp_id, toHom_comp_invHom,
        FormalGroupHom.id_toPowerSeries])
    (by
      rw [← FormalGroupHom.comp_toPowerSeries, ← FormalGroupHom.comp_assoc,
        FormalGroupHom.comp_assoc f.invHom,
        invHom_comp_toHom, FormalGroupHom.comp_id, invHom_comp_toHom,
        FormalGroupHom.id_toPowerSeries])

@[simp]
theorem trans_toHom (f : FormalGroupIso F G) (g : FormalGroupIso G H) :
    (f.trans g).toHom = g.toHom.comp f.toHom := (rfl)

@[simp]
theorem trans_invHom (f : FormalGroupIso F G) (g : FormalGroupIso G H) :
    (f.trans g).invHom = f.invHom.comp g.invHom := (rfl)

@[simp]
theorem refl_trans (f : FormalGroupIso F G) : (refl F).trans f = f := by
  ext
  simp

@[simp]
theorem trans_refl (f : FormalGroupIso F G) : f.trans (refl G) = f := by
  ext
  simp

@[simp]
theorem self_trans_symm (f : FormalGroupIso F G) : f.trans f.symm = refl F := by
  ext
  simp

@[simp]
theorem symm_trans_self (f : FormalGroupIso F G) : f.symm.trans f = refl G := by
  ext
  simp

/-- Composing equality-induced isomorphisms gives the isomorphism of the transitive equality. -/
@[simp]
theorem ofEq_trans (h : F = G) (k : G = H) : (ofEq h).trans (ofEq k) = ofEq (h.trans k) := by
  cases h
  cases k
  simp only [ofEq_rfl, refl_trans]

/-- Composition of formal group isomorphisms is associative. -/
theorem trans_assoc (f : FormalGroupIso F G) (g : FormalGroupIso G H)
    (h : FormalGroupIso H K) : (f.trans g).trans h = f.trans (g.trans h) := by
  ext
  simp only [trans_toHom, FormalGroupHom.comp_assoc]

instance (F : FormalGroup R) : (refl F).IsStrict where
  coeff_one := by simp

/-- The isomorphism induced by equality is strict because its forward series is `X`. -/
instance instIsStrictOfEq (h : F = G) : (ofEq h).IsStrict where
  coeff_one := by simp

instance (f : FormalGroupIso F G) [f.IsStrict] : f.symm.IsStrict where
  coeff_one := by
    have h := congrArg (PowerSeries.coeff 1) f.subst_invHom_toHom
    simpa only [PowerSeries.coeff_one_subst f.invHom.zero_constantCoeff,
      Algebra.algebraMap_self_apply, IsStrict.coeff_one (f := f), one_mul,
      PowerSeries.coeff_X, ↓reduceIte, symm_toHom] using h

instance (f : FormalGroupIso F G) (g : FormalGroupIso G H) [f.IsStrict] [g.IsStrict] :
    (f.trans g).IsStrict where
  coeff_one := by
    simp only [trans_toHom, FormalGroupHom.coeff_one_comp,
      IsStrict.coeff_one (f := f), IsStrict.coeff_one (f := g), mul_one]

/-- The additive equivalence induced on native power-series points. -/
noncomputable def toAddEquiv (f : FormalGroupIso F G) (σ : Type*) : F.Point σ ≃+ G.Point σ where
  toFun := f.toHom.applyPoint
  invFun := f.invHom.applyPoint
  left_inv x := by
    rw [← FormalGroupHom.comp_applyPoint, invHom_comp_toHom, FormalGroupHom.id_applyPoint]
  right_inv x := by
    rw [← FormalGroupHom.comp_applyPoint, toHom_comp_invHom, FormalGroupHom.id_applyPoint]
  map_add' := f.toHom.applyPoint_add

@[simp]
theorem toAddEquiv_apply (f : FormalGroupIso F G) {σ : Type*} (x : F.Point σ) :
    f.toAddEquiv σ x = f.toHom.applyPoint x := (rfl)

@[simp]
theorem toAddEquiv_symm_apply (f : FormalGroupIso F G) {σ : Type*} (x : G.Point σ) :
    (f.toAddEquiv σ).symm x = f.invHom.applyPoint x := (rfl)

@[simp]
theorem toAddEquiv_refl (F : FormalGroup R) (σ : Type*) :
    (refl F).toAddEquiv σ = AddEquiv.refl (F.Point σ) := by
  ext x
  exact FormalGroupHom.id_applyPoint x

@[simp]
theorem toAddEquiv_trans (f : FormalGroupIso F G) (g : FormalGroupIso G H) (σ : Type*) :
    (f.trans g).toAddEquiv σ = (f.toAddEquiv σ).trans (g.toAddEquiv σ) := by
  ext x
  exact FormalGroupHom.comp_applyPoint g.toHom f.toHom x

@[simp]
theorem toAddEquiv_symm (f : FormalGroupIso F G) (σ : Type*) :
    f.symm.toAddEquiv σ = (f.toAddEquiv σ).symm := (rfl)

end FormalGroupIso

namespace FormalGroupHom

/-- A homomorphism with invertible linear coefficient is a formal group isomorphism. -/
noncomputable def toIso (f : FormalGroupHom F G)
    (hf : IsUnit (PowerSeries.coeff 1 f.toPowerSeries)) : FormalGroupIso F G :=
  .ofSubstEqX f
    (f.ofInverse (f.toPowerSeries.substInvOfIsUnit hf)
      (PowerSeries.constantCoeff_substInvOfIsUnit _ _)
      (PowerSeries.subst_substInvOfIsUnit_right _ f.zero_constantCoeff _)
      (PowerSeries.subst_substInvOfIsUnit_left _ f.zero_constantCoeff _))
    (PowerSeries.subst_substInvOfIsUnit_right _ f.zero_constantCoeff _)
    (PowerSeries.subst_substInvOfIsUnit_left _ f.zero_constantCoeff _)

@[simp]
theorem toIso_toHom (f : FormalGroupHom F G)
    (hf : IsUnit (PowerSeries.coeff 1 f.toPowerSeries)) : (f.toIso hf).toHom = f := (rfl)

@[simp]
theorem toIso_invHom_toPowerSeries (f : FormalGroupHom F G)
    (hf : IsUnit (PowerSeries.coeff 1 f.toPowerSeries)) :
    (f.toIso hf).invHom.toPowerSeries = f.toPowerSeries.substInvOfIsUnit hf := (rfl)

end FormalGroupHom

/-! ### Base change -/

section BaseChange

variable {S : Type*} [CommRing S]

/-- Base change along a ring homomorphism `φ` commutes with the homomorphism defect of any series
with zero constant coefficient. -/
theorem _root_.FormalGroup.map_homDefect {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (φ : R →+* S) :
    (F.homDefect G f).map φ = (F.map φ).homDefect (G.map φ) (f.map φ) := by
  rw [FormalGroup.homDefect_def, FormalGroup.homDefect_def, map_sub,
    FormalGroup.map_toPowerSeries, FormalGroup.map_toPowerSeries,
    PowerSeries.map_subst (.of_constantCoeff_zero F.zero_constantCoeff),
    MvPowerSeries.map_subst (MvPowerSeries.HasSubst.toMvPowerSeries hf)]
  congr 2
  funext i
  exact PowerSeries.map_toMvPowerSeries φ i f

namespace FormalGroupHom

/-- The base change of a formal group homomorphism along a ring homomorphism `φ`: its series is
obtained by applying `φ` to every coefficient, and it maps `F.map φ` to `G.map φ`. -/
noncomputable def map (f : FormalGroupHom F G) (φ : R →+* S) :
    FormalGroupHom (F.map φ) (G.map φ) where
  toPowerSeries := f.toPowerSeries.map φ
  zero_constantCoeff := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, f.zero_constantCoeff, map_zero]
  hom := by
    rw [← FormalGroup.homDefect_eq_zero_iff,
      ← FormalGroup.map_homDefect
        (by rw [PowerSeries.constantCoeff_eq]; exact f.zero_constantCoeff),
      f.homDefect_toPowerSeries, map_zero]

@[simp]
theorem map_toPowerSeries (f : FormalGroupHom F G) (φ : R →+* S) :
    (f.map φ).toPowerSeries = f.toPowerSeries.map φ := (rfl)

/-- A homomorphism whose series becomes `X` after base change along `φ` forces the two laws to
have the same base change along `φ`. For `φ = R → R ⧸ I`: a homomorphism congruent to `X`
modulo `I` forces the laws to agree modulo `I`. -/
theorem map_eq_map_of_map_sub_X_eq_zero (f : FormalGroupHom F G) {φ : R →+* S}
    (hf : PowerSeries.map φ (f.toPowerSeries - PowerSeries.X) = 0) : F.map φ = G.map φ := by
  rw [map_sub, PowerSeries.map_X, sub_eq_zero] at hf
  have h := (f.map φ).homDefect_toPowerSeries
  rw [map_toPowerSeries, hf, FormalGroup.homDefect_X, sub_eq_zero] at h
  exact FormalGroup.ext h

/-- Base change sends the identity homomorphism to the identity homomorphism. -/
@[simp]
theorem map_id (φ : R →+* S) : (id F).map φ = id (F.map φ) := by
  ext : 1
  simp

/-- Base change commutes with composition of homomorphisms. -/
@[simp]
theorem map_comp (g : FormalGroupHom G H) (f : FormalGroupHom F G) (φ : R →+* S) :
    (g.comp f).map φ = (g.map φ).comp (f.map φ) := by
  ext : 1
  -- `PowerSeries.map` is `MvPowerSeries.map` on the unit index type.
  exact PowerSeries.map_subst f.hasSubst g.toPowerSeries

/-- Base change along the identity ring homomorphism does nothing. The formal groups
`F.map (RingHom.id R)` and `F` are definitionally equal, so no transport is needed. -/
@[simp]
theorem map_ringHomId (f : FormalGroupHom F G) :
    (f.map (RingHom.id R) : FormalGroupHom F G) = f := (rfl)

/-- Successive base changes agree with base change along the composite. The formal groups
`(F.map φ).map ψ` and `F.map (ψ.comp φ)` are definitionally equal, so no transport is
needed. -/
@[simp]
theorem map_map {T : Type*} [CommRing T] (f : FormalGroupHom F G) (φ : R →+* S) (ψ : S →+* T) :
    ((f.map φ).map ψ : FormalGroupHom (F.map (ψ.comp φ)) (G.map (ψ.comp φ))) =
      f.map (ψ.comp φ) := (rfl)

/-- **Descent of formal group homomorphisms along a jointly injective family of maps**
`f i : R →+* S' i`: a series `ρ` over `R` whose coefficient extension along every `f i` is a
homomorphism `e i` between the base changes of `F` and `G` is a homomorphism from `F` to `G`. The
base changes are given up to equality, as `F' i` and `G' i`, so that no transport is needed. -/
noncomputable def ofJointlyInjective {ι : Type*} {S' : ι → Type*} [∀ i, CommRing (S' i)]
    (f : ∀ i, R →+* S' i) (hf : Function.Injective (RingHom.pi f))
    {F' G' : ∀ i, FormalGroup (S' i)} (hF : ∀ i, F.map (f i) = F' i)
    (hG : ∀ i, G.map (f i) = G' i) (ρ : PowerSeries R) (e : ∀ i, FormalGroupHom (F' i) (G' i))
    (hρ : ∀ i, ρ.map (f i) = (e i).toPowerSeries) : FormalGroupHom F G :=
  have h₀ : PowerSeries.constantCoeff ρ = 0 := hf <| funext fun i ↦ by
    have hi := (e i).zero_constantCoeff
    rw [← hρ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at hi
    simpa using hi
  ofHomDefectEqZero h₀ <| MvPowerSeries.eq_of_forall_map_eq hf fun i ↦ by
    rw [FormalGroup.map_homDefect h₀, map_zero, hρ, hF, hG, homDefect_toPowerSeries]

/-- The series of the descended homomorphism is the given series. -/
@[simp]
theorem ofJointlyInjective_toPowerSeries {ι : Type*} {S' : ι → Type*} [∀ i, CommRing (S' i)]
    (f : ∀ i, R →+* S' i) (hf : Function.Injective (RingHom.pi f))
    {F' G' : ∀ i, FormalGroup (S' i)} (hF : ∀ i, F.map (f i) = F' i)
    (hG : ∀ i, G.map (f i) = G' i) (ρ : PowerSeries R) (e : ∀ i, FormalGroupHom (F' i) (G' i))
    (hρ : ∀ i, ρ.map (f i) = (e i).toPowerSeries) :
    (ofJointlyInjective f hf hF hG ρ e hρ).toPowerSeries = ρ := (rfl)

end FormalGroupHom

namespace FormalGroupIso

/-- The base change of a formal group isomorphism along a ring homomorphism `φ`, with forward
and inverse homomorphisms the base changes of those of `e`. -/
noncomputable def map (e : FormalGroupIso F G) (φ : R →+* S) :
    FormalGroupIso (F.map φ) (G.map φ) :=
  .ofSubstEqX (e.toHom.map φ) (e.invHom.map φ)
    -- `PowerSeries.map` is `MvPowerSeries.map` on the unit index type.
    ((PowerSeries.map_subst e.invHom.hasSubst _).symm.trans
      (by rw [subst_invHom_toHom]; exact PowerSeries.map_X φ))
    ((PowerSeries.map_subst e.toHom.hasSubst _).symm.trans
      (by rw [subst_toHom_invHom]; exact PowerSeries.map_X φ))

@[simp]
theorem map_toHom (e : FormalGroupIso F G) (φ : R →+* S) : (e.map φ).toHom = e.toHom.map φ :=
  (rfl)

@[simp]
theorem map_invHom (e : FormalGroupIso F G) (φ : R →+* S) :
    (e.map φ).invHom = e.invHom.map φ := (rfl)

/-- Base change sends the identity isomorphism to the identity isomorphism. -/
@[simp]
theorem map_refl (φ : R →+* S) : (refl F).map φ = refl (F.map φ) := by
  ext : 1
  simp

/-- Base change commutes with reversing an isomorphism. -/
@[simp]
theorem map_symm (e : FormalGroupIso F G) (φ : R →+* S) : e.symm.map φ = (e.map φ).symm := by
  ext : 1
  simp

/-- Base change commutes with composition of isomorphisms. -/
@[simp]
theorem map_trans (e : FormalGroupIso F G) (e' : FormalGroupIso G H) (φ : R →+* S) :
    (e.trans e').map φ = (e.map φ).trans (e'.map φ) := by
  ext : 1
  simp

/-- Base change along the identity ring homomorphism does nothing. The formal groups
`F.map (RingHom.id R)` and `F` are definitionally equal, so no transport is needed. -/
@[simp]
theorem map_ringHomId (e : FormalGroupIso F G) :
    (e.map (RingHom.id R) : FormalGroupIso F G) = e := (rfl)

/-- Successive base changes agree with base change along the composite. The formal groups
`(F.map φ).map ψ` and `F.map (ψ.comp φ)` are definitionally equal, so no transport is
needed. -/
@[simp]
theorem map_map {T : Type*} [CommRing T] (e : FormalGroupIso F G) (φ : R →+* S) (ψ : S →+* T) :
    ((e.map φ).map ψ : FormalGroupIso (F.map (ψ.comp φ)) (G.map (ψ.comp φ))) =
      e.map (ψ.comp φ) := (rfl)

/-- The base change of a strict isomorphism is strict. -/
instance (e : FormalGroupIso F G) [e.IsStrict] (φ : R →+* S) : (e.map φ).IsStrict where
  coeff_one := by simp [IsStrict.coeff_one (f := e)]

end FormalGroupIso

end BaseChange

end TauCeti
