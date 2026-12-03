/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.Basic

/-!
# The orbit zeta function of a single orbit

Let `g` be an exponent of positive period `N g > 0`, the class of one primitive periodic orbit, and
let `ε m` be the sign of its `m`-fold iterate. Its orbit zeta function is
`exp (∑ₘ ε m / m · e^(m • g))`: the orbit zeta function `TauCeti.NovikovSeries.orbitZeta` of the
constant family `fun _ : ι => g` indexed by a type `ι` with exactly one element. This file computes
it when all signs are `+1` and when they alternate, and shows that the weights `1 / m` of the
iterates cannot be replaced by `1`.

* **All signs `+1`.** Then `∑ₘ e^(m • g) / m = -log (1 - e^g)`, and the orbit zeta function is
  `(1 - e^g)⁻¹` (`TauCeti.NovikovSeries.orbitZeta_const_one_mul_one_sub_single`), the inverse of
  `1 - e^g` in the Novikov ring, where `1 - e^g` is a unit because `N g > 0`
  (`TauCeti.NovikovSeries.isUnit_one_sub_single`).
* **Alternating signs `(-1) ^ (m + 1)`.** Then `∑ₘ (-1) ^ (m + 1) e^(m • g) / m = log (1 + e^g)`,
  and the orbit zeta function is `1 + e^g` (`TauCeti.NovikovSeries.orbitZeta_const_neg_one_pow`).
* **The weights `1 / m` matter.** The iterates of a single orbit of positive period have the
  distinct classes `m • g`, so over a nonzero `ℚ`-algebra the orbit zeta function determines the
  sign of every iterate (`TauCeti.NovikovSeries.orbitZeta_const_eq_orbitZeta_const_iff`). Counting
  every `m`-fold iterate with weight `1` instead of `1 / m` gives `exp (∑ₘ e^(m • g))`, the orbit
  zeta function for the integers `ε m = m`. Since `2` is neither `1` nor `(-1) ^ 3`, it is neither
  `(1 - e^g)⁻¹` (`TauCeti.NovikovSeries.orbitZeta_const_natCast_mul_one_sub_single_ne_one`) nor
  `1 + e^g` (`TauCeti.NovikovSeries.orbitZeta_const_natCast_ne_one_add_single`).

For the closed orbits of a flow, `ε m / m` is the weight `sign / multiplicity` of the `m`-fold
cover of a simple closed orbit, whose multiplicity `m` is the order of its stabilizer.

## References

* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2.
-/

public section

noncomputable section

open Filter

namespace TauCeti.NovikovSeries

variable {ι H : Type*} [Unique ι] [AddCommMonoid H] {N : H →+ ℝ} {g : H} {K : Type*}
  [CommRing K] [Algebra ℚ K]

/-- The period of a single orbit tends to infinity along the cofinite filter, which is `⊥` on the
finite index type. -/
private theorem tendsto_const_cofinite : Tendsto (fun _ : ι => N g) cofinite atTop := by
  rw [cofinite_eq_bot]
  exact tendsto_bot

/-- The iterates of a single orbit of positive period have distinct classes. -/
private theorem injective_succ_nsmul_const (hg : 0 < N g) :
    Function.Injective fun p : ι × ℕ => (p.2 + 1) • g := by
  rintro ⟨i, k⟩ ⟨i', k'⟩ h
  have hN := congrArg N h
  simp only [map_nsmul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hN
  have hk : (k : ℝ) = k' := by linarith [mul_right_cancel₀ hg.ne' hN]
  exact Prod.ext (Subsingleton.elim i i') (by exact_mod_cast hk)

/-- **The orbit zeta function of a single orbit determines its signs.** Over a nonzero
`ℚ`-algebra, two sign assignments for the iterates of one orbit of positive period have the same
orbit zeta function exactly when they agree on every iterate. -/
theorem orbitZeta_const_eq_orbitZeta_const_iff [Nontrivial K] (hg : 0 < N g) {ε ε' : ℕ → ℤ} :
    orbitZeta K N (fun _ : ι => g) (fun _ => ε) = orbitZeta K N (fun _ : ι => g) (fun _ => ε') ↔
      ∀ n, n ≠ 0 → ε n = ε' n := by
  rw [orbitZeta_eq_orbitZeta_iff_of_injective (fun _ => hg) tendsto_const_cofinite
    (injective_succ_nsmul_const hg)]
  exact ⟨fun h => h default, fun h _ => h⟩

/-- The orbit zeta function of a single orbit whose iterates have the geometric signs
`ε (k + 1) = ε 1 * σ ^ k` is the single factor `(1 - σ e^g) ^ (-(ε 1 * σ))` of the product
formula. -/
private theorem orbitZeta_const_eq_zpow (hg : 0 < N g) (ε : ℕ → ℤ) (σ : ℤˣ)
    (hε : ∀ k, ε (k + 1) = ε 1 * σ ^ k) :
    orbitZeta K N (fun _ : ι => g) (fun _ => ε) =
      ((↑(unitsOneSubSingle hg ((σ : ℤ) : K) ^ (-(ε 1 * σ))) : nonnegSubring K N) :
        NovikovSeries K H N) := by
  rw [orbitZeta_eq_eulerProduct (fun _ => hg) tendsto_const_cofinite _ (fun _ => σ)
    (fun _ => hε), (hasProd_eulerProduct tendsto_const_cofinite _ _).unique (hasProd_fintype _),
    Fintype.prod_unique]

/-- **All iterates with sign `+1`.** The orbit zeta function `exp (∑ₘ e^(m • g) / m)` of a single
orbit of positive period all of whose iterates have sign `1` is `(1 - e^g)⁻¹`. -/
theorem orbitZeta_const_one_mul_one_sub_single (hg : 0 < N g) :
    orbitZeta K N (fun _ : ι => g) (fun _ _ => 1) * (1 - single g 1) = 1 := by
  rw [orbitZeta_const_eq_zpow hg (fun _ => 1) 1 (by simp)]
  simp only [Units.val_one, Int.cast_one, mul_one, zpow_neg, zpow_one]
  rw [← coe_unitsOneSubSingle hg (1 : K), ← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, OneMemClass.coe_one]

/-- **Iterates with alternating signs.** The orbit zeta function
`exp (∑ₘ (-1) ^ (m + 1) e^(m • g) / m)` of a single orbit of positive period whose `m`-fold
iterate has sign `(-1) ^ (m + 1)` is `1 + e^g`. -/
theorem orbitZeta_const_neg_one_pow (hg : 0 < N g) :
    orbitZeta K N (fun _ : ι => g) (fun _ n => (-1) ^ (n + 1)) = 1 + single g 1 := by
  have he : -((-1 : ℤ) ^ (1 + 1) * ((-1 : ℤˣ) : ℤ)) = 1 := by norm_num
  rw [orbitZeta_const_eq_zpow hg (fun n => (-1) ^ (n + 1)) (-1) fun k => by simp [pow_succ], he,
    zpow_one, coe_unitsOneSubSingle]
  simp [sub_eq_add_neg, single_neg]

/-- **Weight one does not give `(1 - e^g)⁻¹`.** Counting every `m`-fold iterate of a single orbit
of positive period with weight `1` instead of `1 / m`, over a nonzero `ℚ`-algebra, gives the orbit
zeta function `exp (∑ₘ e^(m • g))` of the integers `ε m = m`, which is not `(1 - e^g)⁻¹`. -/
theorem orbitZeta_const_natCast_mul_one_sub_single_ne_one [Nontrivial K] (hg : 0 < N g) :
    orbitZeta K N (fun _ : ι => g) (fun _ n => n) * (1 - single g 1) ≠ 1 := by
  intro h
  -- Both orbit zeta functions would be the inverse of the unit `1 - e^g`.
  have heq := (isUnit_one_sub_single hg (1 : K)).mul_left_cancel ((mul_comm _ _).trans
    (h.trans (orbitZeta_const_one_mul_one_sub_single (ι := ι) hg).symm) |>.trans (mul_comm _ _))
  have h2 := (orbitZeta_const_eq_orbitZeta_const_iff (K := K) hg).1 heq 2 two_ne_zero
  norm_num at h2

/-- **Weight one does not give `1 + e^g`.** Counting every `m`-fold iterate of a single orbit of
positive period with weight `1` instead of `1 / m`, over a nonzero `ℚ`-algebra, gives the orbit
zeta function `exp (∑ₘ e^(m • g))` of the integers `ε m = m`, which is not `1 + e^g`. -/
theorem orbitZeta_const_natCast_ne_one_add_single [Nontrivial K] (hg : 0 < N g) :
    orbitZeta K N (fun _ : ι => g) (fun _ n => n) ≠ 1 + single g 1 := by
  intro h
  rw [← orbitZeta_const_neg_one_pow (ι := ι) (K := K) hg] at h
  have h2 := (orbitZeta_const_eq_orbitZeta_const_iff (K := K) hg).1 h 2 two_ne_zero
  norm_num at h2

end TauCeti.NovikovSeries
