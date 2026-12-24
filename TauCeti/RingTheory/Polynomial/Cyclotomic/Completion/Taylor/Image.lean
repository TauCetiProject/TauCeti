/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# The Taylor maps of the full cyclotomic completion have proper image

Let `R` be a domain over which the positive orders are connected, that is, `p`-adically separated
for every prime `p` (`TauCeti.isCycloAdjConnected_pos_iff`): for instance `ℤ`, or the ring of
integers of a number field. Habiro's rigidity theorem, in the form
`TauCeti.CycloCompletion.taylorAt_pos_injective`, embeds the full cyclotomic completion `R[q]^S`,
`S` the set of all positive orders, in the power series ring `B⟦X⟧`, `X = q - ζ`, at each root `ζ`
of `Φ_n` in an `R`-algebra `B` containing `R`. For `R = ℤ` the completion is the Habiro ring. The
embedding is never onto.

A bijective Taylor map reflects units, since a power series is a unit as soon as its constant
coefficient is. So it suffices to find an element of the completion that is not a unit but whose
value at `ζ` is. No prime number is a unit of `R`, so no natural number other than `1` is. At
order one, `2 - q` has value `1` at `ζ = 1`, but it is not a unit, since its value at `-1` is
three. At an order `n ≥ 2`, `1 + Φ_n` has value `1` at `ζ`, but its value at one is `1 + p` if `n`
is a power of a prime `p`, and `2` otherwise.

## Main results

* `TauCeti.CycloCompletion.isUnit_iff_isUnit_evalRoot_of_bijective`: if the Taylor expansion at
  `ζ` is bijective, an element is a unit exactly when its value at `ζ` is.
* `TauCeti.CycloCompletion.taylorAt_pos_not_surjective`: the Taylor expansions of the full
  cyclotomic completion over a domain over which the positive orders are connected are not
  surjective.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §1, p. 1128.
-/

public section

open Polynomial

namespace TauCeti

namespace CycloCompletion

variable {R : Type*} [CommRing R] {S : Set ℕ} {n : ℕ} {B : Type*} [CommRing B] [Algebra R B]

/-- If the Taylor expansion of `R[q]^S` at `ζ` is bijective, an element is a unit exactly when its
value at `ζ` is: a power series is a unit as soon as its constant coefficient is. -/
theorem isUnit_iff_isUnit_evalRoot_of_bijective {hn : n ∈ S} {ζ : B}
    {hζ : aeval ζ (cyclotomic n R) = 0} (h : Function.Bijective (taylorAt hn ζ hζ))
    {u : CycloCompletion R S} : IsUnit u ↔ IsUnit (evalRoot hn ζ hζ u) := by
  rw [← constantCoeff_taylorAt, ← PowerSeries.isUnit_iff_constantCoeff]
  exact (isUnit_map_iff (AlgEquiv.ofBijective _ h) u).symm

/-- **The Taylor maps of the full completion have proper image** (Habiro, §1, p. 1128). Let `R` be
a domain over which the positive orders are connected, for instance `ℤ`. At every root `ζ` of
`Φ_n`, `n > 0`, in an `R`-algebra `B` containing `R`, the Taylor expansion of the full cyclotomic
completion `R[q]^S`, `S` the set of all positive orders, is not surjective. It is injective by
`TauCeti.CycloCompletion.taylorAt_pos_injective`. -/
theorem taylorAt_pos_not_surjective [IsDomain R] (hS : IsCycloAdjConnected R {m | 0 < m})
    [FaithfulSMul R B] (hn : 0 < n) {ζ : B} (hζ : aeval ζ (cyclotomic n R) = 0) :
    ¬Function.Surjective (taylorAt (S := {m | 0 < m}) hn ζ hζ) := by
  have hsep := (isCycloAdjConnected_pos_iff (R := R)).1 hS
  -- No natural number other than `1` is a unit, as its least prime factor is not.
  have hunit {m : ℕ} (hm : m ≠ 1) : ¬IsUnit (m : R) := fun h ↦
    (hsep _ (Nat.minFac_prime hm)).not_isUnit_of_span_singleton
      (isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.minFac_dvd m)) h)
  intro hsurj
  have h (u : CycloCompletion R {m | 0 < m}) := isUnit_iff_isUnit_evalRoot_of_bijective (u := u)
    ⟨taylorAt_pos_injective hS hn hζ, hsurj⟩
  obtain rfl | hn2 : n = 1 ∨ 1 < n := by omega
  · -- Order one: `2 - q` has value `1` at `ζ = 1`, but value `3` at `-1`.
    have hζ1 : ζ = 1 := by simpa [sub_eq_zero] using hζ
    have h3 := (h (fromPoly R _ (2 - X))).2 (by
      rw [evalRoot_fromPoly, hζ1, map_sub, aeval_X, map_ofNat]
      norm_num) |>.map (evalRoot (S := {m | 0 < m}) (n := 2) (by simp) (-1 : R) (by simp))
    rw [evalRoot_fromPoly, map_sub, aeval_X, map_ofNat, sub_neg_eq_add] at h3
    exact hunit (m := 3) (by norm_num) (by norm_num at h3 ⊢; exact h3)
  · -- Order `n ≥ 2`: `1 + Φ_n` has value `1` at `ζ`, but value `1 + Φ_n(1)` at one.
    have h1 := (h (fromPoly R _ (1 + cyclotomic n R))).2 (by simp [evalRoot_fromPoly, hζ])
      |>.map (evalRoot (S := {m | 0 < m}) (n := 1) (by simp) (1 : R) (by simp))
    rw [evalRoot_fromPoly, map_add, map_one, coe_aeval_eq_eval] at h1
    by_cases hpp : IsPrimePow n
    · -- `Φ_n(1) = p` for `n` a power of the prime `p`.
      obtain ⟨p, _ | k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
      · exact absurd hk (lt_irrefl 0)
      have : Fact p.Prime := ⟨hp⟩
      rw [eval_one_cyclotomic_prime_pow] at h1
      exact hunit (m := 1 + p) (by have := hp.two_le; omega) (by simpa using h1)
    · -- `Φ_n(1) = 1` otherwise.
      rw [eval_one_cyclotomic_of_not_isPrimePow hn2.ne' hpp, one_add_one_eq_two] at h1
      exact hunit (m := 2) (by norm_num) (by simpa using h1)

end CycloCompletion

end TauCeti
