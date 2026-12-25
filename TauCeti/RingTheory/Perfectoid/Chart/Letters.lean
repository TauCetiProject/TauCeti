/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Perfectoid.Chart

import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.WittVector.Teichmuller.Basic
import TauCeti.RingTheory.WittVector.Teichmuller.Orthogonality

/-!
# The letters of a chart

Let `A♭ = PreTilt A p` be the tilt of a ring `A` and `f ≥ 1`. The *letters* are the units `i` of the
subring `𝔽_{p^f} ⊆ A♭` fixed by the `p ^ f`-power Frobenius. For a chart `c` with constants
`Λ = W(𝔽_{p^f})`, the Teichmüller lift `[i]` lies in the ring `S ⊆ A_inf` of the chart, and the
Frobenius `φ` of `A_inf` permutes the lifts, `φ [i] = [i ^ p]`.

When `A♭` is an absolutely integrally closed domain, as for `A = 𝓞_ℂ_[p]`, there are `p ^ f - 1`
letters. Their lifts are then the `q`-th roots of unity of `Λ`, for `q = p ^ f - 1`, so they are the
possible eigenvalues of an operator `ζ` with `ζ ^ q = 1` on a `Λ`-module. As `q` is invertible in
`ℤ_[p]`, one can form the projectors `e_i = q⁻¹ Σ_{n < q} ([i]⁻¹ ζ) ^ n` onto the eigenspaces, and
the character orthogonality `sum_letterTeich_inv_pow` says that they sum to `1`.

## Main definitions

* `TauCeti.Perfectoid.Letter`: the letters, the unit group of `𝔽_{p^f}`. For `f ≠ 0` and `A♭` a
  domain it is finite and cyclic.
* `TauCeti.Perfectoid.letterFrob`: the permutation `i ↦ i ^ p`.
* `TauCeti.Perfectoid.Letter.stepBack`: the letter `a` steps before `i`, that is the `p ^ a`-th root
  of `i`.
* `TauCeti.Perfectoid.Chart.letterTeich`: the Teichmüller lift, in the ring `S` of the chart.

## Main statements

* `TauCeti.Perfectoid.natCard_letter`: there are `p ^ f - 1` letters.
* `TauCeti.Perfectoid.isUnit_card_letter`: the number of letters is a unit of `ℤ_[p]`.
* `TauCeti.Perfectoid.Chart.sum_letterTeich_inv_pow`: character orthogonality, `Σ_i [i]⁻ⁿ` is the
  number `q` of letters if `q ∣ n` and `0` otherwise.
* `TauCeti.Perfectoid.Chart.frobenius_letterTeich`: `φ [i] = [i ^ p]`.
* `TauCeti.Perfectoid.Chart.isUnit_letterTeich_sub`: the lifts of two distinct letters differ by
  a unit of `S`.

## Provenance

Adapted from `src/Lib/PadicHodge/Kisin/Modules.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean,
where `A = 𝓞_ℂ_[p]` and the chart is a Kummer chart. `Chart.isUnit_letterTeich_sub` is adapted
from `New.Lift.KummerChart.isUnit_letterTeich_sub` in `src/New/Congruences/Lifting/SidePoints.lean`
of the same repository, stated here for a chart over any ring `A` whose tilt is a domain.
-/

public section

noncomputable section

namespace TauCeti.Perfectoid

variable (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : A)] (f : ℕ)

/-- The letters: the units of the subring `𝔽_{p^f}` of the tilt `A♭` fixed by the `p ^ f`-power
Frobenius. -/
abbrev Letter : Type _ := (frobeniusFixedSubring (PreTilt A p) p f)ˣ

/-- There are `p ^ f - 1` letters. -/
@[simp]
theorem natCard_letter [IsDomain (PreTilt A p)] [IsAbsolutelyIntegrallyClosed (PreTilt A p)]
    [NeZero f] : Nat.card (Letter A p f) = p ^ f - 1 := by
  let := (isField_frobeniusFixedSubring (PreTilt A p) p (NeZero.ne f)).toField
  rw [← IsAbsolutelyIntegrallyClosed.natCard_frobeniusFixedSubring (A := PreTilt A p) p
    (NeZero.ne f)]
  exact Nat.card_units _

/-- The number of letters is a unit of `ℤ_[p]`: it is the order of the unit group of a finite field
of characteristic `p`, so it is prime to `p`. -/
theorem isUnit_card_letter [IsDomain (PreTilt A p)] [NeZero f] [Fintype (Letter A p f)] :
    IsUnit (Fintype.card (Letter A p f) : ℤ_[p]) := by
  let k := frobeniusFixedSubring (PreTilt A p) p f
  rw [PadicInt.isUnit_natCast_iff, Fintype.card_eq_nat_card, ← CharP.cast_eq_zero_iff k p]
  exact FiniteField.natCast_natCard_units_ne_zero k

/-- The number of letters is invertible in `ℤ_[p]`. -/
instance [IsDomain (PreTilt A p)] [NeZero f] [Fintype (Letter A p f)] :
    Invertible (Fintype.card (Letter A p f) : ℤ_[p]) :=
  (isUnit_card_letter A p f).invertible

section Frobenius

variable [NeZero f]

/-- The permutation `i ↦ i ^ p` of the letters. -/
def letterFrob : Equiv.Perm (Letter A p f) :=
  have := perfectRing_frobeniusFixedSubring (PreTilt A p) p f (NeZero.ne f)
  (Units.mapEquiv (frobeniusEquiv (frobeniusFixedSubring (PreTilt A p) p f) p).toMulEquiv).toEquiv

variable {A p f}

/-- `letterFrob` is `i ↦ i ^ p`. -/
@[simp]
theorem letterFrob_apply (i : Letter A p f) : letterFrob A p f i = i ^ p :=
  Units.ext (rfl)

/-- The `a`-th power of `letterFrob` is `i ↦ i ^ (p ^ a)`. -/
@[simp]
theorem letterFrob_pow_apply (a : ℕ) (i : Letter A p f) : (letterFrob A p f ^ a) i = i ^ p ^ a := by
  rw [Equiv.Perm.coe_pow, funext letterFrob_apply, pow_iterate]

/-- The letter `a` steps before `i`: the letter `i'` with `i' ^ (p ^ a) = i`
(`Letter.pow_stepBack`). -/
def Letter.stepBack (i : Letter A p f) (a : ℕ) : Letter A p f :=
  (letterFrob A p f ^ a).symm i

/-- `i.stepBack a` is the preimage of `i` under the `a`-th power of `letterFrob`. -/
theorem Letter.stepBack_def (i : Letter A p f) (a : ℕ) :
    i.stepBack a = (letterFrob A p f ^ a).symm i :=
  (rfl)

/-- The `p ^ a`-th power of the letter `a` steps before `i` is `i`. -/
@[simp]
theorem Letter.pow_stepBack (i : Letter A p f) (a : ℕ) : i.stepBack a ^ p ^ a = i := by
  rw [← letterFrob_pow_apply, stepBack_def, Equiv.apply_symm_apply]

/-- The letter `a` steps before `i ^ (p ^ a)` is `i`. -/
@[simp]
theorem Letter.stepBack_pow (i : Letter A p f) (a : ℕ) :
    Letter.stepBack (i ^ p ^ a) a = i := by
  rw [← letterFrob_pow_apply, stepBack_def, Equiv.symm_apply_apply]

/-- Zero steps before `i` is `i`. -/
@[simp]
theorem Letter.stepBack_zero (i : Letter A p f) : i.stepBack 0 = i := by
  simpa using i.pow_stepBack 0

/-- Going `a + b` steps back is going `a` steps back and then `b` steps back. -/
theorem Letter.stepBack_add (i : Letter A p f) (a b : ℕ) :
    i.stepBack (a + b) = (i.stepBack a).stepBack b := by
  rw [stepBack_def, Equiv.symm_apply_eq, letterFrob_pow_apply, add_comm, pow_add, pow_mul,
    pow_stepBack, pow_stepBack]

end Frobenius

namespace Chart

variable {A p f} [IsAdicComplete (Ideal.span {(p : A)}) A] (c : Chart p A f)

/-- The Teichmüller lift of a letter, in the ring `S` of the chart. -/
def letterTeich : Letter A p f →* c.S :=
  (c.seriesMapS.comp PowerSeries.C).toMonoidHom.comp
    ((WittVector.teichmuller p).comp (Units.coeHom (frobeniusFixedSubring (PreTilt A p) p f)))

/-- The Teichmüller lift `[i]` of a letter, as an element of `A_inf`. -/
@[simp]
theorem coe_letterTeich (i : Letter A p f) :
    (c.letterTeich i : WittVector p (PreTilt A p)) =
      WittVector.teichmuller p ((i : frobeniusFixedSubring (PreTilt A p) p f) : PreTilt A p) := by
  simp [letterTeich]

/-- Distinct letters have distinct Teichmüller lifts. -/
theorem coe_letterTeich_injective :
    Function.Injective fun i : Letter A p f ↦ (c.letterTeich i : WittVector p (PreTilt A p)) := by
  intro a b h
  simp only [coe_letterTeich] at h
  exact Units.ext (Subtype.ext (WittVector.teichmuller_injective p h))

/-- **Character orthogonality for the Teichmüller lifts**: `Σ_i [i]⁻ⁿ` is the number `q` of letters
if `q ∣ n`, and `0` otherwise. -/
theorem sum_letterTeich_inv_pow [IsDomain (PreTilt A p)] [Fintype (Letter A p f)] (n : ℕ) :
    ∑ i : Letter A p f, (c.letterTeich i⁻¹ : WittVector p (PreTilt A p)) ^ n =
      if Fintype.card (Letter A p f) ∣ n then
        (Fintype.card (Letter A p f) : WittVector p (PreTilt A p)) else 0 := by
  -- `[i'] - [i]` is the image of the difference of the Teichmüller lifts over the field
  -- `𝔽_{p^f}`, a unit as `i' - i ≠ 0`
  let := (isField_frobeniusFixedSubring (PreTilt A p) p c.f_ne_zero).toField
  have h := congrArg (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype)
    (WittVector.sum_teichmuller_units_inv_pow (p := p) n)
  simp only [map_sum, map_pow, WittVector.map_teichmuller, Subring.subtype_apply] at h
  rw [apply_ite (WittVector.map _), map_natCast, map_zero] at h
  simpa only [coe_letterTeich] using h

/-- The Witt-vector Frobenius sends the lift of `i` to the lift of `i ^ p`. -/
theorem frobenius_letterTeich [NeZero f] (i : Letter A p f) :
    WittVector.frobenius (c.letterTeich i : WittVector p (PreTilt A p)) =
      c.letterTeich (letterFrob A p f i) := by
  rw [letterFrob_apply, map_pow, SubmonoidClass.coe_pow, coe_letterTeich,
    WittVector.frobenius_teichmuller]

/-- When `A♭` is a domain, the Teichmüller lifts of two distinct letters differ by a unit of the
ring `S` of the chart. So an element of an `S`-module killed by `[i'] - [i]` for some `i' ≠ i` is
zero. -/
theorem isUnit_letterTeich_sub [IsDomain (PreTilt A p)] {i i' : Letter A p f} (h : i' ≠ i) :
    IsUnit (c.letterTeich i' - c.letterTeich i) := by
  -- `[i'] - [i]` is the image of the difference of the Teichmüller lifts over the field
  -- `𝔽_{p^f}`, a unit as `i' - i ≠ 0`
  let := (isField_frobeniusFixedSubring (PreTilt A p) p c.f_ne_zero).toField
  have hu : IsUnit (WittVector.teichmuller p (i' : frobeniusFixedSubring (PreTilt A p) p f) -
      WittVector.teichmuller p (i : frobeniusFixedSubring (PreTilt A p) p f)) :=
    WittVector.isUnit_teichmuller_sub.mpr (sub_ne_zero.mpr fun h' ↦ h (Units.ext h')).isUnit
  convert hu.map (c.seriesMapS.comp PowerSeries.C) using 1
  simp [letterTeich]

end Chart

end TauCeti.Perfectoid
