/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.FreeCommMonoidCharacter
public import TauCeti.RingTheory.DeltaRing.Log.Basic

import TauCeti.Data.Finsupp.Multiset

/-!
# `δ_log`-structures on free commutative monoids

Let `A` be a `δ`-ring and `S` a type. A prelog structure on `A` from the free commutative monoid on
`S` is a family `x : S → A`. A `δ_log`-structure on it is determined by its values `y s` on the
generators, and a family `y : S → A` occurs if and only if `x s ^ p * y s = δ (x s)` for every `s`.
There is no hypothesis on the `p`-torsion of `A`.

The free commutative monoid on `S` is `Multiplicative (S →₀ ℕ)`, with generators
`ofAdd (single s 1)`.

## Main definitions

* `TauCeti.DeltaLogStructure.ofGenerators`: the `δ_log`-structure on the prelog structure
  `s ↦ x s` with prescribed values `y s` on the generators.

## Main results

* `TauCeti.DeltaLogStructure.ext_generators`: a `δ_log`-structure on a prelog structure from a free
  commutative monoid is determined by its values on the generators.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037v3, §2, Remarks 2.5 and 2.6.
-/

public section

noncomputable section

open Multiplicative Finsupp

namespace TauCeti

open DeltaRing

namespace DeltaLogStructure

variable {p : ℕ} {A S : Type*} [CommRing A] [DeltaRing p A]

/-- Two `δ_log`-structures on a prelog structure from the free commutative monoid on `S` agreeing on
the generators are equal. -/
theorem ext_generators {α : Multiplicative (S →₀ ℕ) →* A} {D E : DeltaLogStructure p α}
    (h : ∀ s, D.deltaLog (ofAdd (single s 1)) = E.deltaLog (ofAdd (single s 1))) : D = E := by
  ext m
  induction m using Multiplicative.rec with | ofAdd m =>
  induction m using Finsupp.induction_add_single_one with
  | zero => simp
  | add_single_one s m ih => rw [ofAdd_add, D.deltaLog_mul, E.deltaLog_mul, ih, h]

variable [Fact p.Prime] (x y : S → A) (h : ∀ s, x s ^ p * y s = delta p (x s))

variable (p) in
omit [DeltaRing p A] in
/-- The monoid homomorphism `w_log` of `ofGenerators`, sending `s` to `(1, y s)`. -/
private def wittLogGenerators : Multiplicative (S →₀ ℕ) →* TruncatedWittVector p 2 A :=
  freeCommMonoidCharEquiv.symm fun s ↦ TruncatedWittVector.mk p ![1, y s]

omit [DeltaRing p A] in
private theorem wittLogGenerators_coeff_zero (m : Multiplicative (S →₀ ℕ)) :
    (wittLogGenerators p y m).coeff 0 = 1 := by
  have h : (TruncatedWittVector.constantCoeff (p := p) (n := 2) (A := A)).toMonoidHom.comp
      (wittLogGenerators p y) = 1 :=
    freeCommMonoidCharEquiv.injective <| funext fun s ↦ by
      simp [wittLogGenerators, TruncatedWittVector.constantCoeff_apply]
  simpa [TruncatedWittVector.constantCoeff_apply] using DFunLike.congr_fun h m

include h in
private theorem wittSection_eq_teichmuller_mul_wittLogGenerators (m : Multiplicative (S →₀ ℕ)) :
    wittSection p A (freeCommMonoidCharEquiv.symm x m) =
      WittVector.truncate 2 (WittVector.teichmuller p (freeCommMonoidCharEquiv.symm x m)) *
        wittLogGenerators p y m := by
  have h : ((wittSection p A).toMonoidHom.comp
        (freeCommMonoidCharEquiv.symm x)) =
      ((WittVector.truncate (p := p) (R := A) 2).toMonoidHom.comp
        ((WittVector.teichmuller p).comp (freeCommMonoidCharEquiv.symm x))) *
          wittLogGenerators p y :=
    freeCommMonoidCharEquiv.injective <| funext fun s ↦ by
      ext i
      fin_cases i
      · simp [wittLogGenerators]
      · simp [wittLogGenerators, TruncatedWittVector.mul_coeff_one,
          WittVector.teichmuller_coeff_pos p _ 1 one_pos, h]
  exact DFunLike.congr_fun h m

/-- The `δ_log`-structure on the prelog structure `s ↦ x s` from the free commutative monoid on `S`,
with `δ_log s = y s` on the generators, for elements with `x s ^ p * y s = δ (x s)`. -/
def ofGenerators : DeltaLogStructure p (freeCommMonoidCharEquiv.symm x) :=
  equivWittLog.symm ⟨wittLogGenerators p y, wittLogGenerators_coeff_zero y,
    wittSection_eq_teichmuller_mul_wittLogGenerators x y h⟩

/-- The `δ_log`-structure `ofGenerators x y h` has the value `y s` on the generator `s`. -/
@[simp]
theorem deltaLog_ofGenerators (s : S) :
    (ofGenerators x y h).deltaLog (ofAdd (single s 1)) = y s := by
  simp [ofGenerators, wittLogGenerators]

end DeltaLogStructure

end TauCeti
