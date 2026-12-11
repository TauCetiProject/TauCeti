/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Valuation.PValuation.Basic
import Mathlib.Algebra.CharP.Algebra
import TauCeti.RingTheory.Valuation.Henselian

/-!
# p-valuations in finite extensions of henselian discrete p-valued fields

Let `V` be a p-valuation of p-rank `d` on a field `K` whose ring is henselian with every ideal
principal, that is, a henselian discrete valuation ring, and let `L / K` be a finite extension.
The valuation subring `W` of `L` prolonging `V` is the integral closure of `V`, a free `V`-module
of rank `[L : K]`, so `W / pW ≅ (V / pV) ^ [L : K]` as `V / pV`-modules and `W` is a p-valuation
of p-rank `d · [L : K]`. In Prestel–Roquette's terms, the p-rank is multiplied by
`[Γ_L : Γ_K] · [k_L : k_K]`, which equals `[L : K]` here because `V` is a henselian discrete
valuation ring and `K` has characteristic zero (Lemmas 2.7 and 2.9).

## Main results

* `TauCeti.IsPValuation.of_comap_eq`: the prolongation of a henselian discrete p-valuation of
  p-rank `d` to a finite extension `L / K` is a p-valuation of p-rank `d · [L : K]`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §2.
-/

public section

namespace TauCeti.IsPValuation

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p d : ℕ} {V : ValuationSubring K}
  {W : ValuationSubring L}

/-- **The p-rank of a finite extension of a henselian discrete p-valued field.** If `V` is a
p-valuation of p-rank `d` whose ring is henselian with every ideal principal, and `W` prolongs `V`
to a finite extension `L / K`, then `W` is a p-valuation of p-rank `d · [L : K]`. -/
theorem of_comap_eq (h : IsPValuation p d V) [HenselianRing V (IsLocalRing.maximalIdeal V)]
    [IsPrincipalIdealRing V] [FiniteDimensional K L] (hW : W.comap (algebraMap K L) = V) :
    IsPValuation p (d * Module.finrank K L) W := by
  have := h.charZero
  refine ⟨h.prime, charZero_of_injective_algebraMap (algebraMap K L).injective,
    Nat.mul_pos h.rank_pos Module.finrank_pos, ?_⟩
  rw [W.natCard_quotient_span_singleton_of_comap_eq hW (p : V) (by simp),
    h.card_quotient, pow_mul]

end TauCeti.IsPValuation
