/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Dual
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

/-!
# `p`-curvature of the dual connection

For a connection `c : ModuleConnection (KaehlerDifferential.D R A) M` on a finite projective
`A`-module `M` in exponential characteristic `p`, this file proves the iterated Leibniz identity
for `D^[k] (f m)` via `c` and `c.dual` and deduces **Katz's dual `p`-curvature sign formula**
([Kat72, Remark 6.0.1]):
`f (c.pCurvature p D m) + c.dual.pCurvature p D f m = 0`.

## Main results

* `TauCeti.ModuleConnection.iterate_apply_dual`: iterated Leibniz rule for `D^[k] (f m)`.
* `TauCeti.ModuleConnection.add_pCurvature_dual_apply`,
  `TauCeti.ModuleConnection.pCurvature_dual_apply`: Katz's dual `p`-curvature sign
  `f (ψ_p(D) m) + (ψ^∨_p(D) f) m = 0` ([Kat72, Remark 6.0.1]).

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Remark 6.0.1.
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Iterated Leibniz formula for `D^[k] (f m)` via `c` and `c.dual`. -/
theorem iterate_apply_dual [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A) (k : ℕ)
    (f : Module.Dual A M) (m : M) :
    D^[k] (f m) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j) •
          ((c.dual.evalDerivation D ^ j) f ((c.evalDerivation D ^ (k - j)) m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [map_nsmul, ← add_evalDerivation_dual_apply c D, nsmul_add, Finset.sum_add_distrib]
    rw [Finset.sum_choose_succ_nsmul (fun i j ↦
      (c.dual.evalDerivation D ^ i) f ((c.evalDerivation D ^ j) m)) k]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.sub_add_comm hjle, pow_succ', mul_apply_eq_comp]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_apply_eq_comp]

/-- **Katz's dual `p`-curvature sign formula** ([Kat72, Remark 6.0.1]):
`f (ψ_{p, M}(D) m) + (ψ_{p, M^∨}(D) f) m = 0`. -/
theorem add_pCurvature_dual_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (f : Module.Dual A M) (m : M) :
    f (c.pCurvature p D m) + c.dual.pCurvature p D f m = 0 := by
  obtain _ | ⟨hp⟩ := ‹ExpChar A p›
  · simp
  · have : CharP A p := (expChar_prime_iff A hp).mp ‹ExpChar A p›
    have hpow := iterate_apply_dual c D p f m
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    -- In characteristic `p`, all intermediate binomial terms `0 < j < p` vanish.
    have hsum :
        ∑ j ∈ Finset.range (p + 1),
            p.choose j •
              ((c.dual.evalDerivation D ^ j) f ((c.evalDerivation D ^ (p - j)) m)) =
          (c.dual.evalDerivation D ^ p) f m + f ((c.evalDerivation D ^ p) m) := by
      rw [Finset.sum_range_succ, ← hp1, Finset.sum_range_succ']
      have hmid :
          ∑ j ∈ Finset.range (p - 1),
              (p - 1 + 1).choose (j + 1) •
                ((c.dual.evalDerivation D ^ (j + 1)) f
                  ((c.evalDerivation D ^ (p - 1 + 1 - (j + 1))) m)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [hp1]
        have hlt : j + 1 < p := by have := Finset.mem_range.mp hj; omega
        rcases hp.dvd_choose_self (Nat.succ_ne_zero j) hlt with ⟨q, hq⟩
        rw [hq, mul_smul, ← Nat.cast_smul_eq_nsmul A p, CharP.cast_eq_zero A p, zero_smul]
      rw [hmid, zero_add, hp1]
      simp [add_comm]
    rw [hsum] at hpow
    have hDpow : (D.pPow p) (f m) =
        (c.dual.evalDerivation D ^ p) f m + f ((c.evalDerivation D ^ p) m) := by
      simpa only [Derivation.pPow_apply] using hpow
    have hsub := add_evalDerivation_dual_apply c (D.pPow p) f m
    have heq : (c.dual.evalDerivation D ^ p) f m + f ((c.evalDerivation D ^ p) m) =
        f (c.evalDerivation (D.pPow p) m) + c.dual.evalDerivation (D.pPow p) f m :=
      hDpow.symm.trans hsub.symm
    rw [pCurvature_apply, pCurvature_apply, map_sub, LinearMap.sub_apply]
    linear_combination heq

/-- The `p`-curvature of the dual connection is the negative transpose of the `p`-curvature:
`(c.dual.pCurvature p D f) m = - f (c.pCurvature p D m)`. -/
theorem pCurvature_dual_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (f : Module.Dual A M) (m : M) :
    c.dual.pCurvature p D f m = -f (c.pCurvature p D m) :=
  eq_neg_of_add_eq_zero_right (add_pCurvature_dual_apply c p D f m)

end TauCeti.ModuleConnection
