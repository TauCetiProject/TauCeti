/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Dual
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import Mathlib.Data.Nat.Choose.Dvd

/-!
# `p`-curvature of the dual connection

For a connection `c : ModuleConnection (KaehlerDifferential.D R A) M` on a finite projective
`A`-module `M` in exponential characteristic `p`, this file deduces **Katz's dual `p`-curvature
sign formula** ([Kat72, Remark 6.0.1]):
`f (c.pCurvature p D m) + c.dual.pCurvature p D f m = 0`.

## Main results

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

/-- In characteristic a prime `p`, a binomial sum `∑ j ≤ p, (p choose j) • f j` collapses to
`f 0 + f p`. -/
private theorem sum_range_choose_nsmul_eq_add {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime)
    [CharP B p] (f : ℕ → B) :
    ∑ j ∈ Finset.range (p + 1), p.choose j • f j = f 0 + f p := by
  rw [Finset.sum_eq_add 0 p hp.ne_zero.symm]
  · simp
  · intro j hj ⟨hj0, hjp⟩
    have hlt : j < p := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjp
    rcases hp.dvd_choose_self hj0 hlt with ⟨q, hq⟩
    rw [hq, mul_smul, ← Nat.cast_smul_eq_nsmul B p, CharP.cast_eq_zero B p, zero_smul]
  · simp
  · simp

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
    rw [sum_range_choose_nsmul_eq_add p hp (fun j ↦
      (c.dual.evalDerivation D ^ j) f ((c.evalDerivation D ^ (p - j)) m))] at hpow
    have hDpow : (D.pPow p) (f m) =
        f ((c.evalDerivation D ^ p) m) + (c.dual.evalDerivation D ^ p) f m := by
      simpa only [Derivation.pPow_apply, pow_zero, one_apply_eq_self, Nat.sub_zero,
        Nat.sub_self] using hpow
    have hsub := add_evalDerivation_dual_apply c (D.pPow p) f m
    have heq : f ((c.evalDerivation D ^ p) m) + (c.dual.evalDerivation D ^ p) f m =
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
