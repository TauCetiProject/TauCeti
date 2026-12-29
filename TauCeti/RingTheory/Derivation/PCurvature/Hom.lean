/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Hom
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.Data.Nat.Choose.Dvd

/-!
# `p`-curvature of Hom and dual connections

Let `c` be a connection on a finite projective `A`-module `M` and `c'` a connection on an
`A`-module `N`, both with values in Kähler differentials, in exponential characteristic `p`. This
file computes the `p`-curvature of the Hom connection,
`(c.hom c').pCurvature p D f m = c'.pCurvature p D (f m) - f (c.pCurvature p D m)`,
and deduces **Katz's dual `p`-curvature sign formula** ([Kat72, Remark 6.0.1]):
`f (c.pCurvature p D m) + c.dual.pCurvature p D f m = 0`.

## Main results

* `TauCeti.ModuleConnection.pCurvature_hom_apply`: the `p`-curvature of the Hom connection.
* `TauCeti.ModuleConnection.pCurvature_hom`, `TauCeti.ModuleConnection.pCurvature_dual`: the same
  formulas as identities of endomorphisms, `ψ_{Hom(M, N)}(D) = (ψ_N(D) ∘ ·) - (· ∘ ψ_M(D))` and
  `ψ_{M^∨}(D) = -ψ_M(D)^∨`.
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

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The `p`-curvature of the Hom connection:
`(ψ_{p, Hom(M, N)}(D) f) m = ψ_{p, N}(D) (f m) - f (ψ_{p, M}(D) m)`. -/
@[simp↓]
theorem pCurvature_hom_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (f : M →ₗ[A] N) (m : M) :
    (c.hom c').pCurvature p D f m = c'.pCurvature p D (f m) - f (c.pCurvature p D m) := by
  obtain _ | ⟨hp⟩ := ‹ExpChar A p›
  · simp
  · have : CharP A p := (expChar_prime_iff A hp).mp ‹ExpChar A p›
    have hpow := evalDerivation_pow_apply_hom c c' D p f m
    rw [hp.sum_range_choose_nsmul_eq_add fun _ ↦
      Module.nsmul_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero A p) _] at hpow
    simp only [pow_zero, one_apply_eq_self, Nat.sub_zero, Nat.sub_self] at hpow
    simp only [pCurvature_apply, LinearMap.sub_apply, evalDerivation_hom_apply, map_sub, hpow]
    abel

/-- **The `p`-curvature of the Hom connection** is `f ↦ ψ_{p, N}(D) ∘ f - f ∘ ψ_{p, M}(D)`. -/
@[simp]
theorem pCurvature_hom [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) :
    (c.hom c').pCurvature p D =
      LinearMap.llcomp A M N N (c'.pCurvature p D) - LinearMap.lcomp A N (c.pCurvature p D) :=
  LinearMap.ext fun f ↦ LinearMap.ext fun m ↦ pCurvature_hom_apply c c' p D f m

/-- The `p`-curvature of the dual connection is the negative transpose of the `p`-curvature:
`(c.dual.pCurvature p D f) m = - f (c.pCurvature p D m)`. -/
@[simp↓]
theorem pCurvature_dual_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (f : Module.Dual A M) (m : M) :
    c.dual.pCurvature p D f m = -f (c.pCurvature p D m) := by
  rw [dual_def, pCurvature_hom_apply, pCurvature_moduleConnection, LinearMap.zero_apply, zero_sub]

/-- **The `p`-curvature of the dual connection** is minus the transpose of `ψ_{p, M}(D)`. -/
@[simp]
theorem pCurvature_dual [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) :
    c.dual.pCurvature p D = -(c.pCurvature p D).dualMap :=
  LinearMap.ext fun f ↦ LinearMap.ext fun m ↦ pCurvature_dual_apply c p D f m

/-- **Katz's dual `p`-curvature sign formula** ([Kat72, Remark 6.0.1]):
`f (ψ_{p, M}(D) m) + (ψ_{p, M^∨}(D) f) m = 0`. -/
theorem add_pCurvature_dual_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (f : Module.Dual A M) (m : M) :
    f (c.pCurvature p D m) + c.dual.pCurvature p D f m = 0 := by
  rw [pCurvature_dual_apply, add_neg_cancel]

end TauCeti.ModuleConnection
