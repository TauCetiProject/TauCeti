/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Hom
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
public import TauCeti.RingTheory.Derivation.PCurvature.Nilpotent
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
* `TauCeti.ModuleConnection.pCurvature_dual_eq_zero_iff`: `ψ_{M^∨}(D) = 0 ↔ ψ_M(D) = 0`.
* `TauCeti.ModuleConnection.IsNilpotentPCurvature.dual`,
  `TauCeti.ModuleConnection.isNilpotentPCurvature_dual_iff`: `c.dual` has nilpotent `p`-curvature
  of exponent `≤ ν` if and only if `c` does.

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

/-- For a finite projective `A`-module `M`, the `p`-curvature of the dual connection vanishes along
`D` if and only if the `p`-curvature of `c` vanishes along `D`. -/
theorem pCurvature_dual_eq_zero_iff [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) :
    c.dual.pCurvature p D = 0 ↔ c.pCurvature p D = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun m ↦ ?_,
    fun h ↦ LinearMap.ext fun f ↦ LinearMap.ext fun m ↦ by simp [pCurvature_dual_apply, h]⟩
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective A M›
  have hsm : s (c.pCurvature p D m) = 0 := by
    ext x
    have hx := congrArg (fun φ ↦ φ (FunLike.evalLinearMap A (M →₀ A) x ∘ₗ s) m) h
    simp only [pCurvature_dual_apply, LinearMap.comp_apply, FunLike.evalLinearMap_apply,
      LinearMap.zero_apply, neg_eq_zero] at hx
    exact hx
  have hId := congrArg (fun φ ↦ φ (c.pCurvature p D m)) hs.symm
  simp only [LinearMap.id_apply, LinearMap.comp_apply, hsm, map_zero] at hId
  exact hId

/-- Iterated `p`-curvature of the dual connection along a list `l` of derivations evaluates on
`(f, m)` as `(-1) ^ l.length` times `f` applied to the reversed product of `c.pCurvature p`. -/
theorem prod_pCurvature_dual_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]
    (l : List (Derivation R A A)) (f : Module.Dual A M) (m : M) :
    (l.map (c.dual.pCurvature p)).prod f m =
      (-1 : A) ^ l.length * f ((l.reverse.map (c.pCurvature p)).prod m) := by
  induction l generalizing m with
  | nil => simp
  | cons D l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_eq_comp, LinearMap.comp_apply,
      pCurvature_dual_apply, ih, List.length_cons, List.reverse_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one, pow_succ', neg_mul, one_mul]

/-- The dual of a connection with nilpotent `p`-curvature of exponent `≤ ν` on a finite projective
module has nilpotent `p`-curvature of exponent `≤ ν`. -/
theorem IsNilpotentPCurvature.dual [Module.Projective A M] [Module.Finite A M]
    {c : ModuleConnection (KaehlerDifferential.D R A) M} {p ν : ℕ} [ExpChar A p]
    (hc : c.IsNilpotentPCurvature p ν) : c.dual.IsNilpotentPCurvature p ν := by
  rw [isNilpotentPCurvature_iff] at hc ⊢
  intro l hl
  ext f m
  rw [prod_pCurvature_dual_apply, hc l.reverse (by simpa using hl), LinearMap.zero_apply,
    map_zero, mul_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- On a finite projective module `M`, the dual connection `c.dual` has nilpotent `p`-curvature of
exponent `≤ ν` if and only if `c` does. -/
theorem isNilpotentPCurvature_dual_iff [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (p ν : ℕ) [ExpChar A p] :
    c.dual.IsNilpotentPCurvature p ν ↔ c.IsNilpotentPCurvature p ν := by
  refine ⟨fun h ↦ ?_, IsNilpotentPCurvature.dual⟩
  rw [isNilpotentPCurvature_iff] at h ⊢
  intro l hl
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective A M›
  ext m
  have hsm : s ((l.map (c.pCurvature p)).prod m) = 0 := by
    ext x
    have hx := congrArg (fun φ ↦ φ (FunLike.evalLinearMap A (M →₀ A) x ∘ₗ s) m)
      (h l.reverse (by simpa using hl))
    rw [prod_pCurvature_dual_apply, List.reverse_reverse, LinearMap.zero_apply,
      LinearMap.zero_apply] at hx
    have hmul := congrArg ((-1 : A) ^ l.reverse.length * ·) hx
    simp only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_zero,
      LinearMap.comp_apply, FunLike.evalLinearMap_apply] at hmul
    exact hmul
  have hId := congrArg (fun φ ↦ φ ((l.map (c.pCurvature p)).prod m)) hs.symm
  simp only [LinearMap.id_apply, LinearMap.comp_apply, hsm, map_zero] at hId
  exact hId

end TauCeti.ModuleConnection
