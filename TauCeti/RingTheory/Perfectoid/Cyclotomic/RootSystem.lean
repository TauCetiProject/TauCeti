/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
public import TauCeti.RingTheory.Perfectoid.Untilt
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Primitive compatible systems of `p`-power roots of unity in a tilt

Let `A` be a `p`-adically complete ring with tilt `A♭ = PreTilt A p`. An element `ε ∈ A♭` is a
compatible system `(ε♯, (ε ^ (1 / p))♯, (ε ^ (1 / p²))♯, …)` of `p`-power roots of `ε♯ ∈ A`, read
off by the untilts of the inverse Frobenius iterates of `ε`. We call `ε` a *primitive root system*
(`PreTilt.IsPrimitiveRootSystem`) when `ε♯ = 1` and `(ε ^ (1 / p))♯ ≠ 1`. Then for every `n` the
untilt of `ε ^ (1 / p ^ n)` is a primitive `p ^ n`-th root of unity, and the condition says exactly
that `(ε ^ (1 / p))♯` is a primitive `p`-th root of unity, the hypothesis under which
the cyclotomic periods `μ = [ε] - 1` and `ξ = ∑_{j < p} [ε ^ (1 / p)] ^ j` of `A_inf = W(A♭)`
generate the expected kernels. In the main example `A = O_C` for a complete algebraically closed
extension `C` of `ℚ_p` and `ε = (1, ζ_p, ζ_{p²}, …)`.

The trivial system `ε = 1` is not primitive; it gives `μ = 0`. If `ε` is primitive, then the
delayed system `ε ^ p` is not: it has `(ε ^ p) ^ (1 / p) = ε` with untilt `1`, although its second
root `ε ^ (1 / p)` still has untilt different from `1`.

## Main definitions

* `PreTilt.IsPrimitiveRootSystem`: `ε♯ = 1` and `(ε ^ (1 / p))♯ ≠ 1`.

## Main results

* `PreTilt.IsPrimitiveRootSystem.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm`: the untilt
  of `ε ^ (1 / p ^ n)` is a primitive `p ^ n`-th root of unity.
* `PreTilt.IsPrimitiveRootSystem.hasEnoughRootsOfUnity`: if `A` is a domain whose tilt has a
  primitive root system, then `A` has enough `p ^ n`-th roots of unity for every `n`, so that
  Mathlib's cyclotomic character of `A` is described by its action on these roots of unity.
* `PreTilt.isPrimitiveRootSystem_iff_isPrimitiveRoot`: `ε` is a primitive root system if and only
  if `(ε ^ (1 / p))♯` is a primitive `p`-th root of unity.
* `PreTilt.not_isPrimitiveRootSystem_one`,
  `PreTilt.IsPrimitiveRootSystem.not_isPrimitiveRootSystem_frobeniusEquiv`: the trivial and the
  delayed systems are not primitive.
* `PreTilt.exists_isPrimitiveRootSystem`: an absolutely integrally closed domain in which `p ≠ 0`,
  such as `O_C`, has a primitive root system in its tilt.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, §1.2 and Example 3.16.
-/

public section

open Ideal

namespace PreTilt

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

/-- An element `ε` of the tilt `A♭` is a *primitive root system* if `ε♯ = 1` and
`(ε ^ (1 / p))♯ ≠ 1`. Then the untilts of the `ε ^ (1 / p ^ n)` form a compatible system of
primitive `p ^ n`-th roots of unity
(`IsPrimitiveRootSystem.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm`). -/
structure IsPrimitiveRootSystem (ε : PreTilt A p) : Prop where
  /-- The untilt of `ε` is `1`. -/
  untilt_eq_one : ε.untilt = 1
  /-- The untilt of `ε ^ (1 / p)` is not `1`. -/
  untilt_frobeniusEquiv_symm_ne_one : ((frobeniusEquiv (PreTilt A p) p).symm ε).untilt ≠ 1

namespace IsPrimitiveRootSystem

variable {ε : PreTilt A p}

/-- For a primitive root system `ε`, the untilt of `ε ^ (1 / p ^ n)` is a primitive `p ^ n`-th
root of unity. The untilts are compatible: the `p`-th power of the `(n + 1)`-st is the `n`-th
(`PreTilt.untilt_iterate_frobeniusEquiv_symm_succ_pow`). -/
theorem isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm (h : IsPrimitiveRootSystem ε) (n : ℕ) :
    IsPrimitiveRoot (((frobeniusEquiv (PreTilt A p) p).symm^[n] ε).untilt) (p ^ n) := by
  cases n with
  | zero => simp [h.untilt_eq_one]
  | succ k =>
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime_pow ?_ ?_
    · rw [Function.iterate_succ_apply, untilt_iterate_frobeniusEquiv_symm_pow]
      exact h.untilt_frobeniusEquiv_symm_ne_one
    · rw [untilt_iterate_frobeniusEquiv_symm_pow, h.untilt_eq_one]

/-- For a primitive root system `ε`, the untilt of `ε ^ (1 / p)` is a primitive `p`-th root of
unity. -/
theorem isPrimitiveRoot_untilt_frobeniusEquiv_symm (h : IsPrimitiveRootSystem ε) :
    IsPrimitiveRoot ((frobeniusEquiv (PreTilt A p) p).symm ε).untilt p := by
  simpa using h.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm 1

open TauCeti.Perfectoid _root_.WittVector in
/-- Over a domain with principal Fontaine kernel, the cyclotomic period of any primitive
root system generates that kernel. -/
theorem ker_fontaineTheta_eq_span_xi_of_ker_eq_span [IsDomain A] (h : IsPrimitiveRootSystem ε)
    {ξ : WittVector p (PreTilt A p)} (hξ : RingHom.ker (fontaineTheta A p) = span {ξ}) :
    RingHom.ker (fontaineTheta A p) = span {xi p ε} := by
  have hr := h.isPrimitiveRoot_untilt_frobeniusEquiv_symm
  have hm := RingHom.mem_ker.mpr (ε.fontaineTheta_xi_eq_zero hr)
  have hd := ε.isDistinguished_xi hr.pow_eq_one
  have h₀ := coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta
    (hξ ▸ mem_span_singleton_self ξ : ξ ∈ RingHom.ker (fontaineTheta A p))
  rw [hξ] at hm ⊢
  obtain ⟨y, hy⟩ := mem_span_singleton'.mp hm
  rw [← hy] at hd ⊢
  exact (span_singleton_mul_left_unit
    ((isDistinguished_mul_iff_of_coeff_zero_mem_jacobson h₀ y).mp hd).1 ξ).symm

/-- A primitive root system is not `1`. -/
theorem ne_one (h : IsPrimitiveRootSystem ε) : ε ≠ 1 :=
  ε.ne_one_of_isPrimitiveRoot h.isPrimitiveRoot_untilt_frobeniusEquiv_symm

/-- The delayed system `ε ^ p` of a primitive root system `ε` is not primitive: its `p`-th root
is `ε`, whose untilt is `1`. -/
theorem not_isPrimitiveRootSystem_frobeniusEquiv (h : IsPrimitiveRootSystem ε) :
    ¬IsPrimitiveRootSystem (frobeniusEquiv (PreTilt A p) p ε) := fun h' ↦
  h'.untilt_frobeniusEquiv_symm_ne_one (by rw [RingEquiv.symm_apply_apply, h.untilt_eq_one])

/-- If the tilt of a domain `A` has a primitive root system, then `A` has enough `p ^ n`-th roots
of unity for every `n`: a primitive one, and a cyclic group of them. So Mathlib's cyclotomic
character of an action on `A` is characterised by its action on these roots of unity
(`cyclotomicCharacter.spec`) rather than taking its default value. -/
theorem hasEnoughRootsOfUnity [IsDomain A] (h : IsPrimitiveRootSystem ε) (n : ℕ) :
    HasEnoughRootsOfUnity A (p ^ n) :=
  ⟨⟨_, h.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm n⟩, rootsOfUnity.isCyclic _ _⟩

end IsPrimitiveRootSystem

/-- The trivial system `ε = 1` is not a primitive root system. -/
theorem not_isPrimitiveRootSystem_one : ¬IsPrimitiveRootSystem (1 : PreTilt A p) :=
  fun h ↦ h.ne_one rfl

/-- `ε` is a primitive root system exactly when the untilt of `ε ^ (1 / p)` is a
primitive `p`-th root of unity, the hypothesis of the cyclotomic kernel theorems such as
`PreTilt.ker_fontaineTheta_eq_span_xi`. -/
theorem isPrimitiveRootSystem_iff_isPrimitiveRoot {ε : PreTilt A p} :
    IsPrimitiveRootSystem ε ↔
      IsPrimitiveRoot ((frobeniusEquiv (PreTilt A p) p).symm ε).untilt p :=
  ⟨IsPrimitiveRootSystem.isPrimitiveRoot_untilt_frobeniusEquiv_symm, fun h ↦
    ⟨untilt_eq_one_of_isPrimitiveRoot ε h, h.ne_one hp.out.one_lt⟩⟩

/-- **Existence of a primitive root system.** If `A` is an absolutely integrally closed domain in
which `p ≠ 0`, for instance the ring of integers of a complete algebraically closed extension of
`ℚ_p`, then its tilt contains a primitive root system. -/
theorem exists_isPrimitiveRootSystem [IsDomain A] [TauCeti.IsAbsolutelyIntegrallyClosed A]
    [NeZero (p : A)] : ∃ ε : PreTilt A p, IsPrimitiveRootSystem ε := by
  obtain ⟨ζ, hζ⟩ := TauCeti.IsAbsolutelyIntegrallyClosed.exists_root
    (Polynomial.cyclotomic p A) (Polynomial.cyclotomic.monic p A) (by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp.out]
      exact Nat.sub_pos_of_lt hp.out.one_lt)
  obtain ⟨e, rfl⟩ := untilt_surjective (A := A) (p := p) (fun a ↦
    TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a hp.out.pos) ζ
  refine ⟨frobeniusEquiv (PreTilt A p) p e, isPrimitiveRootSystem_iff_isPrimitiveRoot.mpr ?_⟩
  rw [RingEquiv.symm_apply_apply]
  exact Polynomial.isRoot_cyclotomic_iff.mp hζ

end PreTilt
