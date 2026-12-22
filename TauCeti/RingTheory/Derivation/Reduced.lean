/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Nilpotent.Defs
import TauCeti.RingTheory.Derivation.MinimalPrime
import TauCeti.RingTheory.Finiteness.Nakayama.Tangent

/-!
# Finite algebras with enough derivations in characteristic zero

Let `K` be a field of characteristic zero and `R` an Artinian `K`-algebra, for instance a finite
one. Every derivation `D` of `R` maps the kernel of every `K`-point `c : R → K` into itself, since
that kernel is a prime of an Artinian ring, hence minimal
(`Derivation.apply_mem_of_isArtinianRing`). So `c ∘ D` vanishes on all of `R`, as `D` kills the
constants.

Suppose moreover that `K` is algebraically closed and that every tangent vector at every
`K`-point comes from a derivation: for every `K`-algebra map `v : R → K[ε]` reducing to `c`, some
derivation `D` has `v = c + ε (c ∘ D)`. Then every tangent vector of `R` vanishes, so by
Nakayama's lemma in tangent form each maximal ideal is killed by an element outside it, and every
nonzero `s ∈ R` is nonzero at some `K`-point: a `K`-point killing the annihilator of `s` does not
kill `s`. In particular `R` is reduced.

This is the algebraic content of Cartier's theorem that a finite group scheme over a field of
characteristic zero is reduced: there translations carry a tangent vector at one point to a
derivation of the whole coordinate ring.

Both hypotheses on `K` are needed. Over `𝔽_p` the algebra `𝔽_p[x] ⧸ (x ^ p)` has the derivation
`d/dx` and is not reduced; over `ℝ` the algebra `ℂ` has no `ℝ`-points at all.

## Main results

* `Derivation.algHom_apply_eq_zero`: in characteristic zero, `c (D f) = 0` for every `K`-point
  `c` and derivation `D` of an Artinian `K`-algebra.
* `TauCeti.exists_algHom_apply_ne_zero_of_forall_tangent`: if every tangent vector at every
  `K`-point of a finite algebra over an algebraically closed field of characteristic zero comes
  from a derivation, the `K`-points separate the elements from `0`.
* `TauCeti.isReduced_of_forall_tangent`: such an algebra is reduced.

## References

* P. Cartier, *Groupes algébriques et groupes formels* (1962); D. Mumford, *Abelian Varieties*,
  §11, Theorem 1.
* Adapted from `New.Variety.point_snd_eq_zero_of_section` and `New.Variety.cartier` in
  `src/Lib/Shimura/CongruenceRelation/KernelReduction.lean` of
  leanprover-community/riemann-hypothesis
  (<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`, Apache 2.0).
-/

public section

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- In characteristic zero, every `K`-point `c` of an Artinian `K`-algebra `R`, for instance a
finite one, kills the image of every derivation of `R`: `c (D f) = 0`. -/
theorem Derivation.algHom_apply_eq_zero [CharZero K] [IsArtinianRing R] (D : Derivation K R R)
    (c : R →ₐ[K] K) (f : R) : c (D f) = 0 := by
  have : (RingHom.ker (c : R →+* K)).IsPrime := RingHom.ker_isPrime _
  -- `f - c f` lies in the prime `ker c`, which `D` preserves, and `D` kills constants.
  have h := D.apply_mem_of_isArtinianRing (P := RingHom.ker (c : R →+* K))
    (fun n hn ↦ by simpa [RingHom.mem_ker] using hn)
    (x := f - algebraMap K R (c f)) (by simp [RingHom.mem_ker])
  rwa [map_sub, D.map_algebraMap, sub_zero, RingHom.mem_ker] at h

namespace TauCeti

variable [Module.Finite K R] [IsAlgClosed K] [CharZero K]

/-- Let `R` be a finite algebra over an algebraically closed field `K` of characteristic zero in
which every tangent vector at every `K`-point comes from a derivation: for every `K`-point `c`
and `K`-algebra map `v : R → K[ε]` reducing to `c`, some derivation `D` has
`(v r).snd = c (D r)`. Then every nonzero `s : R` is nonzero at some `K`-point. -/
theorem exists_algHom_apply_ne_zero_of_forall_tangent
    (h : ∀ (c : R →ₐ[K] K) (v : R →ₐ[K] DualNumber K), (∀ r, (v r).fst = c r) →
      ∃ D : Derivation K R R, ∀ r, (v r).snd = c (D r))
    {s : R} (hs : s ≠ 0) : ∃ c : R →ₐ[K] K, c s ≠ 0 := by
  -- A `K`-point `c` kills the annihilator `J` of `s`: the quotient by a maximal ideal above `J`
  -- is a finite field extension of `K`.
  let J := Ideal.torsionOf R R s
  have hJ : J ≠ ⊤ := by simpa [J] using hs
  obtain ⟨m, hm, hJm⟩ := J.exists_le_maximal hJ
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let c : R →ₐ[K] K := IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ K m)
  have hc : J ≤ RingHom.ker (c : R →+* K) := fun a ha ↦ by
    simp [c, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr (hJm ha)]
  refine ⟨c, fun hcs ↦ ?_⟩
  -- Every tangent vector at `c` vanishes, so some `b` with `c b ≠ 0` kills `ker c`.
  obtain ⟨b, hb, hcb⟩ := exists_mem_colon_and_apply_ne_zero_of_tangent_of_finiteType
    (x := c) (o := c) (by ext; simp) (RingHom.ker_isPrime _) (I := ⊥) bot_le
    fun v hv _ r ↦ by
      obtain ⟨D, hD⟩ := h c v hv
      have : IsArtinianRing R := IsArtinianRing.of_finite K R
      rw [hD, D.algHom_apply_eq_zero]
  -- `b` then kills `s ∈ ker c`, so `b ∈ J ≤ ker c`.
  exact hcb (hc ((Ideal.mem_torsionOf_iff _ _).mpr
    ((Submodule.mem_bot _).mp (Submodule.mem_colon.mp hb s hcs))))

/-- A finite algebra over an algebraically closed field of characteristic zero in which every
tangent vector at every `K`-point comes from a derivation is reduced. -/
theorem isReduced_of_forall_tangent
    (h : ∀ (c : R →ₐ[K] K) (v : R →ₐ[K] DualNumber K), (∀ r, (v r).fst = c r) →
      ∃ D : Derivation K R R, ∀ r, (v r).snd = c (D r)) :
    IsReduced R := by
  refine ⟨fun s hs ↦ by_contra fun hs0 ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_algHom_apply_ne_zero_of_forall_tangent h hs0
  exact hc ((hs.map c).eq_zero)

end TauCeti
