/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Curves through a closed point that meet a given open set

Let `A` be a finitely generated algebra over a field, `V(P)` an irreducible closed subset of
`Spec A`, `m ∈ V(P)` a closed point and `D(b)` a basic open set meeting `V(P)`. Then some
irreducible closed subset `V(p)` of `V(P)`, of dimension at most one, passes through `m` and still
meets `D(b)`. If `m ∉ D(b)`, then `V(p)` is a curve through `m` whose generic point lies in
`D(b)`.

This replaces a closed point in the closure of an open set by a point on a curve, so that
statements about specializations can be checked with discrete valuations. In the classical proof
one cuts `V(P)` by hyperplanes through `m` in general position. Here `p` is a prime maximal among
those between `P` and `m` that do not contain `b`: in the local domain `(A ⧸ p)_m` every nonzero
prime contains `b`, so its dimension is at most one, and `A ⧸ p` has the same dimension.

## Main results

* `Ideal.exists_isPrime_notMem_ringKrullDim_quotient_le_one`: the existence of `p`.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Proposition B.6 of arXiv version 1, for curves through a point of the closure of an open set.
-/

public section

namespace Ideal

/-- **A curve through a closed point meeting an open set.** Let `A` be a finitely generated algebra
over a field `k`, `m` a maximal ideal, `P ≤ m` a prime and `b ∉ P`. Then there is a prime `p` with
`P ≤ p ≤ m` and `b ∉ p` such that `A ⧸ p` has Krull dimension at most one. -/
theorem exists_isPrime_notMem_ringKrullDim_quotient_le_one (k : Type*) [Field k] {A : Type*}
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {P m : Ideal A} [P.IsPrime] [m.IsMaximal]
    (hPm : P ≤ m) {b : A} (hb : b ∉ P) :
    ∃ p : Ideal A, p.IsPrime ∧ P ≤ p ∧ p ≤ m ∧ b ∉ p ∧ ringKrullDim (A ⧸ p) ≤ 1 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨p, ⟨hp, hPp, hpm, hbp⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance
    {p : Ideal A | p.IsPrime ∧ P ≤ p ∧ p ≤ m ∧ b ∉ p} ⟨P, ‹_›, le_rfl, hPm, hb⟩
  refine ⟨p, hp, hPp, hpm, hbp, ?_⟩
  -- `M` is the point `m` of the variety with coordinate ring `A ⧸ p`.
  let M : Ideal (A ⧸ p) := m.map (Ideal.Quotient.mk p)
  have hM : M.comap (Ideal.Quotient.mk p) = m := by
    rw [comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, mk_ker, sup_eq_left.mpr hpm]
  have : M.IsMaximal := by
    refine (map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      ‹m.IsMaximal›).resolve_left fun h ↦ ‹m.IsMaximal›.ne_top ?_
    rw [← hM, show M = ⊤ from h, comap_top]
  let L := Localization.AtPrime M
  have hinj : Function.Injective (algebraMap (A ⧸ p) L) :=
    IsLocalization.injective L M.primeCompl_le_nonZeroDivisors
  -- Every nonzero prime of the local domain `L` contains the nonzero image of `b`.
  have hL : Ring.KrullDimLE 1 L := by
    refine TauCeti.krullDimLE_one_of_mem_of_ne_bot
      (f := algebraMap (A ⧸ p) L (Ideal.Quotient.mk p b)) ?_ fun Q hQ hQ0 ↦ ?_
    · rwa [Ne, map_eq_zero_iff _ hinj, Ideal.Quotient.eq_zero_iff_mem]
    · by_contra hbQ
      let q : Ideal (A ⧸ p) := Q.under (A ⧸ p)
      have hq0 : q ≠ ⊥ := fun h ↦ hQ0 <| by
        rw [← IsLocalization.map_under M.primeCompl L Q, show Q.under _ = ⊥ from h, map_bot]
      have hqM : q ≤ M := fun x hx ↦ not_not.mp <| Set.disjoint_right.mp
        ((IsLocalization.isPrime_iff_isPrime_disjoint M.primeCompl L Q).mp hQ).2 hx
      exact hmax (q.comap (Ideal.Quotient.mk p))
        ⟨inferInstance, hPp.trans (lt_comap_mk_of_ne_bot hq0).le, hM ▸ comap_mono hqM, hbQ⟩
        (lt_comap_mk_of_ne_bot hq0)
  rw [← TauCeti.height_eq_ringKrullDim_of_isMaximal k M,
    ← IsLocalization.AtPrime.ringKrullDim_eq_height M L]
  exact Ring.krullDimLE_iff.mp hL

end Ideal
