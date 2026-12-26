/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# The Krull dimension of the tilt of a valuation ring of rank one

A domain in which every nonzero element divides some power of every nonunit has Krull dimension at
most one: a nonzero prime contains a nonzero element, hence a power of every nonunit, hence every
nonunit. For an integrally closed `p`-adically complete domain `V` this condition passes to the tilt
`V♭` (`PreTilt.exists_dvd_pow_of_not_isUnit`), so `V♭` has Krull dimension at most one. In
particular this holds for `O_C♭`, where `C` is a nontrivially normed ultrametric field.

## Main results

* `Ring.KrullDimLE.of_forall_exists_dvd_pow`: the criterion for dimension at most one.
* `PreTilt.krullDimLE_one`: `V♭` has Krull dimension at most one if every nonzero element of `V`
  divides some power of every nonunit.
* `PreTilt.instKrullDimLEOneInteger`: `O_C♭` has Krull dimension at most one.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Section 4.2.
-/

public section

/-- A domain in which every nonzero element divides some power of every nonunit has Krull dimension
at most one. -/
theorem Ring.KrullDimLE.of_forall_exists_dvd_pow {R : Type*} [CommRing R] [IsDomain R]
    (h : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n) : Ring.KrullDimLE 1 R := by
  refine .mk₁' fun I hI hIp ↦ ?_
  obtain ⟨d, hdI, hd⟩ := I.ne_bot_iff.mp hI
  refine ⟨⟨hIp.ne_top, fun J hJ ↦ by_contra fun hJt ↦ ?_⟩⟩
  obtain ⟨x, hxJ, hxI⟩ := exists_mem_notMem_of_lt hJ
  obtain ⟨n, hn⟩ := h (fun hx ↦ hJt (J.eq_top_of_isUnit_mem hxJ hx)) hd
  exact hxI (hIp.mem_of_pow_mem n (I.mem_of_dvd hn hdI))

namespace PreTilt

variable {p : ℕ} [Fact p.Prime]

/-- Let `V` be an integrally closed `p`-adically complete domain in which every nonzero element
divides some power of every nonunit. Then the tilt `V♭` has Krull dimension at most one. -/
theorem krullDimLE_one {V : Type*} [CommRing V] [Fact ¬IsUnit (p : V)]
    [IsAdicComplete (Ideal.span {(p : V)}) V] [IsDomain V] [IsIntegrallyClosed V]
    (hV : ∀ ⦃x d : V⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n) : Ring.KrullDimLE 1 (PreTilt V p) :=
  .of_forall_exists_dvd_pow fun _ _ ↦ exists_dvd_pow_of_not_isUnit hV

open scoped NormedField Valued in
/-- The tilt of the ring of integers of a nontrivially normed ultrametric field has Krull dimension
at most one. -/
instance instKrullDimLEOneInteger {C : Type*} [NontriviallyNormedField C] [IsUltrametricDist C]
    [Fact ¬IsUnit (p : 𝒪[C])] [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])] :
    Ring.KrullDimLE 1 (PreTilt (𝒪[C]) p) :=
  krullDimLE_one fun _ _ ↦ (Valuation.integer.integers
    (NormedField.valuation (K := C))).exists_dvd_pow_of_not_isUnit

end PreTilt

end
