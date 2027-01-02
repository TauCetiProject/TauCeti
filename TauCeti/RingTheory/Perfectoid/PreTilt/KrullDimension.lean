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

A ring in which every nonzero element divides some power of every nonunit has Krull dimension at
most one: a nonzero prime contains a nonzero element, hence a power of every nonunit, hence every
nonunit. For a nontrivially normed ultrametric field `C` whose ring of integers `O_C` is
`p`-adically complete, this condition holds in `O_C` and passes to the tilt `O_C♭`
(`PreTilt.exists_dvd_pow_of_not_isUnit`), which therefore has Krull dimension at most one.

## Main results

* `Ring.KrullDimLE.of_forall_exists_dvd_pow`: the criterion for dimension at most one.
* `PreTilt.instKrullDimLEOneInteger`: `O_C♭` has Krull dimension at most one.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Section 4.2.
-/

public section

/-- A ring in which every nonzero element divides some power of every nonunit has Krull dimension at
most one. -/
theorem Ring.KrullDimLE.of_forall_exists_dvd_pow {R : Type*} [CommRing R]
    (h : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n) : Ring.KrullDimLE 1 R := by
  refine .mk₁ fun I hIp ↦ ?_
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact .inl ⟨⟨hIp, le_rfl⟩, fun _ _ _ ↦ bot_le⟩
  -- A nonzero element `d` of `I` divides a power of every nonunit `x`, so `x ∈ I`.
  obtain ⟨d, hdI, hd⟩ := I.ne_bot_iff.mp hI
  refine .inr ⟨⟨hIp.ne_top, fun J hJ ↦ by_contra fun hJt ↦ ?_⟩⟩
  obtain ⟨x, hxJ, hxI⟩ := exists_mem_notMem_of_lt hJ
  obtain ⟨n, hn⟩ := h (fun hx ↦ hJt (J.eq_top_of_isUnit_mem hxJ hx)) hd
  exact hxI (hIp.mem_of_pow_mem n (I.mem_of_dvd hn hdI))

open scoped NormedField Valued in
/-- The tilt of the `p`-adically complete ring of integers of a nontrivially normed ultrametric
field has Krull dimension at most one. -/
instance PreTilt.instKrullDimLEOneInteger {p : ℕ} [Fact p.Prime] {C : Type*}
    [NontriviallyNormedField C] [IsUltrametricDist C] [Fact ¬IsUnit (p : 𝒪[C])]
    [IsAdicComplete (Ideal.span {(p : 𝒪[C])}) (𝒪[C])] : Ring.KrullDimLE 1 (PreTilt (𝒪[C]) p) :=
  .of_forall_exists_dvd_pow fun _ _ ↦ exists_dvd_pow_of_not_isUnit fun _ _ ↦
    (Valuation.integer.integers
      (NormedField.valuation (K := C))).exists_dvd_pow_of_not_isUnit

end
