/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.DeltaRing.Distinguished
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.PrimePair
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Regular sequences of Frobenius iterates

Let `φ` be a Frobenius lift on a ring `A`. If `(p, x)` is a regular sequence on an `A`-module, then
so is `(p, φ^r(x))` for every `r`, because `φ^r(x) ≡ x ^ (p ^ r)` modulo `p`.

Now let `A` be a `p`-adically separated `δ`-ring with `p` in the Jacobson radical, and let `d ∈ A`
be distinguished with `(p, d)` a regular sequence. Then `(φ^r(d), φ^s(d))` is a regular sequence for
all `r ≠ s`. Indeed `φ^r(d)` is a nonzerodivisor since `(p, φ^r(d))` is regular and `A` is
`p`-adically separated, `p` is a nonzerodivisor modulo `φ^r(d)`, and `p ∈ (φ^r(d), φ^s(d))`, so that
`φ^s(d)` is a nonzerodivisor modulo `φ^r(d)` as well. This is the lemma of Anschütz and Le Bras on
transversal prisms, for which see `TauCeti.Prism.isRegular_frobenius_pow_frobenius_pow`.

## Main results

* `TauCeti.DeltaRing.IsFrobeniusLift.isWeaklyRegular_natCast_pow_apply` and
  `TauCeti.DeltaRing.IsFrobeniusLift.isRegular_natCast_pow_apply`: the sequence `(p, φ^r(x))`.
* `TauCeti.DeltaRing.IsDistinguished.isWeaklyRegular_frobenius_pow_frobenius_pow` and
  `TauCeti.DeltaRing.IsDistinguished.isRegular_frobenius_pow_frobenius_pow`: the sequence
  `(φ^r(d), φ^s(d))`.

## References

* J. Anschütz and A.-C. Le Bras, *Prismatic Dieudonné theory*, arXiv:1907.10525, Lemma 2.1.7.
-/

public section

namespace TauCeti.DeltaRing

open Ideal RingTheory.Sequence

variable {p : ℕ} {A : Type*} [CommRing A]

section FrobeniusLift

variable {φ : A →+* A} (hφ : IsFrobeniusLift p φ) {M : Type*} [AddCommGroup M] [Module A M] {x : A}
include hφ

/-- The iterates of a Frobenius lift carry `x` into the ideal `(p, x)`. -/
theorem IsFrobeniusLift.pow_apply_mem_span_natCast_self (x : A) (r : ℕ) :
    (φ ^ r) x ∈ span {(p : A), x} := by
  induction r with
  | zero =>
    rw [pow_zero, RingHom.one_def, RingHom.id_apply]
    exact subset_span (Set.mem_insert_of_mem _ rfl)
  | succ r ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]
    exact span_le.mpr (Set.pair_subset (subset_span (Set.mem_insert _ _)) ih)
      (hφ.mem_span_natCast_self _)

/-- If `(p, x)` is a weakly regular sequence on a module, then so is `(p, φ^r(x))` for a Frobenius
lift `φ`. -/
theorem IsFrobeniusLift.isWeaklyRegular_natCast_pow_apply (h : IsWeaklyRegular M [(p : A), x])
    (r : ℕ) : IsWeaklyRegular M [(p : A), (φ ^ r) x] := by
  rw [isWeaklyRegular_cons_iff', List.map_singleton, isWeaklyRegular_singleton_iff] at h ⊢
  rw [hφ.mk_pow_apply]
  exact ⟨h.1, h.2.pow _⟩

/-- If `(p, x)` is a regular sequence on a module, then so is `(p, φ^r(x))` for a Frobenius
lift `φ`. -/
theorem IsFrobeniusLift.isRegular_natCast_pow_apply
    (h : RingTheory.Sequence.IsRegular M [(p : A), x]) (r : ℕ) :
    RingTheory.Sequence.IsRegular M [(p : A), (φ ^ r) x] where
  toIsWeaklyRegular := hφ.isWeaklyRegular_natCast_pow_apply h.toIsWeaklyRegular r
  top_ne_smul := (ne_top_of_le_ne_top h.top_ne_smul.symm <| Submodule.smul_mono_left <| by
    rw [ofList_pair, ofList_pair]
    exact span_le.mpr (Set.pair_subset (subset_span (Set.mem_insert _ _))
      (hφ.pow_apply_mem_span_natCast_self x r))).symm

end FrobeniusLift

variable [hp : Fact p.Prime] [DeltaRing p A] [IsHausdorff (span {(p : A)}) A] {d : A}

/-- Let `A` be a `p`-adically separated `δ`-ring with `p` in the Jacobson radical, and `d` a
distinguished element such that `(p, d)` is a weakly regular sequence. Then `(φ^r(d), φ^s(d))` is a
weakly regular sequence for all `r ≠ s`. -/
theorem IsDistinguished.isWeaklyRegular_frobenius_pow_frobenius_pow (hd : IsDistinguished p d)
    (hpJ : (p : A) ∈ Ring.jacobson A) (h : IsWeaklyRegular A [(p : A), d]) {r s : ℕ}
    (hrs : r ≠ s) : IsWeaklyRegular A [(frobenius p A ^ r) d, (frobenius p A ^ s) d] := by
  have hr := (isFrobeniusLift_frobenius p A).isWeaklyRegular_natCast_pow_apply h r
  refine isWeaklyRegular_pair_of_dvd_mul_left hr.isSMulRegular_right fun z hz ↦ ?_
  -- `p` is a nonzerodivisor modulo `φ^r(d)`, so it suffices that `φ^r(d)` divides `p z`.
  have hreg := hr.isSMulRegular_quotient_pow_smul_top 1
  rw [pow_one, smul_eq_mul, mul_top] at hreg
  refine dvd_of_dvd_mul_left_of_isSMulRegular_quotient hreg ?_
  have hmem := natCast_mem_map_frobenius_pow_sup_map_frobenius_pow hpJ
    (hd.natCast_mem_sup_map_frobenius (mem_span_singleton_self d)) hrs
  rw [map_span, map_span, Set.image_singleton, Set.image_singleton, ← span_insert] at hmem
  obtain ⟨a, b, hab⟩ := mem_span_pair.mp hmem
  rw [← hab, add_mul, mul_right_comm, mul_assoc b]
  exact dvd_add (dvd_mul_left _ _) (hz.mul_left b)

/-- Let `A` be a `p`-adically separated `δ`-ring with `p` in the Jacobson radical, and `d` a
distinguished element such that `(p, d)` is a regular sequence. Then `(φ^r(d), φ^s(d))` is a regular
sequence for all `r ≠ s`. -/
theorem IsDistinguished.isRegular_frobenius_pow_frobenius_pow (hd : IsDistinguished p d)
    (hpJ : (p : A) ∈ Ring.jacobson A) (h : RingTheory.Sequence.IsRegular A [(p : A), d]) {r s : ℕ}
    (hrs : r ≠ s) :
    RingTheory.Sequence.IsRegular A [(frobenius p A ^ r) d, (frobenius p A ^ s) d] where
  toIsWeaklyRegular := hd.isWeaklyRegular_frobenius_pow_frobenius_pow hpJ h.toIsWeaklyRegular hrs
  top_ne_smul := (ne_top_of_le_ne_top h.top_ne_smul.symm <| Submodule.smul_mono_left <| by
    rw [ofList_pair, ofList_pair]
    exact span_le.mpr (Set.pair_subset
      ((isFrobeniusLift_frobenius p A).pow_apply_mem_span_natCast_self d r)
      ((isFrobeniusLift_frobenius p A).pow_apply_mem_span_natCast_self d s))).symm

end TauCeti.DeltaRing
