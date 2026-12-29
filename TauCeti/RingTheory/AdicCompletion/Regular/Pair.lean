/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.AdicCompletion.Iterated
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Weakly regular pairs in adic completions

Let `(a, b)` be a weakly regular pair on a module `M` over a commutative ring `R`: `a` is regular on
`M` and `b` is regular on `M ⧸ a M`. No Noetherian or finiteness hypothesis is made. Then `(a, b)`
is weakly regular on the `a`-adic completion of `M`, on which `b` is moreover regular. Hence on the
`(a, b)`-adic completion, which is the `b`-adic completion of the `a`-adic completion
(`AdicCompletion.iteratedEquivSup`), the pair is weakly regular in both orders. On `M` itself the
pair `(b, a)` need not be weakly regular: `b` may fail to be regular on `M`.

For a `δ`-ring and a pair `(p, d)` this shows that `d` is a nonzerodivisor of the `(p, d)`-adic
completion and that `p` is a nonzerodivisor modulo `d`.

## Main results

* `RingTheory.Sequence.IsWeaklyRegular.adicCompletion_span_left`: the pair on the `a`-adic
  completion.
* `RingTheory.Sequence.IsWeaklyRegular.adicCompletion_span_pair_swap`: the pair in the opposite
  order on the `(a, b)`-adic completion.
* `RingTheory.Sequence.IsWeaklyRegular.adicCompletion_span_pair`: the pair on the `(a, b)`-adic
  completion.
* `RingTheory.Sequence.IsWeaklyRegular.isRegular_algebraMap_adicCompletion`: if `(a, c) = (a, b)`,
  then `c` is a nonzerodivisor of the `(a, b)`-adic completion of the ring.

## References

* The Stacks Project, [Regular sequences](https://stacks.math.columbia.edu/tag/0AUH).
-/

public section

open AdicCompletion Pointwise

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {a b : R}

/-- If `b` is regular on `M ⧸ a M`, then it is regular on `M̂ ⧸ a M̂` for the `a`-adic completion
`M̂` of `M`. -/
theorem IsSMulRegular.quotSMulTop_adicCompletion (h : IsSMulRegular (QuotSMulTop a M) b) :
    IsSMulRegular (QuotSMulTop a (AdicCompletion (Ideal.span {a}) M)) b := by
  have hfg : (Ideal.span {a}).FG := Submodule.fg_span_singleton a
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at h ⊢
  simp only [← Submodule.ideal_span_singleton_smul] at h ⊢
  intro x hx
  -- Write `x = m + y` with `m ∈ M` and `y ∈ a M̂`.
  obtain ⟨_, ⟨m, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp
    ((range_of_sup_smul_top_eq_top hfg M).ge (Submodule.mem_top (x := x)))
  refine add_mem (?_ : _ ∈ (Ideal.span {a} • ⊤ : Submodule R (AdicCompletion _ M))) hy
  rw [smul_add, Submodule.add_mem_iff_left _ (Submodule.smul_mem _ b hy), ← map_smul] at hx
  have hm := h m (comap_of_smul_top_le hfg M hx)
  have h1 := Submodule.mem_map_of_mem (f := of (Ideal.span {a}) M) hm
  rw [Submodule.map_smul''] at h1
  exact Submodule.smul_mono le_rfl le_top h1

namespace RingTheory.Sequence.IsWeaklyRegular

variable (h : IsWeaklyRegular M [a, b])
include h

/-- A weakly regular pair `(a, b)` on `M` is weakly regular on the `a`-adic completion of `M`. -/
theorem adicCompletion_span_left :
    IsWeaklyRegular (AdicCompletion (Ideal.span {a}) M) [a, b] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff] at h ⊢
  exact ⟨h.1.adicCompletion, h.2.quotSMulTop_adicCompletion⟩

/-- If `(a, b)` is a weakly regular pair on `M`, then `(b, a)` is a weakly regular pair on the
`a`-adic completion of `M`. -/
theorem adicCompletion_span_left_swap :
    IsWeaklyRegular (AdicCompletion (Ideal.span {a}) M) [b, a] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨isSMulRegular_of_forall_isSMulRegular_quotient
    h.isSMulRegular_quotient_pow_smul_top_left, ?_⟩
  have h1 := TauCeti.isSMulRegular_quotSMulTop_iff.mp
    (h.adicCompletion_span_left.isSMulRegular_quotSMulTop_pow_swap 1 1)
  simp only [pow_one] at h1
  exact TauCeti.isSMulRegular_quotSMulTop_iff.mpr h1

/-- **A weakly regular pair `(a, b)` on `M` is weakly regular in the opposite order on the
`(a, b)`-adic completion of `M`**: `b` is regular there and `a` is regular modulo `b`. -/
theorem adicCompletion_span_pair_swap :
    IsWeaklyRegular (AdicCompletion (Ideal.span {a, b}) M) [b, a] := by
  rw [Ideal.span_insert, sup_comm]
  exact ((iteratedEquivSup M h.isSMulRegular_quotient_pow_smul_top_left).isWeaklyRegular_congr
    _).mp h.adicCompletion_span_left_swap.adicCompletion_span_left

/-- A weakly regular pair `(a, b)` on `M` is weakly regular on the `(a, b)`-adic completion of
`M`. -/
theorem adicCompletion_span_pair :
    IsWeaklyRegular (AdicCompletion (Ideal.span {a, b}) M) [a, b] := by
  have h' := h.adicCompletion_span_left_swap.adicCompletion_span_left_swap
  rw [Ideal.span_insert, sup_comm]
  exact ((iteratedEquivSup M h.isSMulRegular_quotient_pow_smul_top_left).isWeaklyRegular_congr
    _).mp h'

end RingTheory.Sequence.IsWeaklyRegular

/-- Let `(a, b)` be a weakly regular pair of a ring `R`, and let `c` be an element with
`(a, c) = (a, b)`. Then `c` is a nonzerodivisor of the `(a, b)`-adic completion of `R`, because
`(a, c)` is a weakly regular pair too. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isRegular_algebraMap_adicCompletion {c : R}
    (h : IsWeaklyRegular R [a, b]) (hc : Ideal.span {a, b} = Ideal.span {a, c}) :
    _root_.IsRegular (algebraMap R (AdicCompletion (Ideal.span {a, b}) R) c) := by
  have h' : IsWeaklyRegular R [a, c] :=
    (isWeaklyRegular_append_singleton_iff_of_ofList_eq (rs := [a]) (by
      simpa only [List.singleton_append, Ideal.ofList_pair] using hc)).1 h
  rw [← isLeftRegular_iff_isRegular, hc]
  exact fun x y hxy ↦ ((isWeaklyRegular_cons_iff _ _ _).1 h'.adicCompletion_span_pair_swap).1
    (by simpa [Algebra.smul_def] using hxy)
