/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.Algebra.Algebra.SuccessiveApproximation

/-!
# Multiplicative generation along a nilpotent scalar

If `t` is nilpotent and `s` spans an associative algebra, the elements `1 + t • x`
are generated multiplicatively by `1 + (t * c) • b` for scalars `c` and `b ∈ s`.
In a truncated polynomial algebra this allows multiplicative identities on a spanning
set to be extended to arbitrary sums, one power of the variable at a time.

`IsNilpotent.isUnit_one_add_smul` supplies the unit property of these elements.
-/

public section

open scoped Pointwise

/-- If `t` is a nilpotent scalar, then `1 + t • y` is a unit. -/
theorem IsNilpotent.isUnit_one_add_smul {T B : Type*} [CommRing T] [Semiring B]
    [Algebra T B] {t : T} (ht : IsNilpotent t) (y : B) : IsUnit (1 + t • y) := by
  -- `B` is an algebra over the ring `T`, hence a ring.
  let : Ring B := Algebra.semiringToRing T
  refine IsNilpotent.isUnit_one_add ?_
  rw [Algebra.smul_def]
  exact (Algebra.commute_algebraMap_left t y).isNilpotent_mul_right (ht.map _)

namespace Submonoid

/-- To contain every `1 + t • x` for a nilpotent scalar `t`, it suffices for a submonoid
to contain these elements for scalar multiples of a spanning set. This is the case `t ^ n = 0` of
the approximation `Submonoid.exists_one_add_smul_mem_eq_add_pow_smul`. -/
theorem one_add_smul_mem_of_isNilpotent_of_span_eq_top
    {S R : Type*} [CommRing S] [Semiring R] [Algebra S R] (M : Submonoid R)
    {t : S} (ht : IsNilpotent t) {s : Set R} (hs : Submodule.span S s = ⊤)
    (hgen : ∀ b ∈ s, ∀ c : S, 1 + (t * c) • b ∈ M) (x : R) : 1 + t • x ∈ M := by
  let : Ring R := Algebra.semiringToRing S
  obtain ⟨n, hn⟩ := ht
  -- Approximate `1 + t • x` to order `n + 1` by an element of `M`; the error vanishes.
  have hs' : ((⊤ : NonUnitalSubalgebra S R) : Set R) ⊆
      AddSubmonoid.closure ((Set.univ : Set S) • s) := fun y _ ↦ by
    rw [SetLike.mem_coe, ← Submodule.span_eq_closure, hs]
    exact Submodule.mem_top
  obtain ⟨w, -, hw, y, -, rfl⟩ := M.exists_one_add_smul_mem_eq_add_pow_smul (t := t)
    (fun _ _ ↦ NonUnitalAlgebra.mem_top) hs' (by
      rintro _ ⟨c, -, b, hb, rfl⟩ k
      simpa [smul_smul, pow_succ', mul_assoc] using hgen b hb (t ^ k * c))
    (NonUnitalAlgebra.mem_top (x := x)) n
  simpa [hn] using hw

end Submonoid
