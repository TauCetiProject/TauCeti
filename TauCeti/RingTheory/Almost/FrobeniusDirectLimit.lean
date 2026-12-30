/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import TauCeti.Algebra.Colimit.Module.Semilinear
public import TauCeti.RingTheory.Almost.RootSetup
import TauCeti.RingTheory.Perfection

/-!
# Almost vanishing in a Frobenius direct limit

Let `F` be a Frobenius-semilinear endomorphism of a module over a commutative ring of
prime characteristic `p`. For compatible `p`-power roots `w`, the theorem
`TauCeti.Almost.BasicSetup.isAlmostZero_frobeniusDirectLimit` shows that if a power
of `w 0` kills the module, then every `w n` kills its perfection `F.Perfection`.

## References

* P. Scholze, *Perfectoid spaces*, proof of Proposition 6.11. We isolate the module calculation
  before completion using `LinearMap.Perfection`.
-/

public section

namespace TauCeti.Almost.BasicSetup

open LinearMap.Perfection

variable {V M : Type*} [CommRing V] {p : ℕ} [Fact p.Prime] [CharP V p]
  [AddCommGroup M] [Module V M]

/-- If `(w 0)^N` kills `M`, the direct limit along a Frobenius-semilinear endomorphism
is almost zero for the compatible roots `w`. -/
theorem isAlmostZero_frobeniusDirectLimit (F : M →ₛₗ[_root_.frobenius V p] M)
    {w : ℕ → V} (hw : ∀ n, w (n + 1) ^ p = w n) {N : ℕ} (hN : ∀ x : M, w 0 ^ N • x = 0) :
    (ofCompatibleRoots (Fact.out : p.Prime).two_le hw).IsAlmostZero F.Perfection := by
  have hp : p.Prime := Fact.out
  refine (ofCompatibleRoots_isAlmostZero_iff hp.two_le hw).mpr ?_
  intro n z
  obtain ⟨i, x, rfl⟩ := exists_eq_mk z
  rw [← mk_add_iterate_apply i (n + N), smul_mk, iterate_frobenius]
  have hpow : w n ^ p ^ (i + (n + N)) = w 0 ^ p ^ (i + N) := by
    rw [add_left_comm i n N, pow_add p n, pow_mul]
    rw [← pow_pow_of_succ_pow_eq hw 0 n, zero_add]
  have hle : N ≤ p ^ (i + N) :=
    (Nat.le_add_left N i).trans (Nat.lt_pow_self hp.one_lt).le
  obtain ⟨c, hc⟩ := pow_dvd_pow (w 0) hle
  rw [hpow, hc, mul_comm, mul_smul, hN, smul_zero, map_zero]

end TauCeti.Almost.BasicSetup
