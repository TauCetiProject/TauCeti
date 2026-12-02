/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# The adic filtration of an adically complete module

Let `I` be an ideal of a commutative ring `R`. If `M` is `I`-adically complete (Mathlib's
`IsAdicComplete`), the `I`-adic filtration `n ↦ I ^ n • M` is a complete separated filtration in
the sense of `TauCeti.IsCompleteFiltration`. So the results on complete filtrations, such as the
invertibility of `1 + T` for `T` raising the filtration
(`TauCeti.IsCompleteFiltration.isUnit_one_add`), apply to `I`-adically complete modules.

## Main results

* `TauCeti.isCompleteFiltration_pow_smul_top`: the `I`-adic filtration `I ^ n • ⊤` of an
  `I`-adically complete module is complete and separated.
-/

public section

namespace TauCeti

/-- **Adic filtrations of adically complete modules are complete.** If `M` is `I`-adically
complete (Mathlib's `IsAdicComplete`), the `I`-adic filtration `n ↦ I ^ n • ⊤` is complete and
separated. -/
theorem isCompleteFiltration_pow_smul_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) [IsAdicComplete I M] :
    IsCompleteFiltration fun n ↦ I ^ n • (⊤ : Submodule R M) where
  antitone _ _ h := Submodule.pow_smul_top_le I M h
  eq_zero_of_forall_mem x hx := IsHausdorff.haus' x fun n ↦ SModEq.zero.2 (hx n)
  exists_limit x hx := by
    -- The differences `x m - x n` for `n ≤ m` lie in `I ^ n • ⊤`, so `x` is `I`-adically Cauchy.
    have hsub : ∀ n m, n ≤ m → x m - x n ∈ I ^ n • (⊤ : Submodule R M) := fun n m hnm ↦ by
      induction m, hnm using Nat.le_induction with
      | base => simp
      | succ m hnm ih =>
        simpa using add_mem (Submodule.pow_smul_top_le I M hnm (hx m)) ih
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' x fun {n m} hnm ↦
      (SModEq.sub_mem.2 (by simpa using neg_mem (hsub n m hnm)))
    exact ⟨L, fun n ↦ SModEq.sub_mem.1 (hL n).symm⟩

end TauCeti
