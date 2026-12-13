/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# The `p`-adic completion of a finite abelian group

The `p`-adic completion of a finite abelian group `M` has `p ^ v_p(#M)` elements
(`TauCeti.natCard_adicCompletion_span_singleton`). The completion is computed at a level where the
subgroups `pⁿM` have stabilised: there the completion is `M ⧸ pⁿM`
(`TauCeti.AdicCompletion.eval_bijective_of_pow_smul_eq`), which has as many elements as the kernel
`M[pⁿ]` of multiplication by `pⁿ`, the `p`-primary component of `M`.
-/

public section

open Submodule

open scoped Pointwise

namespace TauCeti

/-- **The `p`-adic completion of a finite abelian group** has `p ^ v_p(#M)` elements: it is the
quotient `M ⧸ pⁿM` for `n ≥ #M`, which has as many elements as the `p`-primary component
`M[pⁿ]`. -/
theorem natCard_adicCompletion_span_singleton (M : Type*) [AddCommGroup M] [Finite M] {p : ℕ}
    (hp : p.Prime) :
    Nat.card (AdicCompletion (Ideal.span {(p : ℤ)}) M) = p ^ (Nat.card M).factorization p := by
  set N := Nat.card M
  set φ : ℕ → M →+ M := fun n ↦ zsmulAddGroupHom ((p : ℤ) ^ n)
  -- `(p)ⁿ M` is the range of multiplication by `pⁿ`
  have hJ (n : ℕ) :
      (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M).toAddSubgroup = (φ n).range := by
    ext x
    rw [Submodule.mem_toAddSubgroup, Ideal.span_singleton_pow,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp [φ]
  -- beyond `#M`, the kernel of multiplication by `pⁿ` is the `p`-primary component
  have hker {n : ℕ} (hn : N ≤ n) : Nat.card (φ n).ker = p ^ N.factorization p := by
    rw [← TauCeti.AddCommGroup.natCard_primaryComponent M hp]
    congr 2
    ext x
    simp only [AddMonoidHom.mem_ker, φ, zsmulAddGroupHom_apply, AddCommGroup.mem_primaryComponent]
    refine ⟨fun h ↦ ⟨n, by rwa [← Nat.cast_pow, natCast_zsmul] at h⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (addOrderOf_dvd_of_nsmul_eq_zero hk)
    have hin : i ≤ n := ((Nat.lt_pow_self hp.one_lt).le.trans (hi ▸ addOrderOf_le_card)).trans hn
    rw [← Nat.cast_pow, natCast_zsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (hi ▸ pow_dvd_pow p hin)
  -- so from `#M` on, `(p)ⁿ M` has index `#(φ n).ker`, independent of `n`
  have hindex {n : ℕ} (hn : N ≤ n) :
      (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ M).toAddSubgroup.index =
        p ^ N.factorization p := by
    rw [hJ, AddSubgroup.index_range, hker hn]
  -- the subgroups `(p)ⁿ M` are constant from `#M` on, since they all have the same index
  have hstab (m : ℕ) (hm : N ≤ m) : (Ideal.span {(p : ℤ)} ^ m • ⊤ : Submodule ℤ M) =
      Ideal.span {(p : ℤ)} ^ N • ⊤ := by
    refine Submodule.toAddSubgroup_injective <| AddSubgroup.eq_of_le_of_card_ge
      (pow_smul_top_le _ M hm) (le_of_eq ?_)
    have h₁ := AddSubgroup.card_mul_index
      (Ideal.span {(p : ℤ)} ^ N • ⊤ : Submodule ℤ M).toAddSubgroup
    have h₂ := AddSubgroup.card_mul_index
      (Ideal.span {(p : ℤ)} ^ m • ⊤ : Submodule ℤ M).toAddSubgroup
    rw [hindex le_rfl] at h₁
    rw [hindex hm] at h₂
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (h₁.trans h₂.symm)
  -- so the completion is the quotient at level `#M`; the quotient module and the quotient group
  -- by `(p)ᴺ M` have the same underlying type, which is what the closing `rfl` uses
  rw [Nat.card_congr (LinearEquiv.ofBijective _
    (AdicCompletion.eval_bijective_of_pow_smul_eq hstab)).toEquiv, ← hindex le_rfl,
    AddSubgroup.index_eq_card]
  rfl

end TauCeti
