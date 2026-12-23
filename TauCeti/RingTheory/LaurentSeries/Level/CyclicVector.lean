/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CyclicVector
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.RingTheory.LaurentSeries.Level.Basis
import TauCeti.RingTheory.Valuation.LinearIndependent
import TauCeti.Data.Int.LinearCongruence
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Valuation.Orthogonality

/-!
# Cyclic vectors for Laurent series with a prescribed order shift

Give coordinate `i` of a vector the weight `r * ord(x i) + i`. This is its order after
expanding the parameter by a factor of `r` and multiplying by the `i`th power of the
new parameter. Distinct indices give disjoint congruence classes of finite orders.

If an additive operator increases this weight by `a` up to permutation, with `a`
coprime to `r`, every nonzero vector is cyclic. For cyclic monomial systems this
requires no choice of an `r`th root of the dilation in the ground field.

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations*,
  Ann. Fac. Sci. Toulouse Math. (6) **16** (2007), Proposition 1.3.
-/

public section

open Module HahnSeries
open scoped LaurentSeries Fin.CommRing

namespace TauCeti.LaurentSeries

variable {k : Type*} [Field k] (r : ℕ+)
local notation "φ" => Level.ringEquivLaurentSeries k r
local notation "L" => Level k r
local notation "B" => Level.basis k r

private noncomputable def levelOrd : AddValuation L (WithTop ℤ) :=
  (HahnSeries.addVal ℤ k).comap (φ).toRingHom

private theorem levelOrd_eq (x : L) : levelOrd r x = (φ x).orderTop := rfl

private theorem val_term (t : k⸨X⸩) (i : Fin r) :
    levelOrd r (t • B i) = r.val • t.orderTop + ↑(i.val : ℤ) := by
  rw [Level.basis_apply, Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow,
    levelOrd_eq, Level.algebraMap_apply, _root_.LaurentSeries.orderTop_expand,
    levelOrd_eq, Level.ringEquiv_parameter, orderTop_single one_ne_zero, ← WithTop.coe_nsmul,
    nsmul_eq_mul, mul_one]

private theorem val_sum (x : Fin r → k⸨X⸩) :
    levelOrd r ((B).equivFun.symm x) =
      Finset.univ.inf (fun i => r.val • (x i).orderTop + ↑(i.val : ℤ)) := by
  rw [Basis.equivFun_symm_apply, AddValuation.map_sum_eq_inf_of_ne]
  · simp_rw [val_term]
  intro i _ j _ hij hi hj he
  rw [val_term, val_term] at he
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (show (x i).orderTop ≠ ⊤ by
    intro ht; rw [orderTop_eq_top.mp ht] at hi; simp at hi)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (show (x j).orderTop ≠ ⊤ by
    intro ht; rw [orderTop_eq_top.mp ht] at hj; simp at hj)
  rw [← hs, ← ht, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add,
    ← WithTop.coe_add, WithTop.coe_eq_coe, nsmul_eq_mul, nsmul_eq_mul] at he
  apply hij
  apply Fin.ext
  apply Int.eq_of_add_mul_modEq 1 (by simp) (c := 0) i.isLt j.isLt
  apply Int.modEq_iff_dvd.mpr
  refine ⟨s - t, ?_⟩
  simp only [zero_add, mul_one]
  linear_combination -he

private theorem val_perm {ι : Type*} [Fintype ι] [Nonempty ι] (f g : ι → WithTop ℤ) (e : ι ≃ ι)
    (a : ℤ) (h : ∀ i, g (e i) = a + f i) :
    Finset.univ.inf g = a + Finset.univ.inf f := by
  apply le_antisymm
  · obtain ⟨i, _, he⟩ := Finset.univ.exists_mem_eq_inf Finset.univ_nonempty f
    rw [he, ← h]
    exact Finset.inf_le (Finset.mem_univ _)
  · apply Finset.le_inf
    intro j _
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [h]
    exact add_le_add le_rfl (Finset.inf_le (Finset.mem_univ _))

/-- A permutation of coordinates increasing each weighted order by the same amount
coprime to the dimension makes every nonzero vector cyclic. -/
theorem isCyclicVector_of_orderTop_shift (a : ℤ) (hcop : Nat.Coprime a.natAbs r.val)
    (D : AddMonoid.End (Fin r → k⸨X⸩)) (e : Equiv.Perm (Fin r))
    (hD : ∀ x i, r.val • (D x (e i)).orderTop + ↑((e i).val : ℤ) =
      a + (r.val • (x i).orderTop + ↑(i.val : ℤ))) (x : Fin r → k⸨X⸩) (hx : x ≠ 0) :
    IsCyclicVector k⸨X⸩ D r.val x := by
  have hv (t : k⸨X⸩) (ht : t ≠ 0) :
      ∃ s : ℤ, levelOrd r (algebraMap k⸨X⸩ (Level k r) t) = ↑((r : ℤ) * s) := by
    refine ⟨t.order, ?_⟩
    rw [levelOrd_eq, Level.algebraMap_apply, _root_.LaurentSeries.orderTop_expand,
      ← HahnSeries.order_eq_orderTop_of_ne_zero ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hi := (levelOrd r).linearIndependent_iterate_of_coprime (B).equivFun.symm.toLinearMap
    D r a hcop hv
    (fun y => by
      change levelOrd r ((B).equivFun.symm (D y)) = ↑a + levelOrd r ((B).equivFun.symm y)
      rw [val_sum, val_sum]
      exact val_perm _ _ e a (hD y)) x (by
        exact fun h => hx ((B).equivFun.symm.injective (h.trans (map_zero _).symm)))
  exact isCyclicVector_iff_iterate.mpr ⟨hi, hi.span_eq_top_of_card_eq_finrank' (by simp)⟩

/-- Every nonzero vector of a reduced cyclic block is cyclic, even when the
multipliers have arbitrary higher terms above their prescribed orders. -/
theorem isCyclicVector_of_rescale_shift (a : ℤ) (hcop : Nat.Coprime a.natAbs r.val)
    (D : AddMonoid.End (Fin r → k⸨X⸩)) (q : kˣ) (u : Fin r → k⸨X⸩)
    (hu : ∀ i, (u i).orderTop = ↑((a + (i.val : ℤ)) / (r.val : ℤ)))
    (hD : ∀ x i, D x (i + (a : Fin r)) = u i * rescale q (x i))
    (x : Fin r → k⸨X⸩) (hx : x ≠ 0) : IsCyclicVector k⸨X⸩ D r.val x := by
  refine isCyclicVector_of_orderTop_shift r a hcop D (Equiv.addRight (a : Fin r)) ?_ x hx
  intro y i
  have ha := Int.emod_nonneg a (Int.natCast_ne_zero.mpr r.ne_zero)
  have he : (r : ℤ) * ((a + (i : ℤ)) / (r : ℤ)) +
      ((i + (a : Fin r) : Fin r) : ℤ) = a + (i : ℤ) := by
    rw [add_comm i]
    simp [Fin.val_add, Fin.val_intCast, Int.natCast_emod, Int.toNat_of_nonneg ha,
      Int.emod_add_emod, Int.mul_ediv_add_emod]
  simp only [Equiv.coe_addRight, hD, orderTop_mul, hu, orderTop_rescale, smul_add,
    ← WithTop.coe_nsmul, nsmul_eq_mul]
  rw [add_right_comm, ← WithTop.coe_add, he, WithTop.coe_add, add_assoc, add_comm _ (_ • _)]

/-- A reduced cyclic block has no proper nonzero forward-invariant subspace. -/
theorem eq_bot_or_eq_top_of_rescale_shift (a : ℤ) (hcop : Nat.Coprime a.natAbs r.val)
    (D : AddMonoid.End (Fin r → k⸨X⸩)) (q : kˣ) (u : Fin r → k⸨X⸩)
    (hu : ∀ i, (u i).orderTop = ↑((a + (i.val : ℤ)) / (r.val : ℤ)))
    (hD : ∀ x i, D x (i + (a : Fin r)) = u i * rescale q (x i))
    (W : Submodule k⸨X⸩ (Fin r → k⸨X⸩)) (hW : ∀ x ∈ W, D x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact Or.inl h
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hc := isCyclicVector_of_rescale_shift r a hcop D q u hu hD x hn
  exact Or.inr (hc.eq_top_of_mem hx hW)

end TauCeti.LaurentSeries
