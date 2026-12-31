/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.Algebra.Group.Submonoid.Telescoping
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Complete filtrations of a derived complete ring

Let `R` be derived `J`-complete for a finitely generated ideal `J` containing an element `g`.
This file gives a criterion for a decreasing filtration `F` of `R` by finitely generated ideals,
finer than the `J`-adic topology (`F r ⊆ J ^ r`), to be complete and separated
(`TauCeti.IsCompleteFiltration`). The topology of `F` need not be the `J`-adic one: `g` need not
be topologically nilpotent for it. Suppose that `J` lies in the radical of each `F r + (g)`, that
`g` is a nonzerodivisor on each `R ⧸ F r` and that `⋂_r (F r + (g)) = (g)`.

* Separatedness: the intersection `K = ⋂_r F r` lies in `(g)`, and `g c ∈ F r` implies `c ∈ F r`, so
  `K = g K`. Hence `K = 0` by derived Nakayama
  (`TauCeti.IsDerivedComplete.eq_bot_of_le_pointwise_smul`).
* Completeness: a sequence that is Cauchy for `F` is `J`-adically Cauchy, so it has a `J`-adic
  limit. This is a limit for `F`, because a power of `J` lies in each `F r + (g ^ n)` and each `F r`
  is `g`-adically closed (`TauCeti.IsDerivedComplete.mem_of_forall_mem_sup_span_pow`).

This applies to the filtrations `r ↦ I_r` and `r ↦ φ(I_r) A` of a transversal prism `(A, I)`, with
`J = (p) + I` and `g = p` (Bhatt and Lurie, *Absolute prismatic cohomology*, §2.2).

## Main results

* `TauCeti.IsDerivedComplete.isCompleteFiltration_of_le_pow`: the criterion.
-/

public section

namespace TauCeti.IsDerivedComplete

open Ideal
open scoped Pointwise

variable {R : Type*} [CommRing R] {J : Ideal R} {g : R}

/-- Let `R` be derived `J`-complete for a finitely generated ideal `J` containing an element `g`,
and let `F` be a decreasing filtration of `R` by finitely generated ideals with `F r ⊆ J ^ r`. If
`J` lies in the radical of each `F r + (g)`, `g` is a nonzerodivisor on each `R ⧸ F r` and
`⋂_r (F r + (g)) = (g)`, then `F` is complete and separated. -/
theorem isCompleteFiltration_of_le_pow (hR : IsDerivedComplete J R) (hJ : J.FG) (hgJ : g ∈ J)
    {F : ℕ → Ideal R} (hanti : Antitone F) (hfg : ∀ r, (F r).FG)
    (hle : ∀ r, F r ≤ J ^ r) (hrad : ∀ r, J ≤ (F r ⊔ span {g}).radical)
    (hreg : ∀ r, IsLeftRegular (Ideal.Quotient.mk (F r) g))
    (hsep : ⨅ r, (F r ⊔ span {g}) = span {g}) : IsCompleteFiltration F := by
  have hRg : IsDerivedComplete (span {g}) R := hR.of_le ((span_singleton_le_iff_mem _).mpr hgJ)
  refine ⟨hanti, fun x hx => ?_, fun x hx => ?_⟩
  · -- Separatedness: `K = ⋂_r F r` satisfies `K ≤ g K`, so it vanishes by derived Nakayama.
    have hK : ⨅ r, F r = ⊥ := hR.eq_bot_of_le_pointwise_smul hgJ fun y hy => by
      rw [Submodule.mem_iInf] at hy
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp <| hsep.le <|
        (Submodule.mem_iInf _).mpr fun r => mem_sup_left (hy r)
      exact Submodule.smul_mem_pointwise_smul c g _ ((Submodule.mem_iInf _).mpr fun r =>
        Ideal.Quotient.isLeftRegular_mk_iff.mp (hreg r) c (hy r))
    exact (Submodule.eq_bot_iff _).mp hK x ((Submodule.mem_iInf _).mpr hx)
  · -- Completeness: the `J`-adic limit is a limit for `F`.
    have hdiff {m n : ℕ} (hmn : m ≤ n) : x m - x n ∈ F m :=
      sub_mem_of_consecutive_sub_mem x hmn fun k hmk _ => by
        rw [← neg_sub]
        exact neg_mem (hanti hmk (hx k))
    obtain ⟨L, hL⟩ := (hR.isPrecomplete hJ).prec fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, mul_top]
      exact hle m (hdiff hmn)
    refine ⟨L, fun r => hRg.mem_of_forall_mem_sup_span_pow (hfg r)
      ((isSMulRegular_algebraMap_iff (R ⧸ F r)).mp ?_) fun n => ?_⟩
    · rw [Ideal.Quotient.algebraMap_eq]
      exact (hreg r).isSMulRegular
    -- A power `J ^ s` lies in `F r + (g ^ n)`.
    obtain ⟨s, hs⟩ := exists_pow_le_of_le_radical_of_fg ((hrad r).trans (radical_le_radical_iff.mpr
      (sup_le (le_sup_left.trans le_radical) ((span_singleton_le_iff_mem _).mpr
        ⟨n, mem_sup_right (mem_span_singleton_self _)⟩)))) hJ
    have hLt := SModEq.sub_mem.mp (hL (max r s))
    rw [smul_eq_mul, mul_top] at hLt
    rw [← neg_sub, ← sub_add_sub_cancel (x r) (x (max r s)) L]
    exact neg_mem (add_mem (mem_sup_left (hdiff (le_max_left r s)))
      (hs (pow_le_pow_right (le_max_right r s) hLt)))

end TauCeti.IsDerivedComplete
