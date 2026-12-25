/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.QuotSMulTop

/-!
# Almost exactness and reduction modulo an element

Let `I` be an idempotent ideal of a commutative ring `V` and `ϖ : V`. For a complex of `V`-modules,
this file compares "the homology is killed by `I`" for the complex and for its reduction modulo `ϖ`,
under torsion-freeness and `ϖ`-adic completeness assumptions on the terms. This is how almost
exactness is lifted from characteristic `p`. The condition "the homology at `B` of `A → B → C` is
killed by `I`" is written as `I • ker g ≤ range f`.

## Main results

* `TauCeti.LinearMap.le_range_of_le_range_sup_smul`: successive approximation, a submodule `N` with
  `N ≤ range f + ϖ N` lies in the range of `f`, given precompleteness and separatedness.
* `TauCeti.Almost.smul_ker_le_range_of_quotSMulTop`: almost exactness of the reduction modulo `ϖ`
  implies almost exactness, when `A` is `ϖ`-adically precomplete, `B` is `ϖ`-adically separated
  and `ϖ` is regular on `C`.
* `TauCeti.Almost.smul_ker_quotSMulTop_le_range`: almost exactness at two consecutive places implies
  almost exactness of the reduction modulo `ϖ`, when `ϖ` is regular on the last term.

## References

* P. Scholze, *Perfectoid spaces*, §6, proof of Proposition 6.14.
-/

public section

namespace TauCeti.Almost

open LinearMap Submodule

variable {V : Type*} [CommRing V] {I : Ideal V}
  {A B C D : Type*} [AddCommGroup A] [Module V A] [AddCommGroup B] [Module V B]
  [AddCommGroup C] [Module V C] [AddCommGroup D] [Module V D]

/-- Successive approximation: let `f : A → B` be linear with `A` `ϖ`-adically precomplete and `B`
`ϖ`-adically separated. A submodule `N` of `B` contained in `range f + ϖ N` is contained in the
range of `f`. -/
theorem _root_.TauCeti.LinearMap.le_range_of_le_range_sup_smul (f : A →ₗ[V] B) (ϖ : V)
    [IsPrecomplete (Ideal.span {ϖ}) A] [IsHausdorff (Ideal.span {ϖ}) B] {N : Submodule V B}
    (h : N ≤ range f ⊔ Ideal.span {ϖ} • N) : N ≤ range f := by
  have step (z : N) : ∃ y, ∃ z' : N, f y + ϖ • (z' : B) = z := by
    obtain ⟨_, ⟨y, rfl⟩, w, hw, hz⟩ := mem_sup.1 (h z.prop)
    rw [ideal_span_singleton_smul] at hw
    obtain ⟨z', hz', rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hw
    exact ⟨y, ⟨z', hz'⟩, hz⟩
  intro z hz
  choose Y Z hYZ using step
  let s : ℕ → N := fun n ↦ Z^[n] ⟨z, hz⟩
  let a : ℕ → A := fun n ↦ ∑ k ∈ Finset.range n, ϖ ^ k • Y (s k)
  have hz_eq (n : ℕ) : z = f (a n) + ϖ ^ n • (s n : B) := by
    induction n with
    | zero => simp [a, s]
    | succ n ih =>
      have hs : s (n + 1) = Z (s n) := Function.iterate_succ_apply' _ _ _
      have ha : a (n + 1) = a n + ϖ ^ n • Y (s n) := Finset.sum_range_succ _ _
      conv_lhs => rw [ih, ← hYZ (s n)]
      rw [hs, ha, map_add, map_smul, smul_add, smul_smul, ← pow_succ, add_assoc]
  have hcauchy {m n : ℕ} (hmn : m ≤ n) :
      a m ≡ a n [SMOD (Ideal.span {ϖ} ^ m • ⊤ : Submodule V A)] := by
    rw [SModEq.comm, SModEq.sub_mem, ← Finset.sum_Ico_eq_sub _ hmn]
    refine sum_mem fun k hk ↦ ?_
    rw [← Nat.add_sub_cancel' (Finset.mem_Ico.1 hk).1, pow_add, mul_smul]
    exact smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self ϖ) m) mem_top
  obtain ⟨L, hL⟩ := IsPrecomplete.prec ‹_› hcauchy
  refine ⟨L, (sub_eq_zero.1 <| IsHausdorff.haus ‹IsHausdorff (Ideal.span {ϖ}) B› _ fun n ↦ ?_).symm⟩
  rw [SModEq.zero]
  have hfa : f (a n - L) ∈ (Ideal.span {ϖ} ^ n • ⊤ : Submodule V B) :=
    smul_top_le_comap_smul_top (Ideal.span {ϖ} ^ n) f (SModEq.sub_mem.1 (hL n))
  have : z - f L = f (a n - L) + ϖ ^ n • (s n : B) := by
    rw [map_sub]
    conv_lhs => rw [hz_eq n]
    abel
  rw [this]
  exact add_mem hfa (smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self ϖ) n) mem_top)

/-- Let `A → B → C` be a complex of `V`-modules with `A` `ϖ`-adically precomplete, `B`
`ϖ`-adically separated and `ϖ` regular on `C`, and let `I` be an idempotent ideal. If `I` kills the
homology at `B / ϖB` of the reduction modulo `ϖ`, then `I` kills the homology at `B`. -/
theorem smul_ker_le_range_of_quotSMulTop (hI : IsIdempotentElem I) (ϖ : V)
    [IsPrecomplete (Ideal.span {ϖ}) A] [IsHausdorff (Ideal.span {ϖ}) B] (hC : IsSMulRegular C ϖ)
    {f : A →ₗ[V] B} {g : B →ₗ[V] C} (hgf : g ∘ₗ f = 0)
    (h : I • ker (QuotSMulTop.map ϖ g) ≤ range (QuotSMulTop.map ϖ f)) : I • ker g ≤ range f := by
  have key : I • ker g ≤ range f ⊔ Ideal.span {ϖ} • ker g := by
    refine smul_le.2 fun r hr x hx ↦ ?_
    have hxbar : Submodule.Quotient.mk x ∈ ker (QuotSMulTop.map ϖ g) := by
      simp [mem_ker.1 hx]
    obtain ⟨ybar, hy⟩ := h (smul_mem_smul hr hxbar)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
    rw [QuotSMulTop.map_apply_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      ← ideal_span_singleton_smul] at hy
    rw [ideal_span_singleton_smul] at hy
    obtain ⟨w, -, hw⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hy
    have hgw : g w = 0 := hC <| by
      simp only [smul_zero]
      rw [← map_smul, hw, map_sub, map_smul, mem_ker.1 hx, ← comp_apply, hgf]
      simp
    refine mem_sup.2 ⟨f y, mem_range_self f y, -(ϖ • w), ?_, by rw [hw]; abel⟩
    exact neg_mem (smul_mem_smul (Ideal.mem_span_singleton_self ϖ) hgw)
  refine LinearMap.le_range_of_le_range_sup_smul f ϖ ?_
  conv_lhs => rw [← hI.eq, mul_smul]
  refine (smul_mono_right I key).trans ?_
  rw [smul_sup, ← mul_smul I, mul_comm, mul_smul]
  exact sup_le_sup_right smul_le_right _

/-- Let `A → B → C → D` be maps of `V`-modules with `C → D` after `B → C` zero and `ϖ` regular on
`D`, and let `I` be an idempotent ideal. If `I` kills the homology at `B` and at `C`, then `I` kills
the homology at `B / ϖB` of the reduction modulo `ϖ`. -/
theorem smul_ker_quotSMulTop_le_range (hI : IsIdempotentElem I) (ϖ : V) (hD : IsSMulRegular D ϖ)
    {f : A →ₗ[V] B} {g : B →ₗ[V] C} {k : C →ₗ[V] D} (hkg : k ∘ₗ g = 0)
    (hB : I • ker g ≤ range f) (hC : I • ker k ≤ range g) :
    I • ker (QuotSMulTop.map ϖ g) ≤ range (QuotSMulTop.map ϖ f) := by
  refine smul_le.2 fun r hr xbar hxbar ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ xbar
  rw [mem_ker, QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero] at hxbar
  obtain ⟨w, -, hw⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hxbar
  have hkw : k w = 0 := hD <| by
    simp only [smul_zero]
    rw [← map_smul, hw, ← comp_apply, hkg, LinearMap.zero_apply]
  rw [← hI.eq] at hr
  refine Submodule.mul_induction_on hr (fun d hd e he ↦ ?_) fun r s hr hs ↦ ?_
  · obtain ⟨v, hv⟩ := hC (smul_mem_smul he (mem_ker.2 hkw))
    have hcycle : g (e • x - ϖ • v) = 0 := by
      rw [map_sub, map_smul, map_smul, hv, ← hw, smul_comm, sub_self]
    obtain ⟨u, hu⟩ := hB (smul_mem_smul hd (mem_ker.2 hcycle))
    refine ⟨Submodule.Quotient.mk u, ?_⟩
    rw [QuotSMulTop.map_apply_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hu,
      smul_sub, mul_smul, sub_sub_cancel_left, smul_comm]
    exact neg_mem (smul_mem_pointwise_smul _ _ _ mem_top)
  · rw [add_smul]
    exact add_mem hr hs

end TauCeti.Almost
