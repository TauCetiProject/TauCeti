/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Ideal.Quotient.LinearEquiv
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Flat modules of finite rank modulo a maximal ideal

Let `M` be a flat module over a domain and `p` a maximal ideal. If `M` is finite, its reduction
modulo `p • M` has dimension `finrank R M`. Therefore `finrank R M` elements of a proper submodule
which contains `p • M` are linearly dependent modulo `p • M`.

If `M` has rank at most one, finite or not, any element of `M` outside `p • M` generates `M` modulo
`p • M`. Therefore a nonzero quotient of such a module that `p` kills is isomorphic to `R ⧸ p`.

## Main results

* `Ideal.exists_sum_smul_mem_smul_top`: in a finite flat module over a domain, at least
  `finrank R M` elements of a proper submodule which contains `p • M` are linearly dependent
  modulo `p • M`.
* `Ideal.exists_sub_smul_mem_smul_top`: any element outside `p • M` generates `M` modulo `p • M`.
* `Ideal.nonempty_quotient_linearEquiv_map_mkQ`: if `p • A ≤ B`, `¬ A ≤ B` and `A` is flat of rank
  at most one, then the image of `A` modulo `B` is isomorphic to `R ⧸ p`.
-/

public section

namespace Ideal

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

open TensorProduct in
/-- Let `M` be a finite flat module over a domain, `p` a maximal ideal and `N` a proper submodule
of `M` which contains `p • M`. Any `n` elements of `N` with `finrank R M ≤ n` are linearly
dependent modulo `p • M`: some linear combination of them lies in `p • M`, with a coefficient
outside `p`. -/
theorem exists_sum_smul_mem_smul_top [IsDomain R] [Module.Finite R M] [Module.Flat R M]
    (p : Ideal R) [p.IsMaximal] {n : ℕ} (hn : Module.finrank R M ≤ n) (N : Submodule R M)
    (hpN : p • ⊤ ≤ N) (hN : N ≠ ⊤) (x : Fin n → M) (hx : ∀ i, x i ∈ N) :
    ∃ (c : Fin n → R) (j : Fin n), c j ∉ p ∧ ∑ i, c i • x i ∈ p • (⊤ : Submodule R M) := by
  let := Ideal.Quotient.field p
  have h0 (m : M) : (1 : R ⧸ p) ⊗ₜ[R] m = 0 ↔ m ∈ p • (⊤ : Submodule R M) := by
    rw [← (quotTensorEquivQuotSMul M p).map_eq_zero_iff, quotTensorEquivQuotSMul_mk_one_tmul,
      Submodule.Quotient.mk_eq_zero]
  have hsum (c : Fin n → R) : ∑ i, Ideal.Quotient.mk p (c i) • (1 : R ⧸ p) ⊗ₜ[R] x i =
      (1 : R ⧸ p) ⊗ₜ[R] ∑ i, c i • x i := by
    rw [tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, tmul_smul]
  have hdep : ¬ LinearIndependent (R ⧸ p) fun i ↦ (1 : R ⧸ p) ⊗ₜ[R] x i := by
    intro hli
    obtain ⟨e, he⟩ := SetLike.exists_notMem_of_ne_top N hN
    have hdim := Module.finrank_tensorProduct_of_flat (R := R) M (R ⧸ p)
    have htop := hli.span_eq_top_of_card_eq_finrank' <| le_antisymm
      hli.fintype_card_le_finrank (by rw [hdim, Fintype.card_fin]; exact hn)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R ⧸ p)).1
      (htop ▸ Submodule.mem_top : (1 : R ⧸ p) ⊗ₜ[R] e ∈ _)
    choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (c i)
    simp_rw [← hr, hsum] at hc
    rw [eq_comm, ← sub_eq_zero, ← tmul_sub, h0] at hc
    exact he <| (N.sub_mem_iff_left (_root_.sum_mem fun i _ ↦ N.smul_mem _ (hx i))).1 (hpN hc)
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.1 hdep
  choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (c i)
  simp_rw [← hr, hsum, h0] at hc
  exact ⟨r, j, fun h ↦ hj <| by rw [← hr, Ideal.Quotient.eq_zero_iff_mem.2 h], hc⟩

/-- Let `M` be a flat module of rank at most one over a domain, `p` a maximal ideal, and `g` an
element of `M` outside `p • M`. Then `g` generates `M` modulo `p • M`. -/
theorem exists_sub_smul_mem_smul_top [IsDomain R] [Module.Flat R M] (hM : Module.rank R M ≤ 1)
    (p : Ideal R) [p.IsMaximal] {g : M} (hg : g ∉ p • (⊤ : Submodule R M)) (a : M) :
    ∃ r : R, a - r • g ∈ p • (⊤ : Submodule R M) := by
  have hdep : ¬ LinearIndependent R ![g, a] := fun h ↦ by
    have := h.cardinal_lift_le_rank.trans (Cardinal.lift_le.2 hM)
    norm_num at this
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hc1 : c 1 ≠ 0 := fun h ↦ by
    have h0 : c 0 • g = 0 := by simpa [Fin.sum_univ_two, h] using hc
    have hg0 : g ≠ 0 := (ne_of_mem_of_not_mem (zero_mem _) hg).symm
    have hc0 := (smul_eq_zero.1 h0).resolve_right hg0
    exact hi (by fin_cases i <;> assumption)
  -- flatness writes `g` and `a` in common elements `y`, with coefficients satisfying the relation
  obtain ⟨κ, m, y, hy, hm⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hc
  have hgy : g = ∑ k, m 0 k • y k := hy 0
  have hay : a = ∑ k, m 1 k • y k := hy 1
  obtain ⟨j, hj⟩ : ∃ j, m 0 j ∉ p := by
    by_contra! h
    exact hg (hgy ▸ _root_.sum_mem fun k _ ↦ Submodule.smul_mem_smul (h k) Submodule.mem_top)
  -- the two rows of coefficients are proportional
  have hprop (k : Fin κ) : m 0 j * m 1 k = m 1 j * m 0 k := by
    have hj' : c 0 * m 0 j + c 1 * m 1 j = 0 := by simpa [Fin.sum_univ_two] using hm j
    have hk : c 0 * m 0 k + c 1 * m 1 k = 0 := by simpa [Fin.sum_univ_two] using hm k
    have : c 1 * (m 0 j * m 1 k - m 1 j * m 0 k) = 0 := by
      linear_combination m 0 j * hk - m 0 k * hj'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc1)
  have hja : m 0 j • a = m 1 j • g := by
    rw [hgy, hay]
    simp_rw [Finset.smul_sum, smul_smul, hprop]
  obtain ⟨s, t, ht, hst⟩ := Ideal.IsMaximal.exists_inv ‹p.IsMaximal› hj
  refine ⟨s * m 1 j, ?_⟩
  have hsg : (s * m 1 j) • g = (s * m 0 j) • a := by rw [mul_smul, ← hja, smul_smul]
  have : a - (s * m 1 j) • g = t • a := by
    rw [hsg, sub_eq_iff_eq_add', ← add_smul, hst, one_smul]
  exact this ▸ Submodule.smul_mem_smul ht Submodule.mem_top

/-- Let `R` be a domain, `p` a maximal ideal, and `A`, `B` submodules of an `R`-module, where `A`
is flat of rank at most one. If `p • A ≤ B` and `A` is not contained in `B`, then the image of `A`
modulo `B` is isomorphic to `R ⧸ p`. -/
theorem nonempty_quotient_linearEquiv_map_mkQ [IsDomain R] (p : Ideal R) [p.IsMaximal]
    (A B : Submodule R M) [Module.Flat R A] (hA : Module.rank R A ≤ 1) (hpA : p • A ≤ B)
    (hAB : ¬ A ≤ B) : Nonempty ((R ⧸ p) ≃ₗ[R] A.map B.mkQ) := by
  obtain ⟨g, hgA, hgB⟩ := not_le_iff_exists_mem_notMem.1 hAB
  have hsmall (z : A) (hz : z ∈ p • (⊤ : Submodule R A)) : (z : M) ∈ B := by
    exact hpA ((Submodule.mem_smul_top_iff p A z).1 hz)
  exact ⟨quotientEquivMapMkQ p A B g hgA hgB (fun a ha ↦ hpA (Submodule.smul_mem_smul ha hgA))
    fun a ha ↦ by
      obtain ⟨r, hr⟩ := exists_sub_smul_mem_smul_top hA p (g := ⟨g, hgA⟩)
        (fun h ↦ hgB (hsmall _ h)) ⟨a, ha⟩
      exact ⟨r, by simpa only [AddSubgroupClass.coe_sub, SetLike.val_smul] using hsmall _ hr⟩⟩

end Ideal
