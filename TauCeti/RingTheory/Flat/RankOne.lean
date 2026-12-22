/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Ideal.Quotient.LinearEquiv

/-!
# Flat modules of rank at most one modulo a maximal ideal

Let `M` be a flat module of rank at most one over a domain and `p` a maximal ideal. Any element of
`M` outside `p • M` generates `M` modulo `p • M`. Therefore a nonzero quotient of such a module
that `p` kills is isomorphic to `R ⧸ p`.

## Main results

* `Ideal.exists_sub_smul_mem_smul_top`: any element outside `p • M` generates `M` modulo `p • M`.
* `Ideal.nonempty_quotientEquiv_map_mkQ`: if `p • A ≤ B`, `¬ A ≤ B` and `A` is flat of rank at
  most one, then the image of `A` modulo `B` is isomorphic to `R ⧸ p`.
-/

public section

namespace Ideal

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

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
theorem nonempty_quotientEquiv_map_mkQ [IsDomain R] (p : Ideal R) [p.IsMaximal]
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
