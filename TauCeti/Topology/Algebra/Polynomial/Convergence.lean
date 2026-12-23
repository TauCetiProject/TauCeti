/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Polynomial.Root.Limit
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Pointwise convergence of polynomials of bounded degree

Interpolation turns pointwise convergence into coefficient convergence.
Reflection sends a nonzero root to its inverse. If the inverses tend to zero,
the degree of the limit is strictly less than the common bound.
-/

public section

open Filter Polynomial Topology

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {d : ℕ}

variable {F : Type*} [Field F] [TopologicalSpace F]
  {p : ι → F[X]} {q : F[X]}

/-- A common degree bound turns pointwise convergence into convergence
of every coefficient over any infinite semitopological field. -/
theorem tendsto_coeff_of_tendsto_eval [IsSemitopologicalRing F] [Infinite F]
    (hp : ∀ᶠ i in l, (p i).natDegree ≤ d)
    (hc : ∀ s, Tendsto (fun i ↦ (p i).eval s) l (𝓝 (q.eval s))) (k : ℕ) :
    Tendsto (fun i ↦ (p i).coeff k) l (𝓝 (q.coeff k)) := by
  let x := Infinite.natEmbedding F
  let s := Finset.range (max d q.natDegree + 1)
  have hdeg {r : F[X]} (hr : r.natDegree ≤ max d q.natDegree) : r.degree < s.card := by
    rw [Finset.card_range]
    exact mem_degreeLT.mp (mem_degreeLT_succ_iff_natDegree_le.mpr hr)
  have hx : Set.InjOn x s := x.injective.injOn
  rw [← Lagrange.sum_coeff_basis_mul_eval hx (hdeg (r := q) (le_max_right _ _)) k]
  refine (tendsto_finsetSum s fun i _ ↦
    (hc (x i)).const_mul ((Lagrange.basis s x i).coeff k)).congr' ?_
  filter_upwards [hp] with i hi
  exact Lagrange.sum_coeff_basis_mul_eval hx (hdeg (r := p i) (hi.trans (le_max_left _ _))) k

/-- If the inverses of nonzero roots tend to zero, the limit has degree strictly below
the common bound. This also applies to fields without a real-valued norm. -/
theorem degree_lt_of_tendsto_of_escaping_root [IsTopologicalRing F] [T1Space F] [l.NeBot]
    {t : ι → F}
    (hp : ∀ᶠ i in l, (p i).natDegree ≤ d)
    (hc : ∀ s, Tendsto (fun i ↦ (p i).eval s) l (𝓝 (q.eval s)))
    (ht : Tendsto (fun i ↦ (t i)⁻¹) l (𝓝 0)) (ht₀ : ∀ᶠ i in l, t i ≠ 0)
    (hz : ∀ᶠ i in l, (p i).eval (t i) = 0) : q.degree < (d : WithBot ℕ) := by
  have : Infinite F := by
    refine ⟨fun hfin ↦ ?_⟩
    have h0 : IsOpen ({0} : Set F) := isClosed_compl_iff.mp (Set.toFinite _).isClosed
    obtain ⟨i, hi, hti⟩ :=
      ((ht.eventually (h0.eventually_mem (Set.mem_singleton 0))).and ht₀).exists
    exact inv_ne_zero hti hi
  by_contra! h
  have hq := ne_zero_of_coe_le_degree h
  have hle := le_natDegree_of_coe_le_degree h
  let D := q.natDegree
  apply Polynomial.eval_zero_reverse_ne_zero hq
  refine eval_eq_zero_of_tendsto_coeff (p := fun i ↦ (p i).reflect D) (q := q.reflect D)
    (d := D) ?_ ?_ (natDegree_reflect_le_of_natDegree_le le_rfl) ?_ ht
  · intro k _
    simp only [coeff_reflect]
    exact tendsto_coeff_of_tendsto_eval hp hc _
  · exact hp.mono fun i hi ↦ natDegree_reflect_le_of_natDegree_le (hi.trans hle)
  · filter_upwards [hp, ht₀, hz] with i hi hti hzi
    exact ((p i).isRoot_reflect_inv_iff (hi.trans hle) hti).mpr hzi

end TauCeti
