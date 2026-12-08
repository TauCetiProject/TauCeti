/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
import TauCeti.Topology.Algebra.Nonarchimedean.Pi

/-!
# Formal difference equations over the Laurent field

On a finite tuple of Laurent series, an additive operator that raises the lower bound on
exponents has iterates tending to zero. The nonarchimedean Neumann series
(`NonarchimedeanAddGroup.tsum_iterate_sub_apply_tsum_iterate`) then solves the inhomogeneous
difference equation, with uniqueness by separation of the Laurent filtration.
It suffices for one positive iterate to raise the bound, by the finite geometric-sum identity.

In particular, for a matrix `B` with entries of positive order and the dilation `σ`, the equation
`σ(x) - Bx = y` has a unique formal Laurent solution. This is the formal calculation used for
nonzero slopes in Ramis, Sauloy and Zhang, *Local analytic classification of q-difference
equations*, §3.1.1 and Appendix A.7.
-/

public section

open Filter Topology
open scoped LaurentSeries Kronecker

namespace TauCeti.LaurentSeries

variable {K ι : Type*} [Field K] [Finite ι]

private theorem exists_forall_mem_lattice (x : ι → K⸨X⸩) :
    ∃ a : ℤ, ∀ i, x i ∈ lattice K K a := by
  obtain ⟨a, ha⟩ := Finite.bddBelow_range (fun i ↦ (x i).order)
  refine ⟨a, fun i ↦ mem_lattice_iff_le_orderTop.mpr ?_⟩
  have hi : a ≤ (x i).order := ha (Set.mem_range_self i)
  by_cases hx : x i = 0
  · simp [hx]
  · rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]

private theorem tendsto_zero_iff_eventually_mem_lattice {α : Type*} {l : Filter α}
    {f : α → ι → K⸨X⸩} :
    Tendsto f l (𝓝 0) ↔ ∀ a : ℤ, ∀ᶠ n in l, ∀ i, f n i ∈ lattice K K a := by
  simp only [tendsto_pi_nhds, Pi.zero_apply, hasBasis_nhds_zero_lattice.tendsto_right_iff,
    true_implies, SetLike.mem_coe, Filter.eventually_all]
  exact forall_comm

private theorem tendsto_pow_zero_of_mem_lattice_succ (T : Module.End ℤ (ι → K⸨X⸩))
    (hT : ∀ (a : ℤ) (x : ι → K⸨X⸩), (∀ i, x i ∈ lattice K K a) →
      ∀ i, T x i ∈ lattice K K (a + 1)) (x : ι → K⸨X⸩) :
    Tendsto (fun n : ℕ ↦ (T ^ n) x) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := exists_forall_mem_lattice x
  have hg (n : ℕ) : ∀ i, (T ^ n) x i ∈ lattice K K (b + n) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      simpa only [pow_succ', mul_apply_eq_comp, Nat.cast_succ, ← add_assoc] using
        hT _ _ ih
  refine tendsto_zero_iff_eventually_mem_lattice.mpr fun a ↦ ?_
  filter_upwards [eventually_ge_atTop (a - b).toNat] with n hn i
  exact lattice_antitone (by omega : a ≤ b + (n : ℤ)) (hg n i)

private theorem bijective_sub_one_of_mem_lattice_succ (T : Module.End ℤ (ι → K⸨X⸩))
    (hT : ∀ (a : ℤ) (x : ι → K⸨X⸩), (∀ i, x i ∈ lattice K K a) →
      ∀ i, T x i ∈ lattice K K (a + 1)) :
    Function.Bijective ⇑(T - 1) := by
  have ht x := tendsto_pow_zero_of_mem_lattice_succ T hT x
  refine ⟨LinearMap.ker_eq_bot.mp ?_, ?_⟩
  · rw [LinearMap.ker_eq_bot']
    intro x hx
    have hfix : T x = x := sub_eq_zero.mp hx
    have hpow (n : ℕ) : (T ^ n) x = x := by
      rw [pow_apply_eq_iterate]
      exact Function.iterate_fixed hfix n
    exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [hpow] using ht x)
  · let : NonarchimedeanAddGroup K⸨X⸩ := by
      refine ⟨fun U hU ↦ ?_⟩
      obtain ⟨a, -, ha⟩ := hasBasis_nhds_zero_lattice.mem_iff.mp hU
      let L := (lattice K K a).toAddSubgroup
      have hL : (L : Set K⸨X⸩) ∈ 𝓝 0 :=
        hasBasis_nhds_zero_lattice.mem_of_mem trivial
      exact ⟨⟨L, AddSubgroup.isOpen_of_mem_nhds L hL⟩, ha⟩
    have hcont : Continuous T := by
      apply continuous_of_continuousAt_zero T
      rw [ContinuousAt, map_zero, tendsto_zero_iff_eventually_mem_lattice]
      intro a
      filter_upwards [(tendsto_zero_iff_eventually_mem_lattice.mp tendsto_id) (a - 1)] with x hx
      simpa only [sub_add_cancel] using hT (a - 1) x hx
    intro y
    refine ⟨∑' n, T^[n] (-y), ?_⟩
    rw [LinearMap.sub_apply, one_apply_eq_self, ← neg_sub,
      NonarchimedeanAddGroup.tsum_iterate_sub_apply_tsum_iterate hcont]
    · simp
    · simpa only [pow_apply_eq_iterate] using ht (-y)

/-- If a positive iterate of a Laurent-series operator raises every lower bound on exponents,
subtracting the identity from the operator gives a bijection. -/
theorem bijective_sub_one_of_pow_mem_lattice_succ (T : Module.End ℤ (ι → K⸨X⸩)) (r : ℕ)
    (hT : ∀ (a : ℤ) (x : ι → K⸨X⸩), (∀ i, x i ∈ lattice K K a) →
      ∀ i, (T ^ r) x i ∈ lattice K K (a + 1)) :
    Function.Bijective ⇑(T - 1) := by
  have h := bijective_sub_one_of_mem_lattice_succ (T ^ r) hT
  constructor
  · intro x y hxy
    apply h.1
    rw [← geom_sum_mul T r]
    exact congrArg (fun z ↦ (∑ i ∈ Finset.range r, T ^ i) z) hxy
  · intro y
    obtain ⟨x, hx⟩ := h.2 y
    rw [← mul_geom_sum T r] at hx
    exact ⟨(∑ i ∈ Finset.range r, T ^ i) x, hx⟩

end TauCeti.LaurentSeries

namespace Matrix

open TauCeti.LaurentSeries

variable {K ι : Type*} [Field K] [Fintype ι]

/-- A matrix with entries in `X K[[X]]`, followed in its argument by dilation, is a contracting
Laurent-series operator. Subtracting the identity gives a bijection. -/
theorem bijective_mulVec_rescale_sub (B : Matrix ι ι K⸨X⸩) (q : Kˣ)
    (hB : ∀ i j, B i j ∈ lattice K K 1) :
    Function.Bijective (fun x : ι → K⸨X⸩ ↦ B *ᵥ (fun j ↦ rescale q (x j)) - x) := by
  let σ : (ι → K⸨X⸩) ≃+ (ι → K⸨X⸩) :=
    AddEquiv.piCongrRight fun _ ↦ (rescale q).toAddEquiv
  let T : Module.End ℤ (ι → K⸨X⸩) :=
    (B.mulVecLin.toAddMonoidHom.comp σ.toAddMonoidHom).toIntLinearMap
  have hT (a : ℤ) (x : ι → K⸨X⸩) (hx : ∀ i, x i ∈ lattice K K a) (i : ι) :
      T x i ∈ lattice K K (a + 1) := by
    -- The additive endomorphism is the composite of the coordinate shift and matrix action.
    change (B *ᵥ fun j ↦ rescale q (x j)) i ∈ lattice K K (a + 1)
    rw [Matrix.mulVec, dotProduct, add_comm a 1]
    refine Submodule.sum_mem _ fun j _ ↦ mul_mem_lattice (hB i j) ?_
    simpa only [mem_lattice_iff_le_orderTop, orderTop_rescale] using
      mem_lattice_iff_le_orderTop.mp (hx j)
  exact bijective_sub_one_of_mem_lattice_succ T hT

/-- If the entries of `B` have positive order, the inhomogeneous equation
`σ(x) - Bx = y` has a unique Laurent-series solution for every right-hand side. -/
theorem bijective_rescale_sub_mulVec (B : Matrix ι ι K⸨X⸩) (q : Kˣ)
    (hB : ∀ i j, B i j ∈ lattice K K 1) :
    Function.Bijective (fun x : ι → K⸨X⸩ ↦ (fun j ↦ rescale q (x j)) - B *ᵥ x) := by
  let σ : (ι → K⸨X⸩) ≃+ (ι → K⸨X⸩) :=
    AddEquiv.piCongrRight fun _ ↦ (rescale q).toAddEquiv
  have hσ (x : ι → K⸨X⸩) (j : ι) : rescale q⁻¹ (σ x j) = x j := by
    -- The coordinate equivalence acts by `rescale q` in each entry.
    change rescale q⁻¹ (rescale q (x j)) = x j
    rw [← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
  have h := (B.bijective_mulVec_rescale_sub q⁻¹ hB).comp σ.bijective
  have hneg : Function.Bijective (fun x : ι → K⸨X⸩ ↦ -x) := neg_involutive.bijective
  have hbij : Function.Bijective (fun x ↦ σ x - B *ᵥ x) := by
    simpa only [Function.comp_def, neg_sub, hσ] using hneg.comp h
  exact hbij

/-- The normalized formal block equation `σ(X) - A X B = Y` has a unique solution if
`A` has entries of positive order and `B` has entries of nonnegative order. -/
theorem bijective_rescale_map_sub_mul_mul {κ : Type*} [Fintype κ]
    (A : Matrix ι ι K⸨X⸩) (B : Matrix κ κ K⸨X⸩) (q : Kˣ)
    (hA : ∀ i j, A i j ∈ lattice K K 1) (hB : ∀ i j, B i j ∈ lattice K K 0) :
    Function.Bijective (fun X : Matrix ι κ K⸨X⸩ ↦ X.map (rescale q) - A * X * B) := by
  have hK : ∀ i j, (Bᵀ ⊗ₖ A) i j ∈ lattice K K 1 := by
    rintro ⟨i, k⟩ ⟨j, l⟩
    rw [kronecker_apply, transpose_apply]
    exact mul_mem_lattice (hB j i) (hA k l)
  have he (X : Matrix ι κ K⸨X⸩) :
      (X.map (rescale q) - A * X * B).vec =
        (fun j ↦ rescale q (X.vec j)) - (Bᵀ ⊗ₖ A) *ᵥ X.vec := by
    rw [vec_sub, kronecker_mulVec_vec, transpose_transpose, vec_map]
    rfl
  have h := ((Bᵀ ⊗ₖ A).bijective_rescale_sub_mulVec q hK).comp
    (Matrix.vec_bijective (m := ι) (n := κ) (R := K⸨X⸩))
  constructor
  · intro X Z hXZ
    apply h.injective
    simp only [Function.comp_def, ← he, hXZ]
  · intro Y
    obtain ⟨X, hX⟩ := h.surjective Y.vec
    exact ⟨X, vec_inj.mp ((he X).trans hX)⟩

end Matrix
