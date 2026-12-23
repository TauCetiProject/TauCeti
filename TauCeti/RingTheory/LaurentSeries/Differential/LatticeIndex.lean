/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.RingTheory.Derivation.CyclicVector
public import TauCeti.RingTheory.LaurentSeries.Differential.Basic
public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.Algebra.Module.Lattice.ComapIndex
import TauCeti.RingTheory.Derivation.Horizontal
import TauCeti.RingTheory.LaurentSeries.Differential.Operator
import TauCeti.RingTheory.LaurentSeries.Module.BasisLattice
import TauCeti.RingTheory.LaurentSeries.Primitive
import TauCeti.RingTheory.Length.Free

/-!
# The relative dimension of `∇⁻¹(L)` and `L`

Let `k` be a field of characteristic zero and `∇` a connection on the punctured formal disc: a
`k`-linear operator on a finite-dimensional vector space `V` over `k⸨X⸩` with
`∇ (f • v) = f′ • v + f • ∇ v`. A *lattice* here is a `k`-subspace `L` of `V` commensurable with a
`k⟦X⟧`-lattice; it need not be stable under `k⟦X⟧`. This file proves that `∇⁻¹(L)` is again a
lattice and estimates its size: the relative dimension over `k` satisfies

`[∇⁻¹(L) : L] ≤ dim_k (ker ∇) - dim V ≤ 0`,

where `[A : B] = dim (A ⧸ (A ⊓ B)) - dim (B ⧸ (A ⊓ B))` is `Submodule.lengthIndex A B`. Equality
with `0` holds exactly when `∇` is trivial, that is `dim_k (ker ∇) = dim V`, and every element of
`L` has a primitive. In particular it holds when `L` is stable under `∇`.

For `V = k⸨X⸩` and `∇ = d/dX` the relative dimension is `0` for `L = Xᵃ k⟦X⟧` with `a ≥ 0`, although
`L` is stable only for `a = 0`, and it is `-1` for `a < 0`, where `X⁻¹ ∈ L` has no primitive. For
`∇ = d/dX + X⁻²` one has `∇⁻¹(k⟦X⟧) = X² k⟦X⟧`, of relative dimension `-2`
(`TauCeti.LaurentSeries.lengthIndex_comap_derivative_add_mulLeft_single_lattice`).

## Main statements

Here `L` is commensurable with a `k⟦X⟧`-lattice and `∇` is as above, written `D` in the statements.

* `TauCeti.IsDifferentialModuleMap.commensurable_comap`: `∇⁻¹(L)` is commensurable with `L`.
* `TauCeti.IsDifferentialModuleMap.lengthIndex_comap_le`: `[∇⁻¹(L) : L] ≤ dim_k (ker ∇) - dim V`.
* `TauCeti.IsDifferentialModuleMap.lengthIndex_comap_nonpos`: `[∇⁻¹(L) : L] ≤ 0`.
* `TauCeti.IsDifferentialModuleMap.lengthIndex_comap_eq_zero_iff`: the case of equality.
* `TauCeti.IsDifferentialModuleMap.finrank_ker_eq_of_le_comap`: a connection with a stable lattice
  is trivial.
* `TauCeti.LaurentSeries.comap_derivative_add_mulLeft_single_lattice`: `∇⁻¹(Xᵃ R⟦X⟧) = Xᵃ⁺ʳ R⟦X⟧`
  for `∇ = d/dX + X⁻ʳ` with `r ≥ 2`.

## Implementation notes

The proof reduces to one lattice. A cyclic vector identifies `V` with the quotient of the ring of
differential operators by a monic scalar operator of order `dim V`. Solving the adjoint scalar
equation at large order gives a `k⟦X⟧`-lattice `M` with `X⁻¹ M ⊆ ∇ M`. Hence
`∇⁻¹(X⁻¹ M) ⊆ M + ker ∇`, and `[M : X⁻¹ M] = -dim V`.

## References

* E. Frenkel, X. Zhu, *Any flat bundle on a punctured disc has an oper structure*, Math. Res.
  Lett. 17 (2010), 27–37.
-/

public section

open HahnSeries LaurentSeries Module Submodule
open scoped Differential PowerSeries Pointwise

namespace TauCeti

open LaurentSeries

variable {k : Type*} [Field k]

/-- Solving `∇ x = y` in cyclic coordinates. If `zᵢ ∈ k⸨X⸩` satisfy `∑ᵢ (-1)ⁱ ∂ⁱ zᵢ = 0`, there are
`uᵢ` with `uᵢ₊₁′ + uᵢ = zᵢ` and `u₀ = 0`, whose orders are bounded in terms of those of `zᵢ`. -/
private theorem exists_eq_sub_derivative (n : ℕ) (a : ℤ) (z : ℕ → k⸨X⸩)
    (hz : ∀ j ≤ n, z j ∈ lattice k k (a + j))
    (h : ∑ j ∈ Finset.range (n + 1), (-1 : k) ^ j • (derivative k)^[j] (z j) = 0) :
    ∃ u : ℕ → k⸨X⸩, u 0 = 0 ∧ u n = z n ∧ (∀ i < n, derivative k (u (i + 1)) + u i = z i) ∧
      ∀ i ≤ n, u i ∈ lattice k k (a + i) := by
  refine ⟨fun i ↦ ∑ l ∈ Finset.range (n + 1 - i), (-1 : k) ^ l • (derivative k)^[l] (z (i + l)),
    by simpa using h, by simp, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · beta_reduce
    rw [show n + 1 - i = (n + 1 - (i + 1)) + 1 by lia, Finset.sum_range_succ', map_sum, ← add_assoc,
      ← Finset.sum_add_distrib, Finset.sum_eq_zero, zero_add]
    · simp
    · intro l _
      rw [map_smul, ← Function.iterate_succ_apply' (derivative k), pow_succ, mul_neg_one, neg_smul,
        show i + 1 + l = i + (l + 1) by ring, add_neg_cancel]
  · refine Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ ?_
    have := iterate_derivative_mem_lattice (hz (i + l) (by have := Finset.mem_range.1 hl; lia)) l
    rwa [show a + ((i + l : ℕ) : ℤ) - l = a + i by push_cast; ring] at this

namespace IsDifferentialModuleMap

variable {V : Type*} [AddCommGroup V] [Module k⸨X⸩ V]

section CyclicBasis

variable [Module k⟦X⟧ V] [IsScalarTower k⟦X⟧ k⸨X⸩ V] {D : V →+ V}

omit [Module k⟦X⟧ V] [IsScalarTower k⟦X⟧ k⸨X⸩ V] in
/-- Solving `D x = y` along the iterates of a vector `v` satisfying a scalar equation
`∑ᵢ cᵢ Dⁱ v = 0` of order `n`, for `y` whose coordinates have large order. -/
private theorem exists_map_sum_smul_iterate_eq [CharZero k] (hD : IsDifferentialModuleMap k⸨X⸩ D)
    {n : ℕ} {c : ℕ → k⸨X⸩} (hcn : c n ≠ 0) {v : V}
    (hc : ∑ i ∈ Finset.range (n + 1), c i • D^[i] v = 0) :
    ∃ r : ℤ, ∀ y : ℕ → k⸨X⸩, y n = 0 → (∀ i : ℕ, y i ∈ lattice k k (r + i)) →
      ∃ x : ℕ → k⸨X⸩, (∀ i < n, x i ∈ lattice k k (r + 1 + i)) ∧
        D (∑ i ∈ Finset.range n, x i • D^[i] v) = ∑ i ∈ Finset.range n, y i • D^[i] v := by
  -- The adjoint scalar equation is solvable at large order.
  obtain ⟨ρ, hρ, m, hm⟩ := exists_forall_surjOn_sum_iterate_derivative (N := n + 1)
    (fun i ↦ (-1 : k) ^ i • c i) ⟨n, n.lt_succ_self, smul_ne_zero (by simp) hcn⟩
  refine ⟨m - ρ, fun y hyn hy ↦ ?_⟩
  obtain ⟨g, hg, hgy⟩ := hm m le_rfl (a := -∑ j ∈ Finset.range (n + 1),
    (-1 : k) ^ j • (derivative k)^[j] (y j)) <| Submodule.neg_mem _ <| Submodule.sum_mem _
      fun j _ ↦ Submodule.smul_mem _ _ <| by
        simpa using iterate_derivative_mem_lattice (hy j) j
  have hz (j : ℕ) (hj : j ≤ n) : y j + c j * g ∈ lattice k k (m - ρ + j) := by
    have h₁ : c j ∈ lattice k k (j - ρ) := by
      have := Submodule.smul_mem _ ((-1 : k) ^ j) (hρ j (by lia))
      rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at this
    have := mul_mem_lattice h₁ hg
    exact Submodule.add_mem _ (hy j) (by rwa [show (j : ℤ) - ρ + m = m - ρ + j by ring] at this)
  have hadj : ∑ j ∈ Finset.range (n + 1), (-1 : k) ^ j • (derivative k)^[j] (y j + c j * g) =
      0 := by
    simp only [smul_mul_assoc, ← FunLike.coe_pow_eq_iterate, map_smul] at hgy
    simp only [← FunLike.coe_pow_eq_iterate, map_add, smul_add, Finset.sum_add_distrib, hgy,
      add_neg_cancel]
  obtain ⟨u, hu₀, hun, hu, hulat⟩ := exists_eq_sub_derivative n (m - ρ) _ hz hadj
  refine ⟨fun i ↦ u (i + 1), fun i hi ↦ ?_, ?_⟩
  · have := hulat (i + 1) hi
    rwa [show m - ρ + ((i + 1 : ℕ) : ℤ) = m - ρ + 1 + i by push_cast; ring] at this
  -- `∑ᵢ (yᵢ + cᵢ g) Dⁱ v = ∑ᵢ yᵢ Dⁱ v`, and the left side telescopes.
  have hzy : ∑ i ∈ Finset.range (n + 1), (y i + c i * g) • D^[i] v =
      ∑ i ∈ Finset.range n, y i • D^[i] v := by
    simp only [add_smul, Finset.sum_add_distrib, mul_comm _ g, mul_smul, ← Finset.smul_sum, hc,
      smul_zero, add_zero]
    rw [Finset.sum_range_succ, hyn, zero_smul, add_zero]
  have hs := Finset.sum_range_succ' (fun i ↦ u i • D^[i] v) n
  rw [Finset.sum_range_succ, hu₀, zero_smul, add_zero] at hs
  have hu' : ∑ i ∈ Finset.range n, (y i + c i * g) • D^[i] v =
      ∑ i ∈ Finset.range n, (derivative k (u (i + 1)) • D^[i] v + u i • D^[i] v) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [← hu i (Finset.mem_range.1 hi), add_smul]
  rw [← hzy, Finset.sum_range_succ, ← hun, hu', Finset.sum_add_distrib, add_assoc, hs, map_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hD.leibniz, deriv_eq_derivative, Function.iterate_succ_apply']

/-- Some `k⟦X⟧`-lattice `M`, described by a basis and bounds on the orders of the coordinates,
satisfies `X⁻¹ M ⊆ D(M)`. -/
private theorem exists_laurentLattice_subset_image [CharZero k] [Module.Finite k⸨X⸩ V]
    (hD : IsDifferentialModuleMap k⸨X⸩ D) :
    ∃ (e : Basis (Fin (finrank k⸨X⸩ V)) k⸨X⸩ V) (a : Fin (finrank k⸨X⸩ V) → ℤ),
      ∀ y ∈ e.laurentLattice (fun i ↦ -1 + a i), ∃ x ∈ e.laurentLattice a, D x = y := by
  have : CharZero k⸨X⸩ := charZero_of_injective_algebraMap (algebraMap k k⸨X⸩).injective
  obtain ⟨v, hv⟩ := exists_cyclicVector k⸨X⸩ deriv_ne_zero D hD
  set n := finrank k⸨X⸩ V
  let e : Basis (Fin n) k⸨X⸩ V :=
    .mk hv (hv.span_eq_top_of_card_eq_finrank' (Fintype.card_fin n)).ge
  have he (i : Fin n) : e i = D^[i] v := by simp [e]
  -- The monic relation `∑ cᵢ Dⁱ v = 0`.
  let c (i : ℕ) : k⸨X⸩ := if h : i < n then -e.repr (D^[n] v) ⟨i, h⟩ else 1
  have hc : ∑ i ∈ Finset.range (n + 1), c i • D^[i] v = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range]
    simp only [c, Fin.is_lt, dite_true, lt_irrefl, dite_false, one_smul, neg_smul, Fin.eta, ← he,
      Finset.sum_neg_distrib, e.sum_repr, neg_add_cancel]
  obtain ⟨r, hr⟩ := hD.exists_map_sum_smul_iterate_eq (by simp [c]) hc
  refine ⟨e, fun i ↦ r + 1 + (i : ℕ), fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hr (fun i ↦ if h : i < n then e.repr y ⟨i, h⟩ else 0) (by simp) fun i ↦ by
    split_ifs with h
    · have := Module.Basis.mem_laurentLattice.1 hy ⟨i, h⟩
      rwa [show -1 + (r + 1 + (i : ℤ)) = r + i by ring] at this
    · exact Submodule.zero_mem _
  refine ⟨∑ i : Fin n, x i • e i, Module.Basis.mem_laurentLattice.2 fun i ↦ ?_, ?_⟩
  · rw [e.repr_sum_self]
    exact hx i i.is_lt
  · simpa only [Finset.sum_range, Fin.is_lt, dite_true, Fin.eta, ← he, e.sum_repr] using hxy

/-- A connection is continuous: it maps some lattice into a given one. -/
private theorem exists_laurentLattice_mapsTo {ι : Type*} [Finite ι]
    (hD : IsDifferentialModuleMap k⸨X⸩ D) (e : Basis ι k⸨X⸩ V) (a : ι → ℤ) :
    ∃ p : ℤ, ∀ x ∈ e.laurentLattice fun _ ↦ p, D x ∈ e.laurentLattice a := by
  have := Fintype.ofFinite ι
  obtain ⟨q, hq⟩ := exists_forall_mem_lattice k fun ij : ι × ι ↦ e.repr (D (e ij.1)) ij.2
  obtain ⟨A, hA⟩ := (Set.finite_range a).bddAbove
  have hA (i) : a i ≤ A := hA (Set.mem_range_self i)
  refine ⟨max (A + 1) (A - q), fun x hx ↦ Module.Basis.mem_laurentLattice.2 fun j ↦ ?_⟩
  rw [Module.Basis.mem_laurentLattice] at hx
  rw [← e.sum_repr x, map_sum, map_sum, sum_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [hD.leibniz, map_add, add_apply, map_smul, map_smul, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  refine Submodule.add_mem _ ?_ ?_
  · classical
    rw [e.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    split_ifs
    · rw [deriv_eq_derivative]
      exact lattice_antitone (by have := hA j; have := le_max_left (A + 1) (A - q); push_cast; lia)
        (iterate_derivative_mem_lattice (hx i) 1)
    · exact Submodule.zero_mem _
  · exact lattice_antitone (by have := hA j; have := le_max_right (A + 1) (A - q); lia)
      (mul_mem_lattice (hx i) (hq (i, j)))

end CyclicBasis

variable [Module k⟦X⟧ V] [IsScalarTower k⟦X⟧ k⸨X⸩ V] [Module k V] [IsScalarTower k k⟦X⟧ V]
  {D : V →ₗ[k] V}

/-- The kernel of a connection has dimension at most that of `V`. -/
private theorem finite_ker_and_finrank_ker_le [CharZero k] [Module.Finite k⸨X⸩ V]
    (hD : IsDifferentialModuleMap k⸨X⸩ D.toAddMonoidHom) :
    Module.Finite k (LinearMap.ker D) ∧ finrank k (LinearMap.ker D) ≤ finrank k⸨X⸩ V := by
  have : IsScalarTower k k⸨X⸩ V := .to₁₃₄ k k⟦X⟧ k⸨X⸩ V
  have h : hD.horizontal k deriv_algebraMap = LinearMap.ker D := by
    ext
    simp
  exact h ▸ ⟨hD.finiteDimensional_horizontal _, hD.finrank_horizontal_le _⟩

/-- If the kernel of `D` has the dimension of `V`, some lattice is stable under `D` and contained in
the image of `D`. -/
private theorem exists_lattice_le_comap_le_range [CharZero k] [Module.Finite k⸨X⸩ V]
    (hD : IsDifferentialModuleMap k⸨X⸩ D.toAddMonoidHom)
    (h : finrank k (LinearMap.ker D) = finrank k⸨X⸩ V) :
    ∃ N : Submodule k⟦X⟧ V, N.IsFullLattice k⸨X⸩ ∧ N.restrictScalars k ≤ LinearMap.range D ∧
      N.restrictScalars k ≤ (N.restrictScalars k).comap D := by
  have : IsScalarTower k k⸨X⸩ V := .to₁₃₄ k k⟦X⟧ k⸨X⸩ V
  have := (finite_ker_and_finrank_ker_le hD).1
  let b₀ := finBasisOfFinrankEq k (LinearMap.ker D) h
  have hb₀ (i) : D (b₀ i) = 0 := (b₀ i).property
  have hli := hD.linearIndependent_of_map_eq_zero k hb₀
    (b₀.linearIndependent.map' _ (LinearMap.ker D).ker_subtype)
  let b : Basis (Fin (finrank k⸨X⸩ V)) k⸨X⸩ V :=
    .mk hli (hli.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge
  have hDb (f : Fin (finrank k⸨X⸩ V) → k⸨X⸩) :
      D (∑ i, f i • b i) = ∑ i, derivative k (f i) • b i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (hD.leibniz _ _).trans ?_
    simp [b, hb₀, deriv_eq_derivative]
  refine ⟨b.laurentLattice 0, inferInstance, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx := Module.Basis.mem_laurentLattice.1 hx
    have hp (i) := (mem_range_laurentSeries_derivative_iff k (b.repr x i)).2
      (coeff_eq_zero_of_mem_lattice (hx i) (by simp))
    choose g hg using hp
    exact ⟨∑ i, g i • b i, by rw [hDb]; simp only [hg, b.sum_repr]⟩
  · have hx := Module.Basis.mem_laurentLattice.1 hx
    refine Module.Basis.mem_laurentLattice.2 fun i ↦ ?_
    rw [← b.sum_repr x, hDb, b.repr_sum_self]
    refine mem_lattice_iff.2 fun n hn ↦ ?_
    rw [← deriv_eq_derivative, coeff_deriv]
    obtain rfl | hn' := eq_or_ne n (-1)
    · simp
    · rw [coeff_eq_zero_of_mem_lattice (hx i) (by simp at hn ⊢; lia), smul_zero]

/-- One lattice `N` in the image of `D` satisfies the estimate. -/
private theorem exists_lattice_le_range [CharZero k] [Module.Finite k⸨X⸩ V]
    (hD : IsDifferentialModuleMap k⸨X⸩ D.toAddMonoidHom) :
    ∃ N : Submodule k⟦X⟧ V, N.IsFullLattice k⸨X⸩ ∧ N.restrictScalars k ≤ LinearMap.range D ∧
      ((N.restrictScalars k).comap D).Commensurable (N.restrictScalars k) ∧
      lengthIndex ((N.restrictScalars k).comap D) (N.restrictScalars k) ≤
        finrank k (LinearMap.ker D) - finrank k⸨X⸩ V := by
  obtain ⟨e, a, h⟩ := exists_laurentLattice_subset_image hD
  obtain ⟨p, hp⟩ := exists_laurentLattice_mapsTo hD e fun i ↦ -1 + a i
  have := (finite_ker_and_finrank_ker_le hD).1
  have hker : IsFiniteLength k (LinearMap.ker D) := length_ne_top_iff.1 length_ne_top
  set M := e.laurentLattice a
  set N := e.laurentLattice fun i ↦ -1 + a i with hN
  set P := e.laurentLattice fun _ ↦ p
  have hNM : N.restrictScalars k ≤ (M.restrictScalars k).map D := h
  have hMN := commensurable_restrictScalars M N
  have hPM := (commensurable_restrictScalars P M).trans
    (commensurable_sup_of_isFiniteLength (M.restrictScalars k) hker)
  have hP : P.restrictScalars k ≤ (N.restrictScalars k).comap D := hp
  have hcomap : ((N.restrictScalars k).comap D).Commensurable (N.restrictScalars k) :=
    (hPM.of_le_of_le hP (comap_map_eq D (M.restrictScalars k) ▸ comap_mono hNM)).symm.trans
      (commensurable_restrictScalars P N)
  refine ⟨N, inferInstance, hNM.trans LinearMap.map_le_range, hcomap, ?_⟩
  have h₁ := lengthIndex_comap_self_le_add_of_le_map hcomap hMN hNM hker
  have h₂ := lengthIndex_unitX_zpow_smul (k := k) M (-1)
  rw [e.unitX_zpow_smul_laurentLattice, ← hN] at h₂
  rwa [h₂, neg_one_mul, ← sub_eq_add_neg, toNat_length_eq_finrank] at h₁

variable [CharZero k] (hD : IsDifferentialModuleMap k⸨X⸩ D.toAddMonoidHom) {L : Submodule k V}
  (M : Submodule k⟦X⟧ V) [M.IsFullLattice k⸨X⸩] (hL : L.Commensurable (M.restrictScalars k))
include hD hL

/-- **The preimage of a lattice under a connection is a lattice**: if `L` is commensurable with a
`k⟦X⟧`-lattice, then `∇⁻¹(L)` is commensurable with `L`. -/
theorem commensurable_comap : (L.comap D).Commensurable L := by
  have : Module.Finite k⸨X⸩ V := .of_isFullLattice M
  obtain ⟨N, _, -, hN, -⟩ := exists_lattice_le_range hD
  exact hN.comap_self ((commensurable_restrictScalars N M).trans hL.symm)

/-- **The lattice estimate.** The relative dimension of `∇⁻¹(L)` and `L` is at most
`dim_k (ker ∇) - dim V`. -/
theorem lengthIndex_comap_le :
    lengthIndex (L.comap D) L ≤ finrank k (LinearMap.ker D) - finrank k⸨X⸩ V := by
  have : Module.Finite k⸨X⸩ V := .of_isFullLattice M
  obtain ⟨N, _, hNr, hN, hle⟩ := exists_lattice_le_range hD
  have hNL := (commensurable_restrictScalars N M).trans hL.symm
  refine le_trans ?_ hle
  rw [← lengthIndex_comap_self_eq_of_le_range hN hNL.inf_left.symm hNr (inf_le_left.trans hNr)]
  exact lengthIndex_comap_self_le_of_le (hN.comap_self hNL.inf_left.symm) inf_le_right hNL.inf_right

/-- The relative dimension of `∇⁻¹(L)` and `L` is at most `0`. -/
theorem lengthIndex_comap_nonpos : lengthIndex (L.comap D) L ≤ 0 := by
  have : Module.Finite k⸨X⸩ V := .of_isFullLattice M
  have h₁ := hD.lengthIndex_comap_le M hL
  have h₂ := (finite_ker_and_finrank_ker_le hD).2
  lia

/-- **The case of equality.** The relative dimension of `∇⁻¹(L)` and `L` is `0` exactly when `∇` is
trivial, that is, `V` has a basis of horizontal vectors, and `L` is contained in the image of
`∇`. -/
theorem lengthIndex_comap_eq_zero_iff :
    lengthIndex (L.comap D) L = 0 ↔
      finrank k (LinearMap.ker D) = finrank k⸨X⸩ V ∧ L ≤ LinearMap.range D := by
  have : Module.Finite k⸨X⸩ V := .of_isFullLattice M
  have hker := (finite_ker_and_finrank_ker_le hD).2
  constructor
  · intro h
    have h₀ := hD.lengthIndex_comap_le M hL
    refine ⟨by lia, ?_⟩
    obtain ⟨N, _, hNr, -, -⟩ := exists_lattice_le_range hD
    have hNL := (commensurable_restrictScalars N M).trans hL.symm
    have hinf := hNL.inf_right
    have hinf' := (hD.commensurable_comap M hL).comap_self hinf.symm
    have h₁ := lengthIndex_comap_self_le_of_le hinf' inf_le_right hinf
    have h₂ := hD.lengthIndex_comap_nonpos M (hinf.trans hL)
    exact ((lengthIndex_comap_self_eq_iff_of_le hinf' inf_le_right hinf).1 (by lia)).trans
      (sup_le (inf_le_left.trans hNr) le_rfl)
  · rintro ⟨h, hLr⟩
    obtain ⟨N, _, hNr, hN⟩ := exists_lattice_le_comap_le_range hD h
    refine (hD.lengthIndex_comap_nonpos M hL).antisymm ?_
    rw [lengthIndex_comap_self_eq_of_le_range
      (hD.commensurable_comap N (.refl _)) ((commensurable_restrictScalars N M).trans hL.symm)
      hNr hLr]
    exact lengthIndex_nonneg hN

/-- A connection which stabilizes a lattice `L` is trivial: its horizontal vectors span a
`k`-subspace of dimension `dim V`. -/
theorem finrank_ker_eq_of_le_comap (h : L ≤ L.comap D) :
    finrank k (LinearMap.ker D) = finrank k⸨X⸩ V :=
  ((hD.lengthIndex_comap_eq_zero_iff M hL).1
    ((hD.lengthIndex_comap_nonpos M hL).antisymm (lengthIndex_nonneg h))).1

end IsDifferentialModuleMap

namespace LaurentSeries

variable {R : Type*} [CommRing R] {r : ℤ}

/-- For the irregular connection `∇ = d/dX + X⁻ʳ` with `r ≥ 2`, the preimage of `Xᵃ R⟦X⟧` is
`Xᵃ⁺ʳ R⟦X⟧`. This fails for `r = 1`, where `∇ X⁻¹ = 0`. -/
theorem comap_derivative_add_mulLeft_single_lattice (hr : 2 ≤ r) (a : ℤ) :
    (lattice R R a).comap (derivative R + LinearMap.mulLeft R (single (-r) (1 : R))) =
      lattice R R (a + r) := by
  have hcoeff (f : R⸨X⸩) (n : ℤ) :
      (derivative R f + single (-r) 1 * f).coeff n =
        (n + 1) • f.coeff (n + 1) + f.coeff (n + r) := by
    rw [coeff_add, coeff_derivative, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  ext f
  rw [mem_comap]
  change derivative R f + single (-r) 1 * f ∈ lattice R R a ↔ f ∈ lattice R R (a + r)
  simp only [mem_lattice_iff (a := a), hcoeff]
  refine ⟨fun h ↦ of_not_not fun hf ↦ ?_, fun h n hn ↦ ?_⟩
  · have hf₀ : f ≠ 0 := fun h₀ ↦ hf (h₀ ▸ Submodule.zero_mem _)
    have hlt : f.order < a + r := not_le.1 fun hle ↦ hf <| mem_lattice_iff.2 fun n hn ↦
      coeff_eq_zero_of_lt_order (hn.trans_le hle)
    have := h (f.order - r) (by lia)
    rw [coeff_eq_zero_of_lt_order (by lia), smul_zero, zero_add, sub_add_cancel] at this
    exact coeff_order_eq_zero.not.2 hf₀ this
  · rw [coeff_eq_zero_of_mem_lattice h (by lia), coeff_eq_zero_of_mem_lattice h (by lia), smul_zero,
      add_zero]

/-- For `∇ = d/dX + X⁻ʳ` with `r ≥ 2`, the relative dimension of `∇⁻¹(Xᵃ k⟦X⟧)` and `Xᵃ k⟦X⟧` is
`-r`. For `r = 2` and `a = 0` this is `[X² k⟦X⟧ : k⟦X⟧] = -2`. -/
theorem lengthIndex_comap_derivative_add_mulLeft_single_lattice (hr : 2 ≤ r) (a : ℤ) :
    lengthIndex ((lattice k k a).comap (derivative k + LinearMap.mulLeft k (single (-r) (1 : k))))
      (lattice k k a) = -r := by
  rw [comap_derivative_add_mulLeft_single_lattice hr, ← neg_lengthIndex,
    lengthIndex_of_le (lattice_antitone (by lia)), toNat_length_eq_finrank]
  have := finrank_latticeQuotient k k a (a + r)
  rw [finrank_self, mul_one, add_sub_cancel_left] at this
  rw [this]
  lia

end LaurentSeries

end TauCeti
