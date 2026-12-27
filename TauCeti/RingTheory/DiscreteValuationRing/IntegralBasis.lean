/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing

/-!
# An integral basis of a finite extension of discrete valuation rings

Let `S` be a discrete valuation ring which is a finite free algebra over a discrete valuation ring
`R`, with ramification index `e` and residue fields `k` of `R` and `l` of `S`. If `ϖ` is a
uniformizer of `S` and the residue classes of `y j ∈ S` form a `k`-basis of `l`, then the products
`ϖ ^ i * y j` with `i < e` form an `R`-basis of `S`. Neither completeness of `R` nor separability of
the residue field extension is assumed. The totally ramified case, where `ϖ` generates a power
basis, is treated over a complete base in
`TauCeti.RingTheory.DiscreteValuationRing.TotallyRamified`.

## Main results

* `TauCeti.IsDiscreteValuationRing.span_range_pow_mul_eq_top`: if the residue classes of the `y j`
  span `l` over `k`, then the products `ϖ ^ i * y j` with `i < e` span `S` over `R`.
* `TauCeti.IsDiscreteValuationRing.exists_basis_pow_mul`: if they form a basis, then so do the
  products.
* `TauCeti.IsDiscreteValuationRing.residue_basis_pow_mul_repr`: the coordinates on the block `i = 0`
  of that basis reduce to the coordinates of the residue class.

## References

* J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979, Chapter I, §4 and Chapter II, §2.
-/

public section

open IsLocalRing Module

namespace TauCeti.IsDiscreteValuationRing

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
  [Module.Free R S] [Module.Finite R S]

/-- Let `ϖ` be a uniformizer of `S` and `e` the ramification index of `S` over `R`. If the residue
classes of finitely many elements `y j` of `S` span the residue field of `S` over that of `R`, then
the products `ϖ ^ i * y j` with `i < e` span `S` over `R`. -/
theorem span_range_pow_mul_eq_top {ι : Type*} [Finite ι] {ϖ : S} (hϖ : Irreducible ϖ) {y : ι → S}
    (hy : Submodule.span (ResidueField R) (Set.range (residue S ∘ y)) = ⊤) :
    Submodule.span R (Set.range fun p : Fin ((maximalIdeal S).ramificationIdx R) × ι ↦
      ϖ ^ (p.1 : ℕ) * y p.2) = ⊤ := by
  have := Fintype.ofFinite ι
  set e := (maximalIdeal S).ramificationIdx R
  set N := Submodule.span R (Set.range fun p : Fin e × ι ↦ ϖ ^ (p.1 : ℕ) * y p.2)
  -- Every element of `S` is, modulo `ϖ`, a combination of the `y j` with coefficients in `R`.
  have hstep (s : S) : ∃ c : ι → R, ϖ ∣ s - ∑ j, c j • y j := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ResidueField R)).1
      (hy.ge (Submodule.mem_top (x := residue S s)))
    choose c' hc' using fun j ↦ residue_surjective (c j)
    refine ⟨c', ?_⟩
    rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq, ← residue_eq_zero_iff, map_sub, ← hc,
      map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hc', Algebra.smul_def, Algebra.smul_def, map_mul, ResidueField.algebraMap_residue,
      Function.comp_apply]
  -- Hence `ϖ ^ i S ⊆ N + ϖ ^ (i + 1) S` for `i < e`, and `S = N + ϖ ^ e S = N + 𝔪_R S`.
  have hpow (n : ℕ) (hn : n ≤ e) (s : S) : ∃ x ∈ N, ϖ ^ n ∣ s - x := by
    induction n with
    | zero => exact ⟨0, N.zero_mem, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx, r, hr⟩ := ih (by omega)
      obtain ⟨c, r', hr'⟩ := hstep r
      refine ⟨x + ϖ ^ n * ∑ j, c j • y j, add_mem hx ?_, r', ?_⟩
      · rw [Finset.mul_sum]
        refine sum_mem fun j _ ↦ ?_
        rw [mul_smul_comm]
        exact N.smul_mem _ (Submodule.subset_span ⟨(⟨n, hn⟩, j), rfl⟩)
      · linear_combination hr + ϖ ^ n * hr'
  refine top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal R)
    Module.Finite.fg_top (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge fun s _ ↦ ?_)
  obtain ⟨x, hx, hs⟩ := hpow e le_rfl s
  rw [Ideal.smul_top_eq_map, ← add_sub_cancel x s]
  exact Submodule.add_mem_sup hx (by simpa [mem_map_maximalIdeal_iff hϖ] using hs)

/-- **An integral basis.** Let `ϖ` be a uniformizer of `S` and `e` the ramification index of `S`
over `R`. If the residue classes of the elements `y j` of `S` form a basis of the residue field of
`S` over that of `R`, then the products `ϖ ^ i * y j` with `i < e` form a basis of `S` over `R`. -/
theorem exists_basis_pow_mul {ϖ : S} (hϖ : Irreducible ϖ) {ι : Type*}
    (b : Basis ι (ResidueField R) (ResidueField S)) {y : ι → S} (hy : ∀ j, residue S (y j) = b j) :
    ∃ B : Basis (Fin ((maximalIdeal S).ramificationIdx R) × ι) R S,
      ∀ i j, B (i, j) = ϖ ^ (i : ℕ) * y j := by
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite ι
  have hspan := span_range_pow_mul_eq_top (R := R) hϖ (y := y) (by
    rw [show residue S ∘ y = b from funext hy, b.span_eq])
  have hcard : Fintype.card (Fin ((maximalIdeal S).ramificationIdx R) × ι) = finrank R S := by
    rw [← RamificationInertia.ramificationIdx_mul_inertiaDeg_eq_finrank_of_isLocalRing R,
      IsLocalRing.inertiaDeg_maximalIdeal, Fintype.card_prod, Fintype.card_fin,
      finrank_eq_card_basis b]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan.ge hcard, fun i j ↦ by simp⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [Module.Free R S] [Module.Finite R S] in
/-- **Reduction of coordinates.** In a basis `ϖ ^ i * y j` of `S` over `R` as in
`TauCeti.IsDiscreteValuationRing.exists_basis_pow_mul`, the coordinates of `s` on the block `i = 0`
reduce to the coordinates of the residue class of `s` in the basis of the residue classes of the
`y j`. -/
theorem residue_basis_pow_mul_repr [IsLocalRing R] [IsLocalHom (algebraMap R S)] {ϖ : S}
    (hϖ : Irreducible ϖ) {ι : Type*} [Finite ι] (b : Basis ι (ResidueField R) (ResidueField S))
    {y : ι → S} (hy : ∀ j, residue S (y j) = b j) {m : ℕ} (B : Basis (Fin (m + 1) × ι) R S)
    (hB : ∀ i j, B (i, j) = ϖ ^ (i : ℕ) * y j) (s : S) (j : ι) :
    residue R (B.repr s (0, j)) = b.repr (residue S s) j := by
  have := Fintype.ofFinite ι
  have h : residue S s = ∑ j, residue R (B.repr s (0, j)) • b j := by
    conv_lhs => rw [← B.sum_repr s]
    rw [Fintype.sum_prod_type, Fin.sum_univ_succ, map_add, map_sum, map_sum,
      Finset.sum_eq_zero (s := Finset.univ (α := Fin m)), add_zero]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [hB, Algebra.smul_def, hy, ResidueField.algebraMap_residue]
    · -- The blocks `i ≥ 1` consist of multiples of `ϖ`.
      intro i _
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hB, residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton, Algebra.smul_def]
      exact ((dvd_pow_self ϖ (by simp)).mul_right _).mul_left _
  rw [h, b.repr_sum_self]

end TauCeti.IsDiscreteValuationRing
