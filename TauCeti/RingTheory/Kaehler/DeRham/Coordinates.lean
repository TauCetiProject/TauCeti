/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
public import TauCeti.RingTheory.Kaehler.DualDerivation
import TauCeti.Data.Multiset.Sort
import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates

/-!
# The de Rham complex in coordinates

Let `S` be an `R`-algebra whose module of differentials has a basis `db_i` of exact differentials,
indexed by a linear order, with dual derivations `∂_i`. The de Rham complex `⋀_S Ω[S⁄R]` then has
the basis `db_s = db_{s₁} ∧ ⋯ ∧ db_{sₙ}`, indexed by the finite sets `s = {s₁ < ⋯ < sₙ}`. This file
computes the exterior derivative and, in characteristic `p`, the inverse Cartier operator in this
basis.

Every field has such a basis over any base ring (`KaehlerDifferential.exists_basis_D`), which may
be infinite.

## Main results

* `TauCeti.KaehlerDeRham.extDeriv_basis`: the forms `db_s` are closed.
* `TauCeti.KaehlerDeRham.repr_extDeriv`: the coefficient of `dω` at `db_s` is
  `∑_{i ∈ s} ± ∂_i ω_{s \ {i}}`.
* `TauCeti.KaehlerDeRham.repr_extDeriv_algebraMap_singleton`,
  `TauCeti.KaehlerDeRham.repr_extDeriv_algebraMap_of_card_ne_one`: the coordinates of `df` for
  a `0`-form `f` are `∂_i f` at `{i}` and `0` elsewhere.
* `TauCeti.KaehlerDeRham.exists_inverseCartier_eq_mk_and_repr_eq`: the image of `ω` under the
  inverse Cartier operator is the class of `∑_s (∏_{i ∈ s} b_i) ^ (p - 1) ω_s ^ p db_s`.

## References

* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2.
-/

public section

open KaehlerDifferential TauCeti.ExteriorAlgebra

namespace TauCeti.KaehlerDeRham

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [LinearOrder ι]
  {B : Module.Basis ι S Ω[S⁄R]} {b : ι → S}

/-- In a basis `db_i` of exact differentials, the products `db_{s₁} ∧ ⋯ ∧ db_{sₙ}` are closed. -/
theorem extDeriv_basis (hB : ∀ i, D R S (b i) = B i) (s : Finset ι) :
    extDeriv R S (B.ExteriorAlgebra s) = 0 := by
  rw [_root_.ExteriorAlgebra.basis_apply]
  exact extDeriv_ιMulti_eq_zero _ fun i ↦ by simp [← hB]

/-- **The exterior derivative in coordinates.** In a basis `db_i` of exact differentials with dual
derivations `∂_i`, the coefficient of `dω` at `db_s` is `∑_{i ∈ s} ± ∂_i ω_{s \ {i}}`. The sign is
that of moving `i` to the front of `s`. -/
theorem repr_extDeriv (hB : ∀ i, D R S (b i) = B i) (ω : ExteriorAlgebra S Ω[S⁄R]) (s : Finset ι) :
    B.ExteriorAlgebra.repr (extDeriv R S ω) s =
      ∑ i ∈ s, basisEraseSign i s • B.dualDerivation i (B.ExteriorAlgebra.repr ω (s.erase i)) := by
  classical
  obtain ⟨c, rfl⟩ := B.ExteriorAlgebra.repr.symm.surjective ω
  rw [LinearEquiv.apply_symm_apply]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    simp only [map_add, add_apply, hc, hc', smul_add, Finset.sum_add_distrib]
  | single t a =>
    rw [Module.Basis.repr_symm_single, extDeriv_smul, extDeriv_basis hB, smul_zero, add_zero,
      B.exteriorAlgebra_repr_ι_mul_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

/-- For a `0`-form `f`, the coordinate of `df` at the singleton `{i}` is `∂_i f`. -/
theorem repr_extDeriv_algebraMap_singleton (hB : ∀ i, D R S (b i) = B i) (f : S) (i : ι) :
    B.ExteriorAlgebra.repr (extDeriv R S (algebraMap S _ f)) {i} = B.dualDerivation i f := by
  classical
  have h1 : B.ExteriorAlgebra ∅ = 1 := by simp [_root_.ExteriorAlgebra.basis_apply]
  have h0 : B.ExteriorAlgebra.repr (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) f) ∅ = f := by
    rw [Algebra.algebraMap_eq_smul_one, ← h1]
    simp
  rw [repr_extDeriv hB, Finset.sum_singleton, Finset.erase_singleton, h0]
  simp [Finset.filter_singleton]

/-- For a `0`-form `f`, the coordinate of `df` at any finite set `s` with `s.card ≠ 1` vanishes. -/
theorem repr_extDeriv_algebraMap_of_card_ne_one (hB : ∀ i, D R S (b i) = B i) (f : S)
    {s : Finset ι} (hs : s.card ≠ 1) :
    B.ExteriorAlgebra.repr (extDeriv R S (algebraMap S _ f)) s = 0 := by
  classical
  have h1 : B.ExteriorAlgebra ∅ = 1 := by simp [_root_.ExteriorAlgebra.basis_apply]
  rw [repr_extDeriv hB]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hne : s.erase i ≠ ∅ := by
    intro h
    have hc : (s.erase i).card = 0 := by rw [h, Finset.card_empty]
    rw [Finset.card_erase_of_mem hi] at hc
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have h0 : B.ExteriorAlgebra.repr (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) f) (s.erase i) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, ← h1]
    simp [hne.symm]
  rw [h0, map_zero, smul_zero]

/-- **The inverse Cartier operator in coordinates.** In a basis `db_i` of exact differentials, the
image of `ω = ∑_s ω_s db_s` under the inverse Cartier operator is the class of the closed form
`∑_s (∏_{i ∈ s} b_i) ^ (p - 1) ω_s ^ p db_s`. -/
theorem exists_inverseCartier_eq_mk_and_repr_eq (p : ℕ) [Fact p.Prime] [CharP S p]
    (hB : ∀ i, D R S (b i) = B i) (ω : ExteriorAlgebra S Ω[S⁄R]) :
    ∃ θ : (isDGAlgebra R S).cycles, inverseCartier p R S ω = Ideal.Quotient.mk _ θ ∧
      ∀ s, B.ExteriorAlgebra.repr (θ : ExteriorAlgebra S Ω[S⁄R]) s =
        (∏ i ∈ s, b i) ^ (p - 1) * B.ExteriorAlgebra.repr ω s ^ p := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨c, rfl⟩ := B.ExteriorAlgebra.repr.symm.surjective ω
  rw [LinearEquiv.apply_symm_apply]
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, fun s ↦ by simp [hp]⟩
  | add c c' hc hc' =>
    obtain ⟨θ, h, hθ⟩ := hc
    obtain ⟨θ', h', hθ'⟩ := hc'
    exact ⟨θ + θ', by rw [map_add, map_add, h, h', map_add],
      fun s ↦ by simp [hθ, hθ', add_pow_char, mul_add]⟩
  | single t a =>
    have ht : (t.sort.map b).prod = ∏ i ∈ t, b i := by
      rw [← Finset.sort_val, Multiset.prod_map_sort, Finset.prod_eq_multiset_prod]
    have hBt : ((t.sort.map b).map fun x ↦ ExteriorAlgebra.ι S (D R S x)).prod =
        B.ExteriorAlgebra t := by
      simp [B.exteriorAlgebra_eq_prod_map_sort, Function.comp_def, hB]
    refine ⟨⟨_, algebraMap_pow_mem_cycles (CharP.cast_eq_zero S p) a⟩ *
      ⟨_, prod_pow_smul_prod_ι_D_mem_cycles (R := R) (t.sort.map b) (p - 1)⟩, ?_, fun s ↦ ?_⟩
    · rw [Module.Basis.repr_symm_single, inverseCartier_smul, inverseCartier_algebraMap, ← hBt,
        inverseCartier_prod_ι_D, map_mul]
    · refine (congrArg (B.ExteriorAlgebra.repr · s) (?_ : _ =
        (a ^ p * (∏ i ∈ t, b i) ^ (p - 1)) • B.ExteriorAlgebra t)).trans ?_
      · simp only [Subalgebra.coe_mul, hBt, ht, ← Algebra.smul_def, smul_smul]
      rw [← Module.Basis.repr_symm_single, LinearEquiv.apply_symm_apply, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs with h
      · subst h
        ring
      · simp [hp]

end TauCeti.KaehlerDeRham
