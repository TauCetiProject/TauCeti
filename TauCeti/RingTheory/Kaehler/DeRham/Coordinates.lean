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
* `TauCeti.KaehlerDeRham.prod_pow_smul_basis_eq`,
  `TauCeti.KaehlerDeRham.extDeriv_prod_pow_smul_basis`: the forms `(∏_{i ∈ s} b_i) ^ n db_s` as
  products over a list, and their closedness.
* `TauCeti.KaehlerDeRham.repr_extDeriv`: the coefficient of `dω` at `db_s` is
  `∑_{i ∈ s} ± ∂_i ω_{s \ {i}}`.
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

/-- In a basis `db_i` of exact differentials, the form `(∏_{i ∈ s} b_i) ^ n db_s` is the product
over the sorted list of `s` of the forms `b_i ^ n db_i`, with the powers collected in front. -/
theorem prod_pow_smul_basis_eq (hB : ∀ i, D R S (b i) = B i) (s : Finset ι) (n : ℕ) :
    (∏ i ∈ s, b i) ^ n • B.ExteriorAlgebra s =
      (s.sort.map b).prod ^ n •
        ((s.sort.map b).map fun x ↦ ExteriorAlgebra.ι S (D R S x)).prod := by
  congr 1
  · rw [← Finset.sort_val, Multiset.prod_map_sort, Finset.prod_eq_multiset_prod]
  · simp [B.exteriorAlgebra_eq_prod_map_sort, Function.comp_def, hB]

/-- In a basis `db_i` of exact differentials, the forms `(∏_{i ∈ s} b_i) ^ n db_s` are closed. -/
theorem extDeriv_prod_pow_smul_basis (hB : ∀ i, D R S (b i) = B i) (s : Finset ι) (n : ℕ) :
    extDeriv R S ((∏ i ∈ s, b i) ^ n • B.ExteriorAlgebra s) = 0 := by
  rw [prod_pow_smul_basis_eq hB, ← IsDGAlgebra.mem_cycles (isDGAlgebra R S)]
  exact prod_pow_smul_prod_ι_D_mem_cycles _ _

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
    have hBt : ((t.sort.map b).map fun x ↦ ExteriorAlgebra.ι S (D R S x)).prod =
        B.ExteriorAlgebra t := by
      simpa using (prod_pow_smul_basis_eq hB t 0).symm
    refine ⟨⟨_, algebraMap_pow_mem_cycles (CharP.cast_eq_zero S p) a⟩ *
      ⟨_, prod_pow_smul_prod_ι_D_mem_cycles (R := R) (t.sort.map b) (p - 1)⟩, ?_, fun s ↦ ?_⟩
    · rw [Module.Basis.repr_symm_single, inverseCartier_smul, inverseCartier_algebraMap, ← hBt,
        inverseCartier_prod_ι_D, map_mul]
    · refine (congrArg (B.ExteriorAlgebra.repr · s) (?_ : _ =
        (a ^ p * (∏ i ∈ t, b i) ^ (p - 1)) • B.ExteriorAlgebra t)).trans ?_
      · refine (congrArg (algebraMap S _ (a ^ p) * ·)
          (prod_pow_smul_basis_eq hB t (p - 1)).symm).trans ?_
        simp only [← Algebra.smul_def, smul_smul]
      rw [← Module.Basis.repr_symm_single, LinearEquiv.apply_symm_apply, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs with h
      · subst h
        ring
      · simp [hp]

end TauCeti.KaehlerDeRham
