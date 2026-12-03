/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Parahoric determinant-product eigenvectors and Iwahori character descent

Let `R` be a commutative local ring with residue field `k := IsLocalRing.ResidueField R` and
residue map `residue R : R →+* k`, let `m` and `α` be finite index types with `[LinearOrder α]`,
let `b : m → α` be a level function, and let `χ : α → kˣ →* A` be a family of multiplicative
characters into a commutative semiring `A`.

Consider an `A`-linear representation `ρ` of `GL m R` on `V` and a vector `y : V` on which every
`g : GL m R` whose residue reduction lies in the block upper-triangular subgroup
`TauCeti.blockTriangularGroup k b` acts by the product of `χ a` evaluated on the determinants of
its diagonal blocks `TauCeti.BlockTriangularGroup.diagBlock b a`. This file establishes the
consequent action of the Iwahori subgroup, the pro-`p` Iwahori subgroup, the diagonal torus, and
level-preserving permutation matrices on `y`:

* `Representation.apply_iwahori_of_parahoric_detProd`: when `b` is monotone, every `g ∈ iwahori m R`
  acts on `y` by the product of `χ (b i)` evaluated on the residue diagonal entries of `g`.
* `Representation.apply_iwahoriOne_of_parahoric_detProd`: when `b` is monotone, `y` is fixed by the
  pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m R`.
* `Representation.apply_diagGL_of_parahoric_detProd`: without monotonicity on `b`, every diagonal
  matrix `TauCeti.diagGL t` (`t : m → Rˣ`) acts on `y` by `∏ i, χ (b i) (residue (t i))`.
* `Representation.apply_permutationGL_of_parahoric_detProd`: without monotonicity on `b`, every
  permutation matrix `TauCeti.permutationGL σ` with `∀ i, b (σ i) = b i` acts on `y` by the product
  of `χ a` evaluated on the signs of the restricted permutations `σ` on the fibers `{i // b i = a}`.
* `Representation.apply_permutationGL_of_forall_comp_residue_eq`: when `χ` is injective, every
  permutation preserving the residue-unit diagonal character preserves `b` and therefore acts on
  `y` by a scalar (given explicitly by `apply_permutationGL_of_parahoric_detProd`).

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* Adapted from `src/Lib/LocalGL/Iwahori/SortedExponents.lean` in grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.blockTriangular_intGL_map_reindexGL_symm_of_valuation_lt_one`,
  `New.reindexGL_apply_eq_prod_smul_of_blockTriangular`,
  `New.mem_levelSpace_proIwahori_of_forall_apply_eq_prod_smul`,
  `New.apply_eq_prod_smul_of_valuation_lt_one`, and
  `New.eq_of_forall_mulChar_residue_eq`, generalized here to an arbitrary commutative local ring
  `R` and arbitrary commutative coefficient semiring `A`.
-/

public section

open Matrix IsLocalRing TauCeti

namespace Representation

/-- Regroup a product `∏ i, χ (b i) (f i)` by the fibers of `b`, pulling each `χ a` outside the
fiber product. -/
private theorem prod_apply_eq_prod_map_fiber {m α M A : Type*} [Fintype m] [Fintype α]
    [DecidableEq α] [CommMonoid M] [CommMonoid A] (b : m → α) (χ : α → M →* A) (f : m → M) :
    ∏ i : m, χ (b i) (f i) = ∏ a : α, χ a (∏ i : {i // b i = a}, f i.val) := by
  rw [← Fintype.prod_fiberwise b]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [i.property]

section MonotoneIwahori

variable {m α R A V : Type*} [Fintype m] [LinearOrder m] [Fintype α] [LinearOrder α]
  [CommRing R] [IsLocalRing R] [CommSemiring A] [AddCommMonoid V] [Module A V]

/-- Let `b : m → α` be monotone, and suppose every element of `GL m R` whose residue reduction lies
in `blockTriangularGroup (ResidueField R) b` acts on `y` by the product of `χ a` on the
determinants of its diagonal blocks. Then every `g ∈ iwahori m R` acts on `y` by the product of
`χ (b i)` on the residue diagonal entries of `g`. -/
theorem apply_iwahori_of_parahoric_detProd (ρ : Representation A (GL m R) V) {b : m → α}
    (hb : Monotone b) (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = (∏ a : α, χ a (BlockTriangularGroup.diagBlock b a ⟨_, hg⟩).det) • y)
    (g : iwahori m R) :
    ρ g.val y = (∏ i : m, χ (b i) (iwahoriQuotientEquiv m R
      (g : iwahori m R ⧸ (iwahoriOne m R).subgroupOf (iwahori m R)) i)) • y := by
  have hg_ut := generalLinearGroupMap_residue_mem_upperTriangularGroup_of_mem_iwahori g.property
  have hg_bt := upperTriangularGroup_le_blockTriangularGroup hb hg_ut
  rw [hy g.val hg_bt, prod_apply_eq_prod_map_fiber b χ]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  congr 1
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, BlockTriangularGroup.coe_diagBlock]
  have h_ut : (((GeneralLinearGroup.map (residue R) g.val : GL m (ResidueField R)) :
      Matrix m m (ResidueField R)).toSquareBlock b a).BlockTriangular id :=
    fun _ _ hij ↦ (UpperTriangularGroup.mem_iff.mp hg_ut) hij
  rw [det_of_isUpperTriangular h_ut, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [iwahoriQuotientEquiv_mk_apply_val]
  simp only [toBlock_apply, GeneralLinearGroup.map, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Under the hypotheses of `apply_iwahori_of_parahoric_detProd`, the vector `y` is fixed by the
pro-`p` Iwahori subgroup `iwahoriOne m R`. -/
theorem apply_iwahoriOne_of_parahoric_detProd (ρ : Representation A (GL m R) V) {b : m → α}
    (hb : Monotone b) (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = (∏ a : α, χ a (BlockTriangularGroup.diagBlock b a ⟨_, hg⟩).det) • y)
    {g : GL m R} (hg : g ∈ iwahoriOne m R) :
    ρ g y = y := by
  have h := apply_iwahori_of_parahoric_detProd ρ hb χ hy ⟨g, iwahoriOne_le_iwahori hg⟩
  have h_one : ((⟨g, iwahoriOne_le_iwahori hg⟩ : iwahori m R) :
      iwahori m R ⧸ (iwahoriOne m R).subgroupOf (iwahori m R)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hg
  simpa [h_one] using h

end MonotoneIwahori

section DiagonalAndPermutation

variable {m α R A V : Type*} [Fintype m] [DecidableEq m] [Fintype α] [LinearOrder α]
  [CommRing R] [IsLocalRing R] [CommSemiring A] [AddCommMonoid V] [Module A V]

/-- Every diagonal matrix `diagGL t` (`t : m → Rˣ`) acts on a parahoric determinant-product
eigenvector `y` by `∏ i, χ (b i) (residue (t i))`, without monotonicity on `b`. -/
theorem apply_diagGL_of_parahoric_detProd (ρ : Representation A (GL m R) V) (b : m → α)
    (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = (∏ a : α, χ a (BlockTriangularGroup.diagBlock b a ⟨_, hg⟩).det) • y)
    (t : m → Rˣ) :
    ρ (diagGL t) y = (∏ i : m, χ (b i) (Units.map (residue R).toMonoidHom (t i))) • y := by
  have ht_bt : GeneralLinearGroup.map (residue R) (diagGL t) ∈
      blockTriangularGroup (ResidueField R) b := by
    rw [map_diagGL, mem_blockTriangularGroup_iff, diagGL_coe]
    exact blockTriangular_diagonal _
  rw [hy (diagGL t) ht_bt, prod_apply_eq_prod_map_fiber b χ]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  congr 1
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, BlockTriangularGroup.coe_diagBlock]
  dsimp only
  rw [map_diagGL, diagGL_coe, toSquareBlock_def, toBlock_diagonal_self, Matrix.det_diagonal,
    Units.coe_prod]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- Every permutation matrix `permutationGL σ` whose permutation `σ` preserves the level function
`b` (`∀ i, b (σ i) = b i`) acts on a parahoric determinant-product eigenvector `y` by the product
of `χ a` evaluated on the signs of the restricted permutations on the fibers `{i // b i = a}`. -/
theorem apply_permutationGL_of_parahoric_detProd (ρ : Representation A (GL m R) V) (b : m → α)
    (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = (∏ a : α, χ a (BlockTriangularGroup.diagBlock b a ⟨_, hg⟩).det) • y)
    {σ : Equiv.Perm m} (hσ : ∀ i, b (σ i) = b i) :
    ρ (permutationGL σ) y =
      (∏ a : α, χ a (Units.map (Int.castRingHom (ResidueField R)).toMonoidHom
        (Equiv.Perm.sign (σ.subtypePerm (p := fun i ↦ b i = a) fun i ↦ by rw [hσ])))) • y := by
  have hσ_bt : GeneralLinearGroup.map (residue R) (permutationGL σ) ∈
      blockTriangularGroup (ResidueField R) b := by
    rw [map_permutationGL, mem_blockTriangularGroup_iff]
    intro i j hij
    have hne : σ.symm i ≠ j := fun h ↦ by
      have : b i = b j := by rw [← h, ← hσ (σ.symm i), Equiv.apply_symm_apply]
      exact hij.ne' this
    simp [permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hne]
  rw [hy (permutationGL σ) hσ_bt]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  congr 1
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, BlockTriangularGroup.coe_diagBlock]
  set σa : Equiv.Perm {i // b i = a} := σ.subtypePerm (p := fun i ↦ b i = a) fun i ↦ by rw [hσ]
  have h_block : ((GeneralLinearGroup.map (residue R) (permutationGL σ) :
      GL m (ResidueField R)) : Matrix m m (ResidueField R)).toSquareBlock b a =
      (permutationGL (k := ResidueField R) σa :
        Matrix {i // b i = a} {i // b i = a} (ResidueField R)) := by
    ext i j
    have hiff : σ.symm i.val = j.val ↔ σa.symm i = j := by
      rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, Subtype.ext_iff, Equiv.Perm.subtypePerm_apply]
    simp [map_permutationGL, permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hiff]
  rw [h_block, ← GeneralLinearGroup.val_det_apply, det_permutationGL]
  simp

/-- When `χ` is injective, any permutation `σ : Equiv.Perm m` preserving the residue-unit diagonal
character `i ↦ χ (b i) ∘ residue` preserves the level function `b` and therefore acts on a
parahoric determinant-product eigenvector `y` by a scalar (given explicitly by
`apply_permutationGL_of_parahoric_detProd`). -/
theorem apply_permutationGL_of_forall_comp_residue_eq (ρ : Representation A (GL m R) V)
    (b : m → α) {χ : α → (ResidueField R)ˣ →* A} (hχ : Function.Injective χ) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = (∏ a : α, χ a (BlockTriangularGroup.diagBlock b a ⟨_, hg⟩).det) • y)
    {σ : Equiv.Perm m}
    (hσ : ∀ (i : m) (u : Rˣ), χ (b (σ i)) (Units.map (residue R).toMonoidHom u) =
      χ (b i) (Units.map (residue R).toMonoidHom u)) :
    ∃ c : A, ρ (permutationGL σ) y = c • y :=
  ⟨_, apply_permutationGL_of_parahoric_detProd ρ b χ hy fun i ↦
    hχ (TauCeti.IsLocalRing.monoidHom_comp_unitsMap_residue_eq_iff.mp (MonoidHom.ext (hσ i)))⟩

end DiagonalAndPermutation

end Representation
