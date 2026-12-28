/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

/-!
# Parahoric determinant-product eigenvectors and Iwahori character descent

Let `R` be a commutative local ring with residue field `k := IsLocalRing.ResidueField R` and
residue map `residue R : R →+* k`, let `m` and `α` be finite index types with `[LinearOrder α]`,
let `b : m → α` be a level function, and let `χ : α → kˣ →* A` be a family of multiplicative
characters into a commutative semiring `A`.

Consider an `A`-linear representation `ρ` of `GL m R` on `V` and a vector `y : V` on which every
`g : GL m R` whose residue reduction lies in the block upper-triangular subgroup
`TauCeti.blockTriangularGroup k b` acts by the determinant-product character
`TauCeti.BlockTriangularGroup.detProdChar b χ`. This file establishes the consequent action of the
Iwahori subgroup, the pro-`p` Iwahori subgroup, the diagonal torus, and level-preserving
permutation matrices on `y`:

* `Representation.apply_iwahori_of_parahoric_detProd`: when `b` is monotone, every `g ∈ iwahori m R`
  acts on `y` by the product of `χ (b i)` evaluated on the residue diagonal entries of `g`.
* `Representation.apply_iwahoriOne_of_parahoric_detProd`: when `b` is monotone, `y` is fixed by the
  pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m R`.
* `Representation.apply_diagGL_of_parahoric_detProd`: without monotonicity on `b`, every diagonal
  matrix `GeneralLinearGroup.diagonal t` (`t : m → Rˣ`) acts on `y` by
  `∏ i, χ (b i) (residue (t i))`.
* `Representation.apply_permutationGL_of_parahoric_detProd`: without monotonicity on `b`, every
  permutation matrix `TauCeti.permutationGL σ` with `∀ i, b (σ i) = b i` acts on `y` by the product
  of `χ a` evaluated on the signs of the restricted permutations `σ` on the fibers `{i // b i = a}`.
* `Representation.exists_apply_permutationGL_eq_smul_of_forall_comp_residue_eq`: when `χ` is
  injective, every permutation preserving the residue-unit diagonal character acts on `y` by some
  scalar `c : A`.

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

section MonotoneIwahori

variable {m α R A V : Type*} [Fintype m] [LinearOrder m] [Fintype α] [LinearOrder α]
  [CommRing R] [IsLocalRing R] [CommSemiring A] [AddCommMonoid V] [Module A V]

/-- Let `b : m → α` be monotone, and suppose every element of `GL m R` whose residue reduction lies
in `blockTriangularGroup (ResidueField R) b` acts on `y` by `BlockTriangularGroup.detProdChar b χ`.
Then every `g ∈ iwahori m R` acts on `y` by the product of `χ (b i)` on the residue diagonal
entries of `g`. -/
theorem apply_iwahori_of_parahoric_detProd (ρ : Representation A (GL m R) V) {b : m → α}
    (hb : Monotone b) (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = BlockTriangularGroup.detProdChar b χ ⟨_, hg⟩ • y)
    (g : iwahori m R) :
    ρ g.val y = (∏ i : m, χ (b i) (iwahoriQuotientEquiv m R
      (g : iwahori m R ⧸ (iwahoriOne m R).subgroupOf (iwahori m R)) i)) • y := by
  have hg_ut : GeneralLinearGroup.map (residue R) g.val ∈
      upperTriangularGroup m (ResidueField R) :=
    map_mem_upperTriangularGroup_iff.mpr g.property
  rw [hy g.val (upperTriangularGroup_le_blockTriangularGroup hb hg_ut),
    BlockTriangularGroup.detProdChar_of_mem_upperTriangularGroup hb χ hg_ut]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  ext
  rw [UpperTriangularGroup.diag_apply_val, iwahoriQuotientEquiv_mk,
    iwahoriDiag_apply_val, Matrix.GeneralLinearGroup.map_apply]

/-- Under the hypotheses of `apply_iwahori_of_parahoric_detProd`, the vector `y` is fixed by the
pro-`p` Iwahori subgroup `iwahoriOne m R`. -/
theorem apply_iwahoriOne_of_parahoric_detProd (ρ : Representation A (GL m R) V) {b : m → α}
    (hb : Monotone b) (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = BlockTriangularGroup.detProdChar b χ ⟨_, hg⟩ • y)
    {g : GL m R} (hg : g ∈ iwahoriOne m R) :
    ρ g y = y := by
  have hg_uu : GeneralLinearGroup.map (residue R) g ∈
      upperUnitriangularGroup m (ResidueField R) := by
    rwa [← comap_generalLinearGroupMap_residue_upperUnitriangularGroup] at hg
  rw [hy g (upperTriangularGroup_le_blockTriangularGroup hb
      (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hg_uu)),
    BlockTriangularGroup.detProdChar_eq_one_of_mem_upperUnitriangularGroup hb χ hg_uu,
    one_smul]

end MonotoneIwahori

section DiagonalAndPermutation

variable {m α R A V : Type*} [Fintype m] [DecidableEq m] [Fintype α] [LinearOrder α]
  [CommRing R] [IsLocalRing R] [CommSemiring A] [AddCommMonoid V] [Module A V]

/-- Every diagonal matrix `GeneralLinearGroup.diagonal t` (`t : m → Rˣ`) acts on a parahoric
determinant-product
eigenvector `y` by `∏ i, χ (b i) (residue (t i))`, without monotonicity on `b`. -/
theorem apply_diagGL_of_parahoric_detProd (ρ : Representation A (GL m R) V) (b : m → α)
    (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = BlockTriangularGroup.detProdChar b χ ⟨_, hg⟩ • y)
    (t : m → Rˣ) :
    ρ (GeneralLinearGroup.diagonal t) y = (∏ i : m, χ (b i) (Units.map (residue R).toMonoidHom
        (t i))) • y := by
  have ht_bt : GeneralLinearGroup.map (residue R) (GeneralLinearGroup.diagonal t) ∈
      blockTriangularGroup (ResidueField R) b := by
    rw [map_diagGL]
    exact leviSubgroup_le_blockTriangularGroup (diagGL_mem_leviSubgroup b _)
  have hsub : (⟨GeneralLinearGroup.map (residue R) (GeneralLinearGroup.diagonal t), ht_bt⟩ :
      blockTriangularGroup (ResidueField R) b) =
      ⟨GeneralLinearGroup.diagonal (fun i ↦ Units.map (residue R).toMonoidHom (t i)),
        leviSubgroup_le_blockTriangularGroup (diagGL_mem_leviSubgroup b _)⟩ :=
    Subtype.ext (map_diagGL (residue R) t)
  rw [hy (GeneralLinearGroup.diagonal t) ht_bt, hsub, BlockTriangularGroup.detProdChar_diagGL]

/-- Every permutation matrix `permutationGL σ` whose permutation `σ` preserves the level function
`b` (`∀ i, b (σ i) = b i`) acts on a parahoric determinant-product eigenvector `y` by the product
of `χ a` evaluated on the signs of the restricted permutations on the fibers `{i // b i = a}`. -/
theorem apply_permutationGL_of_parahoric_detProd (ρ : Representation A (GL m R) V) (b : m → α)
    (χ : α → (ResidueField R)ˣ →* A) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = BlockTriangularGroup.detProdChar b χ ⟨_, hg⟩ • y)
    {σ : Equiv.Perm m} (hσ : ∀ i, b (σ i) = b i) :
    ρ (permutationGL σ) y =
      (∏ a : α, χ a (Units.map (Int.castRingHom (ResidueField R)).toMonoidHom
        (Equiv.Perm.sign (σ.subtypePerm (p := fun i ↦ b i = a) fun i ↦ by rw [hσ])))) • y := by
  have hσ_bt : GeneralLinearGroup.map (residue R) (permutationGL σ) ∈
      blockTriangularGroup (ResidueField R) b := by
    rw [map_permutationGL]
    exact leviSubgroup_le_blockTriangularGroup (permutationGL_mem_leviSubgroup hσ)
  have hsub : (⟨GeneralLinearGroup.map (residue R) (permutationGL σ), hσ_bt⟩ :
      blockTriangularGroup (ResidueField R) b) =
      ⟨permutationGL σ,
        leviSubgroup_le_blockTriangularGroup (permutationGL_mem_leviSubgroup hσ)⟩ :=
    Subtype.ext (map_permutationGL (residue R) σ)
  rw [hy (permutationGL σ) hσ_bt, hsub, BlockTriangularGroup.detProdChar_permutationGL χ hσ]

/-- When `χ` is injective, any permutation `σ : Equiv.Perm m` preserving the residue-unit diagonal
character `i ↦ χ (b i) ∘ residue` acts on a parahoric determinant-product eigenvector `y` by some
scalar `c : A`. -/
theorem exists_apply_permutationGL_eq_smul_of_forall_comp_residue_eq
    (ρ : Representation A (GL m R) V) (b : m → α) {χ : α → (ResidueField R)ˣ →* A}
    (hχ : Function.Injective χ) {y : V}
    (hy : ∀ (g : GL m R)
      (hg : GeneralLinearGroup.map (residue R) g ∈ blockTriangularGroup (ResidueField R) b),
      ρ g y = BlockTriangularGroup.detProdChar b χ ⟨_, hg⟩ • y)
    {σ : Equiv.Perm m}
    (hσ : ∀ (i : m) (u : Rˣ), χ (b (σ i)) (Units.map (residue R).toMonoidHom u) =
      χ (b i) (Units.map (residue R).toMonoidHom u)) :
    ∃ c : A, ρ (permutationGL σ) y = c • y :=
  -- By surjectivity of `Units.map (residue R)` and injectivity of `χ`, `σ` preserves `b`,
  -- so `apply_permutationGL_of_parahoric_detProd` applies.
  ⟨_, apply_permutationGL_of_parahoric_detProd ρ b χ hy fun i ↦
    hχ ((MonoidHom.cancel_right
      (IsLocalRing.surjective_units_map_of_local_ringHom (residue R) residue_surjective
        inferInstance)).mp (MonoidHom.ext (hσ i)))⟩

end DiagonalAndPermutation

end Representation
