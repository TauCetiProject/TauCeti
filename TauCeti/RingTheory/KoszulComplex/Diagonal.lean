/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Pi.Map
public import TauCeti.RingTheory.KoszulComplex.ChangeOfRings
public import TauCeti.RingTheory.KoszulComplex.QuotientAlgebra
public import TauCeti.RingTheory.MvPolynomial.Diagonal

/-!
# The Koszul bimodule resolution of a polynomial algebra

Let `P = k[X₁, …, Xₘ]` be a polynomial algebra over a commutative ring `k` and `Pᵉ = P ⊗[k] Pᵐᵒᵖ`
its enveloping algebra. The elements `tᵢ = Xᵢ ⊗ 1 - 1 ⊗ op Xᵢ` are a weakly regular sequence
generating the kernel of the multiplication `Pᵉ → P`, so their Koszul complex

`0 → ⋀ᵐ (Pᵉ)ᵐ → ⋯ → ⋀² (Pᵉ)ᵐ → (Pᵉ)ᵐ → Pᵉ`,  `eᵢ ↦ tᵢ`,  `eᵢ ∧ eⱼ ↦ tᵢ eⱼ - tⱼ eᵢ`,

is a resolution of the bimodule `P` by finite free `Pᵉ`-modules, with the wedges of the `eᵢ` as
bases. Nothing is assumed of `k`: it may have torsion, or be zero.

The bimodule `P` is symmetric, that is, `Pᵉ` acts on it through the multiplication, so each `tᵢ`
annihilates it. Hence the differentials of `P ⊗ K` and of `Hom(K, P)` vanish and
`Torⱼ(P, P) ≅ ⋀ʲ Pᵐ`, `Extʲ(P, P) ≅ ⋀ʲ (Pᵐ)*` over `Pᵉ`. The exterior powers on the right are those
of `P`-modules, with `Pᵉ` acting through the multiplication; restricting along the left factor
`P → Pᵉ`, these are isomorphisms of `P`-modules.

A homomorphism `σ : k → k'` of ground rings induces a chain map from the resolution over `k` to the
resolution over `k'`, semilinear over `Pᵉ → P'ᵉ`, which sends every basis wedge to the same basis
wedge and is compatible with the augmentations.

The action of `Pᵉ` on `P`, and the algebra structure it comes from, are
`Algebra.TensorProduct.algebraEnveloping`, a local instance in this file.

## Main definitions

* `MvPolynomial.diagonalKoszulComplex`: the Koszul complex of the diagonal.
* `MvPolynomial.diagonalKoszulBasis`: the bases of its terms by wedges.
* `MvPolynomial.diagonalKoszulResolution`: the Koszul bimodule resolution of `P`.
* `MvPolynomial.diagonalTorIso`: `Torⱼ(P, P) ≅ ⋀ʲ Pᵐ` over the enveloping algebra.
* `MvPolynomial.diagonalExtLinearEquiv`: `⋀ʲ (Pᵐ)* ≃ Extʲ(P, P)` over the enveloping algebra.
* `MvPolynomial.diagonalKoszulComplexMap`: the chain map induced by a map of ground rings.

## Main results

* `MvPolynomial.exactAt_diagonalKoszulComplex`: exactness in positive degrees.
* `MvPolynomial.hasProjectiveDimensionLT_enveloping`: `P` has projective dimension at most `m` over
  its enveloping algebra.
* `MvPolynomial.map_diagonalKoszulResolution_π`: the augmentation is natural in the ground ring.

## References

* J.-L. Loday, *Cyclic Homology*, §3.2.
* V. Ginzburg, *Lectures on noncommutative geometry*, §9.3.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian MulOpposite TauCeti TensorProduct

universe w u

namespace MvPolynomial

-- The enveloping algebra acts on `P` through the multiplication.
attribute [local instance] Algebra.TensorProduct.algebraEnveloping

variable (k : Type u) [CommRing k] (m : ℕ)

local notation "P" => MvPolynomial (Fin m) k
local notation "E" => MvPolynomial (Fin m) k ⊗[k] (MvPolynomial (Fin m) k)ᵐᵒᵖ

/-- The functional `eᵢ ↦ Xᵢ ⊗ 1 - 1 ⊗ op Xᵢ` on the free module `(Pᵉ)ᵐ` over the enveloping algebra
of the polynomial algebra `P` in `m` variables. -/
-- Exposed so that it unfolds to the functional of a finite family, as in the general results.
@[expose] def diagonalFunctional : Module.Dual E (Fin m → E) :=
  Fintype.linearCombination E fun i ↦ X i ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op (X i)

/-- The functional defining the Koszul complex of the diagonal, on a basis vector. -/
@[simp]
theorem diagonalFunctional_single (i : Fin m) :
    diagonalFunctional k m (Pi.single i 1) = X i ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op (X i) := by
  simp [diagonalFunctional, Fintype.linearCombination_apply_single]

/-- **The Koszul complex of the diagonal** of the polynomial algebra `P` in `m` variables: the
Koszul complex over the enveloping algebra of the elements `Xᵢ ⊗ 1 - 1 ⊗ op Xᵢ`. -/
-- Exposed so that its terms unfold to exterior powers.
@[expose] def diagonalKoszulComplex : ChainComplex (ModuleCat.{u} E) ℕ :=
  koszulComplex (diagonalFunctional k m)

/-- The terms of the Koszul complex of the diagonal are exterior powers of `(Pᵉ)ᵐ`. -/
@[simp]
theorem diagonalKoszulComplex_X (j : ℕ) :
    (diagonalKoszulComplex k m).X j = ModuleCat.of E (⋀[E]^j (Fin m → E)) :=
  (rfl)

/-- The differential of the Koszul complex of the diagonal is the Koszul differential. -/
theorem diagonalKoszulComplex_d (j : ℕ) :
    (diagonalKoszulComplex k m).d (j + 1) j =
      ModuleCat.ofHom (koszulDifferential (diagonalFunctional k m) j) :=
  koszulComplex_d _ j

/-- The differential of the Koszul complex of the diagonal, on elements. -/
-- Not a simp lemma: `diagonalKoszulComplex_X` rewrites the type of the left-hand side.
theorem diagonalKoszulComplex_d_apply (j : ℕ) (x : ⋀[E]^(j + 1) (Fin m → E)) :
    ((diagonalKoszulComplex k m).d (j + 1) j).hom x =
      koszulDifferential (diagonalFunctional k m) j x :=
  koszulComplex_d_apply _ j x

/-- In degree one, the differential of the Koszul complex of the diagonal is
`eᵢ ↦ Xᵢ ⊗ 1 - 1 ⊗ op Xᵢ`. -/
theorem zeroEquiv_diagonalKoszulComplex_d_single (i : Fin m) :
    exteriorPower.zeroEquiv E (Fin m → E) (((diagonalKoszulComplex k m).d 1 0).hom
      (exteriorPower.ιMulti E 1 ![Pi.single i 1])) = X i ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op (X i) := by
  rw [diagonalKoszulComplex_d_apply, zeroEquiv_koszulDifferential_zero]
  simp

/-- In degree two, the differential of the Koszul complex of the diagonal is
`eᵢ ∧ eⱼ ↦ tᵢ eⱼ - tⱼ eᵢ` with `tᵢ = Xᵢ ⊗ 1 - 1 ⊗ op Xᵢ`. -/
theorem oneEquiv_diagonalKoszulComplex_d_single_single (i j : Fin m) :
    exteriorPower.oneEquiv E (Fin m → E) (((diagonalKoszulComplex k m).d 2 1).hom
        (exteriorPower.ιMulti E 2 ![Pi.single i 1, Pi.single j 1])) =
      (X i ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op (X i) : E) • Pi.single j 1 -
        (X j ⊗ₜ[k] 1 - 1 ⊗ₜ[k] op (X j) : E) • Pi.single i 1 := by
  rw [diagonalKoszulComplex_d_apply, oneEquiv_koszulDifferential_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, diagonalFunctional_single]

/-- The basis of the degree `j` term of the Koszul complex of the diagonal, consisting of the
wedges of `j` distinct standard basis vectors of `(Pᵉ)ᵐ`. -/
def diagonalKoszulBasis (j : ℕ) :
    Module.Basis (Set.powersetCard (Fin m) j) E ((diagonalKoszulComplex k m).X j) :=
  (Pi.basisFun E (Fin m)).exteriorPower j

/-- The basis vector at a set `s` of `j` indices is the wedge of the `eᵢ` with `i ∈ s`, in
increasing order. -/
theorem diagonalKoszulBasis_apply (j : ℕ) (s : Set.powersetCard (Fin m) j) :
    diagonalKoszulBasis k m j s =
      exteriorPower.ιMulti_family E j (fun i : Fin m ↦ (Pi.single i 1 : Fin m → E)) s :=
  (exteriorPower.basis_apply ..).trans <|
    congrArg (exteriorPower.ιMulti_family E j · s) (funext fun i ↦ Pi.basisFun_apply E (Fin m) i)

/-- **The Koszul complex of the diagonal is exact in positive degrees**, over every ground ring. -/
theorem exactAt_diagonalKoszulComplex (j : ℕ) : (diagonalKoszulComplex k m).ExactAt (j + 1) :=
  koszulComplex.exactAt_of_isWeaklyRegular _
    (isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X k m) j

/-- The Koszul complex of the diagonal in `m` variables vanishes above degree `m`. -/
theorem isZero_diagonalKoszulComplex_X {j : ℕ} (hj : m < j) :
    Limits.IsZero ((diagonalKoszulComplex k m).X j) :=
  koszulComplex.isZero_X_of_lt _ hj

/-- **The Koszul bimodule resolution** of the polynomial algebra `P` in `m` variables over any
commutative ring: the Koszul complex of the diagonal, augmented by the multiplication, is a
projective resolution of `P` over its enveloping algebra. -/
-- Exposed so that its complex unfolds to the Koszul complex of the diagonal.
@[expose] def diagonalKoszulResolution : ProjectiveResolution (ModuleCat.of E P) :=
  koszulComplex.quotientResolution Algebra.TensorProduct.lmulOp_surjective
    (ker_lmulOp_eq_span (Fin m) k) (isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X k m)

/-- The complex of the Koszul bimodule resolution is the Koszul complex of the diagonal. -/
@[simp]
theorem diagonalKoszulResolution_complex :
    (diagonalKoszulResolution k m).complex = diagonalKoszulComplex k m :=
  (rfl)

/-- The augmentation of the Koszul bimodule resolution is the multiplication `Pᵉ → P`. -/
-- Not a simp lemma: `ChainComplex.single₀_obj_zero` rewrites the type of the left-hand side.
theorem diagonalKoszulResolution_π_f_zero_hom_apply (y : ⋀[E]^0 (Fin m → E)) :
    ((diagonalKoszulResolution k m).π.f 0).hom y =
      Algebra.TensorProduct.lmulOp k P (exteriorPower.zeroEquiv E (Fin m → E) y) :=
  (koszulComplex.quotientResolution_π_f_zero_hom_apply _ _ _ y).trans
    (Algebra.TensorProduct.algebraEnveloping_algebraMap_apply (R := k) (S := P) _)

/-- The polynomial algebra in `m` variables has projective dimension at most `m` over its
enveloping algebra. -/
theorem hasProjectiveDimensionLT_enveloping :
    HasProjectiveDimensionLT (ModuleCat.of E P) (m + 1) :=
  koszulComplex.hasProjectiveDimensionLT_of_isWeaklyRegular Algebra.TensorProduct.lmulOp_surjective
    (ker_lmulOp_eq_span (Fin m) k) (isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X k m)

/-- The values of the functional `eᵢ ↦ Xᵢ ⊗ 1 - 1 ⊗ op Xᵢ` annihilate the bimodule `P`. -/
theorem diagonalFunctional_smul_eq_zero (v : Fin m → E) (p : P) :
    diagonalFunctional k m v • p = 0 :=
  Fintype.linearCombination_smul_eq_zero_of_ker_eq_span (ker_lmulOp_eq_span (Fin m) k) v p

/-- The differentials of `P ⊗ K` vanish, for `K` the Koszul complex of the diagonal. -/
theorem whiskerLeft_diagonalKoszulComplex_d_eq_zero (i j : ℕ) :
    MonoidalCategory.whiskerLeft (ModuleCat.of E P) ((diagonalKoszulComplex k m).d i j) = 0 :=
  koszulComplex.whiskerLeft_d_eq_zero (N := ModuleCat.of E P)
    (diagonalFunctional_smul_eq_zero k m) i j

/-- The differentials of `Hom(K, P)` vanish, for `K` the Koszul complex of the diagonal. -/
theorem diagonalKoszulComplex_d_comp_eq_zero (j : ℕ)
    (f : (diagonalKoszulComplex k m).X j ⟶ ModuleCat.of E P) :
    (diagonalKoszulComplex k m).d (j + 1) j ≫ f = 0 :=
  koszulComplex.d_comp_eq_zero (N := ModuleCat.of E P) (diagonalFunctional_smul_eq_zero k m) j f

/-- **`Tor` of the diagonal**: for the polynomial algebra `P` in `m` variables,
`Torⱼ(P, P) ≅ ⋀ʲ Pᵐ` over the enveloping algebra, which acts on the right-hand side through the
multiplication `Pᵉ → P`. -/
def diagonalTorIso (j : ℕ) :
    ((Tor (ModuleCat.{u} E) j).obj (ModuleCat.of E P)).obj (ModuleCat.of E P) ≅
      ModuleCat.of E (⋀[P]^j (Fin m → P)) :=
  koszulComplex.selfTorIso Algebra.TensorProduct.lmulOp_surjective
    (ker_lmulOp_eq_span (Fin m) k) (isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X k m) j

/-- `diagonalTorIso` is the isomorphism `TauCeti.koszulComplex.selfTorIso` of the Koszul bimodule
resolution. -/
theorem diagonalTorIso_def (j : ℕ) :
    diagonalTorIso k m j = koszulComplex.selfTorIso Algebra.TensorProduct.lmulOp_surjective
      (ker_lmulOp_eq_span (Fin m) k) (isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X k m) j :=
  (rfl)

/-- `diagonalTorIso` sends the class of a cycle of `P ⊗ K`, for `K` the Koszul complex of the
diagonal, to that cycle, read through `P ⊗ ⋀ʲ (Pᵉ)ᵐ ≅ ⋀ʲ Pᵐ`. -/
@[reassoc]
theorem homologyπ_isoLeftDerivedObj_inv_diagonalTorIso_hom (j : ℕ) :
    ((((MonoidalCategory.tensoringLeft (ModuleCat.{u} E)).obj
        (ModuleCat.of E P)).mapHomologicalComplex _).obj
        (diagonalKoszulResolution k m).complex).homologyπ j ≫
      ((diagonalKoszulResolution k m).isoLeftDerivedObj
        ((MonoidalCategory.tensoringLeft (ModuleCat.{u} E)).obj (ModuleCat.of E P)) j).inv ≫
      (diagonalTorIso k m j).hom =
    ((((MonoidalCategory.tensoringLeft (ModuleCat.{u} E)).obj
        (ModuleCat.of E P)).mapHomologicalComplex _).obj
        (diagonalKoszulResolution k m).complex).iCycles j ≫
      ModuleCat.ofHom (((IsBaseChange.finitePow (Fin m)
        (IsBaseChange.linearMap E P)).exteriorPowerEquiv j).toLinearMap.restrictScalars E) := by
  rw [diagonalTorIso_def]
  -- `diagonalKoszulResolution` is by definition the `quotientResolution` of the diagonal.
  exact koszulComplex.homologyπ_isoLeftDerivedObj_inv_selfTorIso_hom
    Algebra.TensorProduct.lmulOp_surjective (ker_lmulOp_eq_span (Fin m) k)
    (isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X k m) j

/-- **`Ext` of the diagonal**: for the polynomial algebra `P` in `m` variables,
`Extʲ(P, P) ≅ ⋀ʲ (Pᵐ)*` over the enveloping algebra, which acts on the left-hand side through the
multiplication `Pᵉ → P`. -/
def diagonalExtLinearEquiv [HasExt.{w} (ModuleCat.{u} E)] (j : ℕ) :
    ⋀[P]^j (Module.Dual P (Fin m → P)) ≃ₗ[E]
      Ext.{w} (ModuleCat.of E P) (ModuleCat.of E P) j :=
  koszulComplex.selfExtLinearEquiv Algebra.TensorProduct.lmulOp_surjective
    (ker_lmulOp_eq_span (Fin m) k) (isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X k m) j

/-- `diagonalExtLinearEquiv` is the isomorphism `TauCeti.koszulComplex.selfExtLinearEquiv` of the
Koszul bimodule resolution. -/
theorem diagonalExtLinearEquiv_def [HasExt.{w} (ModuleCat.{u} E)] (j : ℕ) :
    diagonalExtLinearEquiv.{w} k m j =
      koszulComplex.selfExtLinearEquiv Algebra.TensorProduct.lmulOp_surjective
        (ker_lmulOp_eq_span (Fin m) k) (isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X k m) j :=
  (rfl)

/-- In degree zero, `diagonalExtLinearEquiv` sends `p ∈ P ≅ ⋀⁰ (Pᵐ)*` to the class of
multiplication by `p` on `P`. -/
theorem diagonalExtLinearEquiv_zero_zeroEquiv_symm [HasExt.{w} (ModuleCat.{u} E)] (p : P) :
    diagonalExtLinearEquiv.{w} k m 0 ((exteriorPower.zeroEquiv P _).symm p) =
      Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulLeft E p)) := by
  rw [diagonalExtLinearEquiv_def]
  exact koszulComplex.selfExtLinearEquiv_zero_zeroEquiv_symm Algebra.TensorProduct.lmulOp_surjective
    (ker_lmulOp_eq_span (Fin m) k) (isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X k m) p

/-- In positive degrees, `diagonalExtLinearEquiv` sends a wedge of functionals to the class
represented by the cocycle `⋀ʲ⁺¹ (Pᵉ)ᵐ → P` of the Koszul bimodule resolution given by the
determinant pairing. -/
theorem diagonalExtLinearEquiv_succ_apply [HasExt.{w} (ModuleCat.{u} E)] (j : ℕ)
    (ω : ⋀[P]^(j + 1) (Module.Dual P (Fin m → P))) :
    diagonalExtLinearEquiv.{w} k m (j + 1) ω =
      (diagonalKoszulResolution k m).extMk
        (ModuleCat.ofHom ((IsBaseChange.finitePow (Fin m)
          (IsBaseChange.linearMap E P)).exteriorPowerDualEquiv (j + 1) ω)) (j + 2) rfl
        (diagonalKoszulComplex_d_comp_eq_zero k m (j + 1) _) := by
  rw [diagonalExtLinearEquiv_def]
  -- `diagonalKoszulResolution` is by definition the `quotientResolution` of the diagonal.
  exact koszulComplex.selfExtLinearEquiv_succ_apply Algebra.TensorProduct.lmulOp_surjective
    (ker_lmulOp_eq_span (Fin m) k) (isWeaklyRegular_ofFn_X_tmul_one_sub_one_tmul_op_X k m) j ω

section Naturality

variable {k} {k' : Type u} [CommRing k'] (σ : k →+* k')

/-- The functional defining the Koszul complex of the diagonal is natural in the ground ring. -/
theorem diagonalFunctional_compLeftSemilinear (v : Fin m → E) :
    diagonalFunctional k' m
        ((mapEnveloping (Fin m) σ).toSemilinearMap.compLeftSemilinear (Fin m) v) =
      mapEnveloping (Fin m) σ (diagonalFunctional k m v) := by
  simp [diagonalFunctional, Fintype.linearCombination_apply]

/-- **The Koszul complex of the diagonal is natural in the ground ring**: the chain map induced by
`σ : k → k'` from the complex over `k` to the restriction of scalars of the complex over `k'`. -/
def diagonalKoszulComplexMap :
    diagonalKoszulComplex k m ⟶
      ((ModuleCat.restrictScalars (mapEnveloping (Fin m) σ)).mapHomologicalComplex _).obj
        (diagonalKoszulComplex k' m) :=
  koszulComplex.semilinearMap ((mapEnveloping (Fin m) σ).toSemilinearMap.compLeftSemilinear (Fin m))
    (diagonalFunctional_compLeftSemilinear m σ)

/-- In each degree, the chain map induced by `σ` is the map of exterior powers induced by applying
`σ` to the coordinates. -/
theorem diagonalKoszulComplexMap_f_hom_apply (j : ℕ) (x : ⋀[E]^j (Fin m → E)) :
    ((diagonalKoszulComplexMap m σ).f j).hom x =
      exteriorPower.semilinearMap j
        ((mapEnveloping (Fin m) σ).toSemilinearMap.compLeftSemilinear (Fin m)) x :=
  koszulComplex.semilinearMap_f_hom_apply _ _ j x

/-- The chain map induced by `σ` sends each basis wedge to the same basis wedge. -/
theorem diagonalKoszulComplexMap_f_hom_diagonalKoszulBasis (j : ℕ)
    (s : Set.powersetCard (Fin m) j) :
    ((diagonalKoszulComplexMap m σ).f j).hom (diagonalKoszulBasis k m j s) =
      diagonalKoszulBasis k' m j s :=
  (diagonalKoszulComplexMap_f_hom_apply m σ j _).trans <|
    exteriorPower.semilinearMap_basis j _ _ _ (fun i ↦ funext fun l ↦ by
      by_cases h : l = i <;> simp [h]) s

/-- **The augmentation of the Koszul bimodule resolution is natural in the ground ring.** -/
theorem map_diagonalKoszulResolution_π (y : ⋀[E]^0 (Fin m → E)) :
    ((diagonalKoszulResolution k' m).π.f 0).hom
        (((diagonalKoszulComplexMap m σ).f 0).hom y) =
      map σ (((diagonalKoszulResolution k m).π.f 0).hom y) := by
  -- Restriction of scalars does not change the underlying elements, so the image of `y` under the
  -- chain map is an element of the exterior power over the enveloping algebra of `k'`.
  have hy : exteriorPower.zeroEquiv _ _ (((diagonalKoszulComplexMap m σ).f 0).hom y) =
      mapEnveloping (Fin m) σ (exteriorPower.zeroEquiv E (Fin m → E) y) :=
    (congrArg (exteriorPower.zeroEquiv _ _) (diagonalKoszulComplexMap_f_hom_apply m σ 0 y)).trans
      (exteriorPower.zeroEquiv_semilinearMap _ y)
  calc
    _ = Algebra.TensorProduct.lmulOp k' (MvPolynomial (Fin m) k')
        (exteriorPower.zeroEquiv _ _ (((diagonalKoszulComplexMap m σ).f 0).hom y)) :=
      diagonalKoszulResolution_π_f_zero_hom_apply k' m _
    _ = Algebra.TensorProduct.lmulOp k' (MvPolynomial (Fin m) k')
        (mapEnveloping (Fin m) σ (exteriorPower.zeroEquiv E (Fin m → E) y)) := by rw [hy]
    _ = map σ (Algebra.TensorProduct.lmulOp k P (exteriorPower.zeroEquiv E (Fin m → E) y)) :=
      lmulOp_mapEnveloping (Fin m) σ _
    _ = _ := by rw [diagonalKoszulResolution_π_f_zero_hom_apply]

end Naturality

end MvPolynomial
