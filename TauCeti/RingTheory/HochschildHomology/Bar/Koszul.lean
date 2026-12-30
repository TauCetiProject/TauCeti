/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildHomology.Bar.Antisymmetrization
public import TauCeti.RingTheory.KoszulComplex.Diagonal
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Comparison of the Koszul and bar resolutions of a polynomial algebra

Let `P = k[X₁, …, Xₘ]` be a polynomial algebra over a commutative ring `k` and `Pᵉ = P ⊗[k] Pᵐᵒᵖ`
its enveloping algebra. The bimodule `P` has two projective resolutions over `Pᵉ`: the Koszul
complex `K(P)` of the elements `tᵢ = Xᵢ ⊗ 1 - 1 ⊗ op Xᵢ`
(`MvPolynomial.diagonalKoszulResolution`), and the bar complex `B•(P)`
(`TauCeti.hochschildBarResolution`). The antisymmetrization

`ι(e_{i₁} ∧ ⋯ ∧ e_{iⱼ}) = ∑_σ sgn(σ) 1 ⊗ X_{i_σ(1)} ⊗ ⋯ ⊗ X_{i_σ(j)} ⊗ 1`

is a chain map `K(P) → B•(P)` over the identity of `P`, hence a homotopy equivalence of projective
resolutions. Nothing is assumed of `k`.

That `ι` commutes with the differentials is an instance of a formula for the boundary of an
antisymmetrized bar chain of a commutative algebra
(`TauCeti.hochschildBarBoundary_antisymmetrizedHochschildChain`): the inner faces cancel in pairs,
and the two outer faces multiply the coefficient by `tᵢ`, as the Koszul differential does. The sign
of the permutation is needed: the unsigned chain `1 ⊗ X₁ ⊗ X₂ ⊗ 1 + 1 ⊗ X₂ ⊗ X₁ ⊗ 1` has boundary
`ι(d(e₁ ∧ e₂)) + 2 (X₂ ⊗ X₁ ⊗ 1 + 1 ⊗ X₂ ⊗ X₁ - 1 ⊗ X₁ X₂ ⊗ 1)`, where
`ι(d(e₁ ∧ e₂)) = t₁ (1 ⊗ X₂ ⊗ 1) - t₂ (1 ⊗ X₁ ⊗ 1)`, so it is not a chain map when `2 ≠ 0` in `k`.

## Main definitions

* `MvPolynomial.diagonalKoszulBarMap`: the chain map `ι : K(P) → B•(P)`.
* `MvPolynomial.diagonalKoszulBarHomotopyEquiv`: the homotopy equivalence of resolutions whose
  underlying chain map is `ι`.

## Main results

* `MvPolynomial.diagonalKoszulBarMap_f_hom_ιMulti`: the values of `ι` on wedges of basis vectors.
* `MvPolynomial.diagonalKoszulBarMap_comp_hochschildBarπ`: `ι` is compatible with the
  augmentations.
* `MvPolynomial.quasiIso_diagonalKoszulBarMap`: `ι` is a quasi-isomorphism.
* `MvPolynomial.hochschildBarChainsTensorEquiv_tmul_diagonalKoszulBarMap`: for every bimodule `M`,
  `M ⊗_{Pᵉ} ι` sends `x ⊗ e_{i₁} ∧ ⋯ ∧ e_{iⱼ}` to the antisymmetrized Hochschild chain
  `∑_σ sgn(σ) x ⊗ X_{i_σ(1)} ⊗ ⋯ ⊗ X_{i_σ(j)}` of `Cⱼ(P, M)`.
* `MvPolynomial.diagonalKoszulBarMap_naturality`: `ι` is natural in the ground ring `k`.

## References

* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
* G. Hochschild, B. Kostant, A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962), §5.
* J.-L. Loday, *Cyclic Homology*, §3.2.
-/

public section

noncomputable section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

universe u

namespace MvPolynomial

open TauCeti

variable (k : Type u) [CommRing k] (m : ℕ)

local notation "P" => MvPolynomial (Fin m) k
local notation "E" => MvPolynomial (Fin m) k ⊗[k] (MvPolynomial (Fin m) k)ᵐᵒᵖ

/-- The multilinear map `(e_{i₁}, …, e_{iⱼ}) ↦ 1 ⊗ X_{i₁} ⊗ ⋯ ⊗ X_{iⱼ} ⊗ 1` from the free module
`(Pᵉ)ᵐ` to the bar chains, defined on the products of basis vectors. -/
private def diagonalKoszulBarMultilinear (j : ℕ) :
    MultilinearMap (RingHom.id E) (fun _ : Fin j ↦ Fin m → E) (hochschildBarChains k P j) :=
  ((Basis.piTensorProduct fun _ : Fin j ↦ Pi.basisFun E (Fin m)).constr E
    fun i ↦ (.of 1 : InnerBimodule k P) ⊗ₜ[k] tprod k fun p ↦ X (i p)).compMultilinearMap
      (tprod E)

private theorem diagonalKoszulBarMultilinear_single (j : ℕ) (i : Fin j → Fin m) :
    diagonalKoszulBarMultilinear k m j (fun p ↦ Pi.single (i p) 1) =
      (.of 1 : InnerBimodule k P) ⊗ₜ[k] tprod k fun p ↦ (X (i p) : P) := by
  have h := (Basis.piTensorProduct fun _ : Fin j ↦ Pi.basisFun E (Fin m)).constr_basis E
    (fun i ↦ (.of 1 : InnerBimodule k P) ⊗ₜ[k] tprod k fun p ↦ (X (i p) : P)) i
  rw [Basis.piTensorProduct_apply] at h
  simpa [diagonalKoszulBarMultilinear] using h

/-- The alternating map `(v₁, …, vⱼ) ↦ ι(v₁ ∧ ⋯ ∧ vⱼ)` from the free module `(Pᵉ)ᵐ` to the bar
chains. -/
private def diagonalKoszulBarAlternating (j : ℕ) :
    (Fin m → E) [⋀^Fin j]→ₗ[E] hochschildBarChains k P j :=
  MultilinearMap.alternatization (N' := hochschildBarChains k P j)
    (diagonalKoszulBarMultilinear k m j)

private theorem diagonalKoszulBarAlternating_single (j : ℕ) (i : Fin j → Fin m) :
    diagonalKoszulBarAlternating k m j (fun p ↦ Pi.single (i p) 1) =
      antisymmetrizedHochschildChain k P (InnerBimodule k P) j (.of 1) fun p ↦ X (i p) := by
  rw [diagonalKoszulBarAlternating, MultilinearMap.alternatization_apply,
    antisymmetrizedHochschildChain_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact congrArg (σ.sign • ·) (diagonalKoszulBarMultilinear_single k m j (i ∘ σ))

/-- The degree `j` component of `ι`, as a linear map. -/
private def diagonalKoszulBarMapAux (j : ℕ) :
    ⋀[E]^j (Fin m → E) →ₗ[E] hochschildBarChains k P j :=
  exteriorPower.alternatingMapLinearEquiv (N := hochschildBarChains k P j)
    (diagonalKoszulBarAlternating k m j)

private theorem diagonalKoszulBarMapAux_ιMulti (j : ℕ) (i : Fin j → Fin m) :
    diagonalKoszulBarMapAux k m j (exteriorPower.ιMulti E j fun p ↦ Pi.single (i p) 1) =
      antisymmetrizedHochschildChain k P (InnerBimodule k P) j (.of 1) fun p ↦ X (i p) := by
  rw [diagonalKoszulBarMapAux, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    diagonalKoszulBarAlternating_single]

/-- The components of `ι` commute with the differentials, on wedges of basis vectors. -/
private theorem hochschildBarBoundary_diagonalKoszulBarMapAux (j : ℕ) (i : Fin (j + 1) → Fin m) :
    hochschildBarBoundary k P j (diagonalKoszulBarMapAux k m (j + 1)
        (exteriorPower.ιMulti E (j + 1) fun p ↦ Pi.basisFun E (Fin m) (i p))) =
      diagonalKoszulBarMapAux k m j (koszulDifferential (diagonalFunctional k m) j
        (exteriorPower.ιMulti E (j + 1) fun p ↦ Pi.basisFun E (Fin m) (i p))) := by
  simp only [Pi.basisFun_apply, diagonalKoszulBarMapAux_ιMulti,
    hochschildBarBoundary_antisymmetrizedHochschildChain, koszulDifferential_ιMulti, map_sum,
    map_smul, diagonalFunctional_single]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  -- Deleting an entry of `p ↦ eᵢ₍ₚ₎` is by definition taking the basis vectors at the remaining
  -- indices.
  rw [show Fin.removeNth p (fun q ↦ (Pi.single (i q) 1 : Fin m → E)) =
    fun q ↦ Pi.single (p.removeNth i q) 1 from rfl, diagonalKoszulBarMapAux_ιMulti,
    ← Int.cast_smul_eq_zsmul E, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact smul_smul (M := E) (α := hochschildBarChains k P j) _ _ _

/-- **The comparison map from the Koszul resolution to the bar resolution** of the polynomial
algebra `P` in `m` variables: the chain map `ι : K(P) → B•(P)` of complexes of `Pᵉ`-modules with

`ι(e_{i₁} ∧ ⋯ ∧ e_{iⱼ}) = ∑_σ sgn(σ) 1 ⊗ X_{i_σ(1)} ⊗ ⋯ ⊗ X_{i_σ(j)} ⊗ 1`

(`MvPolynomial.diagonalKoszulBarMap_f_hom_ιMulti`). -/
def diagonalKoszulBarMap : diagonalKoszulComplex k m ⟶ hochschildBarComplex k P where
  f j := ModuleCat.ofHom (diagonalKoszulBarMapAux k m j)
  comm' := by
    rintro _ j rfl
    rw [hochschildBarComplex_d, diagonalKoszulComplex_d]
    exact ModuleCat.hom_ext <| exteriorPower.linearMap_ext <|
      Module.Basis.ext_alternating (Pi.basisFun E (Fin m)) fun i _ ↦
        hochschildBarBoundary_diagonalKoszulBarMapAux k m j i

/-- The comparison map `ι` on a wedge of basis vectors is the antisymmetrized bar chain
`∑_σ sgn(σ) 1 ⊗ X_{i_σ(1)} ⊗ ⋯ ⊗ X_{i_σ(j)} ⊗ 1`. -/
@[simp]
theorem diagonalKoszulBarMap_f_hom_ιMulti (j : ℕ) (i : Fin j → Fin m) :
    ((diagonalKoszulBarMap k m).f j).hom (exteriorPower.ιMulti E j fun p ↦ Pi.single (i p) 1) =
      antisymmetrizedHochschildChain k P (InnerBimodule k P) j (.of 1) fun p ↦ X (i p) :=
  diagonalKoszulBarMapAux_ιMulti k m j i

section Tensor

-- The local notation `P` cannot be used in `variable` binders, so the algebra is written out.
variable {M : Type u} [AddCommGroup M] [Module k M] [Module (MvPolynomial (Fin m) k) M]
  [Module (MvPolynomial (Fin m) k)ᵐᵒᵖ M] [IsScalarTower k (MvPolynomial (Fin m) k) M]
  [IsScalarTower k (MvPolynomial (Fin m) k)ᵐᵒᵖ M]
  [SMulCommClass (MvPolynomial (Fin m) k) (MvPolynomial (Fin m) k)ᵐᵒᵖ M]

-- The right action `x (a ⊗ op b) = b x a` of the enveloping algebra on a bimodule.
attribute [local instance 10] envelopingRightModule

/-- **The comparison map with coefficients**: for every bimodule `M`, the map
`M ⊗_{Pᵉ} ι : M ⊗_{Pᵉ} K(P) → M ⊗_{Pᵉ} B•(P) ≅ C•(P, M)` sends `x ⊗ (e_{i₁} ∧ ⋯ ∧ e_{iⱼ})` to the
antisymmetrized Hochschild chain `∑_σ sgn(σ) x ⊗ X_{i_σ(1)} ⊗ ⋯ ⊗ X_{i_σ(j)}`. -/
theorem hochschildBarChainsTensorEquiv_tmul_diagonalKoszulBarMap (j : ℕ) (x : M)
    (i : Fin j → Fin m) :
    hochschildBarChainsTensorEquiv k P M j (BalancedTensorProduct.tmul k E x
        (((diagonalKoszulBarMap k m).f j).hom
          (exteriorPower.ιMulti E j fun p ↦ Pi.single (i p) 1))) =
      antisymmetrizedHochschildChain k P M j x fun p ↦ X (i p) := by
  rw [diagonalKoszulBarMap_f_hom_ιMulti,
    hochschildBarChainsTensorEquiv_tmul_antisymmetrizedHochschildChain]

end Tensor

attribute [local instance] Algebra.TensorProduct.algebraEnveloping in
/-- In degree zero, `ι` followed by the multiplication of the bar resolution is the multiplication
`Pᵉ → P`. -/
private theorem hochschildBarAugmentation_diagonalKoszulBarMapAux (x : ⋀[E]^0 (Fin m → E)) :
    hochschildBarAugmentation k P (diagonalKoszulBarMapAux k m 0 x) =
      Algebra.TensorProduct.lmulOp k P (exteriorPower.zeroEquiv E (Fin m → E) x) := by
  obtain ⟨r, rfl⟩ := (exteriorPower.zeroEquiv E (Fin m → E)).symm.surjective x
  have h : (exteriorPower.zeroEquiv E (Fin m → E)).symm r =
      r • exteriorPower.ιMulti E 0 fun p ↦ Pi.single (Fin.elim0 p : Fin m) 1 := by
    rw [LinearEquiv.symm_apply_eq, map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
  have h₁ : (1 : E) = (1 : P) ⊗ₜ[k] op (1 : P) := by rw [op_one, Algebra.TensorProduct.one_def]
  rw [LinearEquiv.apply_symm_apply, h, map_smul, map_smul, diagonalKoszulBarMapAux_ιMulti,
    antisymmetrizedHochschildChain_of_le_one (Nat.zero_le 1), h₁,
    hochschildBarAugmentation_tmul_tprod, mul_one]
  exact (Algebra.smul_def r (1 : P)).trans (mul_one _)

/-- The comparison map `ι` is compatible with the augmentations of the two resolutions, the
multiplication `Pᵉ → P` and the multiplication `P ⊗ P → P`. -/
@[reassoc (attr := simp)]
theorem diagonalKoszulBarMap_comp_hochschildBarπ :
    diagonalKoszulBarMap k m ≫ hochschildBarπ k P = (diagonalKoszulResolution k m).π := by
  refine HomologicalComplex.to_single_hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  exact ((hochschildBarπ_f_zero_hom_apply k P _).trans
    (hochschildBarAugmentation_diagonalKoszulBarMapAux k m x)).trans
      (diagonalKoszulResolution_π_f_zero_hom_apply k m x).symm

/-- **The Koszul and bar resolutions of a polynomial algebra are homotopy equivalent through the
antisymmetrization**: `ι : K(P) → B•(P)` is a homotopy equivalence, whose homotopy inverse is a
chain map over the identity of `P`. -/
def diagonalKoszulBarHomotopyEquiv :
    HomotopyEquiv (diagonalKoszulComplex k m) (hochschildBarComplex k P) :=
  (ProjectiveResolution.homotopyEquiv (diagonalKoszulResolution k m)
    (hochschildBarResolution k P)).copy
      (ProjectiveResolution.liftHomotopy (𝟙 _) _ (diagonalKoszulBarMap k m)
        (by rw [ProjectiveResolution.homotopyEquiv_hom_π]; simp)
        (by rw [CategoryTheory.Functor.map_id, Category.comp_id]
            exact diagonalKoszulBarMap_comp_hochschildBarπ k m))

/-- The underlying chain map of the homotopy equivalence of the Koszul and bar resolutions is the
antisymmetrization `ι`. -/
@[simp]
theorem diagonalKoszulBarHomotopyEquiv_hom :
    (diagonalKoszulBarHomotopyEquiv k m).hom = diagonalKoszulBarMap k m :=
  (rfl)

/-- The homotopy inverse of `ι` is compatible with the augmentations. -/
@[simp, reassoc]
theorem diagonalKoszulBarHomotopyEquiv_inv_comp_π :
    (diagonalKoszulBarHomotopyEquiv k m).inv ≫ (diagonalKoszulResolution k m).π =
      hochschildBarπ k P :=
  ProjectiveResolution.homotopyEquiv_inv_π _ (hochschildBarResolution k P)

/-- The comparison map `ι` is a quasi-isomorphism. -/
instance quasiIso_diagonalKoszulBarMap : QuasiIso (diagonalKoszulBarMap k m) :=
  diagonalKoszulBarHomotopyEquiv_hom k m ▸ inferInstance

section Naturality

variable {k} {k' : Type u} [CommRing k'] (σ : k →+* k')

/-- **The comparison map is natural in the ground ring**: for `σ : k → k'`, it intertwines the chain
maps which `σ` induces on the Koszul complexes of the diagonal and on the bar complexes. -/
@[reassoc]
theorem diagonalKoszulBarMap_naturality :
    diagonalKoszulBarMap k m ≫ hochschildBarComplexSemilinearMap σ (map σ)
        (RingHom.ext fun c ↦ by simp [algebraMap_eq]) (mapEnveloping (Fin m) σ) (by simp) =
      diagonalKoszulComplexMap m σ ≫
        ((ModuleCat.restrictScalars (mapEnveloping (Fin m) σ)).mapHomologicalComplex _).map
          (diagonalKoszulBarMap k' m) := by
  refine HomologicalComplex.hom_ext _ _ fun j ↦ ModuleCat.hom_ext <| exteriorPower.linearMap_ext <|
    Module.Basis.ext_alternating (Pi.basisFun E (Fin m)) fun i _ ↦ ?_
  simp only [Pi.basisFun_apply]
  have hX : map σ ∘ (fun p ↦ X (i p) : Fin j → P) = fun p ↦ X (i p) :=
    funext fun p ↦ map_X σ (i p)
  have hs : (mapEnveloping (Fin m) σ).toSemilinearMap.compLeftSemilinear (Fin m) ∘
      (fun p ↦ Pi.single (i p) 1 : Fin j → Fin m → E) = fun p ↦ Pi.single (i p) 1 := by
    funext p l
    by_cases h : l = i p <;> simp [h]
  have h₁ := congrArg (hochschildBarChainsSemilinearMap σ (map σ)
    (RingHom.ext fun c ↦ by simp [algebraMap_eq]) (mapEnveloping (Fin m) σ) (by simp) j)
    (diagonalKoszulBarMap_f_hom_ιMulti k m j i)
  rw [hochschildBarChainsSemilinearMap_antisymmetrizedHochschildChain, hX, map_one] at h₁
  have h₂ := diagonalKoszulComplexMap_f_hom_apply m σ j
    (exteriorPower.ιMulti E j fun p ↦ Pi.single (i p) 1)
  rw [exteriorPower.semilinearMap_ιMulti, hs] at h₂
  -- Restriction of scalars does not change the underlying maps, so both sides are, by definition,
  -- the composites evaluated in `h₁` and `h₂`.
  exact (hochschildBarComplexSemilinearMap_f_hom_apply _ _ _ _ _ j _).trans <| h₁.trans <|
    (diagonalKoszulBarMap_f_hom_ιMulti k' m j i).symm.trans <|
      congrArg ((diagonalKoszulBarMap k' m).f j).hom h₂.symm

end Naturality

end MvPolynomial
