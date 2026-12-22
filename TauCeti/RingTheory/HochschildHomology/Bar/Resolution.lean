/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import TauCeti.RingTheory.HochschildHomology.Bar.Construction
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.AlgebraicTopology.SimplicialObject.ExtraDegeneracy
import TauCeti.LinearAlgebra.PiTensorProduct.Projective

/-!
# The bar resolution of an algebra

Let `A` be an algebra over a commutative ring `k` and `Aᵉ = A ⊗[k] Aᵐᵒᵖ` its enveloping algebra. The
bar complex `B•(A)` is the alternating face map complex of the two-sided bar construction
(`TauCeti.hochschildBarSimplicial`), a complex of `Aᵉ`-modules with terms `A ⊗ A^{⊗n} ⊗ A` and
differential

`b'(a₀ ⊗ ⋯ ⊗ aₙ₊₁) = ∑_{i ≤ n} (-1)ⁱ a₀ ⊗ ⋯ ⊗ aᵢ aᵢ₊₁ ⊗ ⋯ ⊗ aₙ₊₁`,

augmented to `A` by the multiplication. Over `k` the augmented complex is contractible, so the
augmentation is a quasi-isomorphism of complexes of `Aᵉ`-modules, with no hypothesis on `A`. The
terms are `Bₙ(A) ≃ Aᵉ ⊗[k] A^{⊗n}`, so when `A` is projective over `k` they are projective over
`Aᵉ`, and `B•(A)` is a projective resolution of the `Aᵉ`-module `A`.

The action of `Aᵉ` on `A` is Mathlib's `instModuleTensorProductMop`, `(c ⊗ op d) • a = c a d`. It is
not a global instance; it is a local instance in this file.

## Main definitions

* `TauCeti.hochschildBarComplex`: the bar complex, a chain complex of `Aᵉ`-modules.
* `TauCeti.hochschildBarπ`: its augmentation to `A`.
* `TauCeti.hochschildBarExtraDegeneracy`: the contraction over `k`, as an extra degeneracy.
* `TauCeti.hochschildBarChainsEquiv`: `Bₙ(A) ≃ Aᵉ ⊗[k] A^{⊗n}`.
* `TauCeti.hochschildBarResolution`: the bar resolution of a `k`-projective algebra.
* `TauCeti.hochschildBarChainsMap`: functoriality in the algebra.

## Main results

* `TauCeti.quasiIso_hochschildBarπ`: the augmentation is a quasi-isomorphism.
* `TauCeti.projective_hochschildBarChains`: the terms are projective when `A` is projective over
  `k`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Chapter IX.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.1.
* J.-L. Loday, *Cyclic Homology*, §1.1.
* V. Ginzburg, *Lectures on noncommutative geometry*, §4.2.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct Simplicial

namespace TauCeti

universe u

variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]

-- The action `(c ⊗ op d) • a = c * a * d` of the enveloping algebra on `A`.
attribute [local instance] instModuleTensorProductMop
  Algebra.TensorProduct.isScalarTower_enveloping_self

/-- The **bar complex** `B•(A)` of `A`, a chain complex of modules over the enveloping algebra: the
alternating face map complex of the bar construction. -/
-- Exposed so that its terms unfold to the bar chains in the statements below.
@[expose] noncomputable def hochschildBarComplex : ChainComplex (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (hochschildBarSimplicial k A)

/-- The term of degree `n` of the bar complex is the module of bar chains. -/
@[simp]
theorem hochschildBarComplex_X (n : ℕ) :
    (hochschildBarComplex k A).X n = ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (hochschildBarChains k A n) :=
  (rfl)

/-- The differential of the bar complex is the boundary `b'` of the bar construction. -/
@[simp]
theorem hochschildBarComplex_d (n : ℕ) :
    (hochschildBarComplex k A).d (n + 1) n = ModuleCat.ofHom (hochschildBarBoundary k A n) := by
  rw [hochschildBarBoundary_def]
  exact (AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ n).trans
    (ModuleCat.hom_ext <| (ModuleCat.hom_sum _ _).trans <| Finset.sum_congr rfl fun _ _ ↦
      ModuleCat.hom_zsmul _ _)

/-- The augmentation `B•(A) ⟶ A` of the bar complex, the multiplication in degree zero. -/
noncomputable def hochschildBarπ :
    hochschildBarComplex k A ⟶ (ChainComplex.single₀ _).obj (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) :=
  AlgebraicTopology.AlternatingFaceMapComplex.ε.app (hochschildBarAugmented k A)

/-- In degree zero, the augmentation of the bar complex is the multiplication. -/
-- Not a simp lemma: `ChainComplex.single₀_obj_zero` rewrites the target type in the left-hand side.
theorem hochschildBarπ_f_zero_hom_apply (x : hochschildBarChains k A 0) :
    ((hochschildBarπ k A).f 0).hom x = hochschildBarAugmentation k A x := by
  rw [hochschildBarπ, AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero]
  exact congr($(hochschildBarAugmented_hom_app_zero k A).hom x)

/-- **The augmented bar complex is contractible over `k`.** After restriction of scalars
to `k`, the augmented bar construction has an extra degeneracy, given by the contracting homotopy.
By `CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv`, the augmentation of
the underlying complex of `k`-modules is a homotopy equivalence. -/
noncomputable def hochschildBarExtraDegeneracy :
    (((SimplicialObject.Augmented.whiskering _ _).obj
      (ModuleCat.restrictScalars (algebraMap k (A ⊗[k] Aᵐᵒᵖ)))).obj
        (hochschildBarAugmented k A)).ExtraDegeneracy where
  s' := ModuleCat.ofHomRestrictScalarsAlgebraMap _ (hochschildBarSection k A)
  s n := ModuleCat.ofHomRestrictScalarsAlgebraMap _ (hochschildBarHomotopy k A n)
  s'_comp_ε := ModuleCat.hom_ext <| LinearMap.ext fun (a : A) ↦
    congr($(hochschildBarAugmented_hom_app_zero k A).hom (hochschildBarSection k A a)).trans
      (hochschildBarAugmentation_hochschildBarSection a)
  s₀_comp_δ₁ := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (hochschildBarFace_one_hochschildBarHomotopy x).trans <| congrArg (hochschildBarSection k A)
      congr($(hochschildBarAugmented_hom_app_zero k A).hom x).symm
  s_comp_δ₀ _ := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    hochschildBarFace_zero_hochschildBarHomotopy x
  s_comp_δ _ i := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    hochschildBarFace_succ_hochschildBarHomotopy i x
  s_comp_σ _ i := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    hochschildBarDegeneracy_succ_hochschildBarHomotopy i x

/-- The extra degeneracy of the bar construction is the contracting homotopy. -/
@[simp]
theorem hochschildBarExtraDegeneracy_s_hom_apply (n : ℕ) (x : hochschildBarChains k A n) :
    ((hochschildBarExtraDegeneracy k A).s n).hom x = hochschildBarHomotopy k A n x :=
  (rfl)

/-- The section belonging to the extra degeneracy of the bar construction is `a ↦ 1 ⊗ a`. -/
@[simp]
theorem hochschildBarExtraDegeneracy_s'_hom_apply (a : A) :
    (hochschildBarExtraDegeneracy k A).s'.hom a = hochschildBarSection k A a :=
  (rfl)

/-- The augmentation of the bar complex is a quasi-isomorphism, over every commutative ring `k`. -/
instance quasiIso_hochschildBarπ : QuasiIso (hochschildBarπ k A) :=
  SimplicialObject.Augmented.ExtraDegeneracy.quasiIso_ε_of_forget
    (X := hochschildBarAugmented k A)
    ((hochschildBarExtraDegeneracy k A).map (forget (ModuleCat k)))

/-- The terms of the bar complex are extended from `k`: `Bₙ(A) ≃ Aᵉ ⊗[k] A^{⊗n}`, sending
`a₀ ⊗ ⋯ ⊗ aₙ₊₁` to `(a₀ ⊗ op aₙ₊₁) ⊗ (a₁ ⊗ ⋯ ⊗ aₙ)`. -/
noncomputable def hochschildBarChainsEquiv (n : ℕ) :
    hochschildBarChains k A n ≃ₗ[A ⊗[k] Aᵐᵒᵖ] (A ⊗[k] Aᵐᵒᵖ) ⊗[k] ⨂[k]^n A :=
  TensorProduct.AlgebraTensorModule.congr (InnerBimodule.linearEquiv k A) (LinearEquiv.refl k _)

/-- The equivalence `Bₙ(A) ≃ Aᵉ ⊗[k] A^{⊗n}` on pure tensors. -/
@[simp]
theorem hochschildBarChainsEquiv_tmul (n : ℕ) (x : InnerBimodule k A) (y : ⨂[k]^n A) :
    hochschildBarChainsEquiv k A n (x ⊗ₜ y) = x.toEnveloping ⊗ₜ y :=
  congrArg (· ⊗ₜ y) (InnerBimodule.linearEquiv_apply x)

/-- The inverse equivalence `Aᵉ ⊗[k] A^{⊗n} ≃ Bₙ(A)` on pure tensors. -/
@[simp]
theorem hochschildBarChainsEquiv_symm_tmul (n : ℕ) (e : A ⊗[k] Aᵐᵒᵖ) (y : ⨂[k]^n A) :
    (hochschildBarChainsEquiv k A n).symm (e ⊗ₜ y) = .of e ⊗ₜ y := by
  simp [LinearEquiv.symm_apply_eq]

/-- If `A` is projective over `k`, the terms of the bar complex are projective over the enveloping
algebra. -/
instance projective_hochschildBarChains [Module.Projective k A] (n : ℕ) :
    Module.Projective (A ⊗[k] Aᵐᵒᵖ) (hochschildBarChains k A n) :=
  .of_equiv' (hochschildBarChainsEquiv k A n).symm

/-- **The bar resolution.** If `A` is projective over `k`, the bar complex is a projective
resolution of `A` as a module over its enveloping algebra. -/
-- Exposed so that its complex unfolds to the bar complex.
@[expose, simps] noncomputable def hochschildBarResolution [Module.Projective k A] :
    ProjectiveResolution (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) where
  complex := hochschildBarComplex k A
  projective n := (IsProjective.iff_projective _).1
    (inferInstanceAs (Module.Projective (A ⊗[k] Aᵐᵒᵖ) (hochschildBarChains k A n)))
  π := hochschildBarπ k A

/-! ### Functoriality -/

section Map

variable {k A} {B : Type u} [Ring B] [Algebra k B] (φ : A →ₐ[k] B)

/-- The map `a₀ ⊗ ⋯ ⊗ aₙ₊₁ ↦ φ a₀ ⊗ ⋯ ⊗ φ aₙ₊₁` of bar chains induced by an algebra homomorphism. -/
noncomputable def hochschildBarChainsMap (n : ℕ) :
    hochschildBarChains k A n →ₗ[k] hochschildBarChains k B n :=
  hochschildChainsMap φ (InnerBimodule.map φ) n

/-- The map of bar chains on pure tensors. -/
@[simp]
theorem hochschildBarChainsMap_tmul_tprod {n : ℕ} (a b : A) (v : Fin n → A) :
    hochschildBarChainsMap φ n (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      .of (φ a ⊗ₜ op (φ b)) ⊗ₜ tprod k (φ ∘ v) := by
  rw [hochschildBarChainsMap, hochschildChainsMap_tmul_tprod, InnerBimodule.map_of_tmul]

/-- The identity of `A` induces the identity on bar chains. -/
@[simp]
theorem hochschildBarChainsMap_id (n : ℕ) :
    hochschildBarChainsMap (AlgHom.id k A) n = LinearMap.id := by
  rw [hochschildBarChainsMap, InnerBimodule.map_id, hochschildChainsMap_id]

/-- The maps of bar chains compose. -/
theorem hochschildBarChainsMap_comp {C : Type u} [Ring C] [Algebra k C] (ψ : B →ₐ[k] C) (n : ℕ) :
    hochschildBarChainsMap (ψ.comp φ) n =
      hochschildBarChainsMap ψ n ∘ₗ hochschildBarChainsMap φ n := by
  rw [hochschildBarChainsMap, InnerBimodule.map_comp, hochschildChainsMap_comp]
  rfl

/-- The maps of bar chains are linear over the map `φ ⊗ φ.op` of enveloping algebras. -/
theorem hochschildBarChainsMap_smul {n : ℕ} (e : A ⊗[k] Aᵐᵒᵖ) (x : hochschildBarChains k A n) :
    hochschildBarChainsMap φ n (e • x) =
      Algebra.TensorProduct.map φ φ.op e • hochschildBarChainsMap φ n x := by
  induction x using TensorProduct.inductionOn with
  | tmul m t =>
    simp only [hochschildBarChainsMap, hochschildChainsMap, TensorProduct.smul_tmul',
      TensorProduct.map_tmul, InnerBimodule.map_smul_enveloping]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

/-- The maps of bar chains commute with the differential of the bar complex. -/
theorem hochschildBarBoundary_hochschildBarChainsMap (n : ℕ) (x : hochschildBarChains k A (n + 1)) :
    hochschildBarBoundary k B n (hochschildBarChainsMap φ (n + 1) x) =
      hochschildBarChainsMap φ n (hochschildBarBoundary k A n x) := by
  rw [hochschildBarBoundary_apply, hochschildBarBoundary_apply]
  exact congr($(hochschildBoundary_comp_hochschildChainsMap φ (InnerBimodule.map φ)
    (InnerBimodule.map_smul_left φ) (InnerBimodule.map_smul_right φ) n) x)

/-- The maps of bar chains commute with the augmentations. -/
theorem hochschildBarAugmentation_hochschildBarChainsMap (x : hochschildBarChains k A 0) :
    hochschildBarAugmentation k B (hochschildBarChainsMap φ 0 x) =
      φ (hochschildBarAugmentation k A x) := by
  induction x using hochschildBarChains_induction with
  | tmul a b v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Map

end TauCeti
