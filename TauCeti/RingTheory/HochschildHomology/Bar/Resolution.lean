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
public import TauCeti.RingTheory.HochschildHomology.Bar.ChangeOfRings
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
* `TauCeti.hochschildBarResolution`: the bar resolution of a `k`-projective algebra.
* `TauCeti.hochschildBarComplexRestrictScalarsIso`: over `k`, the bar complex is the Hochschild
  chain complex with coefficients in `InnerBimodule k A`.
* `TauCeti.hochschildBarRestrictScalarsπ`: the augmentation over `k`.
* `TauCeti.hochschildBarChainsMap`, `TauCeti.hochschildBarComplexMap`: functoriality in the
  algebra, on the terms and on the bar complexes over `k`.
* `TauCeti.hochschildBarComplexSemilinearMap`: functoriality in the algebra and the ground ring, as
  a chain map to a restriction of scalars along the map of enveloping algebras.

## Main results

* `TauCeti.quasiIso_hochschildBarπ`: the augmentation is a quasi-isomorphism.
* `TauCeti.projective_hochschildBarChains`: the terms are projective when `A` is projective over
  `k`.
* `TauCeti.hochschildBarComplexMap_comp_hochschildBarRestrictScalarsπ`: the augmentation is natural
  in the algebra.
* `TauCeti.hochschildBarπ_hochschildBarComplexSemilinearMap`: the augmentation is natural in the
  algebra and the ground ring.
* `TauCeti.hochschildBarChainsSemilinearMap_id_eq_hochschildBarChainsMap`: over a fixed ground ring,
  the maps of terms induced by a change of rings are those of `TauCeti.hochschildBarChainsMap`.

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
    (ModuleCat.hom_ext <| (ModuleCat.hom_sum _ _).trans <| Finset.sum_congr rfl fun i _ ↦
      (ModuleCat.hom_zsmul _ _).trans
        congr(_ • ModuleCat.Hom.hom $(hochschildBarSimplicial_δ k A i)))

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
  -- In each field, an element of a composite in `ModuleCat k` of `ModuleCat.restrictScalars.map`
  -- of structure maps of `hochschildBarAugmented k A` (`SimplicialObject.Augmented.whiskering`)
  -- and the maps `ModuleCat.ofHomRestrictScalarsAlgebraMap` is definitionally the corresponding
  -- composite of underlying maps. The structure maps are then turned into the bar maps by
  -- `hochschildBarSimplicial_δ`, `hochschildBarSimplicial_σ` and
  -- `hochschildBarAugmented_hom_app_zero`, and the other maps by
  -- `ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply`. The terms of `hochschildBarAugmented`
  -- are only definitionally the bar chains, so these steps are composed as terms, not rewrites.
  s'_comp_ε := ModuleCat.hom_ext <| LinearMap.ext fun (a : A) ↦ by
    have hs := ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply (S := A ⊗[k] Aᵐᵒᵖ)
      (hochschildBarSection k A) a
    exact congr(ModuleCat.Hom.hom $(hochschildBarAugmented_hom_app_zero k A) $hs).trans
      (hochschildBarAugmentation_hochschildBarSection a)
  s₀_comp_δ₁ := ModuleCat.hom_ext <| LinearMap.ext fun (x : hochschildBarChains k A 0) ↦ by
    have hh := ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply (S := A ⊗[k] Aᵐᵒᵖ)
      (hochschildBarHomotopy k A 0) x
    have hs := ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply (S := A ⊗[k] Aᵐᵒᵖ)
      (hochschildBarSection k A) (hochschildBarAugmentation k A x)
    exact congr(ModuleCat.Hom.hom $(hochschildBarSimplicial_δ k A 1) $hh).trans <|
      (hochschildBarFace_one_hochschildBarHomotopy x).trans <| hs.symm.trans <|
        congrArg (ModuleCat.ofHomRestrictScalarsAlgebraMap _ (hochschildBarSection k A)).hom
          congr(ModuleCat.Hom.hom $(hochschildBarAugmented_hom_app_zero k A) x).symm
  s_comp_δ₀ n := ModuleCat.hom_ext <| LinearMap.ext fun (x : hochschildBarChains k A n) ↦ by
    have hh := ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply (S := A ⊗[k] Aᵐᵒᵖ)
      (hochschildBarHomotopy k A n) x
    exact congr(ModuleCat.Hom.hom $(hochschildBarSimplicial_δ k A 0) $hh).trans
      (hochschildBarFace_zero_hochschildBarHomotopy x)
  s_comp_δ n i := ModuleCat.hom_ext <| LinearMap.ext fun (x : hochschildBarChains k A (n + 1)) ↦ by
    have hh₁ := ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply (S := A ⊗[k] Aᵐᵒᵖ)
      (hochschildBarHomotopy k A (n + 1)) x
    have hh₀ := ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply (S := A ⊗[k] Aᵐᵒᵖ)
      (hochschildBarHomotopy k A n) (hochschildBarFace k A n i x)
    exact congr(ModuleCat.Hom.hom $(hochschildBarSimplicial_δ k A i.succ) $hh₁).trans <|
      (hochschildBarFace_succ_hochschildBarHomotopy i x).trans <| hh₀.symm.trans <|
        congrArg (ModuleCat.ofHomRestrictScalarsAlgebraMap _ (hochschildBarHomotopy k A n)).hom
          congr(ModuleCat.Hom.hom $(hochschildBarSimplicial_δ k A i) x).symm
  s_comp_σ n i := ModuleCat.hom_ext <| LinearMap.ext fun (x : hochschildBarChains k A n) ↦ by
    have hh₀ := ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply (S := A ⊗[k] Aᵐᵒᵖ)
      (hochschildBarHomotopy k A n) x
    have hh₁ := ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply (S := A ⊗[k] Aᵐᵒᵖ)
      (hochschildBarHomotopy k A (n + 1)) (hochschildBarDegeneracy k A n i x)
    exact congr(ModuleCat.Hom.hom $(hochschildBarSimplicial_σ k A i.succ) $hh₀).trans <|
      (hochschildBarDegeneracy_succ_hochschildBarHomotopy i x).trans <| hh₁.symm.trans <|
        congrArg
          (ModuleCat.ofHomRestrictScalarsAlgebraMap _ (hochschildBarHomotopy k A (n + 1))).hom
          congr(ModuleCat.Hom.hom $(hochschildBarSimplicial_σ k A i) x).symm

/-- The extra degeneracy of the bar construction is the contracting homotopy. -/
@[simp]
theorem hochschildBarExtraDegeneracy_s_hom_apply (n : ℕ) (x : hochschildBarChains k A n) :
    ((hochschildBarExtraDegeneracy k A).s n).hom x = hochschildBarHomotopy k A n x :=
  ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply (S := A ⊗[k] Aᵐᵒᵖ)
    (hochschildBarHomotopy k A n) x

/-- The section belonging to the extra degeneracy of the bar construction is `a ↦ 1 ⊗ a`. -/
@[simp]
theorem hochschildBarExtraDegeneracy_s'_hom_apply (a : A) :
    (hochschildBarExtraDegeneracy k A).s'.hom a = hochschildBarSection k A a :=
  ModuleCat.ofHomRestrictScalarsAlgebraMap_hom_apply (S := A ⊗[k] Aᵐᵒᵖ)
    (hochschildBarSection k A) a

/-- The augmentation of the bar complex is a quasi-isomorphism, over every commutative ring `k`. -/
instance quasiIso_hochschildBarπ : QuasiIso (hochschildBarπ k A) :=
  SimplicialObject.Augmented.ExtraDegeneracy.quasiIso_ε_of_forget
    (X := hochschildBarAugmented k A)
    ((hochschildBarExtraDegeneracy k A).map (forget (ModuleCat k)))

/-- If `A` is projective over `k`, the terms of the bar complex are projective over the enveloping
algebra. -/
instance projective_hochschildBarChains [Module.Projective k A] (n : ℕ) :
    Module.Projective (A ⊗[k] Aᵐᵒᵖ) (hochschildBarChains k A n) :=
  .of_equiv' (hochschildBarChainsEquiv k A n).symm

/-- **The bar resolution.** If `A` is projective over `k`, the bar complex is a projective
resolution of `A` as a module over its enveloping algebra. -/
-- Exposed, and reducible in implicit arguments, so that its complex unfolds to the bar complex in
-- the types of morphisms.
@[expose, simps, implicit_reducible]
noncomputable def hochschildBarResolution [Module.Projective k A] :
    ProjectiveResolution (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) where
  complex := hochschildBarComplex k A
  projective n := (IsProjective.iff_projective _).1
    (inferInstanceAs (Module.Projective (A ⊗[k] Aᵐᵒᵖ) (hochschildBarChains k A n)))
  π := hochschildBarπ k A

/-! ### The bar complex over the base ring -/

/-- Over `k`, the bar complex of `A` is the Hochschild chain complex with coefficients in
`InnerBimodule k A`. In each degree the isomorphism is the identity of the bar chains. -/
noncomputable def hochschildBarComplexRestrictScalarsIso :
    ((ModuleCat.restrictScalars (algebraMap k (A ⊗[k] Aᵐᵒᵖ))).mapHomologicalComplex _).obj
        (hochschildBarComplex k A) ≅
      hochschildChainComplex k A (InnerBimodule k A) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := A ⊗[k] Aᵐᵒᵖ)
      (hochschildBarChains k A n)) (by
      rintro _ n rfl
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : hochschildBarChains k A (n + 1)) ↦ ?_)
      have hx := ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := A ⊗[k] Aᵐᵒᵖ) _ x
      have hb := ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := A ⊗[k] Aᵐᵒᵖ) _
        (hochschildBarBoundary k A n x)
      -- As in `hochschildBarExtraDegeneracy`, the composites in `ModuleCat k` are definitionally
      -- composites of the underlying maps, so the steps are composed as terms.
      exact congr(ModuleCat.Hom.hom
          $(hochschildChainComplex_d k A (InnerBimodule k A) n) $hx).trans <|
        (hochschildBarBoundary_apply k A n x).symm.trans <| hb.symm.trans <|
          congrArg (ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := A ⊗[k] Aᵐᵒᵖ)
              (hochschildBarChains k A n)).hom
            congr(ModuleCat.Hom.hom $(hochschildBarComplex_d k A n) x).symm)

/-- In each degree, the comparison with the Hochschild chain complex is the identity. -/
-- Not a simp lemma, and neither are the two evaluation lemmas for the inverse and for
-- `hochschildBarComplexMap`: `Functor.mapHomologicalComplex_obj_X` rewrites the types in the
-- left-hand sides.
theorem hochschildBarComplexRestrictScalarsIso_hom_f_hom_apply (n : ℕ)
    (x : hochschildBarChains k A n) :
    ((hochschildBarComplexRestrictScalarsIso k A).hom.f n).hom x = x :=
  ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := A ⊗[k] Aᵐᵒᵖ) _ x

/-- In each degree, the inverse comparison with the Hochschild chain complex is the identity. -/
theorem hochschildBarComplexRestrictScalarsIso_inv_f_hom_apply (n : ℕ)
    (x : hochschildBarChains k A n) :
    ((hochschildBarComplexRestrictScalarsIso k A).inv.f n).hom x = x :=
  ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (R := k) (S := A ⊗[k] Aᵐᵒᵖ) _ x

/-- The augmentation `B•(A) ⟶ A` of the bar complex, as a chain map of complexes of `k`-modules. -/
noncomputable def hochschildBarRestrictScalarsπ :
    ((ModuleCat.restrictScalars (algebraMap k (A ⊗[k] Aᵐᵒᵖ))).mapHomologicalComplex _).obj
        (hochschildBarComplex k A) ⟶
      (ChainComplex.single₀ _).obj (ModuleCat.of k A) :=
  ((ModuleCat.restrictScalars (algebraMap k (A ⊗[k] Aᵐᵒᵖ))).mapHomologicalComplex _).map
      (hochschildBarπ k A) ≫
    (HomologicalComplex.singleMapHomologicalComplex _ _ 0).hom.app _ ≫
      (ChainComplex.single₀ _).map (ModuleCat.restrictScalarsAlgebraMapIso A).hom

/-- In degree zero, the augmentation over `k` is the multiplication. -/
theorem hochschildBarRestrictScalarsπ_f_zero_hom_apply (x : hochschildBarChains k A 0) :
    ((hochschildBarRestrictScalarsπ k A).f 0).hom x = hochschildBarAugmentation k A x := by
  rw [← hochschildBarπ_f_zero_hom_apply, hochschildBarRestrictScalarsπ,
    HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  -- The components of `singleObjXSelf` in degree zero are identities by definition.
  exact ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := A ⊗[k] Aᵐᵒᵖ) A _

/-! ### Functoriality -/

section ChangeOfRings

variable {k A} {k' A' : Type u} [CommRing k'] [Ring A'] [Algebra k' A'] (σ : k →+* k')
  (φ : A →+* A') (hφ : φ.comp (algebraMap k A) = (algebraMap k' A').comp σ)
  (e : A ⊗[k] Aᵐᵒᵖ →+* A' ⊗[k'] A'ᵐᵒᵖ) (he : ∀ a b, e (a ⊗ₜ op b) = φ a ⊗ₜ op (φ b))

/-- **The bar complex is natural in the ground ring**: the chain map induced by `φ : A → A'` over
`σ : k → k'`, from the bar complex of `A` to the restriction of scalars of the bar complex of `A'`
along the induced map of enveloping algebras. -/
noncomputable def hochschildBarComplexSemilinearMap :
    hochschildBarComplex k A ⟶
      ((ModuleCat.restrictScalars e).mapHomologicalComplex _).obj (hochschildBarComplex k' A') where
  f n := ModuleCat.semilinearMapAddEquiv e (ModuleCat.of _ (hochschildBarChains k A n))
    (ModuleCat.of _ (hochschildBarChains k' A' n)) (hochschildBarChainsSemilinearMap σ φ hφ e he n)
  comm' := by
    rintro _ n rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : hochschildBarChains k A (n + 1)) ↦ ?_)
    -- Restriction of scalars does not change the underlying maps, so both sides are the composites
    -- in `hochschildBarBoundary_hochschildBarChainsSemilinearMap`.
    exact congr(ModuleCat.Hom.hom $(hochschildBarComplex_d k' A' n) _).trans <|
      (hochschildBarBoundary_hochschildBarChainsSemilinearMap σ φ hφ e he n x).trans <|
        congrArg (hochschildBarChainsSemilinearMap σ φ hφ e he n)
          congr(ModuleCat.Hom.hom $(hochschildBarComplex_d k A n) x).symm

/-- In degree `n`, the chain map of bar complexes induced by a change of rings is the map of bar
chains. -/
-- Not a simp lemma: `Functor.mapHomologicalComplex_obj_X` rewrites the type of the left-hand side.
theorem hochschildBarComplexSemilinearMap_f_hom_apply (n : ℕ) (x : hochschildBarChains k A n) :
    ((hochschildBarComplexSemilinearMap σ φ hφ e he).f n).hom x =
      hochschildBarChainsSemilinearMap σ φ hφ e he n x :=
  (rfl)

/-- The chain map of bar complexes induced by a change of rings **lies over `φ`** through the
augmentations of the bar complexes. -/
theorem hochschildBarπ_hochschildBarComplexSemilinearMap (x : hochschildBarChains k A 0) :
    ((hochschildBarπ k' A').f 0).hom (((hochschildBarComplexSemilinearMap σ φ hφ e he).f 0).hom x) =
      φ (((hochschildBarπ k A).f 0).hom x) :=
  -- Restriction of scalars along `e` does not change the underlying type, so an element of the
  -- degree-zero term of the target is an element of `hochschildBarChains k' A' 0`. The steps are
  -- composed as terms because `rw` does not identify the two types.
  (hochschildBarπ_f_zero_hom_apply k' A' _).trans <|
    (congrArg (hochschildBarAugmentation k' A')
      (hochschildBarComplexSemilinearMap_f_hom_apply σ φ hφ e he 0 x)).trans <|
    (hochschildBarAugmentation_hochschildBarChainsSemilinearMap σ φ hφ e he x).trans
      congr(φ $(hochschildBarπ_f_zero_hom_apply k A x)).symm

end ChangeOfRings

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

/-- Over a fixed ground ring, the map of bar chains induced by a change of rings is
`TauCeti.hochschildBarChainsMap`. -/
theorem hochschildBarChainsSemilinearMap_id_eq_hochschildBarChainsMap (n : ℕ)
    (x : hochschildBarChains k A n) :
    hochschildBarChainsSemilinearMap (RingHom.id k) (φ : A →+* B) (by ext; simp)
        (Algebra.TensorProduct.map φ φ.op : A ⊗[k] Aᵐᵒᵖ →+* B ⊗[k] Bᵐᵒᵖ) (by simp) n x =
      hochschildBarChainsMap φ n x := by
  induction x using hochschildBarChains_induction with
  | tmul a b v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The identity of `A` induces the identity on bar chains. -/
@[simp]
theorem hochschildBarChainsMap_id (n : ℕ) :
    hochschildBarChainsMap (AlgHom.id k A) n = LinearMap.id := by
  rw [hochschildBarChainsMap, InnerBimodule.map_id, hochschildChainsMap_id]

/-- The maps of bar chains compose. -/
theorem hochschildBarChainsMap_comp {C : Type u} [Ring C] [Algebra k C] (ψ : B →ₐ[k] C) (n : ℕ) :
    hochschildBarChainsMap (ψ.comp φ) n =
      hochschildBarChainsMap ψ n ∘ₗ hochschildBarChainsMap φ n := by
  simp only [hochschildBarChainsMap, InnerBimodule.map_comp, hochschildChainsMap_comp]

/-- The maps of bar chains are linear over the map `φ ⊗ φ.op` of enveloping algebras. -/
@[simp]
theorem hochschildBarChainsMap_smul {n : ℕ} (e : A ⊗[k] Aᵐᵒᵖ) (x : hochschildBarChains k A n) :
    hochschildBarChainsMap φ n (e • x) =
      Algebra.TensorProduct.map φ φ.op e • hochschildBarChainsMap φ n x := by
  simp only [← hochschildBarChainsSemilinearMap_id_eq_hochschildBarChainsMap, map_smulₛₗ,
    RingHom.coe_coe]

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
  rw [← hochschildBarChainsSemilinearMap_id_eq_hochschildBarChainsMap,
    hochschildBarAugmentation_hochschildBarChainsSemilinearMap, RingHom.coe_coe]

/-- The chain map `B•(A) ⟶ B•(B)` of bar complexes over `k` induced by an algebra homomorphism, in
degree `n` the map `TauCeti.hochschildBarChainsMap`. The bar complexes are complexes of modules over
different enveloping algebras, so their scalars are restricted to `k`. -/
noncomputable def hochschildBarComplexMap :
    ((ModuleCat.restrictScalars (algebraMap k (A ⊗[k] Aᵐᵒᵖ))).mapHomologicalComplex _).obj
        (hochschildBarComplex k A) ⟶
      ((ModuleCat.restrictScalars (algebraMap k (B ⊗[k] Bᵐᵒᵖ))).mapHomologicalComplex _).obj
        (hochschildBarComplex k B) :=
  (hochschildBarComplexRestrictScalarsIso k A).hom ≫
    hochschildChainComplexMap φ (InnerBimodule.map φ) (InnerBimodule.map_smul_left φ)
      (InnerBimodule.map_smul_right φ) ≫
    (hochschildBarComplexRestrictScalarsIso k B).inv

/-- The chain map of bar complexes is the chain map of Hochschild chain complexes induced by
`InnerBimodule.map φ`. -/
theorem hochschildBarComplexMap_comp_hochschildBarComplexRestrictScalarsIso_hom :
    hochschildBarComplexMap φ ≫ (hochschildBarComplexRestrictScalarsIso k B).hom =
      (hochschildBarComplexRestrictScalarsIso k A).hom ≫
        hochschildChainComplexMap φ (InnerBimodule.map φ) (InnerBimodule.map_smul_left φ)
          (InnerBimodule.map_smul_right φ) := by
  simp only [hochschildBarComplexMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- In degree `n`, the chain map of bar complexes is the map of bar chains. -/
theorem hochschildBarComplexMap_f_hom_apply (n : ℕ) (x : hochschildBarChains k A n) :
    ((hochschildBarComplexMap φ).f n).hom x = hochschildBarChainsMap φ n x :=
  (hochschildBarComplexRestrictScalarsIso_inv_f_hom_apply k B n _).trans
    congr($(hochschildChainComplexMap_f_hom φ (InnerBimodule.map φ) (InnerBimodule.map_smul_left φ)
      (InnerBimodule.map_smul_right φ) n)
        $(hochschildBarComplexRestrictScalarsIso_hom_f_hom_apply k A n x))

/-- The identity of `A` induces the identity chain map of bar complexes. -/
@[simp]
theorem hochschildBarComplexMap_id : hochschildBarComplexMap (AlgHom.id k A) = 𝟙 _ := by
  simp only [hochschildBarComplexMap, InnerBimodule.map_id, hochschildChainComplexMap_id,
    Category.id_comp, Iso.hom_inv_id]

/-- The chain maps of bar complexes compose. -/
theorem hochschildBarComplexMap_comp {C : Type u} [Ring C] [Algebra k C] (ψ : B →ₐ[k] C) :
    hochschildBarComplexMap (ψ.comp φ) =
      hochschildBarComplexMap φ ≫ hochschildBarComplexMap ψ := by
  simp only [hochschildBarComplexMap, InnerBimodule.map_comp, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [hochschildChainComplexMap_comp ψ φ _ _ (InnerBimodule.map_smul_left ψ)
    (InnerBimodule.map_smul_right ψ) (InnerBimodule.map_smul_left φ)
    (InnerBimodule.map_smul_right φ), Category.assoc]

/-- **Naturality of the augmentation.** The chain map of bar complexes induced by `φ` lies over
`φ`. -/
@[reassoc (attr := simp)]
theorem hochschildBarComplexMap_comp_hochschildBarRestrictScalarsπ :
    hochschildBarComplexMap φ ≫ hochschildBarRestrictScalarsπ k B =
      hochschildBarRestrictScalarsπ k A ≫
        (ChainComplex.single₀ _).map (ModuleCat.ofHom φ.toLinearMap) := by
  refine HomologicalComplex.to_single_hom_ext
    (ModuleCat.hom_ext (LinearMap.ext fun (x : hochschildBarChains k A 0) ↦ ?_))
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero]
  exact congr(((hochschildBarRestrictScalarsπ k B).f 0).hom
      $(hochschildBarComplexMap_f_hom_apply φ 0 x)).trans <|
    (hochschildBarRestrictScalarsπ_f_zero_hom_apply k B _).trans <|
      (hochschildBarAugmentation_hochschildBarChainsMap φ x).trans
        congr(φ $(hochschildBarRestrictScalarsπ_f_zero_hom_apply k A x)).symm

end Map

end TauCeti
