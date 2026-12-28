/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RingTheory.HochschildHomology.Bar.Resolution
import TauCeti.Algebra.Algebra.Hom
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Change of the ground ring in the bar complex

Let `A` be an algebra over `k` and `A'` an algebra over `k'`, let `σ : k → k'` and `φ : A → A'` be
ring homomorphisms compatible with the structure maps, and let `e : Aᵉ → A'ᵉ` be the induced
homomorphism of enveloping algebras, `a ⊗ op b ↦ φ(a) ⊗ op φ(b)`. The maps

`Bₙ(A) → Bₙ(A')`,  `a₀ ⊗ ⋯ ⊗ aₙ₊₁ ↦ φ(a₀) ⊗ ⋯ ⊗ φ(aₙ₊₁)`,

from tensor products over `k` to tensor products over `k'`, are semilinear over `e`, commute with
the differentials, and lie over `φ` through the augmentations. They form a chain map from the bar
complex of `A` to the restriction of scalars along `e` of the bar complex of `A'`.

For `k = k'` the maps of terms are those of `TauCeti.hochschildBarChainsMap`.

The homomorphism `e` is a variable with its values on pure tensors as a hypothesis, so that the
results apply to `Algebra.TensorProduct.mapRingHom` and to `MvPolynomial.mapEnveloping`.

## Main definitions

* `TauCeti.hochschildBarChainsSemilinearMap`: the maps `Bₙ(A) → Bₙ(A')`.
* `TauCeti.hochschildBarComplexSemilinearMap`: the chain map of bar complexes.

## Main results

* `TauCeti.hochschildBarChainsSemilinearMap_eq_hochschildChainsSemilinearMap`: the maps are the maps
  of Hochschild chains with coefficients in the inner bimodules.
* `TauCeti.hochschildBarChainsSemilinearMap_id_eq_hochschildBarChainsMap`,
  `TauCeti.hochschildBarChainsSemilinearMap_comp`: over a fixed ground ring the maps are
  `TauCeti.hochschildBarChainsMap`, and they compose.
* `TauCeti.hochschildBarBoundary_hochschildBarChainsSemilinearMap`: compatibility with the
  differentials.
* `TauCeti.hochschildBarAugmentation_hochschildBarChainsSemilinearMap`,
  `TauCeti.hochschildBarπ_hochschildBarComplexSemilinearMap`: compatibility with the augmentations,
  for the maps of terms and for the chain map.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable {k k' A A' : Type u} [CommRing k] [CommRing k'] [Ring A] [Algebra k A] [Ring A']
  [Algebra k' A'] (σ : k →+* k') (φ : A →+* A')
  (hφ : φ.comp (algebraMap k A) = (algebraMap k' A').comp σ)
  (e : A ⊗[k] Aᵐᵒᵖ →+* A' ⊗[k'] A'ᵐᵒᵖ) (he : ∀ a b, e (a ⊗ₜ op b) = φ a ⊗ₜ op (φ b))

/-- **The map of bar chains induced by a change of rings**: for `φ : A → A'` over `σ : k → k'`, the
map `Bₙ(A) → Bₙ(A')`, `a₀ ⊗ ⋯ ⊗ aₙ₊₁ ↦ φ(a₀) ⊗ ⋯ ⊗ φ(aₙ₊₁)`, semilinear over the induced map `e` of
enveloping algebras. Under `Bₙ(A) ≃ Aᵉ ⊗[k] A^{⊗n}` it is the scalar extension of `φ^{⊗n}` along
`e`. -/
def hochschildBarChainsSemilinearMap (n : ℕ) :
    hochschildBarChains k A n →ₛₗ[e] hochschildBarChains k' A' n :=
  (hochschildBarChainsEquiv k' A' n).symm.toLinearMap ∘ₛₗ
    (PiTensorProduct.map fun _ : Fin n ↦
      φ.toSemilinearMapOfAlgebra fun c ↦ congr($hφ c)).baseChangeₛₗ (τ := e)
        (InnerBimodule.enveloping_algebraMap σ φ hφ e he) ∘ₛₗ
    (hochschildBarChainsEquiv k A n).toLinearMap

/-- The value of the map of bar chains induced by a change of rings on `m ⊗ v₁ ⊗ ⋯ ⊗ vₙ`, where
`m` is the element of the enveloping algebra formed by the outer factors. -/
theorem hochschildBarChainsSemilinearMap_tmul_tprod' {n : ℕ} (m : InnerBimodule k A)
    (v : Fin n → A) :
    hochschildBarChainsSemilinearMap σ φ hφ e he n (m ⊗ₜ tprod k v) =
      .of (e m.toEnveloping) ⊗ₜ tprod k' (φ ∘ v) := by
  simp [hochschildBarChainsSemilinearMap, Function.comp_def]

/-- The map of bar chains induced by a change of rings is the map of Hochschild chains with
coefficients in the inner bimodules induced by `TauCeti.InnerBimodule.semilinearMap`. -/
theorem hochschildBarChainsSemilinearMap_eq_hochschildChainsSemilinearMap (n : ℕ)
    (x : hochschildBarChains k A n) :
    hochschildBarChainsSemilinearMap σ φ hφ e he n x =
      hochschildChainsSemilinearMap σ φ hφ (InnerBimodule.semilinearMap σ φ hφ e he) n x := by
  induction x using hochschildBarChains_induction with
  | tmul a b v =>
    rw [hochschildBarChainsSemilinearMap_tmul_tprod', hochschildChainsSemilinearMap_tmul_tprod,
      InnerBimodule.semilinearMap_of]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The map of bar chains induced by a change of rings, on pure tensors. -/
@[simp]
theorem hochschildBarChainsSemilinearMap_tmul_tprod {n : ℕ} (a b : A) (v : Fin n → A) :
    hochschildBarChainsSemilinearMap σ φ hφ e he n (.of (a ⊗ₜ op b) ⊗ₜ tprod k v) =
      .of (φ a ⊗ₜ op (φ b)) ⊗ₜ tprod k' (φ ∘ v) := by
  simp only [hochschildBarChainsSemilinearMap_tmul_tprod', he]

/-- The maps of bar chains induced by changes of rings compose. -/
theorem hochschildBarChainsSemilinearMap_comp {k'' A'' : Type u} [CommRing k''] [Ring A'']
    [Algebra k'' A''] (σ' : k' →+* k'') (φ' : A' →+* A'')
    (hφ' : φ'.comp (algebraMap k' A') = (algebraMap k'' A'').comp σ')
    (e' : A' ⊗[k'] A'ᵐᵒᵖ →+* A'' ⊗[k''] A''ᵐᵒᵖ) (he' : ∀ a b, e' (a ⊗ₜ op b) = φ' a ⊗ₜ op (φ' b))
    (n : ℕ) (x : hochschildBarChains k A n) :
    hochschildBarChainsSemilinearMap σ' φ' hφ' e' he' n
        (hochschildBarChainsSemilinearMap σ φ hφ e he n x) =
      hochschildBarChainsSemilinearMap (σ'.comp σ) (φ'.comp φ)
        (by rw [RingHom.comp_assoc, hφ, ← RingHom.comp_assoc, hφ', RingHom.comp_assoc])
        (e'.comp e) (fun a b ↦ by simp [he, he']) n x := by
  induction x using hochschildBarChains_induction with
  | tmul a b v => simp [Function.comp_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Over a fixed ground ring, the map of bar chains induced by a change of rings is
`TauCeti.hochschildBarChainsMap`. -/
theorem hochschildBarChainsSemilinearMap_id_eq_hochschildBarChainsMap {B : Type u} [Ring B]
    [Algebra k B] (φ : A →ₐ[k] B) (n : ℕ) (x : hochschildBarChains k A n) :
    hochschildBarChainsSemilinearMap (RingHom.id k) (φ : A →+* B) (by ext; simp)
        (Algebra.TensorProduct.map φ φ.op : A ⊗[k] Aᵐᵒᵖ →+* B ⊗[k] Bᵐᵒᵖ) (by simp) n x =
      hochschildBarChainsMap φ n x := by
  induction x using hochschildBarChains_induction with
  | tmul a b v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The maps of bar chains induced by a change of rings **commute with the differentials**. -/
theorem hochschildBarBoundary_hochschildBarChainsSemilinearMap (n : ℕ)
    (x : hochschildBarChains k A (n + 1)) :
    hochschildBarBoundary k' A' n (hochschildBarChainsSemilinearMap σ φ hφ e he (n + 1) x) =
      hochschildBarChainsSemilinearMap σ φ hφ e he n (hochschildBarBoundary k A n x) := by
  simp only [hochschildBarChainsSemilinearMap_eq_hochschildChainsSemilinearMap,
    hochschildBarBoundary_apply]
  exact hochschildBoundary_hochschildChainsSemilinearMap σ φ hφ _
    (InnerBimodule.semilinearMap_smul_left σ φ hφ e he)
    (InnerBimodule.semilinearMap_smul_right σ φ hφ e he) n x

-- The action `(c ⊗ op d) • a = c * a * d` of the enveloping algebra on `A`.
attribute [local instance] instModuleTensorProductMop

/-- The maps of bar chains induced by a change of rings **lie over `φ`** through the
augmentations. -/
theorem hochschildBarAugmentation_hochschildBarChainsSemilinearMap
    (x : hochschildBarChains k A 0) :
    hochschildBarAugmentation k' A' (hochschildBarChainsSemilinearMap σ φ hφ e he 0 x) =
      φ (hochschildBarAugmentation k A x) := by
  induction x using hochschildBarChains_induction with
  | tmul a b v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The bar complex is natural in the ground ring**: the chain map induced by `φ : A → A'` over
`σ : k → k'`, from the bar complex of `A` to the restriction of scalars of the bar complex of `A'`
along the induced map of enveloping algebras. -/
def hochschildBarComplexSemilinearMap :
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
  (hochschildBarπ_f_zero_hom_apply k' A' _).trans <|
    (hochschildBarAugmentation_hochschildBarChainsSemilinearMap σ φ hφ e he x).trans
      congr(φ $(hochschildBarπ_f_zero_hom_apply k A x)).symm

end TauCeti
