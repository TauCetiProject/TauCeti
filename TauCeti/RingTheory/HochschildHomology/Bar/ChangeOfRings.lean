/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildHomology.Bar.Construction
import TauCeti.Algebra.Algebra.Hom
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.RingTheory.TensorProduct.Basic

/-!
# Change of the ground ring in the bar chains

Let `A` be an algebra over `k` and `A'` an algebra over `k'`, let `σ : k → k'` and `φ : A → A'` be
ring homomorphisms compatible with the structure maps, and let `e : Aᵉ → A'ᵉ` be the induced
homomorphism of enveloping algebras, `a ⊗ op b ↦ φ(a) ⊗ op φ(b)`. The maps

`Bₙ(A) → Bₙ(A')`,  `a₀ ⊗ ⋯ ⊗ aₙ₊₁ ↦ φ(a₀) ⊗ ⋯ ⊗ φ(aₙ₊₁)`,

from tensor products over `k` to tensor products over `k'`, are semilinear over `e`, commute with
the differentials, and lie over `φ` through the augmentations. The chain map of bar complexes which
they form is `TauCeti.hochschildBarComplexSemilinearMap`, and for `k = k'` they are the maps of
`TauCeti.hochschildBarChainsMap`, both in `TauCeti.RingTheory.HochschildHomology.Bar.Resolution`.

The homomorphism `e` is a variable with its values on pure tensors as a hypothesis, so that the
results apply to `Algebra.TensorProduct.mapRingHom` and to `MvPolynomial.mapEnveloping`.

## Main definitions

* `TauCeti.hochschildBarChainsSemilinearMap`: the maps `Bₙ(A) → Bₙ(A')`.

## Main results

* `TauCeti.hochschildBarChainsSemilinearMap_eq_hochschildChainsSemilinearMap`: the maps are the maps
  of Hochschild chains with coefficients in the inner bimodules.
* `TauCeti.hochschildBarChainsSemilinearMap_id`, `TauCeti.hochschildBarChainsSemilinearMap_comp`:
  the maps are compatible with identities and composition.
* `TauCeti.hochschildBarBoundary_hochschildBarChainsSemilinearMap`: compatibility with the
  differentials.
* `TauCeti.hochschildBarAugmentation_hochschildBarChainsSemilinearMap`: compatibility with the
  augmentations.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1.
-/

public section

noncomputable section

open MulOpposite PiTensorProduct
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
        (Algebra.TensorProduct.apply_algebraMap_of_tmul_one (φ := φ) (fun c ↦ congr($hφ c))
          fun a ↦ by simpa using he a 1) ∘ₛₗ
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

/-- The identities of `k`, `A` and the enveloping algebra induce the identity on bar chains. -/
@[simp]
theorem hochschildBarChainsSemilinearMap_id
    (h : (RingHom.id A).comp (algebraMap k A) = (algebraMap k A).comp (RingHom.id k))
    (he : ∀ a b : A, RingHom.id (A ⊗[k] Aᵐᵒᵖ) (a ⊗ₜ op b) =
      RingHom.id A a ⊗ₜ op (RingHom.id A b)) (n : ℕ) :
    hochschildBarChainsSemilinearMap (RingHom.id k) (RingHom.id A) h (RingHom.id (A ⊗[k] Aᵐᵒᵖ))
      he n = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  rw [hochschildBarChainsSemilinearMap_eq_hochschildChainsSemilinearMap,
    InnerBimodule.semilinearMap_id, hochschildChainsSemilinearMap_id, LinearMap.id_apply,
    LinearMap.id_apply]

/-- The maps of bar chains induced by changes of rings compose. -/
theorem hochschildBarChainsSemilinearMap_comp {k'' A'' : Type u} [CommRing k''] [Ring A'']
    [Algebra k'' A''] (σ' : k' →+* k'') (φ' : A' →+* A'')
    (hφ' : φ'.comp (algebraMap k' A') = (algebraMap k'' A'').comp σ')
    (e' : A' ⊗[k'] A'ᵐᵒᵖ →+* A'' ⊗[k''] A''ᵐᵒᵖ) (he' : ∀ a b, e' (a ⊗ₜ op b) = φ' a ⊗ₜ op (φ' b))
    {σ'' : k →+* k''} (hφ'' : (φ'.comp φ).comp (algebraMap k A) = (algebraMap k'' A'').comp σ'')
    {e'' : A ⊗[k] Aᵐᵒᵖ →+* A'' ⊗[k''] A''ᵐᵒᵖ} [RingHomCompTriple e e' e'']
    (he'' : ∀ a b, e'' (a ⊗ₜ op b) = φ'.comp φ a ⊗ₜ op (φ'.comp φ b)) (n : ℕ) :
    hochschildBarChainsSemilinearMap σ'' (φ'.comp φ) hφ'' e'' he'' n =
      (hochschildBarChainsSemilinearMap σ' φ' hφ' e' he' n).comp
        (hochschildBarChainsSemilinearMap σ φ hφ e he n) := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using hochschildBarChains_induction with
  | tmul a b v => simp [Function.comp_assoc]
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

end TauCeti
