/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import TauCeti.RingTheory.HochschildHomology.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Homology.Linear

/-!
# Functoriality of Hochschild chains and Hochschild homology

Let `φ : A →ₐ[k] B` be a homomorphism of `k`-algebras, `M` an `A`-bimodule, `N` a `B`-bimodule,
and `f : M →ₗ[k] N` a `k`-linear map intertwining the actions through `φ`:
`f (a m) = φ(a) f(m)` and `f (m a) = f(m) φ(a)`. Then

`m ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ f(m) ⊗ φ(a₁) ⊗ ⋯ ⊗ φ(aₙ)`

commutes with the faces and degeneracies of the Hochschild simplicial modules, so it is a morphism
`X(A, M) ⟶ X(B, N)` of simplicial `k`-modules. It induces a chain map
`C•(A, M) ⟶ C•(B, N)` of Hochschild chain complexes and a map `HHₙ(A, M) → HHₙ(B, N)` on
Hochschild homology, and these are compatible with identities and composition.

Two cases are the functorialities of Hochschild homology. With `φ` the identity, `f` is a
homomorphism of `A`-bimodules, and Hochschild chains and homology are functors of the
coefficients; the maps are additive and `k`-linear in `f`. With `f` the identity of a `B`-bimodule
`N` that is regarded as an `A`-bimodule through `φ`, the map is
`n ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ n ⊗ φ(a₁) ⊗ ⋯ ⊗ φ(aₙ)`, the functoriality in the algebra. Since both are
instances of one construction, the composition law also shows that the two functorialities commute.

The faces only see `φ` through its multiplicativity and the intertwining identities, and the
degeneracies only through `φ 1 = 1`.

The maps of chains exist over a change of the ground ring as well: for `A'` an algebra over `k'` and
`φ : A → A'` a ring homomorphism over `σ : k → k'`, a `σ`-semilinear map `f` of the coefficients
induces a `σ`-semilinear map `Cₙ(A, M) → Cₙ(A', M')`, and the maps over a fixed ground ring are the
case `σ = RingHom.id k`.

## Main definitions

* `TauCeti.hochschildChainsSemilinearMap`: the map `Cₙ(A, M) → Cₙ(A', M')` of Hochschild chains over
  a change of the ground ring.
* `TauCeti.hochschildChainsMap`: the map `Cₙ(A, M) → Cₙ(B, N)` of Hochschild chains.
* `TauCeti.hochschildSimplicialMap`: the morphism `X(A, M) ⟶ X(B, N)` of Hochschild simplicial
  modules.
* `TauCeti.hochschildSimplicialStructureMapₗ`: the structure maps of `X(A, M)` as linear maps over
  a ring acting on `M` by bimodule endomorphisms.
* `TauCeti.hochschildSimplicialOver`: `X(A, M)` as a simplicial module over such a ring.
* `TauCeti.hochschildChainComplexMap`: the chain map `C•(A, M) ⟶ C•(B, N)`.
* `TauCeti.hochschildHomologyMap`: the induced map `HHₙ(A, M) → HHₙ(B, N)`.
* `AlgHom.hochschildHomologyMap`: the map `HHₙ(A, A) → HHₙ(B, B)` induced by a homomorphism of
  algebras.

## Main results

* `TauCeti.hochschildChainsSemilinearMap_id`, `TauCeti.hochschildChainsSemilinearMap_comp`,
  `TauCeti.hochschildChainFace_hochschildChainsSemilinearMap`,
  `TauCeti.hochschildChainDegeneracy_hochschildChainsSemilinearMap`,
  `TauCeti.hochschildBoundary_hochschildChainsSemilinearMap`: the maps over a change of the ground
  ring are compatible with identities and composition, and commute with the faces, the degeneracies
  and the boundary.
* `TauCeti.hochschildChainFace_comp_hochschildChainsMap`,
  `TauCeti.hochschildChainDegeneracy_comp_hochschildChainsMap`: the maps commute with the faces and
  degeneracies.
* `TauCeti.hochschildBoundary_comp_hochschildChainsMap`: the maps commute with the Hochschild
  boundary.
* `TauCeti.hochschildChainComplexMap_id`, `TauCeti.hochschildChainComplexMap_comp`,
  `TauCeti.hochschildHomologyMap_id`, `TauCeti.hochschildHomologyMap_comp`: functoriality.
* `TauCeti.hochschildHomologyMap_add`, `TauCeti.hochschildHomologyMap_smul`: additivity and
  `k`-linearity in the coefficient map.
* `TauCeti.hochschildHomologyMap_homologyπ`: the homology map sends the class of a cycle to the
  class of its image.
* `TauCeti.hochschildHomologyMap_hochschildHomologyZeroMk`: in degree zero, the homology map sends
  the class of `m` to the class of `f m`.
* `TauCeti.hochschildChainsMap_id_eq_rTensor`: for a homomorphism of `A`-bimodules, the map of
  `n`-chains is `f ⊗ A^{⊗n}`.
* `TauCeti.hochschildChainComplexMap_comm`: commuting squares of algebra homomorphisms and of
  coefficient maps induce a commuting square of chain maps.
* `TauCeti.hochschildChainsZeroEquiv_iCycles_cyclesMap`: in degree zero, the map on cycles is the
  map of coefficients.
* `TauCeti.hochschildHomologyMap_homologyπ_zero_eq_zero_iff`: when the image of a class of degree
  zero vanishes, in terms of commutators.
* `TauCeti.hochschildHomologyMap_zero_surjective`: surjective maps of coefficients induce surjective
  maps in degree zero.
* `TauCeti.quasiIso_hochschildChainComplexMap_iff`: the chain map is a quasi-isomorphism exactly
  when the maps on Hochschild homology are bijective.
* `TauCeti.hochschildHomologyMap_bijective`: isomorphisms of algebras and of coefficients induce
  bijections on Hochschild homology.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.1.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable {k A B C M N P : Type u} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P]

/-! ### The maps of chains over a change of the ground ring -/

section ChangeOfRings

variable {k' A' M' : Type u} [CommRing k'] [Ring A'] [Algebra k' A'] [AddCommGroup M']
  [Module k' M'] (σ : k →+* k') (φ : A →+* A')
  (hφ : φ.comp (algebraMap k A) = (algebraMap k' A').comp σ) (f : M →ₛₗ[σ] M')

/-- The map `Cₙ(A, M) → Cₙ(A', M')`, `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ f(m) ⊗ φ(a₁) ⊗ ⋯ ⊗ φ(aₙ)`, of Hochschild
chains induced by a ring homomorphism `φ` compatible with a homomorphism `σ : k → k'` of the ground
rings, and a `σ`-semilinear map `f` of the coefficients. -/
noncomputable def hochschildChainsSemilinearMap (n : ℕ) :
    hochschildChains k A M n →ₛₗ[σ] hochschildChains k' A' M' n :=
  TensorProduct.map f
    (PiTensorProduct.map fun _ ↦ φ.toSemilinearMapOfAlgebra fun c ↦ congr($hφ c))

/-- On pure tensors, the semilinear map of chains applies `f` to the coefficient and `φ` to every
entry. -/
@[simp]
theorem hochschildChainsSemilinearMap_tmul_tprod {n : ℕ} (m : M) (a : Fin n → A) :
    hochschildChainsSemilinearMap σ φ hφ f n (m ⊗ₜ tprod k a) = f m ⊗ₜ tprod k' (φ ∘ a) := by
  simp [hochschildChainsSemilinearMap, Function.comp_def]

/-- The identities induce the identity on chains, as a semilinear map over the identity of `k`. -/
@[simp]
theorem hochschildChainsSemilinearMap_id
    (h : (RingHom.id A).comp (algebraMap k A) = (algebraMap k A).comp (RingHom.id k)) (n : ℕ) :
    hochschildChainsSemilinearMap (RingHom.id k) (RingHom.id A) h (LinearMap.id : M →ₗ[k] M) n =
      LinearMap.id :=
  hochschildChains_hom_ext fun m a ↦ by simp

/-- The semilinear maps of chains compose. -/
theorem hochschildChainsSemilinearMap_comp {k'' A'' M'' : Type u} [CommRing k''] [Ring A'']
    [Algebra k'' A''] [AddCommGroup M''] [Module k'' M''] (σ' : k' →+* k'') (φ' : A' →+* A'')
    (hφ' : φ'.comp (algebraMap k' A') = (algebraMap k'' A'').comp σ') (f' : M' →ₛₗ[σ'] M'')
    {σ'' : k →+* k''} [RingHomCompTriple σ σ' σ'']
    (hφ'' : (φ'.comp φ).comp (algebraMap k A) = (algebraMap k'' A'').comp σ'') (n : ℕ) :
    hochschildChainsSemilinearMap σ'' (φ'.comp φ) hφ'' (f'.comp f) n =
      (hochschildChainsSemilinearMap σ' φ' hφ' f' n).comp
        (hochschildChainsSemilinearMap σ φ hφ f n) :=
  hochschildChains_hom_ext fun m a ↦ by simp [Function.comp_assoc]

/-- The semilinear maps of chains commute with the degeneracies, which insert the unit, since
`φ 1 = 1`. -/
theorem hochschildChainDegeneracy_hochschildChainsSemilinearMap (n : ℕ) (j : Fin (n + 1))
    (x : hochschildChains k A M n) :
    hochschildChainDegeneracy k' A' M' n j (hochschildChainsSemilinearMap σ φ hφ f n x) =
      hochschildChainsSemilinearMap σ φ hφ f (n + 1) (hochschildChainDegeneracy k A M n j x) := by
  suffices h : (hochschildChainDegeneracy k' A' M' n j).comp
      (hochschildChainsSemilinearMap σ φ hφ f n) =
        (hochschildChainsSemilinearMap σ φ hφ f (n + 1)).comp
          (hochschildChainDegeneracy k A M n j) from congr($h x)
  refine hochschildChains_hom_ext fun m a ↦ ?_
  simp only [LinearMap.comp_apply, hochschildChainsSemilinearMap_tmul_tprod,
    hochschildChainDegeneracy_tmul_tprod]
  congr 2
  ext i
  induction i using j.succAboveCases <;> simp

variable [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module A' M'] [Module A'ᵐᵒᵖ M'] [IsScalarTower k' A' M'] [IsScalarTower k' A'ᵐᵒᵖ M']

/-- The semilinear maps of chains commute with the faces when `f` intertwines the left actions
(`hl`, used by the last face) and the right actions (`hr`, used by the zeroth face) through `φ`. -/
theorem hochschildChainFace_hochschildChainsSemilinearMap
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ) (i : Fin (n + 2))
    (x : hochschildChains k A M (n + 1)) :
    hochschildChainFace k' A' M' n i (hochschildChainsSemilinearMap σ φ hφ f (n + 1) x) =
      hochschildChainsSemilinearMap σ φ hφ f n (hochschildChainFace k A M n i x) := by
  suffices h : (hochschildChainFace k' A' M' n i).comp
      (hochschildChainsSemilinearMap σ φ hφ f (n + 1)) =
        (hochschildChainsSemilinearMap σ φ hφ f n).comp
          (hochschildChainFace k A M n i) from congr($h x)
  refine hochschildChains_hom_ext fun m a ↦ ?_
  simp only [LinearMap.comp_apply, hochschildChainsSemilinearMap_tmul_tprod]
  induction i using Fin.cases with
  | zero =>
    rw [hochschildChainFace_zero_tmul_tprod, hochschildChainFace_zero_tmul_tprod,
      hochschildChainsSemilinearMap_tmul_tprod, hr, Function.comp_apply, Fin.comp_tail]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hochschildChainFace_last_tmul_tprod, hochschildChainFace_last_tmul_tprod,
        hochschildChainsSemilinearMap_tmul_tprod, hl, Function.comp_apply, Fin.comp_init]
    | cast j =>
      rw [hochschildChainFace_castSucc_succ_tmul_tprod,
        hochschildChainFace_castSucc_succ_tmul_tprod, hochschildChainsSemilinearMap_tmul_tprod,
        Fin.comp_contractNth _ _ (map_mul φ)]

/-- The semilinear maps of chains commute with the Hochschild boundary. -/
theorem hochschildBoundary_hochschildChainsSemilinearMap
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ)
    (x : hochschildChains k A M (n + 1)) :
    hochschildBoundary k' A' M' n (hochschildChainsSemilinearMap σ φ hφ f (n + 1) x) =
      hochschildChainsSemilinearMap σ φ hφ f n (hochschildBoundary k A M n x) := by
  simp only [hochschildBoundary_apply, map_sum, map_zsmul,
    hochschildChainFace_hochschildChainsSemilinearMap σ φ hφ f hl hr]

end ChangeOfRings

/-! ### The maps of chains -/

section Chains

/-- The map `Cₙ(A, M) → Cₙ(B, N)`, `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ f(m) ⊗ φ(a₁) ⊗ ⋯ ⊗ φ(aₙ)`, of Hochschild
chains induced by an algebra homomorphism `φ` and a linear map `f` of the coefficients. It is the
case `σ = RingHom.id k` of `TauCeti.hochschildChainsSemilinearMap`. -/
noncomputable def hochschildChainsMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N) (n : ℕ) :
    hochschildChains k A M n →ₗ[k] hochschildChains k B N n :=
  hochschildChainsSemilinearMap (RingHom.id k) (φ : A →+* B) φ.comp_algebraMap f n

/-- Over the identity of the ground ring, the semilinear map of chains is
`TauCeti.hochschildChainsMap`. -/
theorem hochschildChainsSemilinearMap_id_eq_hochschildChainsMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (h : (φ : A →+* B).comp (algebraMap k A) = (algebraMap k B).comp (RingHom.id k)) (n : ℕ) :
    hochschildChainsSemilinearMap (RingHom.id k) (φ : A →+* B) h f n = hochschildChainsMap φ f n :=
  (rfl)

/-- On pure tensors, the map of chains applies `f` to the coefficient and `φ` to every entry. -/
@[simp]
theorem hochschildChainsMap_tmul_tprod (φ : A →ₐ[k] B) (f : M →ₗ[k] N) {n : ℕ} (m : M)
    (a : Fin n → A) :
    hochschildChainsMap φ f n (m ⊗ₜ tprod k a) = f m ⊗ₜ tprod k (φ ∘ a) := by
  simp [hochschildChainsMap, Function.comp_def]

/-- The identities induce the identity on chains. -/
@[simp]
theorem hochschildChainsMap_id (n : ℕ) :
    hochschildChainsMap (AlgHom.id k A) (LinearMap.id : M →ₗ[k] M) n = LinearMap.id :=
  hochschildChains_hom_ext fun m a ↦ by simp

/-- The maps of chains compose. -/
theorem hochschildChainsMap_comp (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) (g : N →ₗ[k] P) (f : M →ₗ[k] N)
    (n : ℕ) :
    hochschildChainsMap (ψ.comp φ) (g ∘ₗ f) n =
      hochschildChainsMap ψ g n ∘ₗ hochschildChainsMap φ f n :=
  hochschildChains_hom_ext fun m a ↦ by simp [Function.comp_assoc]

/-- With the identity of the algebra, the map of chains is `f ⊗ A^{⊗n}`. -/
theorem hochschildChainsMap_id_eq_rTensor (f : M →ₗ[k] N) (n : ℕ) :
    hochschildChainsMap (AlgHom.id k A) f n = f.rTensor (⨂[k]^n A) :=
  hochschildChains_hom_ext fun m a ↦ by simp

/-- The map of chains induced by the action of a scalar `s` on the coefficients is the action of `s`
on the chains. -/
theorem hochschildChainsMap_id_distribSMulToLinearMap_apply {S : Type*} [Monoid S]
    [DistribMulAction S M] [SMulCommClass k S M] [SMulCommClass S k M] (s : S) {n : ℕ}
    (x : hochschildChains k A M n) :
    hochschildChainsMap (AlgHom.id k A) (DistribSMul.toLinearMap k M s) n x = s • x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
  | tmul m a =>
    rw [hochschildChainsMap_id_eq_rTensor, LinearMap.rTensor_tmul, TensorProduct.smul_tmul',
      DistribSMul.toLinearMap_apply]

/-- The identification `C₀(A, M) ≃ M` is natural. -/
@[simp]
theorem hochschildChainsZeroEquiv_hochschildChainsMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (x : hochschildChains k A M 0) :
    hochschildChainsZeroEquiv k B N (hochschildChainsMap φ f 0 x) =
      f (hochschildChainsZeroEquiv k A M x) := by
  obtain ⟨m, rfl⟩ := (hochschildChainsZeroEquiv k A M).symm.surjective x
  simp

/-- The map of chains is additive in the coefficient map. -/
theorem hochschildChainsMap_add (φ : A →ₐ[k] B) (f g : M →ₗ[k] N) (n : ℕ) :
    hochschildChainsMap φ (f + g) n = hochschildChainsMap φ f n + hochschildChainsMap φ g n :=
  TensorProduct.map_add_left _ _ _

/-- The map of chains is `k`-linear in the coefficient map. -/
theorem hochschildChainsMap_smul (φ : A →ₐ[k] B) (c : k) (f : M →ₗ[k] N) (n : ℕ) :
    hochschildChainsMap φ (c • f) n = c • hochschildChainsMap φ f n :=
  TensorProduct.map_smul_left _ _ _

/-- The maps of chains commute with the degeneracies, which insert the unit, since `φ 1 = 1`. -/
theorem hochschildChainDegeneracy_comp_hochschildChainsMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (n : ℕ) (j : Fin (n + 1)) :
    hochschildChainDegeneracy k B N n j ∘ₗ hochschildChainsMap φ f n =
      hochschildChainsMap φ f (n + 1) ∘ₗ hochschildChainDegeneracy k A M n j :=
  LinearMap.ext <| hochschildChainDegeneracy_hochschildChainsSemilinearMap _ _ _ f n j

variable [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module B N] [Module Bᵐᵒᵖ N] [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]

/-- The maps of chains commute with the faces when `f` intertwines the left actions
(`hl`, used by the last face) and the right actions (`hr`, used by the zeroth face) through `φ`. -/
theorem hochschildChainFace_comp_hochschildChainsMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ) (i : Fin (n + 2)) :
    hochschildChainFace k B N n i ∘ₗ hochschildChainsMap φ f (n + 1) =
      hochschildChainsMap φ f n ∘ₗ hochschildChainFace k A M n i :=
  LinearMap.ext <| hochschildChainFace_hochschildChainsSemilinearMap _ _ _ f hl hr n i

/-- The maps of chains commute with the Hochschild boundary. -/
theorem hochschildBoundary_comp_hochschildChainsMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ) :
    hochschildBoundary k B N n ∘ₗ hochschildChainsMap φ f (n + 1) =
      hochschildChainsMap φ f n ∘ₗ hochschildBoundary k A M n :=
  LinearMap.ext <| hochschildBoundary_hochschildChainsSemilinearMap _ _ _ f hl hr n

end Chains

/-! ### The morphism of simplicial modules and the chain map -/

section Complex

variable [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [Module B N] [Module Bᵐᵒᵖ N] [IsScalarTower k B N]
  [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N] [Module C P] [Module Cᵐᵒᵖ P]
  [IsScalarTower k C P] [IsScalarTower k Cᵐᵒᵖ P] [SMulCommClass C Cᵐᵒᵖ P]

/-- The morphism `X(A, M) ⟶ X(B, N)` of Hochschild simplicial modules induced by an algebra
homomorphism `φ` and a linear map `f` of the coefficients intertwining the left actions (`hl`)
and the right actions (`hr`) through `φ`; in degree `n` it is `hochschildChainsMap φ f n`. -/
noncomputable def hochschildSimplicialMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    hochschildSimplicial k A M ⟶ hochschildSimplicial k B N where
  app n := ModuleCat.ofHom (hochschildChainsMap φ f n.unop.len)
  naturality _ _ θ := by
    -- Naturality holds for every morphism of the simplex category once it holds for the faces
    -- and degeneracies, which generate it. For a generator, the naturality square of `app` is
    -- stated with `X.map` of its opposite, which is `X.δ i` or `X.σ i` by definition; `change`
    -- restates it in that form, with `app` at `⦋n⦌` unfolded to the map of `n`-chains, so that
    -- `hochschildSimplicial_δ` and `hochschildSimplicial_σ` apply.
    let app : ∀ n, (hochschildSimplicial k A M).obj n ⟶ (hochschildSimplicial k B N).obj n :=
      fun n ↦ ModuleCat.ofHom (hochschildChainsMap φ f n.unop.len)
    refine (SimplexCategory.morphismProperty_eq_top (MorphismProperty.naturalityProperty app).unop
      (fun {n} i ↦ ?_) (fun {n} i ↦ ?_)).symm.le θ.unop trivial
    · change (hochschildSimplicial k A M).δ i ≫ ModuleCat.ofHom (hochschildChainsMap φ f n) =
        ModuleCat.ofHom (hochschildChainsMap φ f (n + 1)) ≫ (hochschildSimplicial k B N).δ i
      rw [hochschildSimplicial_δ, hochschildSimplicial_δ]
      exact ModuleCat.hom_ext (hochschildChainFace_comp_hochschildChainsMap φ f hl hr n i).symm
    · change (hochschildSimplicial k A M).σ i ≫ ModuleCat.ofHom (hochschildChainsMap φ f (n + 1)) =
        ModuleCat.ofHom (hochschildChainsMap φ f n) ≫ (hochschildSimplicial k B N).σ i
      rw [hochschildSimplicial_σ, hochschildSimplicial_σ]
      exact ModuleCat.hom_ext (hochschildChainDegeneracy_comp_hochschildChainsMap φ f n i).symm

/-- In degree `n`, the morphism of simplicial modules is the map of chains. -/
@[simp]
theorem hochschildSimplicialMap_app (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ) :
    (hochschildSimplicialMap φ f hl hr).app (Opposite.op (SimplexCategory.mk n)) =
      ModuleCat.ofHom (hochschildChainsMap φ f n) :=
  (rfl)

/-- In degree `n`, the morphism of simplicial modules applies `f` to the coefficient and `φ` to the
other entries of a pure chain. -/
theorem hochschildSimplicialMap_app_tmul_tprod (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) {n : ℕ} (m : M) (a : Fin n → A) :
    ((hochschildSimplicialMap φ f hl hr).app (Opposite.op (SimplexCategory.mk n))).hom
        (m ⊗ₜ tprod k a) = f m ⊗ₜ tprod k (φ ∘ a) :=
  -- the component of degree `n` is `hochschildChainsMap φ f n` by definition
  hochschildChainsMap_tmul_tprod φ f m a

/-- The structure maps of the Hochschild simplicial module `X(A, M)` are linear over every ring `S`
acting on the coefficients by endomorphisms of `A`-bimodules: these are the structure maps as
`S`-linear maps. -/
noncomputable def hochschildSimplicialStructureMapₗ (S : Type*) [Semiring S] [Module S M]
    [SMulCommClass k S M] [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M]
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    hochschildChains k A M m.unop.len →ₗ[S] hochschildChains k A M n.unop.len :=
  let φ : hochschildChains k A M m.unop.len →ₗ[k] hochschildChains k A M n.unop.len :=
    ((hochschildSimplicial k A M).map f).hom
  { toFun := φ
    map_add' := map_add φ
    map_smul' s x := by
      have : SMulCommClass S k M := .symm _ _ _
      have h : hochschildChainsMap (AlgHom.id k A) (DistribSMul.toLinearMap k M s) _ (φ x) =
          φ (hochschildChainsMap (AlgHom.id k A) (DistribSMul.toLinearMap k M s) _ x) :=
        congr($((hochschildSimplicialMap (AlgHom.id k A) (DistribSMul.toLinearMap k M s)
          (fun a m ↦ smul_comm s a m) (fun a m ↦ smul_comm s (op a) m)).naturality f).hom x)
      rw [hochschildChainsMap_id_distribSMulToLinearMap_apply,
        hochschildChainsMap_id_distribSMulToLinearMap_apply] at h
      exact h.symm }

/-- The `S`-linear structure maps are the structure maps of the Hochschild simplicial module. -/
@[simp]
theorem hochschildSimplicialStructureMapₗ_apply (S : Type*) [Semiring S] [Module S M]
    [SMulCommClass k S M] [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M]
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (x : hochschildChains k A M m.unop.len) :
    hochschildSimplicialStructureMapₗ S f x = ((hochschildSimplicial k A M).map f).hom x :=
  (rfl)

variable (k A M) in
/-- The Hochschild simplicial module `X(A, M)` as a simplicial module over a ring `S` acting on the
coefficients by endomorphisms of `A`-bimodules. -/
-- Exposed so that its terms unfold to the Hochschild chains.
@[expose] noncomputable def hochschildSimplicialOver (S : Type*) [Ring S] [Module S M]
    [SMulCommClass k S M] [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M] :
    SimplicialObject (ModuleCat.{u} S) where
  obj n := ModuleCat.of S (hochschildChains k A M n.unop.len)
  map f := ModuleCat.ofHom (hochschildSimplicialStructureMapₗ S f)
  map_id n := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (hochschildSimplicialStructureMapₗ_apply _ _ x).trans
      congr($((hochschildSimplicial k A M).map_id n).hom x)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    ((hochschildSimplicialStructureMapₗ_apply _ _ x).trans
      congr($((hochschildSimplicial k A M).map_comp f g).hom x)).trans <|
      ((hochschildSimplicialStructureMapₗ_apply _ g _).trans
        congr(((hochschildSimplicial k A M).map g).hom
          $(hochschildSimplicialStructureMapₗ_apply _ f x))).symm

/-- The structure maps of `X(A, M)` over `S` are those of the Hochschild simplicial module. -/
@[simp]
theorem hochschildSimplicialOver_map (S : Type*) [Ring S] [Module S M] [SMulCommClass k S M]
    [SMulCommClass S A M] [SMulCommClass S Aᵐᵒᵖ M] {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    (hochschildSimplicialOver k A M S).map f =
      ModuleCat.ofHom (hochschildSimplicialStructureMapₗ S f) :=
  rfl

/-- The identities induce the identity morphism of simplicial modules. The intertwining
hypotheses are arguments, so that any proof of them can be used. -/
@[simp]
theorem hochschildSimplicialMap_id
    (hl : ∀ (a : A) (m : M), (LinearMap.id : M →ₗ[k] M) (a • m) = AlgHom.id k A a • m)
    (hr : ∀ (a : A) (m : M), (LinearMap.id : M →ₗ[k] M) (op a • m) = op (AlgHom.id k A a) • m) :
    hochschildSimplicialMap (AlgHom.id k A) LinearMap.id hl hr = 𝟙 (hochschildSimplicial k A M) :=
  NatTrans.ext <| funext fun n ↦ ModuleCat.hom_ext (hochschildChainsMap_id n.unop.len)

/-- The morphisms of simplicial modules compose. The intertwining hypotheses `hl` and `hr` of the
composite are arguments, so that any proof of them can be used. -/
theorem hochschildSimplicialMap_comp (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) (g : N →ₗ[k] P)
    (f : M →ₗ[k] N) (hlg : ∀ (b : B) (n : N), g (b • n) = ψ b • g n)
    (hrg : ∀ (b : B) (n : N), g (op b • n) = op (ψ b) • g n)
    (hlf : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hrf : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m)
    (hl : ∀ (a : A) (m : M), (g ∘ₗ f) (a • m) = ψ.comp φ a • (g ∘ₗ f) m)
    (hr : ∀ (a : A) (m : M), (g ∘ₗ f) (op a • m) = op (ψ.comp φ a) • (g ∘ₗ f) m) :
    hochschildSimplicialMap (ψ.comp φ) (g ∘ₗ f) hl hr =
      hochschildSimplicialMap φ f hlf hrf ≫ hochschildSimplicialMap ψ g hlg hrg :=
  NatTrans.ext <| funext fun n ↦ ModuleCat.hom_ext (hochschildChainsMap_comp ψ φ g f n.unop.len)

/-- The chain map `C•(A, M) ⟶ C•(B, N)` of Hochschild chain complexes induced by an algebra
homomorphism `φ` and a linear map `f` of the coefficients intertwining the left actions (`hl`)
and the right actions (`hr`) through `φ`: the alternating face map complex of the morphism of
simplicial modules. -/
noncomputable def hochschildChainComplexMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    hochschildChainComplex k A M ⟶ hochschildChainComplex k B N :=
  (AlgebraicTopology.alternatingFaceMapComplex _).map (hochschildSimplicialMap φ f hl hr)

/-- The chain map is the alternating face map complex of the morphism of simplicial modules. -/
theorem hochschildChainComplexMap_def (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    hochschildChainComplexMap φ f hl hr =
      (AlgebraicTopology.alternatingFaceMapComplex _).map (hochschildSimplicialMap φ f hl hr) :=
  (rfl)

/-- In degree `n`, the chain map is the map of chains. -/
@[simp]
theorem hochschildChainComplexMap_f_hom (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ) :
    ((hochschildChainComplexMap φ f hl hr).f n).hom = hochschildChainsMap φ f n :=
  congrArg ModuleCat.Hom.hom (AlgebraicTopology.AlternatingFaceMapComplex.map_f _ n)

/-- In degree `n`, the chain map induced by a homomorphism `f` of `A`-bimodules is
`f ⊗ A^{⊗n}`. -/
theorem hochschildChainComplexMap_id_f_hom {M' : Type u} [AddCommGroup M'] [Module k M']
    [Module A M'] [Module Aᵐᵒᵖ M'] [IsScalarTower k A M'] [IsScalarTower k Aᵐᵒᵖ M']
    [SMulCommClass A Aᵐᵒᵖ M'] (f : M →ₗ[k] M') (hl : ∀ (a : A) (m : M), f (a • m) = a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op a • f m) (n : ℕ) :
    ((hochschildChainComplexMap (AlgHom.id k A) f hl hr).f n).hom = f.rTensor (⨂[k]^n A) :=
  (hochschildChainComplexMap_f_hom _ f hl hr n).trans (hochschildChainsMap_id_eq_rTensor f n)

/-- The identities induce the identity chain map. The intertwining hypotheses are arguments, so
that any proof of them can be used. -/
@[simp]
theorem hochschildChainComplexMap_id
    (hl : ∀ (a : A) (m : M), (LinearMap.id : M →ₗ[k] M) (a • m) = AlgHom.id k A a • m)
    (hr : ∀ (a : A) (m : M), (LinearMap.id : M →ₗ[k] M) (op a • m) = op (AlgHom.id k A a) • m) :
    hochschildChainComplexMap (AlgHom.id k A) LinearMap.id hl hr =
      𝟙 (hochschildChainComplex k A M) :=
  (congrArg _ (hochschildSimplicialMap_id hl hr)).trans (CategoryTheory.Functor.map_id _ _)

/-- The chain maps compose. The intertwining hypotheses `hl` and `hr` of the composite are
arguments, so that any proof of them can be used. -/
theorem hochschildChainComplexMap_comp (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) (g : N →ₗ[k] P)
    (f : M →ₗ[k] N) (hlg : ∀ (b : B) (n : N), g (b • n) = ψ b • g n)
    (hrg : ∀ (b : B) (n : N), g (op b • n) = op (ψ b) • g n)
    (hlf : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hrf : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m)
    (hl : ∀ (a : A) (m : M), (g ∘ₗ f) (a • m) = ψ.comp φ a • (g ∘ₗ f) m)
    (hr : ∀ (a : A) (m : M), (g ∘ₗ f) (op a • m) = op (ψ.comp φ a) • (g ∘ₗ f) m) :
    hochschildChainComplexMap (ψ.comp φ) (g ∘ₗ f) hl hr =
      hochschildChainComplexMap φ f hlf hrf ≫ hochschildChainComplexMap ψ g hlg hrg :=
  (congrArg _ (hochschildSimplicialMap_comp ψ φ g f hlg hrg hlf hrf hl hr)).trans
    (CategoryTheory.Functor.map_comp _ _ _)

/-- Commuting squares `ψ ∘ φ = ψ' ∘ φ'` of algebra homomorphisms and `g ∘ f = g' ∘ f'` of
coefficient maps over them induce a commuting square of chain maps. -/
theorem hochschildChainComplexMap_comm {B' N' : Type u} [Ring B'] [Algebra k B'] [AddCommGroup N']
    [Module k N'] [Module B' N'] [Module B'ᵐᵒᵖ N'] [IsScalarTower k B' N']
    [IsScalarTower k B'ᵐᵒᵖ N'] [SMulCommClass B' B'ᵐᵒᵖ N']
    {ψ : B →ₐ[k] C} {φ : A →ₐ[k] B} {ψ' : B' →ₐ[k] C} {φ' : A →ₐ[k] B'}
    {g : N →ₗ[k] P} {f : M →ₗ[k] N} {g' : N' →ₗ[k] P} {f' : M →ₗ[k] N'}
    (hlg : ∀ (b : B) (n : N), g (b • n) = ψ b • g n)
    (hrg : ∀ (b : B) (n : N), g (op b • n) = op (ψ b) • g n)
    (hlf : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hrf : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m)
    (hlg' : ∀ (b : B') (n : N'), g' (b • n) = ψ' b • g' n)
    (hrg' : ∀ (b : B') (n : N'), g' (op b • n) = op (ψ' b) • g' n)
    (hlf' : ∀ (a : A) (m : M), f' (a • m) = φ' a • f' m)
    (hrf' : ∀ (a : A) (m : M), f' (op a • m) = op (φ' a) • f' m)
    (hφ : ψ.comp φ = ψ'.comp φ') (h : g ∘ₗ f = g' ∘ₗ f') :
    hochschildChainComplexMap φ f hlf hrf ≫ hochschildChainComplexMap ψ g hlg hrg =
      hochschildChainComplexMap φ' f' hlf' hrf' ≫ hochschildChainComplexMap ψ' g' hlg' hrg' := by
  rw [← hochschildChainComplexMap_comp ψ φ g f hlg hrg hlf hrf (fun a m ↦ by simp [hlf, hlg])
      (fun a m ↦ by simp [hrf, hrg]),
    ← hochschildChainComplexMap_comp ψ' φ' g' f' hlg' hrg' hlf' hrf'
      (fun a m ↦ by simp [hlf', hlg']) (fun a m ↦ by simp [hrf', hrg'])]
  -- Both composites are the map induced by `ψ ∘ φ` and `g ∘ f`; `congr` closes this with `hφ`, `h`.
  congr 1

/-- The chain map is additive in the coefficient map. -/
theorem hochschildChainComplexMap_add (φ : A →ₐ[k] B) (f g : M →ₗ[k] N)
    (hlf : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hrf : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m)
    (hlg : ∀ (a : A) (m : M), g (a • m) = φ a • g m)
    (hrg : ∀ (a : A) (m : M), g (op a • m) = op (φ a) • g m)
    (hl : ∀ (a : A) (m : M), (f + g) (a • m) = φ a • (f + g) m)
    (hr : ∀ (a : A) (m : M), (f + g) (op a • m) = op (φ a) • (f + g) m) :
    hochschildChainComplexMap φ (f + g) hl hr =
      hochschildChainComplexMap φ f hlf hrf + hochschildChainComplexMap φ g hlg hrg :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| by
    rw [HomologicalComplex.add_f_apply, ModuleCat.hom_add, hochschildChainComplexMap_f_hom,
      hochschildChainComplexMap_f_hom, hochschildChainComplexMap_f_hom]
    exact hochschildChainsMap_add φ f g n

/-- The chain map is `k`-linear in the coefficient map. -/
theorem hochschildChainComplexMap_smul (φ : A →ₐ[k] B) (c : k) (f : M →ₗ[k] N)
    (hlf : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hrf : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m)
    (hl : ∀ (a : A) (m : M), (c • f) (a • m) = φ a • (c • f) m)
    (hr : ∀ (a : A) (m : M), (c • f) (op a • m) = op (φ a) • (c • f) m) :
    hochschildChainComplexMap φ (c • f) hl hr = c • hochschildChainComplexMap φ f hlf hrf :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| by
    rw [HomologicalComplex.smul_f_apply, ModuleCat.hom_smul, hochschildChainComplexMap_f_hom,
      hochschildChainComplexMap_f_hom]
    exact hochschildChainsMap_smul φ c f n

end Complex

/-! ### The map on Hochschild homology -/

section Homology

variable [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [Module B N] [Module Bᵐᵒᵖ N] [IsScalarTower k B N]
  [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N] [Module C P] [Module Cᵐᵒᵖ P]
  [IsScalarTower k C P] [IsScalarTower k Cᵐᵒᵖ P] [SMulCommClass C Cᵐᵒᵖ P]

/-- The map `HHₙ(A, M) → HHₙ(B, N)` on Hochschild homology induced by an algebra homomorphism `φ`
and a linear map `f` of the coefficients intertwining the left actions (`hl`) and the right
actions (`hr`) through `φ`. -/
noncomputable def hochschildHomologyMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ) :
    hochschildHomology k A M n →ₗ[k] hochschildHomology k B N n :=
  (HomologicalComplex.homologyMap (hochschildChainComplexMap φ f hl hr) n).hom

/-- The map on Hochschild homology is the underlying linear map of the homology map of the chain
map. -/
theorem hochschildHomologyMap_def (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ) :
    hochschildHomologyMap φ f hl hr n =
      (HomologicalComplex.homologyMap (hochschildChainComplexMap φ f hl hr) n).hom :=
  (rfl)

/-- The homology map sends the class of a cycle to the class of its image. -/
@[simp]
theorem hochschildHomologyMap_homologyπ (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (n : ℕ)
    (z : (hochschildChainComplex k A M).cycles n) :
    hochschildHomologyMap φ f hl hr n ((hochschildChainComplex k A M).homologyπ n z) =
      (hochschildChainComplex k B N).homologyπ n
        (HomologicalComplex.cyclesMap (hochschildChainComplexMap φ f hl hr) n z) :=
  HomologicalComplex.moduleCat_homologyMap_homologyπ _ n z

/-- The identities induce the identity on Hochschild homology. -/
@[simp]
theorem hochschildHomologyMap_id
    (hl : ∀ (a : A) (m : M), (LinearMap.id : M →ₗ[k] M) (a • m) = AlgHom.id k A a • m)
    (hr : ∀ (a : A) (m : M), (LinearMap.id : M →ₗ[k] M) (op a • m) = op (AlgHom.id k A a) • m)
    (n : ℕ) :
    hochschildHomologyMap (AlgHom.id k A) LinearMap.id hl hr n = LinearMap.id := by
  rw [hochschildHomologyMap_def, hochschildChainComplexMap_id, HomologicalComplex.homologyMap_id,
    ModuleCat.hom_id]

/-- The maps on Hochschild homology compose. -/
theorem hochschildHomologyMap_comp (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) (g : N →ₗ[k] P)
    (f : M →ₗ[k] N) (hlg : ∀ (b : B) (n : N), g (b • n) = ψ b • g n)
    (hrg : ∀ (b : B) (n : N), g (op b • n) = op (ψ b) • g n)
    (hlf : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hrf : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m)
    (hl : ∀ (a : A) (m : M), (g ∘ₗ f) (a • m) = ψ.comp φ a • (g ∘ₗ f) m)
    (hr : ∀ (a : A) (m : M), (g ∘ₗ f) (op a • m) = op (ψ.comp φ a) • (g ∘ₗ f) m) (n : ℕ) :
    hochschildHomologyMap (ψ.comp φ) (g ∘ₗ f) hl hr n =
      hochschildHomologyMap ψ g hlg hrg n ∘ₗ hochschildHomologyMap φ f hlf hrf n := by
  simp only [hochschildHomologyMap_def, hochschildChainComplexMap_comp ψ φ g f hlg hrg hlf hrf,
    HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]

/-- The map `HHₙ(A, A) → HHₙ(B, B)` on Hochschild homology with coefficients in the algebras
themselves, induced by an algebra homomorphism `φ : A → B`. -/
noncomputable abbrev _root_.AlgHom.hochschildHomologyMap (φ : A →ₐ[k] B) (n : ℕ) :
    hochschildHomology k A A n →ₗ[k] hochschildHomology k B B n :=
  TauCeti.hochschildHomologyMap φ φ.toLinearMap (by simp) (by simp) n

/-- The identity induces the identity on Hochschild homology with coefficients in the algebra
itself. -/
@[simp]
theorem _root_.AlgHom.hochschildHomologyMap_id (n : ℕ) :
    (AlgHom.id k A).hochschildHomologyMap n = LinearMap.id := by
  simp only [AlgHom.hochschildHomologyMap, AlgHom.toLinearMap_id, TauCeti.hochschildHomologyMap_id]

/-- The maps on Hochschild homology with coefficients in the algebras themselves compose. -/
theorem _root_.AlgHom.hochschildHomologyMap_comp (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) (n : ℕ) :
    (ψ.comp φ).hochschildHomologyMap n =
      ψ.hochschildHomologyMap n ∘ₗ φ.hochschildHomologyMap n := by
  simp only [AlgHom.hochschildHomologyMap, AlgHom.comp_toLinearMap]
  exact TauCeti.hochschildHomologyMap_comp ψ φ ψ.toLinearMap φ.toLinearMap _ _ _ _ _ _ n

/-- The maps on Hochschild homology with coefficients in the algebras themselves compose, on
elements. -/
theorem _root_.AlgHom.hochschildHomologyMap_comp_apply (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) (n : ℕ)
    (x : hochschildHomology k A A n) :
    (ψ.comp φ).hochschildHomologyMap n x =
      ψ.hochschildHomologyMap n (φ.hochschildHomologyMap n x) :=
  LinearMap.congr_fun (AlgHom.hochschildHomologyMap_comp ψ φ n) x

/-- The map on Hochschild homology is additive in the coefficient map. -/
theorem hochschildHomologyMap_add (φ : A →ₐ[k] B) (f g : M →ₗ[k] N)
    (hlf : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hrf : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m)
    (hlg : ∀ (a : A) (m : M), g (a • m) = φ a • g m)
    (hrg : ∀ (a : A) (m : M), g (op a • m) = op (φ a) • g m)
    (hl : ∀ (a : A) (m : M), (f + g) (a • m) = φ a • (f + g) m)
    (hr : ∀ (a : A) (m : M), (f + g) (op a • m) = op (φ a) • (f + g) m) (n : ℕ) :
    hochschildHomologyMap φ (f + g) hl hr n =
      hochschildHomologyMap φ f hlf hrf n + hochschildHomologyMap φ g hlg hrg n := by
  simp only [hochschildHomologyMap_def, hochschildChainComplexMap_add φ f g hlf hrf hlg hrg,
    HomologicalComplex.homologyMap_add, ModuleCat.hom_add]

/-- The map on Hochschild homology is `k`-linear in the coefficient map. -/
theorem hochschildHomologyMap_smul (φ : A →ₐ[k] B) (c : k) (f : M →ₗ[k] N)
    (hlf : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hrf : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m)
    (hl : ∀ (a : A) (m : M), (c • f) (a • m) = φ a • (c • f) m)
    (hr : ∀ (a : A) (m : M), (c • f) (op a • m) = op (φ a) • (c • f) m) (n : ℕ) :
    hochschildHomologyMap φ (c • f) hl hr n = c • hochschildHomologyMap φ f hlf hrf n := by
  simp only [hochschildHomologyMap_def, hochschildChainComplexMap_smul φ c f hlf hrf,
    HomologicalComplex.homologyMap_smul, ModuleCat.hom_smul]

/-- Under `C₀(A, M) ≃ M`, the map induced on cycles of degree zero is `f`. -/
theorem hochschildChainsZeroEquiv_iCycles_cyclesMap (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m)
    (z : (hochschildChainComplex k A M).cycles 0) :
    hochschildChainsZeroEquiv k B N ((hochschildChainComplex k B N).iCycles 0
        (HomologicalComplex.cyclesMap (hochschildChainComplexMap φ f hl hr) 0 z)) =
      f (hochschildChainsZeroEquiv k A M ((hochschildChainComplex k A M).iCycles 0 z)) := by
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply]
  -- The terms of the complexes are the modules of chains by definition
  -- (`hochschildChainComplex_X`), so the steps are composed as terms.
  exact (congrArg (hochschildChainsZeroEquiv k B N)
    (LinearMap.congr_fun (hochschildChainComplexMap_f_hom φ f hl hr 0) _)).trans
      (hochschildChainsZeroEquiv_hochschildChainsMap φ f _)

/-- In degree zero, the map on Hochschild homology applies `f` to representatives in the
coefficients. -/
@[simp]
theorem hochschildHomologyMap_hochschildHomologyZeroMk (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (m : M) :
    hochschildHomologyMap φ f hl hr 0 (hochschildHomologyZeroMk k A M m) =
      hochschildHomologyZeroMk k B N (f m) := by
  rw [hochschildHomologyZeroMk_apply, hochschildHomologyMap_homologyπ,
    ← hochschildHomologyZeroMk_hochschildChainsZeroEquiv_iCycles,
    hochschildChainsZeroEquiv_iCycles_cyclesMap,
    hochschildChainsZeroEquiv_iCycles_moduleCatCyclesMk]

/-- The image in `HH₀(B, N)` of the class of a cycle over `A` vanishes exactly when the image under
`f` of the cycle, as an element of `M`, lies in the submodule `[B, N]` spanned by the
commutators. -/
theorem hochschildHomologyMap_homologyπ_zero_eq_zero_iff (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m)
    (z : (hochschildChainComplex k A M).cycles 0) :
    hochschildHomologyMap φ f hl hr 0 ((hochschildChainComplex k A M).homologyπ 0 z) = 0 ↔
      f (hochschildChainsZeroEquiv k A M ((hochschildChainComplex k A M).iCycles 0 z)) ∈
        bimoduleCommutator k B N := by
  rw [hochschildHomologyMap_homologyπ, hochschildChainComplex_homologyπ_zero_eq_zero_iff,
    hochschildChainsZeroEquiv_iCycles_cyclesMap]

/-- There are no differentials out of degree zero, so `HH₀(A, M) → HH₀(B, N)` is surjective if
`M → N` is. -/
theorem hochschildHomologyMap_zero_surjective (φ : A →ₐ[k] B) {f : M →ₗ[k] N}
    (hf : Function.Surjective f) (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    Function.Surjective (hochschildHomologyMap φ f hl hr 0) := by
  have h : hochschildHomologyMap φ f hl hr 0 ∘ hochschildHomologyZeroMk k A M =
      hochschildHomologyZeroMk k B N ∘ f :=
    funext (hochschildHomologyMap_hochschildHomologyZeroMk φ f hl hr)
  refine Function.Surjective.of_comp (g := hochschildHomologyZeroMk k A M) ?_
  rw [h]
  exact hochschildHomologyZeroMk_surjective.comp hf

/-- The chain map induced by `φ` and `f` is a quasi-isomorphism exactly when the maps it induces on
Hochschild homology are bijective. -/
theorem quasiIso_hochschildChainComplexMap_iff (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) :
    QuasiIso (hochschildChainComplexMap φ f hl hr) ↔
      ∀ n, Function.Bijective (hochschildHomologyMap φ f hl hr n) := by
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective,
    hochschildHomologyMap_def]

/-- An isomorphism `φ` of algebras and a bijective map `f` of the coefficients intertwining the
actions through `φ` induce a bijection on Hochschild homology. -/
theorem hochschildHomologyMap_bijective (φ : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ (a : A) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : A) (m : M), f (op a • m) = op (φ a) • f m) (hφ : Function.Bijective φ)
    (hf : Function.Bijective f) (n : ℕ) :
    Function.Bijective (hochschildHomologyMap φ f hl hr n) := by
  obtain ⟨φ', hφ₁, hφ₂⟩ : ∃ φ' : B →ₐ[k] A, φ'.comp φ = .id k A ∧ φ.comp φ' = .id k B :=
    ⟨(AlgEquiv.ofBijective φ hφ).symm, AlgEquiv.symm_comp _,
      AlgEquiv.comp_symm (AlgEquiv.ofBijective φ hφ)⟩
  obtain ⟨f', hf₁, hf₂⟩ : ∃ f' : N →ₗ[k] M, f' ∘ₗ f = .id ∧ f ∘ₗ f' = .id :=
    ⟨(LinearEquiv.ofBijective f hf).symm, LinearEquiv.symm_comp _,
      LinearEquiv.comp_symm (LinearEquiv.ofBijective f hf)⟩
  have hφ' (b : B) : φ (φ' b) = b := AlgHom.congr_fun hφ₂ b
  have hf' (y : N) : f (f' y) = y := LinearMap.congr_fun hf₂ y
  have hl' (b : B) (y : N) : f' (b • y) = φ' b • f' y := hf.1 (by rw [hl, hf', hf', hφ'])
  have hr' (b : B) (y : N) : f' (op b • y) = op (φ' b) • f' y := hf.1 (by rw [hr, hf', hf', hφ'])
  refine Function.bijective_iff_has_inverse.2 ⟨hochschildHomologyMap φ' f' hl' hr' n,
    LinearMap.congr_fun (f := _ ∘ₗ _) (g := .id) ?_,
    LinearMap.congr_fun (f := _ ∘ₗ _) (g := .id) ?_⟩
  · rw [← hochschildHomologyMap_comp φ' φ f' f hl' hr' hl hr (by simp [hl, hl'])
      (by simp [hr, hr'])]
    simp only [hφ₁, hf₁, hochschildHomologyMap_id]
  · rw [← hochschildHomologyMap_comp φ φ' f f' hl hr hl' hr' (by simp [hl, hl'])
      (by simp [hr, hr'])]
    simp only [hφ₂, hf₂, hochschildHomologyMap_id]

end Homology

end TauCeti
