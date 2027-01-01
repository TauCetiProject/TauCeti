/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import TauCeti.Algebra.Algebra.NonUnitalHom
public import TauCeti.Algebra.TensorProduct.Module
public import TauCeti.LinearAlgebra.Multilinear.Comp.Basic
public import TauCeti.RingTheory.HochschildCohomology.Bimodule
-- The cochain complex and the identification of its terms with the cochains are not exposed; the
-- cochain maps below are defined, and computed in each degree, through their bodies.
import all TauCeti.RingTheory.HochschildCohomology.Bimodule
import TauCeti.Algebra.Homology.Linear
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Functoriality of Hochschild cochains and Hochschild cohomology

Let `φ : A →ₙₐ[R] B` be a nonunital homomorphism of `R`-algebras, `M` an `A`-bimodule, `N` a
`B`-bimodule, and `f : N →ₗ[R] M` an `R`-linear map intertwining the actions through `φ`:
`f (φ(a) x) = a f(x)` and `f (x φ(a)) = f(x) a`. Then

`ψ ↦ f ∘ ψ ∘ (φ × ⋯ × φ)`, that is `(a₁, …, aₙ) ↦ f (ψ (φ(a₁), …, φ(aₙ)))`,

commutes with the cofaces and coboundaries, so it induces a cochain map
`C^•(B, N) ⟶ C^•(A, M)` and a map `HHⁿ(B, N) → HHⁿ(A, M)` on Hochschild cohomology. These maps
are compatible with identities and composition. If `φ` preserves the unit, the same formula also
commutes with codegeneracies and defines a morphism `Y(B, N) ⟶ Y(A, M)` of cosimplicial modules.

Two cases are the functorialities of Hochschild cohomology. With `φ` the identity, `f` is a
homomorphism of `A`-bimodules, and Hochschild cochains and cohomology are covariant functors of the
coefficients; the maps are additive and `R`-linear in `f`. With `f` the identity of a `B`-bimodule
`N` that is regarded as an `A`-bimodule through `φ`, the map is the pullback
`ψ ↦ ψ ∘ (φ × ⋯ × φ)`, the contravariant functoriality in the algebra. Since both are instances of
one construction, the composition law also shows that the two functorialities commute.

The underlying operation on multilinear maps is the general-index construction
`TauCeti.MultilinearMap.mapLinearMap`. Compatibility with cofaces and coboundaries requires a
nonunital algebra homomorphism and the two relative action identities. Codegeneracy and
cosimplicial compatibility still require a unital algebra homomorphism.

The cofaces only see `φ` through its multiplicativity and the intertwining identities, and the
codegeneracies only through `φ 1 = 1`. This is the cochain counterpart of the functoriality of
Hochschild chains in `TauCeti.RingTheory.HochschildHomology.Functoriality`.

Every declaration is named for the homomorphism it acts on, so that dot notation reaches it: the
nonunital constructions live in `NonUnitalAlgHom`, the ones that need the unit in `AlgHom`, and the
map induced by a homomorphism of bimodules, given as an `A ⊗[k] Aᵐᵒᵖ`-linear map, in `LinearMap`.
Isomorphisms of algebras and bimodules transport Hochschild cohomology covariantly; this is in
`AlgEquiv`.

## Main definitions

* `AlgHom.hochschildBimoduleCosimplicialMap`: the morphism `Y(B, N) ⟶ Y(A, M)` of Hochschild
  cosimplicial modules.
* `NonUnitalAlgHom.hochschildBimoduleCochainComplexMap`: the ordinary nonunital cochain map
  `C^•(B, N) ⟶ C^•(A, M)`.
* `LinearMap.hochschildBimoduleCochainComplexMap`: the cochain map `C^•(A, M) ⟶ C^•(A, N)` of a
  homomorphism `M → N` of `A`-bimodules, given as a linear map over the enveloping algebra
  `A ⊗[k] Aᵐᵒᵖ`.
* `NonUnitalAlgHom.hochschildBimoduleCohomologyMap`: the induced map
  `HHⁿ(B, N) → HHⁿ(A, M)`.
* `LinearMap.hochschildBimoduleCohomologyMap`: the map `HHⁿ(A, M) → HHⁿ(A, N)` of a homomorphism
  `M → N` of `A`-bimodules.
* `AlgEquiv.hochschildBimoduleCohomologyCongr`: the isomorphism `HHⁿ(A, M) ≃ HHⁿ(B, N)` of an
  isomorphism `A ≃ B` and a compatible isomorphism `M ≃ N`.

## Main results

* `NonUnitalAlgHom.hochschildBimoduleCoface_comp_mapLinearMap`,
  `AlgHom.hochschildBimoduleCodegeneracy_comp_mapLinearMap`: the maps commute
  with the cofaces and codegeneracies.
* `NonUnitalAlgHom.hochschildBimoduleCoboundary_comp_mapLinearMap`: the maps commute with
  the Hochschild coboundary and hence preserve cocycles and coboundaries.
* `TauCeti.hochschildBimoduleCoboundary_smul_of_mem_center`: the Hochschild coboundary commutes
  with the action of central elements of the algebra on values.
* `NonUnitalAlgHom.hochschildBimoduleCohomologyMap_mk`: the cohomology map sends the class
  of a cocycle to the class of its image.
* `NonUnitalAlgHom.hochschildBimoduleCochainComplexMap_id`,
  `NonUnitalAlgHom.hochschildBimoduleCochainComplexMap_comp`,
  `NonUnitalAlgHom.hochschildBimoduleCohomologyMap_id`,
  `NonUnitalAlgHom.hochschildBimoduleCohomologyMap_comp`: functoriality.
* `LinearMap.hochschildBimoduleCochainComplexMap_id`,
  `LinearMap.hochschildBimoduleCochainComplexMap_comp`,
  `LinearMap.hochschildBimoduleCohomologyMap_id`,
  `LinearMap.hochschildBimoduleCohomologyMap_comp`: functoriality in the bimodule.
* `LinearMap.hochschildBimoduleCohomologyMap_mk`: the map induced by a homomorphism `f` of bimodules
  sends the class of `ψ` to the class of `f ∘ ψ`.
* `LinearMap.hochschildBimoduleCohomologyMap_eq_nonUnitalAlgHom`: this map is
  `NonUnitalAlgHom.hochschildBimoduleCohomologyMap` for the identity of `A`.
* `AlgEquiv.hochschildBimoduleCohomologyCongr_mk`: the transport along `e` and `f` sends the class
  of `ψ` to the class of `f ∘ ψ ∘ (e⁻¹ × ⋯ × e⁻¹)`.
* `AlgEquiv.hochschildBimoduleCohomologyCongr_refl`,
  `AlgEquiv.hochschildBimoduleCohomologyCongr_trans`,
  `AlgEquiv.hochschildBimoduleCohomologyCongr_symm`: the transport is compatible with identities,
  composition and inverses.
* `NonUnitalAlgHom.hochschildBimoduleCohomologyMap_add`,
  `NonUnitalAlgHom.hochschildBimoduleCohomologyMap_smul`:
  additivity and `R`-linearity in the coefficient map.
* `NonUnitalAlgHom.hochschildBimoduleCochainComplexMap_id_f`: for a homomorphism of
  `A`-bimodules, the cochain map in each degree is postcomposition with it.
* `AlgHom.alternatingCofaceMapComplex_map_hochschildBimoduleCosimplicialMap`: for a unital
  homomorphism, the cochain map agrees with the alternating coface map complex of the morphism of
  cosimplicial modules, under
  `TauCeti.hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex`.
* `NonUnitalAlgHom.comp_intertwines_smul`,
  `NonUnitalAlgHom.comp_intertwines_op_smul`,
  `NonUnitalAlgHom.add_intertwines_smul`, `NonUnitalAlgHom.add_intertwines_op_smul`,
  `NonUnitalAlgHom.smul_intertwines_smul`, `NonUnitalAlgHom.smul_intertwines_op_smul`:
  composites, sums and scalar multiples of coefficient maps inherit the two intertwining
  identities.

## References

* J.-L. Loday, *Cyclic Homology*, §1.5.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace AlgHom

open TauCeti

section Codegeneracies

variable {R A B M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The maps of cochains commute with the codegeneracies, which insert the unit, since
`φ 1 = 1`. -/
theorem hochschildBimoduleCodegeneracy_comp_mapLinearMap (φ : A →ₐ[R] B)
    (f : N →ₗ[R] M) (n : ℕ) (j : Fin (n + 1)) :
    hochschildBimoduleCodegeneracy R A M n j ∘ₗ
        MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f =
      MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f ∘ₗ
        hochschildBimoduleCodegeneracy R B N n j := by
  refine LinearMap.ext fun ψ ↦ MultilinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, hochschildBimoduleCodegeneracy_apply,
    MultilinearMap.mapLinearMap_apply]
  congr 2
  ext i
  induction i using j.succAboveCases <;> simp

end Codegeneracies

end AlgHom

namespace NonUnitalAlgHom

open TauCeti

/-! ### Cofaces, coboundaries, cocycles and coboundaries -/

section Coboundary

variable {R A B M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M]
  [IsScalarTower R Aᵐᵒᵖ M] [AddCommGroup N] [Module R N] [Module B N] [Module Bᵐᵒᵖ N]
  [IsScalarTower R B N] [IsScalarTower R Bᵐᵒᵖ N]

/-- The maps of cochains commute with the cofaces when `f` intertwines the left actions
(`hl`, used by the zeroth coface) and the right actions (`hr`, used by the last coface) through
`φ`. -/
theorem hochschildBimoduleCoface_comp_mapLinearMap (φ : A →ₙₐ[R] B)
    (f : N →ₗ[R] M) (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (n : ℕ) (i : Fin (n + 2)) :
    hochschildBimoduleCoface R A M i ∘ₗ MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f =
      MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f ∘ₗ
        hochschildBimoduleCoface R B N i := by
  refine LinearMap.ext fun ψ ↦ MultilinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply]
  induction i using Fin.cases with
  | zero =>
    rw [hochschildBimoduleCoface_zero_apply, MultilinearMap.mapLinearMap_apply,
      MultilinearMap.mapLinearMap_apply, hochschildBimoduleCoface_zero_apply]
    simp only [NonUnitalAlgHom.coe_toLinearMap]
    rw [← hl]
    congr 2
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hochschildBimoduleCoface_last_apply, MultilinearMap.mapLinearMap_apply,
        MultilinearMap.mapLinearMap_apply, hochschildBimoduleCoface_last_apply]
      simp only [NonUnitalAlgHom.coe_toLinearMap]
      rw [← hr]
      congr 2
    | cast j =>
      rw [hochschildBimoduleCoface_castSucc_succ_apply, MultilinearMap.mapLinearMap_apply,
        MultilinearMap.mapLinearMap_apply, hochschildBimoduleCoface_castSucc_succ_apply]
      simp only [NonUnitalAlgHom.coe_toLinearMap]
      congr 2
      simpa only [Function.comp_def] using
        Fin.comp_contractNth _ _ (map_mul φ) j.castSucc a

/-- The maps of cochains commute with the Hochschild coboundary. -/
theorem hochschildBimoduleCoboundary_comp_mapLinearMap (φ : A →ₙₐ[R] B)
    (f : N →ₗ[R] M) (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (n : ℕ) :
    hochschildBimoduleCoboundary R A M n ∘ₗ MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f =
      MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f ∘ₗ
        hochschildBimoduleCoboundary R B N n := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.comp_apply, hochschildBimoduleCoboundary_eq_sum, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LinearMap.comp_apply (hochschildBimoduleCoface R A M i),
    hochschildBimoduleCoface_comp_mapLinearMap φ f hl hr, LinearMap.comp_apply]

/-- **The Hochschild coboundary commutes with the action of central elements** on the values of
cochains. -/
theorem _root_.TauCeti.hochschildBimoduleCoboundary_smul_of_mem_center [SMulCommClass A Aᵐᵒᵖ M]
    {z : A} (hz : z ∈ Subalgebra.center R A) {n : ℕ} (ψ : (Fin n → A) →ₘₗ[R] M) :
    hochschildBimoduleCoboundary R A M n (z • ψ) = z • hochschildBimoduleCoboundary R A M n ψ := by
  -- Acting by `z` on values is the map of cochains induced by the identity of `A` and by `z • ·`
  -- on `M`. The latter commutes with the left action of `A` on `M`, used by the zeroth coface,
  -- because `z` is central, and with the right action, used by the last coface, because the two
  -- actions commute.
  have h (m : ℕ) (χ : (Fin m → A) →ₘₗ[R] M) :
      MultilinearMap.mapLinearMap (fun _ ↦ (NonUnitalAlgHom.id R A).toLinearMap)
        (DistribSMul.toLinearMap R M z) χ = z • χ :=
    MultilinearMap.ext fun _ ↦ by simp
  simpa only [LinearMap.comp_apply, h] using LinearMap.congr_fun
    (hochschildBimoduleCoboundary_comp_mapLinearMap (NonUnitalAlgHom.id R A)
      (DistribSMul.toLinearMap R M z)
      (fun a x ↦ by simp [smul_smul, Subalgebra.mem_center_iff.1 hz a])
      (fun a x ↦ by simp [smul_comm z]) n) ψ

/-- The maps of cochains send cocycles to cocycles. -/
theorem mapLinearMap_mem_hochschildBimoduleCocycles (φ : A →ₙₐ[R] B)
    (f : N →ₗ[R] M) (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) {n : ℕ}
    {ψ : (Fin n → B) →ₘₗ[R] N} (hψ : ψ ∈ hochschildBimoduleCocycles R B N n) :
    MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f ψ ∈
      hochschildBimoduleCocycles R A M n := by
  rw [mem_hochschildBimoduleCocycles_iff] at hψ ⊢
  rw [← LinearMap.comp_apply,
    hochschildBimoduleCoboundary_comp_mapLinearMap φ f hl hr, LinearMap.comp_apply,
    hψ, map_zero]

/-- The maps of cochains send coboundaries to coboundaries. -/
theorem mapLinearMap_mem_hochschildBimoduleCoboundaries (φ : A →ₙₐ[R] B)
    (f : N →ₗ[R] M) (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) {n : ℕ}
    {ψ : (Fin n → B) →ₘₗ[R] N} (hψ : ψ ∈ hochschildBimoduleCoboundaries R B N n) :
    MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f ψ ∈
      hochschildBimoduleCoboundaries R A M n := by
  cases n with
  | zero =>
    rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at hψ ⊢
    rw [hψ, map_zero]
  | succ n =>
    obtain ⟨χ, rfl⟩ := mem_hochschildBimoduleCoboundaries_succ_iff.1 hψ
    exact mem_hochschildBimoduleCoboundaries_succ_iff.2
      ⟨MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f χ,
      (LinearMap.congr_fun
        (hochschildBimoduleCoboundary_comp_mapLinearMap φ f hl hr n) χ)⟩

end Coboundary

end NonUnitalAlgHom

namespace AlgHom

open TauCeti

/-! ### The morphism of cosimplicial modules and the cochain map -/

section Complex

universe u v w

variable {R : Type u} {A B C : Type v} {M N P : Type w} [CommRing R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] [AddCommGroup M] [Module R M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module B N] [Module Bᵐᵒᵖ N] [IsScalarTower R B N]
  [IsScalarTower R Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N] [AddCommGroup P] [Module R P] [Module C P]
  [Module Cᵐᵒᵖ P] [IsScalarTower R C P] [IsScalarTower R Cᵐᵒᵖ P] [SMulCommClass C Cᵐᵒᵖ P]

/-- The morphism `Y(B, N) ⟶ Y(A, M)` of Hochschild cosimplicial modules induced by an algebra
homomorphism `φ : A →ₐ[R] B` and a linear map `f : N →ₗ[R] M` of the coefficients intertwining the
left actions (`hl`) and the right actions (`hr`) through `φ`; in degree `n` it is
`MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f`. -/
def hochschildBimoduleCosimplicialMap (φ : A →ₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) :
    hochschildBimoduleCosimplicial R B N ⟶ hochschildBimoduleCosimplicial R A M where
  app n := ModuleCat.ofHom (MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f)
  naturality _ _ θ := by
    -- Naturality holds for every morphism of the simplex category once it holds for the cofaces
    -- and codegeneracies, which generate it. For a generator, `change` restates the naturality
    -- square with `Y.map` written as `Y.δ i` or `Y.σ i`, so that
    -- `hochschildBimoduleCosimplicial_δ` and `hochschildBimoduleCosimplicial_σ` apply.
    let app : ∀ n, (hochschildBimoduleCosimplicial R B N).obj n ⟶
        (hochschildBimoduleCosimplicial R A M).obj n :=
      fun n ↦ ModuleCat.ofHom (MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f)
    refine (SimplexCategory.morphismProperty_eq_top (MorphismProperty.naturalityProperty app)
      (fun {n} i ↦ ?_) (fun {n} i ↦ ?_)).symm.le θ trivial
    · change (hochschildBimoduleCosimplicial R B N).δ i ≫
          ModuleCat.ofHom (MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f) =
        ModuleCat.ofHom (MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f) ≫
          (hochschildBimoduleCosimplicial R A M).δ i
      rw [hochschildBimoduleCosimplicial_δ, hochschildBimoduleCosimplicial_δ]
      exact ModuleCat.hom_ext
        (NonUnitalAlgHom.hochschildBimoduleCoface_comp_mapLinearMap
          φ.toNonUnitalAlgHom f hl hr n i).symm
    · change (hochschildBimoduleCosimplicial R B N).σ i ≫
          ModuleCat.ofHom (MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f) =
        ModuleCat.ofHom (MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f) ≫
          (hochschildBimoduleCosimplicial R A M).σ i
      rw [hochschildBimoduleCosimplicial_σ, hochschildBimoduleCosimplicial_σ]
      exact ModuleCat.hom_ext
        (AlgHom.hochschildBimoduleCodegeneracy_comp_mapLinearMap φ f n i).symm

/-- In degree `n`, the morphism of cosimplicial modules is the map of cochains. -/
@[simp]
theorem hochschildBimoduleCosimplicialMap_app (φ : A →ₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (n : ℕ) :
    (hochschildBimoduleCosimplicialMap φ f hl hr).app (SimplexCategory.mk n) =
      ModuleCat.ofHom (MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f) :=
  (rfl)

/-- The identities induce the identity morphism of cosimplicial modules. The intertwining
hypotheses are arguments, so that any proof of them can be used. -/
@[simp]
theorem hochschildBimoduleCosimplicialMap_id
    (hl : ∀ (a : A) (x : M), (LinearMap.id : M →ₗ[R] M) (AlgHom.id R A a • x) = a • x)
    (hr : ∀ (a : A) (x : M), (LinearMap.id : M →ₗ[R] M) (op (AlgHom.id R A a) • x) = op a • x) :
    hochschildBimoduleCosimplicialMap (AlgHom.id R A) LinearMap.id hl hr =
      𝟙 (hochschildBimoduleCosimplicial R A M) :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext MultilinearMap.mapLinearMap_id

/-- The morphisms of cosimplicial modules compose, contravariantly in the algebra. The
intertwining hypotheses `hl` and `hr` of the composite are arguments, so that any proof of them
can be used. -/
theorem hochschildBimoduleCosimplicialMap_comp (χ : B →ₐ[R] C) (φ : A →ₐ[R] B) (f : N →ₗ[R] M)
    (g : P →ₗ[R] N) (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hlg : ∀ (b : B) (y : P), g (χ b • y) = b • g y)
    (hrg : ∀ (b : B) (y : P), g (op (χ b) • y) = op b • g y)
    (hl : ∀ (a : A) (y : P), (f ∘ₗ g) (χ.comp φ a • y) = a • (f ∘ₗ g) y)
    (hr : ∀ (a : A) (y : P), (f ∘ₗ g) (op (χ.comp φ a) • y) = op a • (f ∘ₗ g) y) :
    hochschildBimoduleCosimplicialMap (χ.comp φ) (f ∘ₗ g) hl hr =
      hochschildBimoduleCosimplicialMap χ g hlg hrg ≫
        hochschildBimoduleCosimplicialMap φ f hlf hrf :=
  NatTrans.ext <| funext fun _ ↦
    ModuleCat.hom_ext
      (MultilinearMap.mapLinearMap_comp (fun _ ↦ χ.toLinearMap)
        (fun _ ↦ φ.toLinearMap) f g)

end Complex

end AlgHom

namespace NonUnitalAlgHom

open TauCeti

/-! ### Intertwining identities for composites, sums and scalar multiples

The cochain and cohomology maps take the two intertwining identities as arguments. The composite,
sum and scalar multiple of coefficient maps satisfy them whenever their factors or summands do,
and these lemmas supply those proofs to both the cochain-map and the cohomology-map laws. -/

section Intertwining

variable {R A B C M N P : Type*} [CommSemiring R] [Semiring A] [Module R A] [Semiring B]
  [Module R B] [Semiring C] [Module R C] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]

section LeftActions

variable [Module A M] [Module B N] [Module C P]

/-- The composite `f ∘ₗ g` of coefficient maps intertwines the left actions through the composite
`χ.comp φ` of nonunital algebra homomorphisms. -/
theorem comp_intertwines_smul (χ : B →ₙₐ[R] C) (φ : A →ₙₐ[R] B) (f : N →ₗ[R] M) (g : P →ₗ[R] N)
    (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hlg : ∀ (b : B) (y : P), g (χ b • y) = b • g y) (a : A) (y : P) :
    (f ∘ₗ g) (χ.comp φ a • y) = a • (f ∘ₗ g) y := by
  simp only [LinearMap.comp_apply, NonUnitalAlgHom.comp_apply, hlg, hlf]

/-- The sum of two coefficient maps intertwines the left actions when both summands do. -/
theorem add_intertwines_smul (φ : A →ₙₐ[R] B) (f g : N →ₗ[R] M)
    (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hlg : ∀ (a : A) (x : N), g (φ a • x) = a • g x) (a : A) (x : N) :
    (f + g) (φ a • x) = a • (f + g) x := by
  simp only [LinearMap.add_apply, hlf, hlg, smul_add]

section LeftScalars

variable [SMulCommClass R A M]

/-- A scalar multiple of a coefficient map intertwines the left actions when the map does. -/
theorem smul_intertwines_smul (φ : A →ₙₐ[R] B) (c : R) (f : N →ₗ[R] M)
    (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x) (a : A) (x : N) :
    (c • f) (φ a • x) = a • (c • f) x := by
  simp only [LinearMap.smul_apply, hlf, smul_comm c a]

end LeftScalars

end LeftActions

section RightActions

variable [Module Aᵐᵒᵖ M] [Module Bᵐᵒᵖ N] [Module Cᵐᵒᵖ P]

/-- The composite `f ∘ₗ g` of coefficient maps intertwines the right actions through the composite
`χ.comp φ` of nonunital algebra homomorphisms. -/
theorem comp_intertwines_op_smul (χ : B →ₙₐ[R] C) (φ : A →ₙₐ[R] B) (f : N →ₗ[R] M) (g : P →ₗ[R] N)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hrg : ∀ (b : B) (y : P), g (op (χ b) • y) = op b • g y) (a : A) (y : P) :
    (f ∘ₗ g) (op (χ.comp φ a) • y) = op a • (f ∘ₗ g) y := by
  simp only [LinearMap.comp_apply, NonUnitalAlgHom.comp_apply, hrg, hrf]

/-- The sum of two coefficient maps intertwines the right actions when both summands do. -/
theorem add_intertwines_op_smul (φ : A →ₙₐ[R] B) (f g : N →ₗ[R] M)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hrg : ∀ (a : A) (x : N), g (op (φ a) • x) = op a • g x) (a : A) (x : N) :
    (f + g) (op (φ a) • x) = op a • (f + g) x := by
  simp only [LinearMap.add_apply, hrf, hrg, smul_add]

section RightScalars

variable [SMulCommClass R Aᵐᵒᵖ M]

/-- A scalar multiple of a coefficient map intertwines the right actions when the map does. -/
theorem smul_intertwines_op_smul (φ : A →ₙₐ[R] B) (c : R) (f : N →ₗ[R] M)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (a : A) (x : N) :
    (c • f) (op (φ a) • x) = op a • (c • f) x := by
  simp only [LinearMap.smul_apply, hrf, smul_comm c (op a)]

end RightScalars

end RightActions

end Intertwining

section Complex

universe u v w

variable {R : Type u} {A B C : Type v} {M N P : Type w} [CommRing R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] [AddCommGroup M] [Module R M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module B N] [Module Bᵐᵒᵖ N] [IsScalarTower R B N]
  [IsScalarTower R Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N] [AddCommGroup P] [Module R P] [Module C P]
  [Module Cᵐᵒᵖ P] [IsScalarTower R C P] [IsScalarTower R Cᵐᵒᵖ P] [SMulCommClass C Cᵐᵒᵖ P]

/-- The cochain map `C^•(B, N) ⟶ C^•(A, M)` of Hochschild cochain complexes induced by
a nonunital algebra homomorphism `φ : A →ₙₐ[R] B` and a linear map
`f : N →ₗ[R] M` of the coefficients intertwining the left actions (`hl`) and the right actions
(`hr`) through `φ`. In degree `n`, it is the map
`MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f` under the standard identification of the
complex term with `n`-cochains. -/
def hochschildBimoduleCochainComplexMap (φ : A →ₙₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) :
    hochschildBimoduleCochainComplex R B N ⟶ hochschildBimoduleCochainComplex R A M where
  f n := (hochschildBimoduleCochainComplexXIso R B N n).hom ≫
    ModuleCat.ofHom (MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f) ≫
      (hochschildBimoduleCochainComplexXIso R A M n).inv
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    apply (cancel_mono (hochschildBimoduleCochainComplexXIso R A M (i + 1)).hom).1
    simp only [Category.assoc]
    rw [hochschildBimoduleCochainComplex_d R A M i]
    simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hochschildBimoduleCochainComplex_d_assoc R B N i]
    exact congrArg ((hochschildBimoduleCochainComplexXIso R B N i).hom ≫ ·)
      (ModuleCat.hom_ext
        (hochschildBimoduleCoboundary_comp_mapLinearMap φ f hl hr i))

/-- Under the identifications `hochschildBimoduleCochainComplexXIso`, the cochain map is the map
of cochains in each degree. -/
@[reassoc, elementwise]
theorem hochschildBimoduleCochainComplexMap_f (φ : A →ₙₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (n : ℕ) :
    (hochschildBimoduleCochainComplexMap φ f hl hr).f n ≫
        (hochschildBimoduleCochainComplexXIso R A M n).hom =
      (hochschildBimoduleCochainComplexXIso R B N n).hom ≫
        ModuleCat.ofHom (MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f) := by
  simp only [hochschildBimoduleCochainComplexMap, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- For a unital algebra homomorphism, the cochain map constructed directly from the Hochschild
coboundary is the map obtained from the corresponding morphism of cosimplicial modules, under the
identification `hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex`. -/
theorem _root_.AlgHom.alternatingCofaceMapComplex_map_hochschildBimoduleCosimplicialMap
    (φ : A →ₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) :
    (AlgebraicTopology.alternatingCofaceMapComplex _).map
        (φ.hochschildBimoduleCosimplicialMap f hl hr) =
      (hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex R B N).inv ≫
        φ.toNonUnitalAlgHom.hochschildBimoduleCochainComplexMap f hl hr ≫
          (hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex R A M).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  simp only [HomologicalComplex.comp_f,
    hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex_inv_f,
    hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex_hom_f,
    AlgebraicTopology.alternatingCofaceMapComplex_map,
    AlgebraicTopology.AlternatingCofaceMapComplex.map,
    AlgHom.hochschildBimoduleCosimplicialMap_app]
  exact (Iso.eq_inv_comp (hochschildBimoduleCochainComplexXIso R B N n)).2
    (hochschildBimoduleCochainComplexMap_f φ.toNonUnitalAlgHom f hl hr n).symm

/-- Under the identifications `hochschildBimoduleCochainComplexXIso`, the cochain map induced by a
homomorphism `f` of `A`-bimodules is postcomposition with `f` in each degree. -/
theorem hochschildBimoduleCochainComplexMap_id_f {M' : Type w} [AddCommGroup M'] [Module R M']
    [Module A M'] [Module Aᵐᵒᵖ M'] [IsScalarTower R A M'] [IsScalarTower R Aᵐᵒᵖ M']
    [SMulCommClass A Aᵐᵒᵖ M'] (f : M →ₗ[R] M') (hl : ∀ (a : A) (x : M), f (a • x) = a • f x)
    (hr : ∀ (a : A) (x : M), f (op a • x) = op a • f x) (n : ℕ) :
    (hochschildBimoduleCochainComplexMap (NonUnitalAlgHom.id R A) f hl hr).f n ≫
        (hochschildBimoduleCochainComplexXIso R A M' n).hom =
      (hochschildBimoduleCochainComplexXIso R A M n).hom ≫
        ModuleCat.ofHom (f.compMultilinearMapₗ R) :=
  (hochschildBimoduleCochainComplexMap_f (NonUnitalAlgHom.id R A) f hl hr n).trans <| by
    rw [NonUnitalAlgHom.toLinearMap_id,
      MultilinearMap.mapLinearMap_id_eq_compMultilinearMapₗ]

/-- The identity nonunital algebra homomorphism and identity coefficient map induce the identity
cochain map. -/
@[simp]
theorem hochschildBimoduleCochainComplexMap_id :
    hochschildBimoduleCochainComplexMap (NonUnitalAlgHom.id R A)
        (LinearMap.id : M →ₗ[R] M) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) =
      𝟙 (hochschildBimoduleCochainComplex R A M) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (cancel_mono (hochschildBimoduleCochainComplexXIso R A M n).hom).1
  rw [hochschildBimoduleCochainComplexMap_f]
  rw [NonUnitalAlgHom.toLinearMap_id, MultilinearMap.mapLinearMap_id,
    ModuleCat.ofHom_id, Category.comp_id, HomologicalComplex.id_f, Category.id_comp]

/-- The cochain maps compose, contravariantly in the algebra. Compatibility of the composite is
derived from compatibility of its two factors. -/
theorem hochschildBimoduleCochainComplexMap_comp (χ : B →ₙₐ[R] C) (φ : A →ₙₐ[R] B)
    (f : N →ₗ[R] M) (g : P →ₗ[R] N) (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hlg : ∀ (b : B) (y : P), g (χ b • y) = b • g y)
    (hrg : ∀ (b : B) (y : P), g (op (χ b) • y) = op b • g y) :
    hochschildBimoduleCochainComplexMap (χ.comp φ) (f ∘ₗ g)
        (comp_intertwines_smul χ φ f g hlf hlg)
        (comp_intertwines_op_smul χ φ f g hrf hrg) =
      hochschildBimoduleCochainComplexMap χ g hlg hrg ≫
        hochschildBimoduleCochainComplexMap φ f hlf hrf := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (cancel_mono (hochschildBimoduleCochainComplexXIso R A M n).hom).1
  rw [hochschildBimoduleCochainComplexMap_f, HomologicalComplex.comp_f, Category.assoc,
    hochschildBimoduleCochainComplexMap_f]
  rw [← Category.assoc, hochschildBimoduleCochainComplexMap_f, Category.assoc]
  refine congrArg ((hochschildBimoduleCochainComplexXIso R C P n).hom ≫ ·)
    (ModuleCat.hom_ext ?_)
  rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom]
  rw [NonUnitalAlgHom.toLinearMap_comp]
  exact MultilinearMap.mapLinearMap_comp (fun _ ↦ χ.toLinearMap)
    (fun _ ↦ φ.toLinearMap) f g

/-- A commuting square `f ∘ g = f' ∘ g'` of coefficient maps, over the same algebra homomorphisms
`χ` and `φ`, induces a commuting square of cochain maps. -/
theorem hochschildBimoduleCochainComplexMap_comm {N' : Type w} [AddCommGroup N'] [Module R N']
    [Module B N'] [Module Bᵐᵒᵖ N'] [IsScalarTower R B N'] [IsScalarTower R Bᵐᵒᵖ N']
    [SMulCommClass B Bᵐᵒᵖ N'] (χ : B →ₙₐ[R] C) (φ : A →ₙₐ[R] B) {f : N →ₗ[R] M} {g : P →ₗ[R] N}
    {f' : N' →ₗ[R] M} {g' : P →ₗ[R] N'} (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hlg : ∀ (b : B) (y : P), g (χ b • y) = b • g y)
    (hrg : ∀ (b : B) (y : P), g (op (χ b) • y) = op b • g y)
    (hlf' : ∀ (a : A) (x : N'), f' (φ a • x) = a • f' x)
    (hrf' : ∀ (a : A) (x : N'), f' (op (φ a) • x) = op a • f' x)
    (hlg' : ∀ (b : B) (y : P), g' (χ b • y) = b • g' y)
    (hrg' : ∀ (b : B) (y : P), g' (op (χ b) • y) = op b • g' y) (h : f ∘ₗ g = f' ∘ₗ g') :
    hochschildBimoduleCochainComplexMap χ g hlg hrg ≫
        hochschildBimoduleCochainComplexMap φ f hlf hrf =
      hochschildBimoduleCochainComplexMap χ g' hlg' hrg' ≫
        hochschildBimoduleCochainComplexMap φ f' hlf' hrf' := by
  rw [← hochschildBimoduleCochainComplexMap_comp χ φ f g hlf hrf hlg hrg,
    ← hochschildBimoduleCochainComplexMap_comp χ φ f' g' hlf' hrf' hlg' hrg']
  -- Both composites are the map induced by `f ∘ g = f' ∘ g'`; `congr` closes this with `h`.
  congr 1

/-- The cochain map is additive in the coefficient map. -/
theorem hochschildBimoduleCochainComplexMap_add (φ : A →ₙₐ[R] B) (f g : N →ₗ[R] M)
    (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hlg : ∀ (a : A) (x : N), g (φ a • x) = a • g x)
    (hrg : ∀ (a : A) (x : N), g (op (φ a) • x) = op a • g x) :
    hochschildBimoduleCochainComplexMap φ (f + g)
        (add_intertwines_smul φ f g hlf hlg) (add_intertwines_op_smul φ f g hrf hrg) =
      hochschildBimoduleCochainComplexMap φ f hlf hrf +
        hochschildBimoduleCochainComplexMap φ g hlg hrg :=
  HomologicalComplex.hom_ext _ _ fun n ↦ by
    rw [← cancel_mono (hochschildBimoduleCochainComplexXIso R A M n).hom,
      HomologicalComplex.add_f_apply, Preadditive.add_comp, hochschildBimoduleCochainComplexMap_f,
      hochschildBimoduleCochainComplexMap_f, hochschildBimoduleCochainComplexMap_f,
      ← Preadditive.comp_add]
    refine congrArg _ (ModuleCat.hom_ext ?_)
    rw [ModuleCat.hom_add, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    exact MultilinearMap.mapLinearMap_add (fun _ ↦ φ.toLinearMap) f g

/-- The cochain map is `R`-linear in the coefficient map. -/
theorem hochschildBimoduleCochainComplexMap_smul (φ : A →ₙₐ[R] B) (c : R) (f : N →ₗ[R] M)
    (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) :
    hochschildBimoduleCochainComplexMap φ (c • f)
        (smul_intertwines_smul φ c f hlf) (smul_intertwines_op_smul φ c f hrf) =
      c • hochschildBimoduleCochainComplexMap φ f hlf hrf :=
  HomologicalComplex.hom_ext _ _ fun n ↦ by
    rw [← cancel_mono (hochschildBimoduleCochainComplexXIso R A M n).hom,
      HomologicalComplex.smul_f_apply, Linear.smul_comp, hochschildBimoduleCochainComplexMap_f,
      hochschildBimoduleCochainComplexMap_f, ← Linear.comp_smul]
    refine congrArg _ (ModuleCat.hom_ext ?_)
    rw [ModuleCat.hom_smul, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    exact MultilinearMap.mapLinearMap_smul (fun _ ↦ φ.toLinearMap) c f

end Complex

end NonUnitalAlgHom

/-! ### Coefficient maps over the enveloping algebra -/

namespace LinearMap

open TauCeti

section Enveloping

open scoped TensorProduct

universe u v w

-- The action `(a ⊗ op b) • m = a • op b • m` of the enveloping algebra on a bimodule.
attribute [local instance 10] TensorProduct.Algebra.module
attribute [local instance] Algebra.TensorProduct.isScalarTower_module

variable {k : Type u} {A : Type v} {M N : Type w} [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M]
  [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module A N]
  [Module Aᵐᵒᵖ N] [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]

/-- The map of Hochschild cochain complexes induced by a homomorphism of `A`-bimodules, given as a
linear map over the enveloping algebra. -/
def hochschildBimoduleCochainComplexMap (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) :
    hochschildBimoduleCochainComplex k A M ⟶ hochschildBimoduleCochainComplex k A N :=
  (NonUnitalAlgHom.id k A).hochschildBimoduleCochainComplexMap (f.restrictScalars k)
    f.map_smul_left_of_tensorProductAlgebraModule
    fun a ↦ f.map_smul_right_of_tensorProductAlgebraModule (op a)

/-- In each degree, the map of cochain complexes induced by a homomorphism `f` of bimodules is
postcomposition with `f`. -/
@[reassoc, elementwise]
theorem hochschildBimoduleCochainComplexMap_f (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) (n : ℕ) :
    (hochschildBimoduleCochainComplexMap f).f n ≫
        (hochschildBimoduleCochainComplexXIso k A N n).hom =
      (hochschildBimoduleCochainComplexXIso k A M n).hom ≫
        ModuleCat.ofHom ((f.restrictScalars k).compMultilinearMapₗ k) :=
  NonUnitalAlgHom.hochschildBimoduleCochainComplexMap_id_f _ _ _ n

/-- The identity of a bimodule induces the identity cochain map. -/
@[simp]
theorem hochschildBimoduleCochainComplexMap_id :
    hochschildBimoduleCochainComplexMap (LinearMap.id : M →ₗ[A ⊗[k] Aᵐᵒᵖ] M) =
      𝟙 (hochschildBimoduleCochainComplex k A M) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [← cancel_mono (hochschildBimoduleCochainComplexXIso k A M n).hom]
  ext x v
  simp [hochschildBimoduleCochainComplexMap_f_apply]

/-- The cochain map induced by a composite of homomorphisms of bimodules is the composite of the
induced cochain maps. -/
theorem hochschildBimoduleCochainComplexMap_comp {P : Type w} [AddCommGroup P] [Module k P]
    [Module A P] [Module Aᵐᵒᵖ P] [IsScalarTower k A P] [IsScalarTower k Aᵐᵒᵖ P]
    [SMulCommClass A Aᵐᵒᵖ P] (g : N →ₗ[A ⊗[k] Aᵐᵒᵖ] P) (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) :
    hochschildBimoduleCochainComplexMap (g ∘ₗ f) =
      hochschildBimoduleCochainComplexMap f ≫ hochschildBimoduleCochainComplexMap g := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [← cancel_mono (hochschildBimoduleCochainComplexXIso k A P n).hom]
  ext x v
  simp [hochschildBimoduleCochainComplexMap_f_apply]

end Enveloping

end LinearMap

/-! ### The map on Hochschild cohomology -/

namespace NonUnitalAlgHom

open TauCeti

section Cohomology

universe u v w

variable {R : Type u} {A B C : Type v} {M N P : Type w} [CommRing R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] [AddCommGroup M] [Module R M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module B N] [Module Bᵐᵒᵖ N] [IsScalarTower R B N]
  [IsScalarTower R Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N] [AddCommGroup P] [Module R P] [Module C P]
  [Module Cᵐᵒᵖ P] [IsScalarTower R C P] [IsScalarTower R Cᵐᵒᵖ P] [SMulCommClass C Cᵐᵒᵖ P]

/-- The map `HHⁿ(B, N) → HHⁿ(A, M)` on Hochschild cohomology induced by a nonunital algebra
homomorphism `φ : A →ₙₐ[R] B` and a linear map `f : N →ₗ[R] M` of the coefficients intertwining
the left actions (`hl`) and the right actions (`hr`) through `φ`. -/
def hochschildBimoduleCohomologyMap (φ : A →ₙₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (n : ℕ) :
    hochschildBimoduleCohomology R B N n →ₗ[R] hochschildBimoduleCohomology R A M n :=
  (HomologicalComplex.homologyMap (hochschildBimoduleCochainComplexMap φ f hl hr) n).hom

/-- The map on Hochschild cohomology is the underlying linear map of the homology map of the
cochain map. -/
theorem hochschildBimoduleCohomologyMap_def (φ : A →ₙₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (n : ℕ) :
    hochschildBimoduleCohomologyMap φ f hl hr n =
      (HomologicalComplex.homologyMap (hochschildBimoduleCochainComplexMap φ f hl hr) n).hom :=
  (rfl)

/-- The map on Hochschild cohomology sends the class of a cocycle `ψ` to the class of the cocycle
`f ∘ ψ ∘ (φ × ⋯ × φ)`. -/
@[simp]
theorem hochschildBimoduleCohomologyMap_mk (φ : A →ₙₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) {n : ℕ}
    (ψ : hochschildBimoduleCocycles R B N n) :
    hochschildBimoduleCohomologyMap φ f hl hr n (hochschildBimoduleCohomology.mk R B N n ψ) =
      hochschildBimoduleCohomology.mk R A M n
        ⟨MultilinearMap.mapLinearMap (fun _ ↦ φ.toLinearMap) f ψ,
          mapLinearMap_mem_hochschildBimoduleCocycles
            φ f hl hr ψ.property⟩ := by
  -- Represent the class of `ψ` by a cycle of the cochain complex; the homology map sends its class
  -- to the class of its image, whose underlying cochain is the image of `ψ`.
  let z := (hochschildBimoduleCochainComplex R B N).moduleCatCyclesMk
    ((hochschildBimoduleCochainComplexXIso R B N n).inv ψ.val) (n + 1) (CochainComplex.next ℕ n)
    (by rw [hochschildBimoduleCochainComplex_d_eq_zero_iff, Iso.inv_hom_id_apply]; exact ψ.property)
  have hz : (hochschildBimoduleCochainComplexXIso R B N n).hom
      ((hochschildBimoduleCochainComplex R B N).iCycles n z) = ψ := by
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, Iso.inv_hom_id_apply]
  rw [hochschildBimoduleCohomology.mk_eq_homologyπ R B N ψ z hz,
    hochschildBimoduleCohomologyMap_def, HomologicalComplex.moduleCat_homologyMap_homologyπ]
  refine (hochschildBimoduleCohomology.mk_eq_homologyπ R A M _ _ ?_).symm
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    hochschildBimoduleCochainComplexMap_f_apply, hz]

/-- The identities induce the identity on Hochschild cohomology. -/
@[simp]
theorem hochschildBimoduleCohomologyMap_id (n : ℕ) :
    hochschildBimoduleCohomologyMap (NonUnitalAlgHom.id R A)
        (LinearMap.id : M →ₗ[R] M) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) n =
      LinearMap.id := by
  rw [hochschildBimoduleCohomologyMap_def, hochschildBimoduleCochainComplexMap_id,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_id]

/-- The maps on Hochschild cohomology compose, contravariantly in the algebra. -/
theorem hochschildBimoduleCohomologyMap_comp (χ : B →ₙₐ[R] C) (φ : A →ₙₐ[R] B) (f : N →ₗ[R] M)
    (g : P →ₗ[R] N) (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hlg : ∀ (b : B) (y : P), g (χ b • y) = b • g y)
    (hrg : ∀ (b : B) (y : P), g (op (χ b) • y) = op b • g y) (n : ℕ) :
    hochschildBimoduleCohomologyMap (χ.comp φ) (f ∘ₗ g)
        (comp_intertwines_smul χ φ f g hlf hlg)
        (comp_intertwines_op_smul χ φ f g hrf hrg) n =
      hochschildBimoduleCohomologyMap φ f hlf hrf n ∘ₗ
        hochschildBimoduleCohomologyMap χ g hlg hrg n := by
  simp only [hochschildBimoduleCohomologyMap_def,
    hochschildBimoduleCochainComplexMap_comp χ φ f g hlf hrf hlg hrg,
    HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]

/-- The map on Hochschild cohomology is additive in the coefficient map. -/
theorem hochschildBimoduleCohomologyMap_add (φ : A →ₙₐ[R] B) (f g : N →ₗ[R] M)
    (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hlg : ∀ (a : A) (x : N), g (φ a • x) = a • g x)
    (hrg : ∀ (a : A) (x : N), g (op (φ a) • x) = op a • g x) (n : ℕ) :
    hochschildBimoduleCohomologyMap φ (f + g)
        (add_intertwines_smul φ f g hlf hlg) (add_intertwines_op_smul φ f g hrf hrg) n =
      hochschildBimoduleCohomologyMap φ f hlf hrf n +
        hochschildBimoduleCohomologyMap φ g hlg hrg n := by
  simp only [hochschildBimoduleCohomologyMap_def,
    hochschildBimoduleCochainComplexMap_add φ f g hlf hrf hlg hrg,
    HomologicalComplex.homologyMap_add, ModuleCat.hom_add]

/-- The map on Hochschild cohomology is `R`-linear in the coefficient map. -/
theorem hochschildBimoduleCohomologyMap_smul (φ : A →ₙₐ[R] B) (c : R) (f : N →ₗ[R] M)
    (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (n : ℕ) :
    hochschildBimoduleCohomologyMap φ (c • f)
        (smul_intertwines_smul φ c f hlf) (smul_intertwines_op_smul φ c f hrf) n =
      c • hochschildBimoduleCohomologyMap φ f hlf hrf n := by
  simp only [hochschildBimoduleCohomologyMap_def,
    hochschildBimoduleCochainComplexMap_smul φ c f hlf hrf,
    HomologicalComplex.homologyMap_smul, ModuleCat.hom_smul]

end Cohomology

end NonUnitalAlgHom

namespace LinearMap

open TauCeti

section Cocycles

open scoped TensorProduct

-- The action `(a ⊗ op b) • m = a • op b • m` of the enveloping algebra on a bimodule.
attribute [local instance 10] TensorProduct.Algebra.module
attribute [local instance] Algebra.TensorProduct.isScalarTower_module

variable {k A M N : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- The cochain attached to `ψ`, a linear map `f` and the identity of `A` is `f ∘ ψ`. -/
private theorem mapLinearMap_nonUnitalAlgHom_id_apply (f : M →ₗ[k] N) {n : ℕ}
    (ψ : (Fin n → A) →ₘₗ[k] M) :
    MultilinearMap.mapLinearMap (fun _ ↦ (NonUnitalAlgHom.id k A).toLinearMap) f ψ =
      f.compMultilinearMap ψ := by
  rw [NonUnitalAlgHom.toLinearMap_id, MultilinearMap.mapLinearMap_id_eq_compMultilinearMapₗ,
    compMultilinearMapₗ_apply]

variable [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [Module A N] [Module Aᵐᵒᵖ N] [IsScalarTower k A N]
  [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]

/-- Postcomposition with a homomorphism of bimodules preserves Hochschild cocycles. -/
theorem compMultilinearMap_mem_hochschildBimoduleCocycles (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) {n : ℕ}
    {ψ : (Fin n → A) →ₘₗ[k] M} (hψ : ψ ∈ hochschildBimoduleCocycles k A M n) :
    (f.restrictScalars k).compMultilinearMap ψ ∈ hochschildBimoduleCocycles k A N n := by
  rw [← mapLinearMap_nonUnitalAlgHom_id_apply]
  exact NonUnitalAlgHom.mapLinearMap_mem_hochschildBimoduleCocycles (NonUnitalAlgHom.id k A)
    (f.restrictScalars k) f.map_smul_left_of_tensorProductAlgebraModule
    (fun a ↦ f.map_smul_right_of_tensorProductAlgebraModule (op a)) hψ

end Cocycles

section Cohomology

open scoped TensorProduct

universe u v w

-- The action `(a ⊗ op b) • m = a • op b • m` of the enveloping algebra on a bimodule.
attribute [local instance 10] TensorProduct.Algebra.module
attribute [local instance] Algebra.TensorProduct.isScalarTower_module

variable {k : Type u} {A : Type v} {M N P : Type w} [CommRing k] [Semiring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M]
  [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module A N]
  [Module Aᵐᵒᵖ N] [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]
  [AddCommGroup P] [Module k P] [Module A P] [Module Aᵐᵒᵖ P] [IsScalarTower k A P]
  [IsScalarTower k Aᵐᵒᵖ P] [SMulCommClass A Aᵐᵒᵖ P]

/-- The map `HHⁿ(A, M) → HHⁿ(A, N)` on Hochschild cohomology induced by a homomorphism of
`A`-bimodules, given as a linear map over the enveloping algebra. -/
def hochschildBimoduleCohomologyMap (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) (n : ℕ) :
    hochschildBimoduleCohomology k A M n →ₗ[k] hochschildBimoduleCohomology k A N n :=
  (HomologicalComplex.homologyMap (hochschildBimoduleCochainComplexMap f) n).hom

/-- The map on Hochschild cohomology is the underlying linear map of the homology map of the
cochain map. -/
theorem hochschildBimoduleCohomologyMap_def (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) (n : ℕ) :
    hochschildBimoduleCohomologyMap f n =
      (HomologicalComplex.homologyMap (hochschildBimoduleCochainComplexMap f) n).hom :=
  (rfl)

/-- The map on Hochschild cohomology induced by a homomorphism `f` of bimodules is the one induced
by the identity of `A` and the `k`-linear map underlying `f`. -/
theorem hochschildBimoduleCohomologyMap_eq_nonUnitalAlgHom (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) (n : ℕ) :
    hochschildBimoduleCohomologyMap f n =
      (NonUnitalAlgHom.id k A).hochschildBimoduleCohomologyMap (f.restrictScalars k)
        f.map_smul_left_of_tensorProductAlgebraModule
        (fun a ↦ f.map_smul_right_of_tensorProductAlgebraModule (op a)) n :=
  (rfl)

/-- The map on Hochschild cohomology induced by a homomorphism `f` of bimodules sends the class of
a cocycle `ψ` to the class of `f ∘ ψ`. -/
@[simp]
theorem hochschildBimoduleCohomologyMap_mk (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) {n : ℕ}
    (ψ : hochschildBimoduleCocycles k A M n) :
    hochschildBimoduleCohomologyMap f n (hochschildBimoduleCohomology.mk k A M n ψ) =
      hochschildBimoduleCohomology.mk k A N n ⟨(f.restrictScalars k).compMultilinearMap ψ.val,
        compMultilinearMap_mem_hochschildBimoduleCocycles f ψ.property⟩ :=
  (LinearMap.congr_fun (hochschildBimoduleCohomologyMap_eq_nonUnitalAlgHom f n) _).trans <|
    (NonUnitalAlgHom.hochschildBimoduleCohomologyMap_mk ..).trans <| congrArg _ <| Subtype.ext <|
      mapLinearMap_nonUnitalAlgHom_id_apply (f.restrictScalars k) ψ.val

/-- The identity of a bimodule induces the identity on Hochschild cohomology. -/
@[simp]
theorem hochschildBimoduleCohomologyMap_id (n : ℕ) :
    hochschildBimoduleCohomologyMap (LinearMap.id : M →ₗ[A ⊗[k] Aᵐᵒᵖ] M) n = LinearMap.id := by
  rw [hochschildBimoduleCohomologyMap_def, hochschildBimoduleCochainComplexMap_id,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_id]

/-- The maps on Hochschild cohomology induced by homomorphisms of bimodules compose. -/
theorem hochschildBimoduleCohomologyMap_comp (g : N →ₗ[A ⊗[k] Aᵐᵒᵖ] P)
    (f : M →ₗ[A ⊗[k] Aᵐᵒᵖ] N) (n : ℕ) :
    hochschildBimoduleCohomologyMap (g ∘ₗ f) n =
      hochschildBimoduleCohomologyMap g n ∘ₗ hochschildBimoduleCohomologyMap f n := by
  rw [hochschildBimoduleCohomologyMap_def, hochschildBimoduleCochainComplexMap_comp,
    HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, hochschildBimoduleCohomologyMap_def,
    hochschildBimoduleCohomologyMap_def]

end Cohomology

end LinearMap

namespace AlgEquiv

open TauCeti

/-! ### Isomorphisms of algebras and bimodules -/

section Intertwining

variable {R A B M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- If a linear isomorphism `f` of the coefficients intertwines the left actions through an
isomorphism `e` of algebras, then `f` intertwines them through `e⁻¹`, in the form used by
`NonUnitalAlgHom.hochschildBimoduleCohomologyMap`. -/
theorem symm_intertwines_smul [Module A M] [Module B N] (e : A ≃ₐ[R] B) (f : M ≃ₗ[R] N)
    (hl : ∀ (a : A) (x : M), f (a • x) = e a • f x) (b : B) (x : M) :
    f.toLinearMap (e.symm.toAlgHom.toNonUnitalAlgHom b • x) = b • f.toLinearMap x := by
  simp [hl]

/-- If a linear isomorphism `f` of the coefficients intertwines the right actions through an
isomorphism `e` of algebras, then `f` intertwines them through `e⁻¹`, in the form used by
`NonUnitalAlgHom.hochschildBimoduleCohomologyMap`. -/
theorem symm_intertwines_op_smul [Module Aᵐᵒᵖ M] [Module Bᵐᵒᵖ N] (e : A ≃ₐ[R] B) (f : M ≃ₗ[R] N)
    (hr : ∀ (a : A) (x : M), f (MulOpposite.op a • x) = MulOpposite.op (e a) • f x) (b : B)
    (x : M) :
    f.toLinearMap (MulOpposite.op (e.symm.toAlgHom.toNonUnitalAlgHom b) • x) =
      MulOpposite.op b • f.toLinearMap x := by
  simp [hr]

/-- If `f` intertwines the left actions through `e`, then `f⁻¹` intertwines them through `e⁻¹`. -/
theorem symm_apply_smul_of_intertwines [Module A M] [Module B N] (e : A ≃ₐ[R] B) (f : M ≃ₗ[R] N)
    (hl : ∀ (a : A) (x : M), f (a • x) = e a • f x) (b : B) (y : N) :
    f.symm (b • y) = e.symm b • f.symm y := by
  rw [LinearEquiv.symm_apply_eq, hl, apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- If `f` intertwines the right actions through `e`, then `f⁻¹` intertwines them through `e⁻¹`. -/
theorem symm_apply_op_smul_of_intertwines [Module Aᵐᵒᵖ M] [Module Bᵐᵒᵖ N] (e : A ≃ₐ[R] B)
    (f : M ≃ₗ[R] N)
    (hr : ∀ (a : A) (x : M), f (MulOpposite.op a • x) = MulOpposite.op (e a) • f x) (b : B)
    (y : N) :
    f.symm (MulOpposite.op b • y) = MulOpposite.op (e.symm b) • f.symm y := by
  rw [LinearEquiv.symm_apply_eq, hr, apply_symm_apply, LinearEquiv.apply_symm_apply]

end Intertwining

section Equiv

universe u v w

variable {R : Type u} {A B : Type v} {M N : Type w} [CommRing R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [AddCommGroup M] [Module R M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module B N] [Module Bᵐᵒᵖ N] [IsScalarTower R B N]
  [IsScalarTower R Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]

/-- **Transport of Hochschild cohomology along isomorphisms.** An isomorphism `e : A ≃ₐ[R] B` and a
linear isomorphism `f : M ≃ₗ[R] N` of the coefficients which intertwines the left actions (`hl`) and
the right actions (`hr`) through `e` induce `HHⁿ(A, M) ≃ HHⁿ(B, N)`, which sends the class of `ψ` to
the class of `f ∘ ψ ∘ (e⁻¹ × ⋯ × e⁻¹)`. -/
def hochschildBimoduleCohomologyCongr (e : A ≃ₐ[R] B) (f : M ≃ₗ[R] N)
    (hl : ∀ (a : A) (x : M), f (a • x) = e a • f x)
    (hr : ∀ (a : A) (x : M), f (MulOpposite.op a • x) = MulOpposite.op (e a) • f x) (n : ℕ) :
    hochschildBimoduleCohomology R A M n ≃ₗ[R] hochschildBimoduleCohomology R B N n :=
  LinearEquiv.ofLinearMap
    (e.symm.toAlgHom.toNonUnitalAlgHom.hochschildBimoduleCohomologyMap f.toLinearMap
      (e.symm_intertwines_smul f hl) (e.symm_intertwines_op_smul f hr) n)
    (e.symm.symm.toAlgHom.toNonUnitalAlgHom.hochschildBimoduleCohomologyMap f.symm.toLinearMap
      (e.symm.symm_intertwines_smul f.symm (e.symm_apply_smul_of_intertwines f hl))
      (e.symm.symm_intertwines_op_smul f.symm (e.symm_apply_op_smul_of_intertwines f hr)) n)
    (hochschildBimoduleCohomology.linearMap_ext <| LinearMap.ext fun ψ ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        NonUnitalAlgHom.hochschildBimoduleCohomologyMap_mk,
        NonUnitalAlgHom.hochschildBimoduleCohomologyMap_mk]
      exact congrArg _ (Subtype.ext (MultilinearMap.ext fun b ↦ by simp)))
    (hochschildBimoduleCohomology.linearMap_ext <| LinearMap.ext fun ψ ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        NonUnitalAlgHom.hochschildBimoduleCohomologyMap_mk,
        NonUnitalAlgHom.hochschildBimoduleCohomologyMap_mk]
      exact congrArg _ (Subtype.ext (MultilinearMap.ext fun a ↦ by simp)))

/-- The linear map underlying the transport along `e` and `f` is the map on Hochschild cohomology
induced by `e⁻¹` and `f`. -/
theorem toLinearMap_hochschildBimoduleCohomologyCongr (e : A ≃ₐ[R] B) (f : M ≃ₗ[R] N)
    (hl : ∀ (a : A) (x : M), f (a • x) = e a • f x)
    (hr : ∀ (a : A) (x : M), f (MulOpposite.op a • x) = MulOpposite.op (e a) • f x) (n : ℕ) :
    (e.hochschildBimoduleCohomologyCongr f hl hr n).toLinearMap =
      e.symm.toAlgHom.toNonUnitalAlgHom.hochschildBimoduleCohomologyMap f.toLinearMap
        (e.symm_intertwines_smul f hl) (e.symm_intertwines_op_smul f hr) n := by
  rw [hochschildBimoduleCohomologyCongr, LinearEquiv.toLinearMap_ofLinearMap]

/-- The transport of Hochschild cohomology along `e` and `f` sends the class of a cocycle `ψ` to the
class of `f ∘ ψ ∘ (e⁻¹ × ⋯ × e⁻¹)`. -/
@[simp]
theorem hochschildBimoduleCohomologyCongr_mk (e : A ≃ₐ[R] B) (f : M ≃ₗ[R] N)
    (hl : ∀ (a : A) (x : M), f (a • x) = e a • f x)
    (hr : ∀ (a : A) (x : M), f (MulOpposite.op a • x) = MulOpposite.op (e a) • f x) {n : ℕ}
    (ψ : hochschildBimoduleCocycles R A M n) :
    e.hochschildBimoduleCohomologyCongr f hl hr n (hochschildBimoduleCohomology.mk R A M n ψ) =
      hochschildBimoduleCohomology.mk R B N n
        ⟨MultilinearMap.mapLinearMap (fun _ ↦ e.symm.toLinearMap) f.toLinearMap ψ,
          e.symm.toAlgHom.toNonUnitalAlgHom.mapLinearMap_mem_hochschildBimoduleCocycles
            f.toLinearMap (e.symm_intertwines_smul f hl) (e.symm_intertwines_op_smul f hr)
              ψ.property⟩ := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_hochschildBimoduleCohomologyCongr,
    NonUnitalAlgHom.hochschildBimoduleCohomologyMap_mk]
  exact congrArg _ (Subtype.ext (MultilinearMap.ext fun b ↦ by simp))

/-- The inverse of the transport along `e` and `f` is the transport along their inverses. -/
@[simp]
theorem hochschildBimoduleCohomologyCongr_symm (e : A ≃ₐ[R] B) (f : M ≃ₗ[R] N)
    (hl : ∀ (a : A) (x : M), f (a • x) = e a • f x)
    (hr : ∀ (a : A) (x : M), f (MulOpposite.op a • x) = MulOpposite.op (e a) • f x) (n : ℕ) :
    (e.hochschildBimoduleCohomologyCongr f hl hr n).symm =
      e.symm.hochschildBimoduleCohomologyCongr f.symm
        (e.symm_apply_smul_of_intertwines f hl) (e.symm_apply_op_smul_of_intertwines f hr) n :=
  -- The inverse in `hochschildBimoduleCohomologyCongr` is written with `e.symm.symm`, so it is
  -- literally the map that defines the right-hand side.
  LinearEquiv.toLinearMap_injective <| by
    rw [toLinearMap_hochschildBimoduleCohomologyCongr, hochschildBimoduleCohomologyCongr,
      LinearEquiv.symm_ofLinearMap, LinearEquiv.toLinearMap_ofLinearMap]

/-- The transport along the identities of `A` and `M` is the identity. -/
@[simp]
theorem hochschildBimoduleCohomologyCongr_refl (n : ℕ) :
    (AlgEquiv.refl : A ≃ₐ[R] A).hochschildBimoduleCohomologyCongr (LinearEquiv.refl R M)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) n = LinearEquiv.refl R _ :=
  LinearEquiv.toLinearMap_injective <| hochschildBimoduleCohomology.linearMap_ext <|
    LinearMap.ext fun ψ ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, hochschildBimoduleCohomologyCongr_mk, LinearEquiv.refl_apply]
      exact congrArg _ (Subtype.ext (MultilinearMap.ext fun a ↦ by simp))

/-- The transport along composites is the composite of the transports. -/
theorem hochschildBimoduleCohomologyCongr_trans {C : Type v} {P : Type w} [Semiring C] [Algebra R C]
    [AddCommGroup P] [Module R P] [Module C P] [Module Cᵐᵒᵖ P] [IsScalarTower R C P]
    [IsScalarTower R Cᵐᵒᵖ P] [SMulCommClass C Cᵐᵒᵖ P] (e : A ≃ₐ[R] B) (f : M ≃ₗ[R] N)
    (hl : ∀ (a : A) (x : M), f (a • x) = e a • f x)
    (hr : ∀ (a : A) (x : M), f (MulOpposite.op a • x) = MulOpposite.op (e a) • f x)
    (e' : B ≃ₐ[R] C) (f' : N ≃ₗ[R] P)
    (hl' : ∀ (b : B) (y : N), f' (b • y) = e' b • f' y)
    (hr' : ∀ (b : B) (y : N), f' (MulOpposite.op b • y) = MulOpposite.op (e' b) • f' y) (n : ℕ) :
    (e.trans e').hochschildBimoduleCohomologyCongr (f.trans f') (fun _ _ ↦ by simp [hl, hl'])
        (fun _ _ ↦ by simp [hr, hr']) n =
      (e.hochschildBimoduleCohomologyCongr f hl hr n).trans
        (e'.hochschildBimoduleCohomologyCongr f' hl' hr' n) :=
  LinearEquiv.toLinearMap_injective <| hochschildBimoduleCohomology.linearMap_ext <|
    LinearMap.ext fun ψ ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, hochschildBimoduleCohomologyCongr_mk,
        hochschildBimoduleCohomologyCongr_mk, hochschildBimoduleCohomologyCongr_mk]
      exact congrArg _ (Subtype.ext (MultilinearMap.ext fun a ↦ by simp))

end Equiv

end AlgEquiv
