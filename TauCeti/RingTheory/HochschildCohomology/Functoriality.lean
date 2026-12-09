/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import TauCeti.RingTheory.HochschildCohomology.Bimodule
-- The cochain complex and the identification of its terms with the cochains are not exposed; the
-- cochain maps below are defined, and computed in each degree, through their bodies.
import all TauCeti.RingTheory.HochschildCohomology.Bimodule
import TauCeti.Algebra.Homology.Linear
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Functoriality of Hochschild cochains and Hochschild cohomology

Let `φ : A →ₐ[R] B` be a homomorphism of `R`-algebras, `M` an `A`-bimodule, `N` a `B`-bimodule,
and `f : N →ₗ[R] M` an `R`-linear map intertwining the actions through `φ`:
`f (φ(a) x) = a f(x)` and `f (x φ(a)) = f(x) a`. Then

`ψ ↦ f ∘ ψ ∘ (φ × ⋯ × φ)`, that is `(a₁, …, aₙ) ↦ f (ψ (φ(a₁), …, φ(aₙ)))`,

commutes with the cofaces and codegeneracies of the Hochschild cosimplicial modules, so it is a
morphism `Y(B, N) ⟶ Y(A, M)` of cosimplicial `R`-modules. It induces a cochain map
`C^•(B, N) ⟶ C^•(A, M)` of Hochschild cochain complexes and a map `HHⁿ(B, N) → HHⁿ(A, M)` on
Hochschild cohomology, and these are compatible with identities and composition.

Two cases are the functorialities of Hochschild cohomology. With `φ` the identity, `f` is a
homomorphism of `A`-bimodules, and Hochschild cochains and cohomology are covariant functors of the
coefficients; the maps are additive and `R`-linear in `f`. With `f` the identity of a `B`-bimodule
`N` that is regarded as an `A`-bimodule through `φ`, the map is the pullback
`ψ ↦ ψ ∘ (φ × ⋯ × φ)`, the contravariant functoriality in the algebra. Since both are instances of
one construction, the composition law also shows that the two functorialities commute.

The raw cochain map, its identity and composition laws, and its coefficient-linearity laws
require only a linear map on the inputs. Compatibility with cofaces and coboundaries requires a
nonunital algebra homomorphism and the two relative action identities. The codegeneracy and
cosimplicial constructions below still require unital algebra homomorphisms.

The cofaces only see `φ` through its multiplicativity and the intertwining identities, and the
codegeneracies only through `φ 1 = 1`. This is the cochain counterpart of the functoriality of
Hochschild chains in `TauCeti.RingTheory.HochschildHomology.Functoriality`.

## Main definitions

* `TauCeti.hochschildBimoduleCochainsMap`: the map `Cⁿ(B, N) → Cⁿ(A, M)` of Hochschild cochains.
* `TauCeti.hochschildBimoduleCosimplicialMap`: the morphism `Y(B, N) ⟶ Y(A, M)` of Hochschild
  cosimplicial modules.
* `TauCeti.hochschildBimoduleCochainComplexMap`: the ordinary nonunital cochain map
  `C^•(B, N) ⟶ C^•(A, M)`.
* `TauCeti.hochschildBimoduleCohomologyMap`: the induced map `HHⁿ(B, N) → HHⁿ(A, M)`.

## Main results

* `TauCeti.hochschildBimoduleCoface_comp_hochschildBimoduleCochainsMap`,
  `TauCeti.hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCochainsMap`: the maps commute
  with the cofaces and codegeneracies.
* `TauCeti.hochschildBimoduleCoboundary_comp_hochschildBimoduleCochainsMap`: the maps commute with
  the Hochschild coboundary, so they send cocycles to cocycles
  (`TauCeti.hochschildBimoduleCochainsMap_mem_hochschildBimoduleCocycles`) and coboundaries to
  coboundaries (`TauCeti.hochschildBimoduleCochainsMap_mem_hochschildBimoduleCoboundaries`).
* `TauCeti.hochschildBimoduleCohomologyMap_mk`: the cohomology map sends the class of a cocycle to
  the class of its image.
* `TauCeti.hochschildBimoduleCochainComplexMap_id`,
  `TauCeti.hochschildBimoduleCochainComplexMap_comp`, `TauCeti.hochschildBimoduleCohomologyMap_id`,
  `TauCeti.hochschildBimoduleCohomologyMap_comp`: functoriality.
* `TauCeti.hochschildBimoduleCohomologyMap_add`, `TauCeti.hochschildBimoduleCohomologyMap_smul`:
  additivity and `R`-linearity in the coefficient map.
* `TauCeti.hochschildBimoduleCochainsMap_id_eq_compMultilinearMapₗ`,
  `TauCeti.hochschildBimoduleCochainComplexMap_id_f`: for a homomorphism of `A`-bimodules, the map
  of cochains, and the cochain map in each degree, is postcomposition with it.
* `TauCeti.hochschildBimoduleCochainComplexMap_comm`: a commuting square of coefficient maps
  induces a commuting square of cochain maps.

## References

* J.-L. Loday, *Cyclic Homology*, §1.5.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

/-! ### The maps of cochains -/

section Cochains

variable {R A B C M N P : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
  [AddCommMonoid C] [Module R C] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- The map `Cⁿ(B, N) → Cⁿ(A, M)`, `ψ ↦ f ∘ ψ ∘ (φ × ⋯ × φ)`, of Hochschild cochains induced by a
linear map `φ : A →ₗ[R] B` and a linear map
`f : N →ₗ[R] M` of the coefficients. -/
def hochschildBimoduleCochainsMap (φ : A →ₗ[R] B) (f : N →ₗ[R] M) (n : ℕ) :
    ((Fin n → B) →ₘₗ[R] N) →ₗ[R] ((Fin n → A) →ₘₗ[R] M) :=
  MultilinearMap.compLinearMapₗ (fun _ ↦ φ) ∘ₗ f.compMultilinearMapₗ R

/-- The map of cochains applies `φ` to every argument and `f` to the value. -/
@[simp]
theorem hochschildBimoduleCochainsMap_apply (φ : A →ₗ[R] B) (f : N →ₗ[R] M) {n : ℕ}
    (ψ : (Fin n → B) →ₘₗ[R] N) (a : Fin n → A) :
    hochschildBimoduleCochainsMap φ f n ψ a = f (ψ (φ ∘ a)) :=
  (rfl)

/-- The identities induce the identity on cochains. -/
@[simp]
theorem hochschildBimoduleCochainsMap_id (n : ℕ) :
    hochschildBimoduleCochainsMap ((LinearMap.id : A →ₗ[R] A)) (LinearMap.id : M →ₗ[R] M) n =
      LinearMap.id :=
  (rfl)

/-- The maps of cochains compose, contravariantly in the algebra and covariantly in the
coefficients. -/
theorem hochschildBimoduleCochainsMap_comp (χ : B →ₗ[R] C) (φ : A →ₗ[R] B) (f : N →ₗ[R] M)
    (g : P →ₗ[R] N) (n : ℕ) :
    hochschildBimoduleCochainsMap (χ.comp φ) (f ∘ₗ g) n =
      hochschildBimoduleCochainsMap φ f n ∘ₗ hochschildBimoduleCochainsMap χ g n :=
  (rfl)

/-- With the identity of the algebra, the map of cochains is postcomposition with `f`. -/
theorem hochschildBimoduleCochainsMap_id_eq_compMultilinearMapₗ (f : N →ₗ[R] M) (n : ℕ) :
    hochschildBimoduleCochainsMap ((LinearMap.id : A →ₗ[R] A)) f n = f.compMultilinearMapₗ R :=
  LinearMap.ext fun _ ↦ MultilinearMap.ext fun _ ↦ (rfl)

/-- The map of cochains is additive in the coefficient map. -/
theorem hochschildBimoduleCochainsMap_add (φ : A →ₗ[R] B) (f g : N →ₗ[R] M) (n : ℕ) :
    hochschildBimoduleCochainsMap φ (f + g) n =
      hochschildBimoduleCochainsMap φ f n + hochschildBimoduleCochainsMap φ g n :=
  LinearMap.ext fun _ ↦ MultilinearMap.ext fun _ ↦ (rfl)

/-- The map of cochains is `R`-linear in the coefficient map. -/
theorem hochschildBimoduleCochainsMap_smul (φ : A →ₗ[R] B) (c : R) (f : N →ₗ[R] M) (n : ℕ) :
    hochschildBimoduleCochainsMap φ (c • f) n = c • hochschildBimoduleCochainsMap φ f n :=
  LinearMap.ext fun _ ↦ MultilinearMap.ext fun _ ↦ (rfl)

end Cochains

section Codegeneracies

variable {R A B M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The maps of cochains commute with the codegeneracies, which insert the unit, since
`φ 1 = 1`. -/
theorem hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCochainsMap (φ : A →ₐ[R] B)
    (f : N →ₗ[R] M) (n : ℕ) (j : Fin (n + 1)) :
    hochschildBimoduleCodegeneracy R A M n j ∘ₗ
        hochschildBimoduleCochainsMap φ.toLinearMap f (n + 1) =
      hochschildBimoduleCochainsMap φ.toLinearMap f n ∘ₗ
        hochschildBimoduleCodegeneracy R B N n j := by
  refine LinearMap.ext fun ψ ↦ MultilinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, hochschildBimoduleCodegeneracy_apply,
    hochschildBimoduleCochainsMap_apply]
  congr 2
  ext i
  induction i using j.succAboveCases <;> simp

end Codegeneracies

/-! ### Cofaces, coboundaries, cocycles and coboundaries -/

section Coboundary

variable {R A B M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M]
  [IsScalarTower R Aᵐᵒᵖ M] [AddCommGroup N] [Module R N] [Module B N] [Module Bᵐᵒᵖ N]
  [IsScalarTower R B N] [IsScalarTower R Bᵐᵒᵖ N]

/-- The maps of cochains commute with the cofaces when `f` intertwines the left actions
(`hl`, used by the zeroth coface) and the right actions (`hr`, used by the last coface) through
`φ`. -/
theorem hochschildBimoduleCoface_comp_hochschildBimoduleCochainsMap (φ : A →ₙₐ[R] B)
    (f : N →ₗ[R] M) (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (n : ℕ) (i : Fin (n + 2)) :
    hochschildBimoduleCoface R A M i ∘ₗ hochschildBimoduleCochainsMap φ.toLinearMap f n =
      hochschildBimoduleCochainsMap φ.toLinearMap f (n + 1) ∘ₗ
        hochschildBimoduleCoface R B N i := by
  refine LinearMap.ext fun ψ ↦ MultilinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply]
  induction i using Fin.cases with
  | zero =>
    rw [hochschildBimoduleCoface_zero_apply, hochschildBimoduleCochainsMap_apply,
      hochschildBimoduleCochainsMap_apply, hochschildBimoduleCoface_zero_apply,
      Function.comp_apply]
    simp only [NonUnitalAlgHom.coe_toLinearMap]
    rw [hl, Fin.comp_tail]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hochschildBimoduleCoface_last_apply, hochschildBimoduleCochainsMap_apply,
        hochschildBimoduleCochainsMap_apply, hochschildBimoduleCoface_last_apply,
        Function.comp_apply]
      simp only [NonUnitalAlgHom.coe_toLinearMap]
      rw [hr, Fin.comp_init]
    | cast j =>
      rw [hochschildBimoduleCoface_castSucc_succ_apply, hochschildBimoduleCochainsMap_apply,
        hochschildBimoduleCochainsMap_apply, hochschildBimoduleCoface_castSucc_succ_apply]
      simp only [NonUnitalAlgHom.coe_toLinearMap]
      rw [Fin.comp_contractNth _ _ (map_mul φ)]

/-- The maps of cochains commute with the Hochschild coboundary. -/
theorem hochschildBimoduleCoboundary_comp_hochschildBimoduleCochainsMap (φ : A →ₙₐ[R] B)
    (f : N →ₗ[R] M) (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (n : ℕ) :
    hochschildBimoduleCoboundary R A M n ∘ₗ hochschildBimoduleCochainsMap φ.toLinearMap f n =
      hochschildBimoduleCochainsMap φ.toLinearMap f (n + 1) ∘ₗ
        hochschildBimoduleCoboundary R B N n := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.comp_apply, hochschildBimoduleCoboundary_eq_sum, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← LinearMap.comp_apply (hochschildBimoduleCoface R A M i),
    hochschildBimoduleCoface_comp_hochschildBimoduleCochainsMap φ f hl hr, LinearMap.comp_apply]

/-- The maps of cochains send cocycles to cocycles. -/
theorem hochschildBimoduleCochainsMap_mem_hochschildBimoduleCocycles (φ : A →ₙₐ[R] B)
    (f : N →ₗ[R] M) (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) {n : ℕ}
    {ψ : (Fin n → B) →ₘₗ[R] N} (hψ : ψ ∈ hochschildBimoduleCocycles R B N n) :
    hochschildBimoduleCochainsMap φ.toLinearMap f n ψ ∈ hochschildBimoduleCocycles R A M n := by
  rw [mem_hochschildBimoduleCocycles_iff] at hψ ⊢
  rw [← LinearMap.comp_apply,
    hochschildBimoduleCoboundary_comp_hochschildBimoduleCochainsMap φ f hl hr, LinearMap.comp_apply,
    hψ, map_zero]

/-- The maps of cochains send coboundaries to coboundaries. -/
theorem hochschildBimoduleCochainsMap_mem_hochschildBimoduleCoboundaries (φ : A →ₙₐ[R] B)
    (f : N →ₗ[R] M) (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) {n : ℕ}
    {ψ : (Fin n → B) →ₘₗ[R] N} (hψ : ψ ∈ hochschildBimoduleCoboundaries R B N n) :
    hochschildBimoduleCochainsMap φ.toLinearMap f n ψ ∈ hochschildBimoduleCoboundaries R A M n := by
  cases n with
  | zero =>
    rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at hψ ⊢
    rw [hψ, map_zero]
  | succ n =>
    obtain ⟨χ, rfl⟩ := mem_hochschildBimoduleCoboundaries_succ_iff.1 hψ
    exact mem_hochschildBimoduleCoboundaries_succ_iff.2
      ⟨hochschildBimoduleCochainsMap φ.toLinearMap f n χ,
      (LinearMap.congr_fun
        (hochschildBimoduleCoboundary_comp_hochschildBimoduleCochainsMap φ f hl hr n) χ)⟩

end Coboundary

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
`hochschildBimoduleCochainsMap φ.toLinearMap f n`. -/
def hochschildBimoduleCosimplicialMap (φ : A →ₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) :
    hochschildBimoduleCosimplicial R B N ⟶ hochschildBimoduleCosimplicial R A M where
  app n := ModuleCat.ofHom (hochschildBimoduleCochainsMap φ.toLinearMap f n.len)
  naturality _ _ θ := by
    -- Naturality holds for every morphism of the simplex category once it holds for the cofaces
    -- and codegeneracies, which generate it. For a generator, `change` restates the naturality
    -- square with `Y.map` written as `Y.δ i` or `Y.σ i`, so that
    -- `hochschildBimoduleCosimplicial_δ` and `hochschildBimoduleCosimplicial_σ` apply.
    let app : ∀ n, (hochschildBimoduleCosimplicial R B N).obj n ⟶
        (hochschildBimoduleCosimplicial R A M).obj n :=
      fun n ↦ ModuleCat.ofHom (hochschildBimoduleCochainsMap φ.toLinearMap f n.len)
    refine (SimplexCategory.morphismProperty_eq_top (MorphismProperty.naturalityProperty app)
      (fun {n} i ↦ ?_) (fun {n} i ↦ ?_)).symm.le θ trivial
    · change (hochschildBimoduleCosimplicial R B N).δ i ≫
          ModuleCat.ofHom (hochschildBimoduleCochainsMap φ.toLinearMap f (n + 1)) =
        ModuleCat.ofHom (hochschildBimoduleCochainsMap φ.toLinearMap f n) ≫
          (hochschildBimoduleCosimplicial R A M).δ i
      rw [hochschildBimoduleCosimplicial_δ, hochschildBimoduleCosimplicial_δ]
      exact ModuleCat.hom_ext
        (hochschildBimoduleCoface_comp_hochschildBimoduleCochainsMap
          φ.toNonUnitalAlgHom f hl hr n i).symm
    · change (hochschildBimoduleCosimplicial R B N).σ i ≫
          ModuleCat.ofHom (hochschildBimoduleCochainsMap φ.toLinearMap f n) =
        ModuleCat.ofHom (hochschildBimoduleCochainsMap φ.toLinearMap f (n + 1)) ≫
          (hochschildBimoduleCosimplicial R A M).σ i
      rw [hochschildBimoduleCosimplicial_σ, hochschildBimoduleCosimplicial_σ]
      exact ModuleCat.hom_ext
        (hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCochainsMap φ f n i).symm

/-- In degree `n`, the morphism of cosimplicial modules is the map of cochains. -/
@[simp]
theorem hochschildBimoduleCosimplicialMap_app (φ : A →ₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (n : ℕ) :
    (hochschildBimoduleCosimplicialMap φ f hl hr).app (SimplexCategory.mk n) =
      ModuleCat.ofHom (hochschildBimoduleCochainsMap φ.toLinearMap f n) :=
  (rfl)

/-- The identities induce the identity morphism of cosimplicial modules. The intertwining
hypotheses are arguments, so that any proof of them can be used. -/
@[simp]
theorem hochschildBimoduleCosimplicialMap_id
    (hl : ∀ (a : A) (x : M), (LinearMap.id : M →ₗ[R] M) (AlgHom.id R A a • x) = a • x)
    (hr : ∀ (a : A) (x : M), (LinearMap.id : M →ₗ[R] M) (op (AlgHom.id R A a) • x) = op a • x) :
    hochschildBimoduleCosimplicialMap (AlgHom.id R A) LinearMap.id hl hr =
      𝟙 (hochschildBimoduleCosimplicial R A M) :=
  NatTrans.ext <| funext fun n ↦ ModuleCat.hom_ext (hochschildBimoduleCochainsMap_id n.len)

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
  NatTrans.ext <| funext fun n ↦
    ModuleCat.hom_ext (hochschildBimoduleCochainsMap_comp χ.toLinearMap φ.toLinearMap f g n.len)

/-- The cochain map `C^•(B, N) ⟶ C^•(A, M)` of Hochschild cochain complexes induced by
a nonunital algebra homomorphism `φ : A →ₙₐ[R] B` and a linear map
`f : N →ₗ[R] M` of the coefficients
intertwining the left actions (`hl`) and the right actions (`hr`) through `φ`. Its degreewise
terms use the native term isomorphisms, and its differential commutes by raw coboundary
compatibility. No preservation of codegeneracies is required. -/
def hochschildBimoduleCochainComplexMap (φ : A →ₙₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) :
    hochschildBimoduleCochainComplex R B N ⟶ hochschildBimoduleCochainComplex R A M where
  f n := (hochschildBimoduleCochainComplexXIso R B N n).hom ≫
    ModuleCat.ofHom (hochschildBimoduleCochainsMap φ.toLinearMap f n) ≫
      (hochschildBimoduleCochainComplexXIso R A M n).inv
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    apply (cancel_mono (hochschildBimoduleCochainComplexXIso R A M (i + 1)).hom).1
    simp only [Category.assoc]
    rw [hochschildBimoduleCochainComplex_d R A M i]
    simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hochschildBimoduleCochainComplex_d_assoc R B N i]
    exact congrArg ((hochschildBimoduleCochainComplexXIso R B N i).hom ≫ ·)
      (ModuleCat.hom_ext
        (hochschildBimoduleCoboundary_comp_hochschildBimoduleCochainsMap φ f hl hr i))

/-- Under the identifications `hochschildBimoduleCochainComplexXIso`, the cochain map is the map
of cochains in each degree. -/
@[reassoc, elementwise]
theorem hochschildBimoduleCochainComplexMap_f (φ : A →ₙₐ[R] B) (f : N →ₗ[R] M)
    (hl : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hr : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x) (n : ℕ) :
    (hochschildBimoduleCochainComplexMap φ f hl hr).f n ≫
        (hochschildBimoduleCochainComplexXIso R A M n).hom =
      (hochschildBimoduleCochainComplexXIso R B N n).hom ≫
        ModuleCat.ofHom (hochschildBimoduleCochainsMap φ.toLinearMap f n) := by
  change ((hochschildBimoduleCochainComplexXIso R B N n).hom ≫
    ModuleCat.ofHom (hochschildBimoduleCochainsMap φ.toLinearMap f n) ≫
      (hochschildBimoduleCochainComplexXIso R A M n).inv) ≫
        (hochschildBimoduleCochainComplexXIso R A M n).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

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
    have hid : (NonUnitalAlgHom.id R A).toLinearMap = (LinearMap.id : A →ₗ[R] A) := rfl
    rw [hid, hochschildBimoduleCochainsMap_id_eq_compMultilinearMapₗ]

/-- The identities induce the identity cochain map. The intertwining hypotheses are arguments, so
that any proof of them can be used. -/
@[simp]
theorem hochschildBimoduleCochainComplexMap_id
    (hl : ∀ (a : A) (x : M), (LinearMap.id : M →ₗ[R] M) (NonUnitalAlgHom.id R A a • x) = a • x)
    (hr : ∀ (a : A) (x : M), (LinearMap.id : M →ₗ[R] M) (op (NonUnitalAlgHom.id R A a) • x) =
      op a • x) :
    hochschildBimoduleCochainComplexMap (NonUnitalAlgHom.id R A) LinearMap.id hl hr =
      𝟙 (hochschildBimoduleCochainComplex R A M) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (cancel_mono (hochschildBimoduleCochainComplexXIso R A M n).hom).1
  rw [hochschildBimoduleCochainComplexMap_f]
  change (hochschildBimoduleCochainComplexXIso R A M n).hom ≫
    ModuleCat.ofHom (hochschildBimoduleCochainsMap (LinearMap.id : A →ₗ[R] A)
      (LinearMap.id : M →ₗ[R] M) n) =
    (𝟙 ((hochschildBimoduleCochainComplex R A M).X n)) ≫ _
  rw [hochschildBimoduleCochainsMap_id, ModuleCat.ofHom_id, Category.comp_id,
    Category.id_comp]

/-- The cochain maps compose, contravariantly in the algebra. The intertwining hypotheses `hl` and
`hr` of the composite are arguments, so that any proof of them can be used. -/
theorem hochschildBimoduleCochainComplexMap_comp (χ : B →ₙₐ[R] C) (φ : A →ₙₐ[R] B)
    (f : N →ₗ[R] M) (g : P →ₗ[R] N) (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hlg : ∀ (b : B) (y : P), g (χ b • y) = b • g y)
    (hrg : ∀ (b : B) (y : P), g (op (χ b) • y) = op b • g y)
    (hl : ∀ (a : A) (y : P), (f ∘ₗ g) (χ.comp φ a • y) = a • (f ∘ₗ g) y)
    (hr : ∀ (a : A) (y : P), (f ∘ₗ g) (op (χ.comp φ a) • y) = op a • (f ∘ₗ g) y) :
    hochschildBimoduleCochainComplexMap (χ.comp φ) (f ∘ₗ g) hl hr =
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
  exact hochschildBimoduleCochainsMap_comp χ.toLinearMap φ.toLinearMap f g n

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
  rw [← hochschildBimoduleCochainComplexMap_comp χ φ f g hlf hrf hlg hrg
      (fun a y ↦ by simp [hlf, hlg]) (fun a y ↦ by simp [hrf, hrg]),
    ← hochschildBimoduleCochainComplexMap_comp χ φ f' g' hlf' hrf' hlg' hrg'
      (fun a y ↦ by simp [hlf', hlg']) (fun a y ↦ by simp [hrf', hrg'])]
  -- Both composites are the map induced by `f ∘ g = f' ∘ g'`; `congr` closes this with `h`.
  congr 1

/-- The cochain map is additive in the coefficient map. -/
theorem hochschildBimoduleCochainComplexMap_add (φ : A →ₙₐ[R] B) (f g : N →ₗ[R] M)
    (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hlg : ∀ (a : A) (x : N), g (φ a • x) = a • g x)
    (hrg : ∀ (a : A) (x : N), g (op (φ a) • x) = op a • g x)
    (hl : ∀ (a : A) (x : N), (f + g) (φ a • x) = a • (f + g) x)
    (hr : ∀ (a : A) (x : N), (f + g) (op (φ a) • x) = op a • (f + g) x) :
    hochschildBimoduleCochainComplexMap φ (f + g) hl hr =
      hochschildBimoduleCochainComplexMap φ f hlf hrf +
        hochschildBimoduleCochainComplexMap φ g hlg hrg :=
  HomologicalComplex.hom_ext _ _ fun n ↦ by
    rw [← cancel_mono (hochschildBimoduleCochainComplexXIso R A M n).hom,
      HomologicalComplex.add_f_apply, Preadditive.add_comp, hochschildBimoduleCochainComplexMap_f,
      hochschildBimoduleCochainComplexMap_f, hochschildBimoduleCochainComplexMap_f,
      ← Preadditive.comp_add]
    refine congrArg _ (ModuleCat.hom_ext ?_)
    rw [ModuleCat.hom_add, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    exact hochschildBimoduleCochainsMap_add φ.toLinearMap f g n

/-- The cochain map is `R`-linear in the coefficient map. -/
theorem hochschildBimoduleCochainComplexMap_smul (φ : A →ₙₐ[R] B) (c : R) (f : N →ₗ[R] M)
    (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hl : ∀ (a : A) (x : N), (c • f) (φ a • x) = a • (c • f) x)
    (hr : ∀ (a : A) (x : N), (c • f) (op (φ a) • x) = op a • (c • f) x) :
    hochschildBimoduleCochainComplexMap φ (c • f) hl hr =
      c • hochschildBimoduleCochainComplexMap φ f hlf hrf :=
  HomologicalComplex.hom_ext _ _ fun n ↦ by
    rw [← cancel_mono (hochschildBimoduleCochainComplexXIso R A M n).hom,
      HomologicalComplex.smul_f_apply, Linear.smul_comp, hochschildBimoduleCochainComplexMap_f,
      hochschildBimoduleCochainComplexMap_f, ← Linear.comp_smul]
    refine congrArg _ (ModuleCat.hom_ext ?_)
    rw [ModuleCat.hom_smul, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    exact hochschildBimoduleCochainsMap_smul φ.toLinearMap c f n

end Complex

/-! ### The map on Hochschild cohomology -/

section Cohomology

universe u v w

variable {R : Type u} {A B C : Type v} {M N P : Type w} [CommRing R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [Semiring C] [Algebra R C] [AddCommGroup M] [Module R M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module B N] [Module Bᵐᵒᵖ N] [IsScalarTower R B N]
  [IsScalarTower R Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N] [AddCommGroup P] [Module R P] [Module C P]
  [Module Cᵐᵒᵖ P] [IsScalarTower R C P] [IsScalarTower R Cᵐᵒᵖ P] [SMulCommClass C Cᵐᵒᵖ P]

/-- The map `HHⁿ(B, N) → HHⁿ(A, M)` on Hochschild cohomology induced by an algebra homomorphism
`φ : A →ₙₐ[R] B` and a linear map `f : N →ₗ[R] M` of the coefficients intertwining the left actions
(`hl`) and the right actions (`hr`) through `φ`. -/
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
        ⟨hochschildBimoduleCochainsMap φ.toLinearMap f n ψ,
          hochschildBimoduleCochainsMap_mem_hochschildBimoduleCocycles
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
theorem hochschildBimoduleCohomologyMap_id
    (hl : ∀ (a : A) (x : M), (LinearMap.id : M →ₗ[R] M) (NonUnitalAlgHom.id R A a • x) = a • x)
    (hr : ∀ (a : A) (x : M), (LinearMap.id : M →ₗ[R] M) (op (NonUnitalAlgHom.id R A a) • x) =
      op a • x)
    (n : ℕ) :
    hochschildBimoduleCohomologyMap (NonUnitalAlgHom.id R A) LinearMap.id hl hr n =
      LinearMap.id := by
  rw [hochschildBimoduleCohomologyMap_def, hochschildBimoduleCochainComplexMap_id,
    HomologicalComplex.homologyMap_id, ModuleCat.hom_id]

/-- The maps on Hochschild cohomology compose, contravariantly in the algebra. -/
theorem hochschildBimoduleCohomologyMap_comp (χ : B →ₙₐ[R] C) (φ : A →ₙₐ[R] B) (f : N →ₗ[R] M)
    (g : P →ₗ[R] N) (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hlg : ∀ (b : B) (y : P), g (χ b • y) = b • g y)
    (hrg : ∀ (b : B) (y : P), g (op (χ b) • y) = op b • g y)
    (hl : ∀ (a : A) (y : P), (f ∘ₗ g) (χ.comp φ a • y) = a • (f ∘ₗ g) y)
    (hr : ∀ (a : A) (y : P), (f ∘ₗ g) (op (χ.comp φ a) • y) = op a • (f ∘ₗ g) y) (n : ℕ) :
    hochschildBimoduleCohomologyMap (χ.comp φ) (f ∘ₗ g) hl hr n =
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
    (hrg : ∀ (a : A) (x : N), g (op (φ a) • x) = op a • g x)
    (hl : ∀ (a : A) (x : N), (f + g) (φ a • x) = a • (f + g) x)
    (hr : ∀ (a : A) (x : N), (f + g) (op (φ a) • x) = op a • (f + g) x) (n : ℕ) :
    hochschildBimoduleCohomologyMap φ (f + g) hl hr n =
      hochschildBimoduleCohomologyMap φ f hlf hrf n +
        hochschildBimoduleCohomologyMap φ g hlg hrg n := by
  simp only [hochschildBimoduleCohomologyMap_def,
    hochschildBimoduleCochainComplexMap_add φ f g hlf hrf hlg hrg,
    HomologicalComplex.homologyMap_add, ModuleCat.hom_add]

/-- The map on Hochschild cohomology is `R`-linear in the coefficient map. -/
theorem hochschildBimoduleCohomologyMap_smul (φ : A →ₙₐ[R] B) (c : R) (f : N →ₗ[R] M)
    (hlf : ∀ (a : A) (x : N), f (φ a • x) = a • f x)
    (hrf : ∀ (a : A) (x : N), f (op (φ a) • x) = op a • f x)
    (hl : ∀ (a : A) (x : N), (c • f) (φ a • x) = a • (c • f) x)
    (hr : ∀ (a : A) (x : N), (c • f) (op (φ a) • x) = op a • (c • f) x) (n : ℕ) :
    hochschildBimoduleCohomologyMap φ (c • f) hl hr n =
      c • hochschildBimoduleCohomologyMap φ f hlf hrf n := by
  simp only [hochschildBimoduleCohomologyMap_def,
    hochschildBimoduleCochainComplexMap_smul φ c f hlf hrf,
    HomologicalComplex.homologyMap_smul, ModuleCat.hom_smul]

end Cohomology

end TauCeti

end
