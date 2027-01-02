/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.TensorProduct.BaseChange
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.Algebra.Algebra.Tower
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Central base change of modules over an algebra

Let `A` be a commutative ring, `Λ` an `A`-algebra (possibly noncommutative, so `A` acts
centrally), and `S` a commutative `A`-algebra. For a left `Λ`-module `M` whose `A`-module
structure is the restriction of its `Λ`-module structure, the `S`-module `S ⊗[A] M` is a module
over the ring `S ⊗[A] Λ`, with `(s ⊗ l) • (s' ⊗ m) = (s * s') ⊗ (l • m)`.

The main result is that, when `S` is flat over `A` and `M` is finitely presented over `Λ`, the
canonical `S`-linear map `S ⊗[A] Hom_Λ(M, N) → Hom_{S ⊗[A] Λ}(S ⊗[A] M, S ⊗[A] N)`,
`s ⊗ φ ↦ s • (1 ⊗ φ)`, is an isomorphism for every `Λ`-module `N`. As a consequence,
projectivity of `S ⊗[A] M` over `S ⊗[A] Λ` descends to `M`, both along a single faithfully flat
`S`, and along a family of flat `A`-algebras that jointly detects the vanishing of finitely
generated `A`-modules. Such families, for instance the completions of a Dedekind domain at its
primes, are how lattices over orders are compared with their local completions.

Faithfulness of the action also survives flat base change when `M` is finitely generated over
`A`, as a consequence of the injectivity of `S ⊗[A] End_A(M) → End_S(S ⊗[A] M)`
(`LinearMap.tensorProduct_injective`).

The `S ⊗[A] Λ`-module structure on `S ⊗[A] M` is the definition `TauCeti.CentralBaseChange.module`,
which is not an instance: for `M = Λ` it agrees with the multiplication of `S ⊗[A] Λ` only
propositionally. Files that use it activate it with `attribute [local instance low]`, so that the
multiplication of `S ⊗[A] Λ` on itself is still found first. Mathlib's
`TensorProduct.Algebra.module` builds the same kind of action from commuting `S`- and
`Λ`-actions, but `S ⊗[A] M` carries no `Λ`-action instance, so the two actions are packaged
together here as an `S`-algebra map `TauCeti.CentralBaseChange.lsmul` into
`Module.End S (S ⊗[A] M)`. The action, `TauCeti.CentralBaseChange.includeRight`,
`TauCeti.CentralBaseChange.finsuppRight`, the functoriality in `M` and the comparisons for products
and finite powers of `Λ` need only commutative semirings `A` and `S`, a semiring `Λ`, and additive
commutative monoids as modules.

For a right `Λ`-module, `TauCeti.CentralBaseChange.rightModule` extends the action to
`(S ⊗[A] Λ)ᵐᵒᵖ` using the compatibility of scalar extension with opposite algebras.
Open `scoped TauCeti.CentralBaseChange` for this right action, its `S`-scalar tower, and
commutation with the extended left action when `M` is a bimodule.

## Main definitions

* `TauCeti.CentralBaseChange.lsmul`: the action of `S ⊗[A] Λ` on `S ⊗[A] M`, as an `S`-algebra map.
* `TauCeti.CentralBaseChange.module`: the resulting `S ⊗[A] Λ`-module structure on `S ⊗[A] M`.
* `TauCeti.CentralBaseChange.includeRight`: the map `m ↦ 1 ⊗ m`, semilinear along
  `Λ → S ⊗[A] Λ`.
* `TauCeti.CentralBaseChange.map`: the `S ⊗[A] Λ`-linear map `S ⊗[A] M → S ⊗[A] N` induced by a
  `Λ`-linear map `M → N`, and `TauCeti.CentralBaseChange.mapHom`, the same as an `A`-linear map
  of `Hom` modules.
* `TauCeti.CentralBaseChange.congr`: the `S ⊗[A] Λ`-linear equivalence induced by a `Λ`-linear
  equivalence, and `TauCeti.CentralBaseChange.prodRight`, `TauCeti.CentralBaseChange.finsuppRight`
  and `TauCeti.CentralBaseChange.piRight`, the compatibilities with binary products, with direct
  sums of copies of a module and with finite powers of `Λ`.
* `TauCeti.CentralBaseChange.freeHomEquiv`: an `S ⊗[A] Λ`-linear map out of `S ⊗[A] (ι → Λ)` is
  the same as a family of values on the basis vectors `1 ⊗ Pi.single i 1`.
* `TauCeti.CentralBaseChange.homEquiv`: for flat `S` and finitely presented `M`, the `S`-linear
  equivalence `S ⊗[A] (M →ₗ[Λ] N) ≃ₗ[S] (S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N)`.

## Main results

* `TauCeti.CentralBaseChange.one_tmul_smul`: `1 ⊗ l` acts as the scalar extension of the action of
  `l` on `M`.
* The instance `Module.Free (S ⊗[A] Λ) (S ⊗[A] (ι → Λ))` for finite `ι`: the base change of a
  finite free `Λ`-module is free.
* The instance `IsNoetherian (S ⊗[A] Λ) (S ⊗[A] M)` when `S ⊗[A] M` is Noetherian over `S`.
* `TauCeti.CentralBaseChange.algebraTensorModuleMap_linearMap_smul`: for a tower `A → S → T`, the
  map `S ⊗[A] M → T ⊗[A] M` is semilinear along `S ⊗[A] Λ → T ⊗[A] Λ`.
* `TensorProduct.mapOfCompatibleSMul_smul`: for a tower `A → E → T`, the canonical map
  `T ⊗[A] M → T ⊗[E] M` is semilinear along the evaluation `T ⊗[A] E → T`.
* `TauCeti.CentralBaseChange.isBaseChange_mapHom`: for flat `S` and finitely presented `M`,
  `mapHom` exhibits the `Hom` module over `S ⊗[A] Λ` as the base change of the `Hom` module
  over `Λ`.
* `TauCeti.CentralBaseChange.projective_of_faithfullyFlat`: projectivity descends along a
  faithfully flat `S`.
* `TauCeti.CentralBaseChange.projective_of_forall_projective`: projectivity descends along a
  family of flat `A`-algebras that jointly detects the vanishing of finitely generated
  `A`-modules, when `A` is noetherian and `M` is finite over `A`.
* `TauCeti.CentralBaseChange.projective_of_forall_projective_of_forall_subsingleton`: the same
  along a family that jointly detects the vanishing of all `A`-modules, with no finiteness over
  `A`.
* `TauCeti.CentralBaseChange.lsmul_injective` and the corresponding `FaithfulSMul` instance:
  for flat `S`, if `Λ` acts faithfully on `M` and `M` is finitely generated over `A`, then
  `S ⊗[A] Λ` acts faithfully on `S ⊗[A] M`. For an algebra of operators on a finite free module
  over a domain, this makes the extended operator algebra act faithfully over the fraction field,
  so that its characters can be realized on eigenvectors there.

## Implementation notes

For `M = Λⁿ` the comparison is the base change `Nⁿ → (S ⊗[A] N)ⁿ`. For general `M` one chooses
a finite presentation `Λᵐ → Λⁿ → M → 0`; then `Hom_Λ(M, N)` is the kernel of
`Hom_Λ(Λⁿ, N) → Hom_Λ(Λᵐ, N)`, and flatness of `S` preserves this kernel. This is the argument
of Mathlib's `Module.FinitePresentation.isBaseChange_map`, the case `Λ = A`, which the proof of
`isBaseChange_mapHom` follows. No localization theory of the noncommutative ring `Λ` is used.

## References

* C. A. Weibel, *The K-book*, Chapter I, §2, Locally free modules 2.4 and its proof, pp. 10–11.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ENS 7 (1974),
  Lemme 6.11 and its proof, for the faithfulness of an operator algebra over the fraction field.
-/

public section

open scoped TensorProduct

namespace TauCeti.CentralBaseChange

section Semiring

variable (A : Type*) [CommSemiring A] (S : Type*) [CommSemiring S] [Algebra A S]
  (Λ : Type*) [Semiring Λ] [Algebra A Λ]
  (M : Type*) [AddCommMonoid M] [Module A M] [Module Λ M] [IsScalarTower A Λ M]

/-- The action of `S ⊗[A] Λ` on `S ⊗[A] M`, as an `S`-algebra map to the `S`-linear
endomorphisms: `s ⊗ l` acts as `s` on the left factor and as `l` on the right factor. -/
noncomputable def lsmul : S ⊗[A] Λ →ₐ[S] Module.End S (S ⊗[A] M) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _)
    ((Module.End.baseChangeHom A S M).comp (Algebra.lsmul A A M))
    fun s _ ↦ by simpa only [Algebra.ofId_apply] using Algebra.commute_algebraMap_left s _

/-- The `S ⊗[A] Λ`-module structure on `S ⊗[A] M` given by `TauCeti.CentralBaseChange.lsmul`,
with `(s ⊗ l) • (s' ⊗ m) = (s * s') ⊗ (l • m)`. It is not an instance, since for `M = Λ` it is
only propositionally equal to the multiplication of `S ⊗[A] Λ`; activate it with
`attribute [local instance low]`. -/
noncomputable abbrev module : Module (S ⊗[A] Λ) (S ⊗[A] M) :=
  Module.compHom _ (lsmul A S Λ M).toRingHom

attribute [local instance low] module

variable {A S Λ M}

theorem smul_def (t : S ⊗[A] Λ) (x : S ⊗[A] M) : t • x = lsmul A S Λ M t x := (rfl)

theorem lsmul_tmul (s : S) (l : Λ) :
    lsmul A S Λ M (s ⊗ₜ[A] l) = s • (Algebra.lsmul A A M l).baseChange S := by
  rw [lsmul, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, AlgHom.comp_apply]
  -- `Module.End.baseChangeHom` is `LinearMap.baseChange` bundled as an algebra map.
  rfl

@[simp]
theorem tmul_smul_tmul (s s' : S) (l : Λ) (m : M) :
    (s ⊗ₜ[A] l) • (s' ⊗ₜ[A] m) = (s * s') ⊗ₜ[A] (l • m) := by
  simp [smul_def, lsmul_tmul, TensorProduct.smul_tmul']

/-- `1 ⊗ l` acts on `S ⊗[A] M` as the scalar extension of the action of `l` on `M`. -/
theorem one_tmul_smul (l : Λ) (x : S ⊗[A] M) :
    ((1 : S) ⊗ₜ[A] l) • x = (Algebra.lsmul A A M l).baseChange S x := by
  rw [smul_def, lsmul_tmul, one_smul]

/-- `u • (1 ⊗ m)` is the image of `u` under the scalar extension of `x ↦ x • m`. -/
theorem smul_one_tmul_eq_lTensor (u : S ⊗[A] Λ) (m : M) :
    u • ((1 : S) ⊗ₜ[A] m) =
      ((LinearMap.toSpanSingleton Λ M m).restrictScalars A).lTensor S u := by
  induction u using TensorProduct.inductionOn with
  | tmul r x => simp
  | add u u' h h' => rw [add_smul, h, h', map_add]

/-- The `S`-action on `S ⊗[A] M` is the action of `S ⊗[A] Λ` through `s ↦ s ⊗ 1`. -/
instance : IsScalarTower S (S ⊗[A] Λ) (S ⊗[A] M) where
  smul_assoc s t x := by simp only [smul_def, map_smul, LinearMap.smul_apply]

variable (A S Λ M) in
/-- `TauCeti.CentralBaseChange.lsmul` is the action map of the `S ⊗[A] Λ`-module `S ⊗[A] M`. -/
theorem algebraLsmul_eq_lsmul :
    (Algebra.lsmul S S (S ⊗[A] M) : S ⊗[A] Λ →ₐ[S] Module.End S (S ⊗[A] M)) = lsmul A S Λ M := by
  ext
  simp [smul_def]

/-- If `S ⊗[A] M` is Noetherian over `S`, it is Noetherian over `S ⊗[A] Λ`. -/
instance [IsNoetherian S (S ⊗[A] M)] : IsNoetherian (S ⊗[A] Λ) (S ⊗[A] M) :=
  isNoetherian_of_tower S inferInstance

/-- For a tower `A → S → T`, the map `S ⊗[A] M → T ⊗[A] M` is semilinear along
`S ⊗[A] Λ → T ⊗[A] Λ`. -/
theorem algebraTensorModuleMap_linearMap_smul (T : Type*) [CommSemiring T] [Algebra A T]
    [Algebra S T] [IsScalarTower A S T] (t : S ⊗[A] Λ) (x : S ⊗[A] M) :
    TensorProduct.AlgebraTensorModule.map (Algebra.linearMap S T)
        (LinearMap.id (R := A) (M := M)) (t • x) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A S T) (AlgHom.id A Λ) t •
        TensorProduct.AlgebraTensorModule.map (Algebra.linearMap S T)
          (LinearMap.id (R := A) (M := M)) x := by
  induction t using TensorProduct.inductionOn with
  | tmul s l =>
    induction x using TensorProduct.inductionOn with
    | tmul s' m => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | add t u ht hu => simp only [add_smul, map_add, ht, hu]

/-- For a tower `A → E → T`, with `T` a commutative ring, the canonical map `T ⊗[A] M → T ⊗[E] M` is
semilinear along the evaluation `T ⊗[A] E → T`, `t ⊗ e ↦ t * algebraMap E T e`. -/
theorem _root_.TensorProduct.mapOfCompatibleSMul_smul {E T : Type*} [CommSemiring E]
    [Algebra A E] [Module E M] [IsScalarTower A E M] [CommRing T] [Algebra A T]
    [Algebra E T] [IsScalarTower A E T] (t : T ⊗[A] E) (x : T ⊗[A] M) :
    TensorProduct.mapOfCompatibleSMul E A T T M (t • x) =
      Algebra.TensorProduct.liftEquivRight A T E T (IsScalarTower.toAlgHom A E T) t •
        TensorProduct.mapOfCompatibleSMul E A T T M x := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [add_smul, map_add, ht, hu]
  | tmul a e =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul b m => simp [TensorProduct.smul_tmul', Algebra.smul_def, mul_assoc, mul_left_comm]

variable (Λ) in
/-- An `S`-submodule comes from an `S ⊗[A] Λ`-submodule iff it is stable under every
endomorphism obtained by extending multiplication by an element of `Λ`. -/
theorem exists_restrictScalars_eq_iff (N : Submodule S (S ⊗[A] M)) :
    (∃ W : Submodule (S ⊗[A] Λ) (S ⊗[A] M), W.restrictScalars S = N) ↔
      ∀ e : Λ, N ∈ Module.End.invtSubmodule ((Algebra.lsmul A A M e).baseChange S) := by
  simp only [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  constructor
  · rintro ⟨W, rfl⟩ e x hx
    rw [Submodule.restrictScalars_mem] at hx ⊢
    simpa [smul_def, lsmul_tmul] using W.smul_mem ((1 : S) ⊗ₜ[A] e) hx
  · intro h
    refine ⟨{ N.toAddSubmonoid with smul_mem' := ?_ }, rfl⟩
    intro t x hx
    induction t using TensorProduct.inductionOn with
    | add t u ht hu =>
      rw [add_smul]
      exact N.add_mem ht hu
    | tmul a e =>
      rw [smul_def, lsmul_tmul]
      exact N.smul_mem a (h e x hx)

/-- `S` acts centrally, so `S ⊗[A] Λ`-linear maps between such modules form an `S`-module. -/
instance : SMulCommClass (S ⊗[A] Λ) S (S ⊗[A] M) where
  smul_comm t s x := by simp only [smul_def, LinearMap.map_smul]

/-- `A` acts centrally, so `S ⊗[A] Λ`-linear maps between such modules form an `A`-module. -/
instance : SMulCommClass (S ⊗[A] Λ) A (S ⊗[A] M) where
  smul_comm t a x := by rw [← algebraMap_smul S a x, smul_comm, algebraMap_smul]

variable (A S Λ M) in
/-- The map `m ↦ 1 ⊗ m`, semilinear along the canonical algebra map `Λ → S ⊗[A] Λ`, `l ↦ 1 ⊗ l`. -/
noncomputable def includeRight :
    M →ₛₗ[RingHomClass.toRingHom (Algebra.TensorProduct.includeRight : Λ →ₐ[A] S ⊗[A] Λ)]
      S ⊗[A] M where
  toFun m := 1 ⊗ₜ[A] m
  map_add' := TensorProduct.tmul_add _
  map_smul' l m := by simp

@[simp]
theorem includeRight_apply (m : M) : includeRight A S Λ M m = (1 : S) ⊗ₜ[A] m := (rfl)

/-- `TensorProduct.finsuppRight` is `S ⊗[A] Λ`-linear. -/
private theorem finsuppRight_smul {ι : Type*} [DecidableEq ι] (t : S ⊗[A] Λ) (x : S ⊗[A] (ι →₀ M)) :
    TensorProduct.finsuppRight A S S M ι (t • x) = t • TensorProduct.finsuppRight A S S M ι x := by
  induction t using TensorProduct.inductionOn with
  | tmul s l =>
    induction x using TensorProduct.inductionOn with
    | tmul s' m =>
      refine Finsupp.ext fun i ↦ ?_
      rw [tmul_smul_tmul, TensorProduct.finsuppRight_apply_tmul_apply, _root_.smul_apply,
        _root_.smul_apply, TensorProduct.finsuppRight_apply_tmul_apply, tmul_smul_tmul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | add t t' ht ht' => simp only [add_smul, map_add, ht, ht']

variable (A S Λ M) in
/-- Central base change commutes with direct sums of copies of a module: the `S ⊗[A] Λ`-linear
equivalence `S ⊗[A] (ι →₀ M) ≃ (ι →₀ S ⊗[A] M)` of `TensorProduct.finsuppRight`. -/
noncomputable def finsuppRight (ι : Type*) [DecidableEq ι] :
    S ⊗[A] (ι →₀ M) ≃ₗ[S ⊗[A] Λ] ι →₀ S ⊗[A] M :=
  (TensorProduct.finsuppRight A S S M ι).toAddEquiv.toLinearEquiv finsuppRight_smul

/-- As a function, `finsuppRight` is `TensorProduct.finsuppRight`. -/
theorem coe_finsuppRight {ι : Type*} [DecidableEq ι] :
    ⇑(finsuppRight A S Λ M ι) = TensorProduct.finsuppRight A S S M ι := (rfl)

@[simp]
theorem finsuppRight_tmul_apply {ι : Type*} [DecidableEq ι] (s : S) (p : ι →₀ M) (i : ι) :
    finsuppRight A S Λ M ι (s ⊗ₜ[A] p) i = s ⊗ₜ p i := by
  rw [coe_finsuppRight, TensorProduct.finsuppRight_apply_tmul_apply]

@[simp]
theorem finsuppRight_tmul_single {ι : Type*} [DecidableEq ι] (s : S) (i : ι) (m : M) :
    finsuppRight A S Λ M ι (s ⊗ₜ[A] Finsupp.single i m) = Finsupp.single i (s ⊗ₜ m) := by
  rw [coe_finsuppRight, TensorProduct.finsuppRight_tmul_single]

@[simp]
theorem finsuppRight_symm_single_tmul {ι : Type*} [DecidableEq ι] (s : S) (i : ι) (m : M) :
    (finsuppRight A S Λ M ι).symm (Finsupp.single i (s ⊗ₜ[A] m)) = s ⊗ₜ Finsupp.single i m := by
  rw [LinearEquiv.symm_apply_eq, finsuppRight_tmul_single]

end Semiring

section RightAction

open MulOpposite

variable (A : Type*) [CommSemiring A] (S : Type*) [CommSemiring S] [Algebra A S]
  (Λ : Type*) [Semiring Λ] [Algebra A Λ]
  (M : Type*) [AddCommMonoid M] [Module A M] [Module Λᵐᵒᵖ M] [IsScalarTower A Λᵐᵒᵖ M]

attribute [local instance low] module

/-- The right action on `S ⊗[A] M` obtained by extending the `Λᵐᵒᵖ`-action on `M`. -/
noncomputable scoped instance rightModule : Module (S ⊗[A] Λ)ᵐᵒᵖ (S ⊗[A] M) :=
  Module.compHom _ (Algebra.TensorProduct.baseChangeOpAlgEquiv A S Λ).symm.toRingHom

variable {A S Λ M} in
/-- The extended right action on pure tensors multiplies the `S` coefficients and acts on `M`. -/
@[simp]
theorem op_tmul_smul_tmul (a b : S) (l : Λ) (m : M) :
    op (a ⊗ₜ[A] l) • (b ⊗ₜ[A] m) = (a * b) ⊗ₜ[A] (op l • m) := by
  let e := (Algebra.TensorProduct.baseChangeOpAlgEquiv A S Λ).symm
  calc
    _ = e (op (a ⊗ₜ[A] l)) • (b ⊗ₜ[A] m) :=
      MulAction.compHom_smul_def e.toRingHom.toMonoidHom _ _
    _ = _ := by simp only [e, Algebra.TensorProduct.baseChangeOpAlgEquiv_symm_tmul, tmul_smul_tmul]

/-- The extended right action restricts to the scalar action of `S`. -/
scoped instance rightTower : IsScalarTower S (S ⊗[A] Λ)ᵐᵒᵖ (S ⊗[A] M) :=
  (Algebra.TensorProduct.baseChangeOpAlgEquiv A S Λ).symm.toAlgHom.isScalarTower_compHom
    (M := S ⊗[A] M)

variable [Module Λ M] [IsScalarTower A Λ M] [SMulCommClass Λ Λᵐᵒᵖ M]

/-- Commuting left and right actions on `M` extend to commuting actions on `S ⊗[A] M`. -/
scoped instance actionComm : SMulCommClass (S ⊗[A] Λ) (S ⊗[A] Λ)ᵐᵒᵖ (S ⊗[A] M) where
  smul_comm l r x := by
    obtain ⟨r, rfl⟩ := op_surjective r
    induction l using TensorProduct.inductionOn with
    | add l l' hl hl' => simp only [add_smul, smul_add, hl, hl']
    | tmul a l =>
      induction r using TensorProduct.inductionOn with
      | add r r' hr hr' => simp only [op_add, add_smul, smul_add, hr, hr']
      | tmul b r =>
        induction x using TensorProduct.inductionOn with
        | add x x' hx hx' => simp only [smul_add, hx, hx']
        | tmul c m => simp [mul_left_comm, smul_comm l (op r)]

end RightAction

section Map

variable {A : Type*} [CommSemiring A] {S : Type*} [CommSemiring S] [Algebra A S]
  {Λ : Type*} [Semiring Λ] [Algebra A Λ]
  {M : Type*} [AddCommMonoid M] [Module A M] [Module Λ M] [IsScalarTower A Λ M]

attribute [local instance low] module

/-- An `S ⊗[A] Λ`-linear map out of `S ⊗[A] M` is determined by its values on the tensors
`1 ⊗ m`. -/
@[ext]
theorem hom_ext {P : Type*} [AddCommMonoid P] [Module (S ⊗[A] Λ) P]
    {f g : S ⊗[A] M →ₗ[S ⊗[A] Λ] P} (h : ∀ m, f ((1 : S) ⊗ₜ m) = g ((1 : S) ⊗ₜ m)) : f = g := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    have hs : s ⊗ₜ[A] m = (s ⊗ₜ[A] (1 : Λ)) • ((1 : S) ⊗ₜ[A] m) := by simp
    rw [hs, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {N : Type*} [AddCommMonoid N] [Module A N] [Module Λ N] [IsScalarTower A Λ N]
  {P : Type*} [AddCommMonoid P] [Module A P] [Module Λ P] [IsScalarTower A Λ P]

variable (S) in
/-- The `S ⊗[A] Λ`-linear map `S ⊗[A] M → S ⊗[A] N`, `s ⊗ m ↦ s ⊗ φ m`, induced by a `Λ`-linear
map `φ : M → N`. Its underlying function is `LinearMap.lTensor` (`coe_map`). -/
noncomputable def map (φ : M →ₗ[Λ] N) : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N where
  toFun := (φ.restrictScalars A).lTensor S
  map_add' := map_add _
  map_smul' t x := by
    induction t using TensorProduct.inductionOn with
    | tmul s l =>
      induction x using TensorProduct.inductionOn with
      | tmul s' m => simp
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | add t t' ht ht' => simp only [add_smul, map_add, ht, ht']

theorem coe_map (φ : M →ₗ[Λ] N) :
    ⇑(map S φ : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N) = (φ.restrictScalars A).lTensor S := (rfl)

@[simp]
theorem map_tmul (φ : M →ₗ[Λ] N) (s : S) (m : M) : map S φ (s ⊗ₜ[A] m) = s ⊗ₜ φ m := (rfl)

@[simp]
theorem map_id :
    map S (LinearMap.id : M →ₗ[Λ] M) = (LinearMap.id : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] M) := by
  ext; simp

theorem map_comp (ψ : N →ₗ[Λ] P) (φ : M →ₗ[Λ] N) :
    map S (ψ ∘ₗ φ) = (map S ψ ∘ₗ map S φ : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] P) := by
  ext; simp

variable (S) in
/-- `map` preserves surjectivity, since `S ⊗[A] -` is right exact. -/
theorem map_surjective {φ : M →ₗ[Λ] N} (hφ : Function.Surjective φ) :
    Function.Surjective (map S φ : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N) := by
  rw [coe_map]
  exact LinearMap.lTensor_surjective S hφ

/-- For flat `S`, `map` preserves injective maps. -/
theorem map_injective [Module.Flat A S] {φ : M →ₗ[Λ] N} (hφ : Function.Injective φ) :
    Function.Injective (map S φ : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N) := by
  rw [coe_map]
  exact Module.Flat.lTensor_preserves_injective_linearMap (φ.restrictScalars A) hφ

variable (S) in
/-- The `S ⊗[A] Λ`-linear equivalence `S ⊗[A] M ≃ S ⊗[A] N`, `s ⊗ m ↦ s ⊗ φ m`, induced by a
`Λ`-linear equivalence `φ : M ≃ N`. -/
noncomputable def congr (φ : M ≃ₗ[Λ] N) : S ⊗[A] M ≃ₗ[S ⊗[A] Λ] S ⊗[A] N :=
  .ofLinearMap (map S φ.toLinearMap) (map S φ.symm.toLinearMap)
    (by rw [← map_comp, φ.comp_symm, map_id]) (by rw [← map_comp, φ.symm_comp, map_id])

@[simp]
theorem congr_tmul (φ : M ≃ₗ[Λ] N) (s : S) (m : M) : congr S φ (s ⊗ₜ[A] m) = s ⊗ₜ φ m := (rfl)

@[simp]
theorem congr_symm_tmul (φ : M ≃ₗ[Λ] N) (s : S) (n : N) :
    (congr S φ).symm (s ⊗ₜ[A] n) = s ⊗ₜ φ.symm n := (rfl)

/-- `TensorProduct.prodRight` is `S ⊗[A] Λ`-linear. -/
private theorem prodRight_smul (t : S ⊗[A] Λ) (x : S ⊗[A] (M × N)) :
    TensorProduct.prodRight A S S M N (t • x) = t • TensorProduct.prodRight A S S M N x := by
  induction t using TensorProduct.inductionOn with
  | tmul s l =>
    induction x using TensorProduct.inductionOn with
    | tmul s' m => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | add t t' ht ht' => simp only [add_smul, map_add, ht, ht']

variable (A S Λ M N) in
/-- Central base change commutes with binary products: the `S ⊗[A] Λ`-linear equivalence
`S ⊗[A] (M × N) ≃ (S ⊗[A] M) × (S ⊗[A] N)` of `TensorProduct.prodRight`. -/
noncomputable def prodRight : S ⊗[A] (M × N) ≃ₗ[S ⊗[A] Λ] (S ⊗[A] M) × (S ⊗[A] N) where
  __ := TensorProduct.prodRight A S S M N
  map_smul' := prodRight_smul

@[simp]
theorem prodRight_tmul (s : S) (x : M × N) :
    prodRight A S Λ M N (s ⊗ₜ[A] x) = (s ⊗ₜ x.1, s ⊗ₜ x.2) := (rfl)

@[simp]
theorem prodRight_symm_tmul (s : S) (m : M) (n : N) :
    (prodRight A S Λ M N).symm (s ⊗ₜ[A] m, s ⊗ₜ[A] n) = s ⊗ₜ (m, n) := by
  rw [LinearEquiv.symm_apply_eq, prodRight_tmul]

variable (A S Λ M N) in
/-- `TauCeti.CentralBaseChange.map` as an `A`-linear map
`Hom_Λ(M, N) → Hom_{S ⊗[A] Λ}(S ⊗[A] M, S ⊗[A] N)`. For flat `S` and finitely presented `M` it
exhibits its target as the base change of its source (`isBaseChange_mapHom`). -/
noncomputable def mapHom : (M →ₗ[Λ] N) →ₗ[A] S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N where
  toFun := map S
  map_add' φ ψ := by ext; simp [TensorProduct.tmul_add]
  map_smul' a φ := by ext; simp [TensorProduct.tmul_smul]

@[simp]
theorem mapHom_apply (φ : M →ₗ[Λ] N) : mapHom A S Λ M N φ = map S φ := (rfl)

section Free

/-! ### The comparison for finite free modules -/

variable {ι : Type*}

/-- The coordinates of `S ⊗[A] (ι → Λ)` in `S ⊗[A] Λ` are `S ⊗[A] Λ`-linear. -/
private theorem piRightHom_smul (t : S ⊗[A] Λ) (x : S ⊗[A] (ι → Λ)) (i : ι) :
    TensorProduct.piRightHom A S S (fun _ : ι ↦ Λ) (t • x) i =
      t * TensorProduct.piRightHom A S S (fun _ : ι ↦ Λ) x i := by
  induction t using TensorProduct.inductionOn with
  | tmul s l =>
    induction x using TensorProduct.inductionOn with
    | tmul s' v => simp
    | add x y hx hy => simp only [smul_add, map_add, Pi.add_apply, hx, hy, mul_add]
  | add t t' ht ht' => simp only [add_smul, map_add, Pi.add_apply, ht, ht', add_mul]

variable [Fintype ι] [DecidableEq ι]

/-- Every element of `S ⊗[A] (ι → Λ)` is the combination of the basis vectors `1 ⊗ Pi.single i 1`
with its coordinates in `S ⊗[A] Λ`. -/
private theorem sum_piRightHom_smul (x : S ⊗[A] (ι → Λ)) :
    ∑ i, TensorProduct.piRightHom A S S (fun _ : ι ↦ Λ) x i •
      ((1 : S) ⊗ₜ[A] (Pi.single i 1 : ι → Λ)) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s v =>
    simp only [TensorProduct.piRightHom_tmul, tmul_smul_tmul, mul_one, ← Pi.single_smul',
      smul_eq_mul, ← TensorProduct.tmul_sum, Finset.univ_sum_single]
  | add x y hx hy => simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]

variable (A S Λ N ι) in
/-- An `S ⊗[A] Λ`-linear map out of `S ⊗[A] (ι → Λ)` is determined by its values on the basis
vectors `1 ⊗ Pi.single i 1`, and these values are arbitrary. -/
noncomputable def freeHomEquiv :
    (S ⊗[A] (ι → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) ≃ₗ[S] (ι → S ⊗[A] N) where
  toFun ψ i := ψ ((1 : S) ⊗ₜ Pi.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    { toFun x := ∑ i, TensorProduct.piRightHom A S S (fun _ : ι ↦ Λ) x i • v i
      map_add' x y := by simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' t x := by simp only [piRightHom_smul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  left_inv ψ := by
    ext m
    conv_rhs => rw [← sum_piRightHom_smul ((1 : S) ⊗ₜ m)]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  right_inv v := by
    funext j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.piRightHom_tmul]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij]) (by simp),
      Pi.single_eq_same, ← Algebra.TensorProduct.one_def, one_smul]

@[simp]
theorem freeHomEquiv_apply (ψ : S ⊗[A] (ι → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) (i : ι) :
    freeHomEquiv A S Λ N ι ψ i = ψ ((1 : S) ⊗ₜ Pi.single i 1) := (rfl)

@[simp]
theorem freeHomEquiv_symm_apply_tmul_single (v : ι → S ⊗[A] N) (i : ι) :
    (freeHomEquiv A S Λ N ι).symm v ((1 : S) ⊗ₜ Pi.single i 1) = v i :=
  congrFun ((freeHomEquiv A S Λ N ι).apply_symm_apply v) i

variable (A S Λ ι) in
/-- Central base change commutes with finite powers of `Λ`: the `S ⊗[A] Λ`-linear equivalence
`S ⊗[A] (ι → Λ) ≃ (ι → S ⊗[A] Λ)` of `TensorProduct.piRight`. -/
noncomputable def piRight : S ⊗[A] (ι → Λ) ≃ₗ[S ⊗[A] Λ] (ι → S ⊗[A] Λ) where
  __ := TensorProduct.piRight A S S fun _ : ι ↦ Λ
  map_smul' t x := funext (piRightHom_smul t x)

@[simp]
theorem piRight_tmul (s : S) (v : ι → Λ) : piRight A S Λ ι (s ⊗ₜ[A] v) = fun i ↦ s ⊗ₜ v i :=
  (rfl)

@[simp]
theorem piRight_symm_tmul (s : S) (v : ι → Λ) :
    (piRight A S Λ ι).symm (fun i ↦ s ⊗ₜ[A] v i) = s ⊗ₜ v :=
  TensorProduct.piRight_symm_apply A S S (fun _ : ι ↦ Λ) s v

@[simp]
theorem piRight_symm_single (s : S) (i : ι) (l : Λ) :
    (piRight A S Λ ι).symm (Pi.single i (s ⊗ₜ[A] l)) = s ⊗ₜ Pi.single i l :=
  TensorProduct.piRight_symm_single A S S (fun _ : ι ↦ Λ) s i l

omit [Fintype ι] [DecidableEq ι] in
/-- The comparison map is a base change for a finite free module: under evaluation at the
standard basis it is the base change `Nⁱ → (S ⊗[A] N)ⁱ`. -/
private theorem isBaseChange_mapHom_pi [Finite ι] : IsBaseChange S (mapHom A S Λ (ι → Λ) N) := by
  classical
  cases nonempty_fintype ι
  let e : ((ι → Λ) →ₗ[Λ] N) ≃ₗ[A] (ι → N) := ((Pi.basisFun Λ ι).constr A).symm
  refine (IsBaseChange.iff_of_equiv_comm e (freeHomEquiv A S Λ N ι) ?_).mpr
    (IsBaseChange.pi (fun _ ↦ TensorProduct.mk A S N 1) fun _ ↦ TensorProduct.isBaseChange A N S)
  refine LinearMap.ext fun φ ↦ funext fun i ↦ ?_
  simp [e, freeHomEquiv]

/-- `S ⊗[A] (ι → Λ)` is a free `S ⊗[A] Λ`-module, with basis `1 ⊗ Pi.single i 1`. -/
instance {ι : Type*} [Finite ι] : Module.Free (S ⊗[A] Λ) (S ⊗[A] (ι → Λ)) := by
  classical
  cases nonempty_fintype ι
  exact .of_equiv (piRight A S Λ ι).symm

end Free

end Map

section Ring

variable {A : Type*} [CommRing A] {S : Type*} [CommRing S] [Algebra A S]
  {Λ : Type*} [Ring Λ] [Algebra A Λ]
  {M : Type*} [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower A Λ M]
  {N : Type*} [AddCommGroup N] [Module A N] [Module Λ N] [IsScalarTower A Λ N]
  {P : Type*} [AddCommGroup P] [Module A P] [Module Λ P] [IsScalarTower A Λ P]

attribute [local instance low] module

variable (S) in
/-- `map` preserves exact sequences `M → N → P → 0`, since `S ⊗[A] -` is right exact. -/
theorem map_exact {φ : M →ₗ[Λ] N} {ψ : N →ₗ[Λ] P} (h : Function.Exact φ ψ)
    (hψ : Function.Surjective ψ) :
    Function.Exact (map S φ : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N)
      (map S ψ : S ⊗[A] N →ₗ[S ⊗[A] Λ] S ⊗[A] P) := by
  rw [coe_map, coe_map]
  exact lTensor_exact S (f := φ.restrictScalars A) (g := ψ.restrictScalars A) h hψ

section Flat

variable [Module.Flat A S]

variable (A S Λ M N) in
/-- **Central flat base change of `Hom`.** For a flat `A`-algebra `S` and a finitely presented
`Λ`-module `M`, the `S ⊗[A] Λ`-linear maps `S ⊗[A] M → S ⊗[A] N` are the base change to `S` of
the `Λ`-linear maps `M → N`, through `φ ↦ 1 ⊗ φ`. -/
theorem isBaseChange_mapHom [Module.FinitePresentation Λ M] :
    IsBaseChange S (mapHom A S Λ M N) := by
  obtain ⟨n, m, π, g, hπ, hgπ⟩ := Module.FinitePresentation.exists_fin' Λ M
  -- `Hom(-, N)` turns the presentation `Λᵐ → Λⁿ → M → 0` and its base change into left exact
  -- sequences, and the comparison is a base change on the two free terms.
  have hgπ' : Function.Exact (map S g : _ →ₗ[S ⊗[A] Λ] S ⊗[A] (Fin n → Λ))
      (map S π : _ →ₗ[S ⊗[A] Λ] S ⊗[A] M) := map_exact S hgπ hπ
  let f' : (S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N) →ₗ[S]
      (S ⊗[A] (Fin n → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) := LinearMap.lcomp S _ (map S π)
  let g' : (S ⊗[A] (Fin n → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) →ₗ[S]
      (S ⊗[A] (Fin m → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) := LinearMap.lcomp S _ (map S g)
  have c₁ : (mapHom A S Λ (Fin n → Λ) N).comp (LinearMap.lcomp A N π) =
      (f'.restrictScalars A).comp (mapHom A S Λ M N) := LinearMap.ext fun φ ↦ map_comp φ π
  have c₂ : (mapHom A S Λ (Fin m → Λ) N).comp (LinearMap.lcomp A N g) =
      (g'.restrictScalars A).comp (mapHom A S Λ (Fin n → Λ) N) := LinearMap.ext fun φ ↦ map_comp φ g
  -- The targets are named: inferring them from the comparison maps is very slow.
  exact IsBaseChange.of_left_exact (N₁ := S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N)
    (N₂ := S ⊗[A] (Fin n → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N)
    (N₃ := S ⊗[A] (Fin m → Λ) →ₗ[S ⊗[A] Λ] S ⊗[A] N) S _ _ _ c₁ c₂ isBaseChange_mapHom_pi
    isBaseChange_mapHom_pi (hgπ.lcomp_of_surjective N hπ)
    (LinearMap.lcomp_injective_of_surjective π hπ)
    (hgπ'.lcomp_of_surjective _ (map_surjective S hπ))
    (LinearMap.lcomp_injective_of_surjective _ (map_surjective S hπ))

variable (A S Λ M N) in
/-- The `S`-linear equivalence `S ⊗[A] Hom_Λ(M, N) ≃ Hom_{S ⊗[A] Λ}(S ⊗[A] M, S ⊗[A] N)` for a
flat `A`-algebra `S` and a finitely presented `Λ`-module `M`, sending `s ⊗ φ` to `s • map S φ`. -/
noncomputable def homEquiv [Module.FinitePresentation Λ M] :
    S ⊗[A] (M →ₗ[Λ] N) ≃ₗ[S] (S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] N) :=
  (isBaseChange_mapHom A S Λ M N).equiv

@[simp]
theorem homEquiv_tmul [Module.FinitePresentation Λ M] (s : S) (φ : M →ₗ[Λ] N) :
    homEquiv A S Λ M N (s ⊗ₜ φ) = s • map S φ :=
  IsBaseChange.equiv_tmul _ s φ

@[simp]
theorem homEquiv_symm_map [Module.FinitePresentation Λ M] (φ : M →ₗ[Λ] N) :
    (homEquiv A S Λ M N).symm (map S φ) = 1 ⊗ₜ φ :=
  IsBaseChange.equiv_symm_apply _ φ

/-- `homEquiv` is compatible with composition by a `Λ`-linear map `ψ : N → P`. -/
theorem homEquiv_lTensor_compRight [Module.FinitePresentation Λ M] (ψ : N →ₗ[Λ] P)
    (x : S ⊗[A] (M →ₗ[Λ] N)) :
    homEquiv A S Λ M P ((LinearMap.compRight A ψ).lTensor S x) =
      map S ψ ∘ₗ homEquiv A S Λ M N x := by
  induction x using TensorProduct.inductionOn with
  | tmul s φ => simp [map_comp, LinearMap.comp_smul]
  | add x y hx hy => simp only [map_add, hx, hy, LinearMap.comp_add]

/-- If `S ⊗[A] M` is projective and `π : Λⁿ → M` is onto, then composition with `π` becomes onto
after base change: `Hom(S ⊗[A] M, S ⊗[A] Λⁿ) → Hom(S ⊗[A] M, S ⊗[A] M)` is onto. -/
private theorem surjective_lTensor_compRight [Module.FinitePresentation Λ M]
    [Module.Projective (S ⊗[A] Λ) (S ⊗[A] M)] {n : ℕ} {π : (Fin n → Λ) →ₗ[Λ] M}
    (hπ : Function.Surjective π) :
    Function.Surjective ((LinearMap.compRight A π :
      (M →ₗ[Λ] (Fin n → Λ)) →ₗ[A] (M →ₗ[Λ] M)).lTensor S) := by
  intro y
  obtain ⟨χ, hχ⟩ :=
    Module.projective_lifting_property (map S π) (homEquiv A S Λ M M y) (map_surjective S hπ)
  refine ⟨(homEquiv A S Λ M (Fin n → Λ)).symm χ, (homEquiv A S Λ M M).injective ?_⟩
  rw [homEquiv_lTensor_compRight, LinearEquiv.apply_symm_apply, hχ]

section Faithful

variable [Module.Finite A M] [FaithfulSMul Λ M]

variable (A S Λ M) in
/-- **Faithfulness survives flat base change.** If `Λ` acts faithfully on a finitely generated
`A`-module `M` and `S` is a flat `A`-algebra, then `S ⊗[A] Λ` acts faithfully on `S ⊗[A] M`:
the action map `S ⊗[A] Λ → End_S(S ⊗[A] M)` is injective. -/
theorem lsmul_injective : Function.Injective (lsmul A S Λ M) := by
  have hρ : Function.Injective (Algebra.lsmul A A M : Λ →ₐ[A] Module.End A M) := fun _ _ h ↦
    FaithfulSMul.eq_of_smul_eq_smul fun m ↦ LinearMap.congr_fun h m
  -- The action map factors as the base change of `Λ → End_A(M)`, injective by flatness, followed
  -- by the comparison `S ⊗[A] End_A(M) → End_S(S ⊗[A] M)`.
  have h : ⇑(lsmul A S Λ M) =
      LinearMap.tensorProduct A S M M ∘ (Algebra.lsmul A A M).toLinearMap.lTensor S := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul s l => simp [lsmul_tmul]
    | add x y hx hy => simp_all
  rw [h]
  exact (LinearMap.tensorProduct_injective A S M M).comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ hρ)

/-- If `Λ` acts faithfully on a finitely generated `A`-module `M` and `S` is flat over `A`, then
`S ⊗[A] Λ` acts faithfully on `S ⊗[A] M`. -/
instance : FaithfulSMul (S ⊗[A] Λ) (S ⊗[A] M) where
  eq_of_smul_eq_smul h := lsmul_injective A S Λ M (LinearMap.ext h)

end Faithful

end Flat

variable (S) in
/-- **Faithfully flat descent of projectivity.** A finitely presented `Λ`-module `M` is
projective if `S ⊗[A] M` is a projective `S ⊗[A] Λ`-module for a faithfully flat `A`-algebra
`S`. -/
theorem projective_of_faithfullyFlat [Module.FaithfullyFlat A S] [Module.FinitePresentation Λ M]
    [Module.Projective (S ⊗[A] Λ) (S ⊗[A] M)] : Module.Projective Λ M := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  -- `π` splits as soon as composition with `π` is onto `Hom(M, M)`, which faithful flatness
  -- reflects from the base change.
  obtain ⟨σ, hσ⟩ := (Module.FaithfullyFlat.lTensor_surjective_iff_surjective A S _).mp
    (surjective_lTensor_compRight (S := S) hπ) LinearMap.id
  exact Module.Projective.of_split σ π hσ

/-- If every `S i ⊗[A] M` is projective and `π : Λⁿ → M` is onto, then the cokernel of composition
with `π`, as a map `Hom_Λ(M, Λⁿ) → Hom_Λ(M, M)`, vanishes after every base change `S i ⊗[A] -`. -/
private theorem subsingleton_lTensor_cokernel_compRight {ι : Type*} (S : ι → Type*)
    [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)] [∀ i, Module.Flat A (S i)]
    [Module.FinitePresentation Λ M] [∀ i, Module.Projective (S i ⊗[A] Λ) (S i ⊗[A] M)]
    {n : ℕ} {π : (Fin n → Λ) →ₗ[Λ] M} (hπ : Function.Surjective π) (i : ι) :
    Subsingleton (S i ⊗[A] ((M →ₗ[Λ] M) ⧸ LinearMap.range (LinearMap.compRight A π :
      (M →ₗ[Λ] (Fin n → Λ)) →ₗ[A] (M →ₗ[Λ] M)))) := by
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective (S i) (Submodule.mkQ_surjective _) y
  obtain ⟨z, rfl⟩ := surjective_lTensor_compRight (S := S i) hπ x
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.range_mkQ_comp,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

universe v in
/-- **Descent of projectivity along a detecting family.** Let `A` be noetherian, and let `S i`
be flat `A`-algebras that jointly detect the vanishing of finitely generated `A`-modules: a
finitely generated `A`-module `C` vanishes as soon as every `S i ⊗[A] C` does. For flat `S i`
this is the same as jointly detecting exactness of sequences of finitely generated
`A`-modules. A finitely presented `Λ`-module `M` that is finite over `A` is projective if every
`S i ⊗[A] M` is a projective `S i ⊗[A] Λ`-module.

The detection hypothesis is only used for `A`-modules in the universe of `M`. -/
theorem projective_of_forall_projective {M : Type v} [AddCommGroup M] [Module A M] [Module Λ M]
    [IsScalarTower A Λ M] {ι : Type*} (S : ι → Type*) [∀ i, CommRing (S i)]
    [∀ i, Algebra A (S i)] [∀ i, Module.Flat A (S i)]
    (hS : ∀ (C : Type v) [AddCommGroup C] [Module A C] [Module.Finite A C],
      (∀ i, Subsingleton (S i ⊗[A] C)) → Subsingleton C)
    [IsNoetherianRing A] [Module.Finite A M] [Module.FinitePresentation Λ M]
    [∀ i, Module.Projective (S i ⊗[A] Λ) (S i ⊗[A] M)] : Module.Projective Λ M := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  -- `M →ₗ[Λ] M` embeds into the finitely generated `A`-module `(Fin n → Λ) →ₗ[Λ] M`.
  have : IsNoetherian A (M →ₗ[Λ] M) :=
    isNoetherian_of_injective (LinearMap.lcomp A M π) (LinearMap.lcomp_injective_of_surjective π hπ)
  -- The cokernel of composition with `π` is finitely generated and vanishes after every base
  -- change, so it vanishes.
  obtain ⟨σ, hσ⟩ := LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp
    (hS _ (subsingleton_lTensor_cokernel_compRight S hπ))) LinearMap.id
  exact Module.Projective.of_split σ π hσ

universe v in
/-- **Descent of projectivity along a family detecting all modules.** Let `S i` be flat
`A`-algebras that jointly detect the vanishing of arbitrary `A`-modules: an `A`-module `C`
vanishes as soon as every `S i ⊗[A] C` does. A finitely presented `Λ`-module `M` is projective
if every `S i ⊗[A] M` is a projective `S i ⊗[A] Λ`-module. Unlike
`TauCeti.CentralBaseChange.projective_of_forall_projective`, no finiteness over `A` is needed.

The detection hypothesis is only used for `A`-modules in the universe of `M`. -/
theorem projective_of_forall_projective_of_forall_subsingleton {M : Type v} [AddCommGroup M]
    [Module A M] [Module Λ M] [IsScalarTower A Λ M] {ι : Type*} (S : ι → Type*)
    [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)] [∀ i, Module.Flat A (S i)]
    (hS : ∀ (C : Type v) [AddCommGroup C] [Module A C],
      (∀ i, Subsingleton (S i ⊗[A] C)) → Subsingleton C)
    [Module.FinitePresentation Λ M] [∀ i, Module.Projective (S i ⊗[A] Λ) (S i ⊗[A] M)] :
    Module.Projective Λ M := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  -- The cokernel of composition with `π` vanishes after every base change, so it vanishes.
  obtain ⟨σ, hσ⟩ := LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp
    (hS _ (subsingleton_lTensor_cokernel_compRight S hπ))) LinearMap.id
  exact Module.Projective.of_split σ π hσ

end Ring

end TauCeti.CentralBaseChange
