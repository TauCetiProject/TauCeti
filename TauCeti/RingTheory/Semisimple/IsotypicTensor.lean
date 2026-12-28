/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Semisimple.Multiplicity
import Mathlib.LinearAlgebra.DirectSum.Finsupp
-- Non-public: the rank of a product with finitely many nontrivial factors is used only inside the
-- proof of the hom-space dimension formula.
import TauCeti.LinearAlgebra.Pi
-- Non-public: supported target finiteness is used only inside the hom-dimension formula.
import TauCeti.LinearAlgebra.FiniteDimensional.LinearMap
-- Non-public: used only inside the proofs of injectivity.
import TauCeti.Algebra.DirectSum.Module
import TauCeti.RingTheory.SimpleModule.IndependentMaps
-- Non-public: faithful flatness of a vector space is used only inside the proof that a
-- multiplicity space is simple for a commuting action.
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# An isotypic component is its type tensored with its multiplicity space

Let `A` be an algebra over a field `k` and let `S` be a simple `A`-module.  For any `A`-module `M`
the **multiplicity space** of `S` in `M` is the hom space `S →ₗ[A] M`.  Its dimension deserves the
name: when `k` is algebraically closed, `S` is finite-dimensional and `M` is a finite product of
simple modules, that dimension is the number of factors of `M` isomorphic to `S`
(`TauCeti.finrank_linearMap_eq_natCard_of_linearEquiv_pi`).  Evaluation

`TauCeti.isotypicEval : S ⊗[k] (S →ₗ[A] M) →ₗ[A] M`, `s ⊗ f ↦ f s`,

is `A`-linear for the action on the left factor alone, and has the `S`-isotypic component of `M`
as its range (`TauCeti.range_isotypicEval`).  This file proves that it is injective, so that

`S ⊗[k] (S →ₗ[A] M) ≃ₗ[A] isotypicComponent A M S`.

Injectivity asks that `S` be simple with only the scalars of `k` as `A`-linear endomorphisms, and
nothing at all of `M`.  By Schur's lemma this holds for `S` finite-dimensional over an algebraically
closed `k`.  All the equivalences and results on hom spaces below take the scalar endomorphisms as a
hypothesis `hEnd`, over any field `k` and for simple modules of any dimension.  In the algebraically
closed case it is `(IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2`.

This is the *uncounted* form of the isotypic decomposition.  A counted form is already available
— `TauCeti.nonempty_linearEquiv_isotypicComponent` writes the component as `S ^ m` with
`m = finrank k (S →ₗ[A] M)` — but it asks `M` itself to be finite-dimensional over `k`, and it
produces only an unspecified isomorphism, so it destroys any structure the multiplicity space
carries.  The tensor form asks nothing of `M` and keeps that structure: every `A`-linear map out
of `M` acts on the second factor and on nothing else (`TauCeti.isotypicEval_comp`), which is
exactly what a double-centralizer decomposition consumes.

Summing over components gives the uncounted form of the whole decomposition of a semisimple
module. For pairwise non-isomorphic simple modules `S j` with scalar endomorphisms that represent
every simple submodule of a semisimple `M`, evaluation is an isomorphism
`⨁ⱼ S j ⊗[k] (S j →ₗ[A] M) ≃ₗ[A] M`, over any field and with `S j` of any dimension. Injectivity
combines injectivity on each summand with the independence of the isotypic components
(`TauCeti.iSupIndep_isotypicComponent`). Again nothing is asked of `M` beyond semisimplicity; in
particular infinitely many `S j` may occur, with infinite-dimensional multiplicity spaces.

The decomposition computes maps out of `M`. An `A`-linear map `g : M →ₗ[A] N` into any module is
determined by the maps `φ ↦ g ∘ φ` it induces from the multiplicity spaces of `M` to those of `N`,
and any family of `k`-linear maps between multiplicity spaces arises this way. Hence the
endomorphism algebra of `M` is the product of the full endomorphism algebras of its multiplicity
spaces, and for finite-dimensional `M` and `N` the dimension of `M →ₗ[A] N` is
`∑ⱼ dim (S j →ₗ[A] M) · dim (S j →ₗ[A] N)`.

## Main definitions

* `TauCeti.isotypicComponentTensorEquiv`: **the isotypic component is `S` tensored with its
  multiplicity space**, `S ⊗[k] (S →ₗ[A] M) ≃ₗ[A] isotypicComponent A M S`.
* `TauCeti.isotypicTensorEquiv`: the same for a module that is its own isotypic component,
  `S ⊗[k] (S →ₗ[A] M) ≃ₗ[A] M`.
* `Module.Basis.isotypicComponentEquiv`: for a finite basis `b` of the multiplicity space, the
  **splitting of the isotypic component into copies of `S`**,
  `(ι → S) ≃ₗ[A] isotypicComponent A M S`, `v ↦ ∑ i, b i (v i)`.
* `TauCeti.directSumIsotypicEval`: the sum of the evaluation maps of a family of modules `S j`.
* `TauCeti.directSumIsotypicTensorEquiv`: **the isotypic decomposition of a semisimple module**,
  `⨁ⱼ S j ⊗[k] (S j →ₗ[A] M) ≃ₗ[A] M`.
* `TauCeti.linearMapEquivPiLinearMap`: maps out of a semisimple module are families of maps
  between multiplicity spaces, `(M →ₗ[A] N) ≃ₗ[k] Π j, (S j →ₗ[A] M) →ₗ[k] (S j →ₗ[A] N)`.
* `TauCeti.endAlgEquivPiEnd`: the algebra form,
  `Module.End A M ≃ₐ[k] Π j, Module.End k (S j →ₗ[A] M)`.

## Main results

* `TauCeti.isotypicEval_injective_of_surjective_algebraMap` and
  `TauCeti.directSumIsotypicEval_injective_of_surjective_algebraMap`: injectivity of evaluation and
  of its sum over pairwise non-isomorphic types, for simple modules whose endomorphisms are scalars,
  over any field and in any dimension.
* `TauCeti.isotypicEval_injective`: **evaluation is injective**, for `S` simple and
  finite-dimensional over an algebraically closed `k`, with no finiteness asked of the target.
* `TauCeti.isotypicComponentTensorEquiv_map_coe` and `TauCeti.isotypicTensorEquiv_map`:
  **naturality in the target** — an `A`-linear map `M →ₗ[A] N` acts on the multiplicity space and
  on nothing else, read on the equivalences.
* `TauCeti.isotypicTensorEquiv_symm_apply_map`: the same read on the inverse — the form that,
  taking `N = M`, transports the commutant of `A` onto the multiplicity space.
* `TauCeti.range_directSumIsotypicEval`: the range of the summed evaluation is the sum of the
  isotypic components. `TauCeti.directSumIsotypicEval_surjective` and
  `TauCeti.directSumIsotypicEval_injective_of_surjective_algebraMap` give the two halves of the
  decomposition.
* `TauCeti.directSumIsotypicEval_comp`, `TauCeti.directSumIsotypicTensorEquiv_map` and
  `TauCeti.directSumIsotypicTensorEquiv_symm_apply_map`: naturality of the decomposition in the
  target, so that `A`-linear maps act on the multiplicity spaces alone.
* `TauCeti.mem_iSup_isotypicComponent_iff`: an element lies in a partial sum of isotypic components
  if and only if its other coordinates are zero.
* `TauCeti.finrank_linearMap_eq_finsum`: for finite-dimensional `M` and multiplicity spaces of `N`
  that are finite-dimensional wherever `M` has nonzero multiplicity,
  `dim (M →ₗ[A] N) = ∑ⱼ dim (S j →ₗ[A] M) · dim (S j →ₗ[A] N)`.
* `TauCeti.isotypicComponent_eq_top_of_commuting` and
  `TauCeti.isSimpleModule_linearMap_of_commuting`: for two commuting actions of `A` and `B` with no
  common invariant subspace, `M` is isotypic for `A` and the multiplicity space is a simple
  `B`-module.
* `TauCeti.nonempty_end_algEquiv_pi_matrix`: with finite-dimensional multiplicity spaces,
  `Module.End A M` is the product of the full matrix algebras over `k` whose sizes are the
  multiplicities `dim (S j →ₗ[A] M)`.

## References

* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  §25.
* J.-P. Serre, *Linear Representations of Finite Groups*, §2.6.
-/

public section

namespace TauCeti

open Module TensorProduct

variable (k : Type*) {A S M N : Type*}

/-! ### Injectivity of evaluation -/

section CodRestrict

variable [CommSemiring k] [Ring A] [Algebra k A]
variable [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S] [IsSimpleModule A S]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- Evaluation, corestricted to the isotypic component it surjects onto. -/
private def isotypicEvalCodRestrict :
    S ⊗[k] (S →ₗ[A] M) →ₗ[A] isotypicComponent A M S :=
  (isotypicEval k).codRestrict _ fun x ↦ by
    rw [← range_isotypicEval k]; exact LinearMap.mem_range_self _ x

private theorem isotypicEvalCodRestrict_surjective :
    Function.Surjective (isotypicEvalCodRestrict k (A := A) (S := S) (M := M)) := by
  rintro ⟨y, hy⟩
  rw [← range_isotypicEval k] at hy
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

end CodRestrict

variable [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable [IsSimpleModule A S]

/-- **Evaluation is injective when the endomorphisms of `S` are scalars.** Here `S` is a simple
module over an algebra over any field `k`, of any dimension, and the target `M` is arbitrary. -/
theorem isotypicEval_injective_of_surjective_algebraMap
    (hEnd : Function.Surjective (algebraMap k (Module.End A S))) :
    Function.Injective (isotypicEval k (A := A) (S := S) (M := M)) := by
  classical
  let b := Module.Basis.ofVectorSpace k (S →ₗ[A] M)
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨v, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective x
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at hx
  have : v = 0 := by
    refine (injective_iff_map_eq_zero _).mp
      (hEnd.finsuppLsum_injective_of_linearIndependent b.linearIndependent) v ?_
    simpa [Finsupp.lsum_apply, Finsupp.sum, map_sum] using hx
  rw [this, map_zero]

/-- **Evaluation is injective.**  Only `S` is asked to be simple and finite-dimensional over the
algebraically closed field `k`; the target `M` is arbitrary. -/
theorem isotypicEval_injective [IsAlgClosed k] [FiniteDimensional k S] :
    Function.Injective (isotypicEval k (A := A) (S := S) (M := M)) :=
  isotypicEval_injective_of_surjective_algebraMap k
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2

variable (hEnd : Function.Surjective (algebraMap k (Module.End A S)))

include hEnd in
private theorem isotypicEvalCodRestrict_bijective :
    Function.Bijective (isotypicEvalCodRestrict k (A := A) (S := S) (M := M)) :=
  ⟨fun _ _ h ↦ isotypicEval_injective_of_surjective_algebraMap k hEnd (congrArg Subtype.val h),
    isotypicEvalCodRestrict_surjective k⟩

/-! ### The tensor decomposition -/

/-- **An isotypic component is its type tensored with its multiplicity space.**  Let `S` be a
simple module whose endomorphisms are scalars.  Evaluation
`s ⊗ f ↦ f s` is an isomorphism of `A`-modules from `S ⊗[k] (S →ₗ[A] M)` onto the `S`-isotypic
component of `M`.  The `A`-action is on the left factor only, so the multiplicity space carries
whatever commutes with `A`. -/
noncomputable def isotypicComponentTensorEquiv :
    S ⊗[k] (S →ₗ[A] M) ≃ₗ[A] isotypicComponent A M S :=
  .ofBijective _ (isotypicEvalCodRestrict_bijective k hEnd (A := A) (S := S) (M := M))

@[simp]
theorem isotypicComponentTensorEquiv_apply_coe (x : S ⊗[k] (S →ₗ[A] M)) :
    (isotypicComponentTensorEquiv k hEnd x : M) = isotypicEval k x := by
  rw [isotypicComponentTensorEquiv, LinearEquiv.ofBijective_apply, isotypicEvalCodRestrict,
    LinearMap.codRestrict_apply]

/-- **The component decomposition is natural in the target.**  An `A`-linear map `g : M →ₗ[A] N`
carries the `S`-isotypic component of `M` into that of `N`, and through the equivalences it is the
map `g` induces on multiplicity spaces: it acts on the second factor and on nothing else. -/
theorem isotypicComponentTensorEquiv_map_coe (g : M →ₗ[A] N) (x : S ⊗[k] (S →ₗ[A] M)) :
    (isotypicComponentTensorEquiv k hEnd (M := N)
        (AlgebraTensorModule.map (LinearMap.id (R := A) (M := S))
          (LinearMap.compRight (M := S) k g) x) : N) =
      g (isotypicComponentTensorEquiv k hEnd x : M) := by
  rw [isotypicComponentTensorEquiv_apply_coe, isotypicComponentTensorEquiv_apply_coe,
    isotypicEval_map_apply]

/-- **A module that is its own `S`-isotypic component is `S` tensored with its multiplicity
space.**  The endomorphisms of `S` are assumed to be scalars.  For a semisimple `M` the hypothesis
`h` is `IsIsotypicOfType A M S`, through `isotypicComponent_eq_top_iff`. -/
noncomputable def isotypicTensorEquiv (h : isotypicComponent A M S = ⊤) :
    S ⊗[k] (S →ₗ[A] M) ≃ₗ[A] M :=
  (isotypicComponentTensorEquiv k hEnd (A := A) (S := S) (M := M)).trans (LinearEquiv.ofTop _ h)

@[simp]
theorem isotypicTensorEquiv_apply (h : isotypicComponent A M S = ⊤)
    (x : S ⊗[k] (S →ₗ[A] M)) : isotypicTensorEquiv k hEnd h x = isotypicEval k x := by
  rw [isotypicTensorEquiv, LinearEquiv.trans_apply, LinearEquiv.ofTop_apply,
    isotypicComponentTensorEquiv_apply_coe]

-- Not `@[simp]`: `isotypicTensorEquiv_apply` already rewrites the left-hand side, after which
-- `isotypicEval_map_apply` finishes, so tagging this lemma would leave it outside simp normal
-- form.
/-- **The tensor decomposition is natural in the target.**  For `M` and `N` both their own
`S`-isotypic components, an `A`-linear map `g : M →ₗ[A] N` acts on the multiplicity space alone:
this is `TauCeti.isotypicEval_comp` read through the equivalences. -/
theorem isotypicTensorEquiv_map (hM : isotypicComponent A M S = ⊤)
    (hN : isotypicComponent A N S = ⊤) (g : M →ₗ[A] N) (x : S ⊗[k] (S →ₗ[A] M)) :
    isotypicTensorEquiv k hEnd hN
        (AlgebraTensorModule.map (LinearMap.id (R := A) (M := S))
          (LinearMap.compRight (M := S) k g) x) = g (isotypicTensorEquiv k hEnd hM x) := by
  rw [isotypicTensorEquiv_apply, isotypicTensorEquiv_apply, isotypicEval_map_apply]

/-- **Transporting a map to the multiplicity space.**  Reading
`TauCeti.isotypicTensorEquiv_map` backwards: the inverse equivalences carry an `A`-linear map
`g : M →ₗ[A] N` to `1 ⊗ (g ∘ ·)`.  For `N = M` this says that under the decomposition the
commutant of `A` in `Module.End k M` acts on the multiplicity space and trivially on `S`. -/
@[simp]
theorem isotypicTensorEquiv_symm_apply_map (hM : isotypicComponent A M S = ⊤)
    (hN : isotypicComponent A N S = ⊤) (g : M →ₗ[A] N) (y : M) :
    (isotypicTensorEquiv k hEnd hN).symm (g y) =
      AlgebraTensorModule.map (LinearMap.id (R := A) (M := S))
        (LinearMap.compRight (M := S) k g) ((isotypicTensorEquiv k hEnd hM).symm y) := by
  apply (isotypicTensorEquiv k hEnd hN).injective
  rw [LinearEquiv.apply_symm_apply, isotypicTensorEquiv_map k hEnd hM hN,
    LinearEquiv.apply_symm_apply]

end TauCeti

/-! ### A basis of the multiplicity space -/

namespace Module.Basis

open TauCeti TensorProduct

variable {k A S M ι : Type*} [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [IsSimpleModule A S]

open scoped Classical in
/-- **A basis of the multiplicity space splits the isotypic component into copies of `S`.**  For
`S` simple with only the scalars of `k` as endomorphisms and a finite basis `b` of the
multiplicity space `S →ₗ[A] M`, the map `v ↦ ∑ i, b i (v i)` is an isomorphism of `A`-modules
from `ι → S` onto the `S`-isotypic component of `M`.  This is
`TauCeti.isotypicComponentTensorEquiv` read through the coordinates of `b`, and the explicit form
of `TauCeti.nonempty_linearEquiv_isotypicComponent`: the copies of `S` are the ranges of the basis
maps, and nothing is asked of `M`. -/
noncomputable def isotypicComponentEquiv [Finite ι] (b : Basis ι k (S →ₗ[A] M))
    (hEnd : Function.Surjective (algebraMap k (Module.End A S))) :
    (ι → S) ≃ₗ[A] isotypicComponent A M S :=
  (Finsupp.linearEquivFunOnFinite A S ι).symm ≪≫ₗ (finsuppScalarRight k A S ι).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl A S) b.repr.symm ≪≫ₗ
    isotypicComponentTensorEquiv k hEnd

@[simp]
theorem isotypicComponentEquiv_apply_coe [Fintype ι] (b : Basis ι k (S →ₗ[A] M))
    (hEnd : Function.Surjective (algebraMap k (Module.End A S))) (v : ι → S) :
    (b.isotypicComponentEquiv hEnd v : M) = ∑ i, b i (v i) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single v]
  simp [isotypicComponentEquiv, Finsupp.linearEquivFunOnFinite_symm_single]

end Module.Basis

/-! ### The isotypic decomposition of a semisimple module -/

namespace TauCeti

open TensorProduct

section DirectSum

variable (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
  {κ : Type*} [DecidableEq κ] (S : κ → Type*) [∀ j, AddCommMonoid (S j)] [∀ j, Module k (S j)]
  [∀ j, Module A (S j)] [∀ j, IsScalarTower k A (S j)]
  (M : Type*) [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The sum over a family of modules `S j` of the evaluation maps
`S j ⊗[k] (S j →ₗ[A] M) →ₗ[A] M`, `s ⊗ f ↦ f s`. This construction works over semirings
and needs no additive inverses. -/
noncomputable def directSumIsotypicEval : (Π₀ j, S j ⊗[k] (S j →ₗ[A] M)) →ₗ[A] M :=
  DFinsupp.lsum ℕ fun _ => isotypicEval k

/-- On the `j`-th summand, `directSumIsotypicEval` is the evaluation map of `S j`. -/
@[simp]
theorem directSumIsotypicEval_single (j : κ) (x : S j ⊗[k] (S j →ₗ[A] M)) :
    directSumIsotypicEval k A S M (DFinsupp.single j x) = isotypicEval k x :=
  DFinsupp.lsum_single _ _ _ _

/-- `directSumIsotypicEval` factors through the direct sum of the ranges of the summands. -/
private theorem directSumIsotypicEval_eq_lsum_comp :
    directSumIsotypicEval k A S M =
      (DFinsupp.lsum ℕ fun j => (LinearMap.range (isotypicEval k (S := S j) (M := M))).subtype)
        ∘ₗ DFinsupp.mapRange.linearMap fun _ => (isotypicEval k).rangeRestrict := by
  ext j x
  simp

/-- `directSumIsotypicEval` is Mathlib's `DirectSum.toModule` for the evaluation maps: both are
`DFinsupp.lsum ℕ` by definition. -/
private theorem directSumIsotypicEval_eq_toModule :
    directSumIsotypicEval k A S M = DirectSum.toModule A κ M fun _ => isotypicEval k :=
  rfl

section Naturality

variable {A M} {N : Type*} [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- **Naturality of the summed evaluation in the target.** An `A`-linear map `g : M →ₗ[A] N`
acts on each summand through its multiplicity space alone; the factors `S j` are untouched. -/
theorem directSumIsotypicEval_comp (g : M →ₗ[A] N) :
    g ∘ₗ directSumIsotypicEval k A S M =
      directSumIsotypicEval k A S N ∘ₗ DFinsupp.mapRange.linearMap fun j =>
        AlgebraTensorModule.map (LinearMap.id (R := A) (M := S j))
          (LinearMap.compRight (M := S j) k g) := by
  ext j x
  simp

-- Not `@[simp]`, unlike `TauCeti.isotypicEval_map_apply`: the `simps` lemma
-- `DFinsupp.mapRange.linearMap_apply` already rewrites the left-hand side.
/-- The value form of `TauCeti.directSumIsotypicEval_comp`. -/
theorem directSumIsotypicEval_map_apply (g : M →ₗ[A] N) (x : Π₀ j, S j ⊗[k] (S j →ₗ[A] M)) :
    directSumIsotypicEval k A S N
        (DFinsupp.mapRange.linearMap (fun j =>
          AlgebraTensorModule.map (LinearMap.id (R := A) (M := S j))
            (LinearMap.compRight (M := S j) k g)) x) =
      g (directSumIsotypicEval k A S M x) :=
  (LinearMap.congr_fun (directSumIsotypicEval_comp k S g) x).symm

end Naturality

end DirectSum

section DirectSumRange

variable (k A : Type*) [CommSemiring k] [Ring A] [Algebra k A]
  {κ : Type*} [DecidableEq κ] (S : κ → Type*) [∀ j, AddCommGroup (S j)] [∀ j, Module k (S j)]
  [∀ j, Module A (S j)] [∀ j, IsScalarTower k A (S j)] [∀ j, IsSimpleModule A (S j)]
  (M : Type*) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The range of `directSumIsotypicEval` is the sum of the isotypic components of the `S j`. -/
theorem range_directSumIsotypicEval :
    LinearMap.range (directSumIsotypicEval k A S M) = ⨆ j, isotypicComponent A M (S j) := by
  rw [directSumIsotypicEval_eq_lsum_comp, LinearMap.range_comp_of_range_eq_top,
    ← Submodule.iSup_eq_range_dfinsupp_lsum]
  · simp only [range_isotypicEval]
  · exact LinearMap.range_eq_top.mpr <|
      (DFinsupp.mapRange_surjective _ fun _ => map_zero _).mpr fun _ =>
        LinearMap.surjective_rangeRestrict _

variable {A M}

omit [∀ j, IsSimpleModule A (S j)] in
/-- Evaluation is onto a semisimple module `M` as soon as each simple submodule of `M` is
isomorphic to one of the `S j`. The remaining `S j` need not be simple. -/
theorem directSumIsotypicEval_surjective [IsSemisimpleModule A M]
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m)) :
    Function.Surjective (directSumIsotypicEval k A S M) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← IsSemisimpleModule.sSup_simples_eq_top]
  refine sSup_le fun m hm x hx => ?_
  obtain ⟨j, ⟨e⟩⟩ := hcover m hm
  refine ⟨DFinsupp.single j (e.symm ⟨x, hx⟩ ⊗ₜ[k] (m.subtype ∘ₗ (e : S j →ₗ[A] m))), ?_⟩
  simp

end DirectSumRange

section DirectSumEquiv

variable (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A]
  {κ : Type*} [DecidableEq κ] (S : κ → Type*) [∀ j, AddCommGroup (S j)] [∀ j, Module k (S j)]
  [∀ j, Module A (S j)] [∀ j, IsScalarTower k A (S j)] [∀ j, IsSimpleModule A (S j)]
  {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- For pairwise non-isomorphic simple modules `S j` whose endomorphisms are scalars, evaluation
`⨁ⱼ S j ⊗[k] (S j →ₗ[A] M) → M` is injective. Nothing is asked of the field `k`, of the dimensions
of the `S j`, or of `M`. -/
theorem directSumIsotypicEval_injective_of_surjective_algebraMap
    (hEnd : ∀ j, Function.Surjective (algebraMap k (Module.End A (S j))))
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) :
    Function.Injective (directSumIsotypicEval k A S M) := by
  -- Each summand maps injectively onto its isotypic component, and these are independent.
  have hind : iSupIndep fun j => LinearMap.range (isotypicEval k (A := A) (S := S j) (M := M)) := by
    simpa only [range_isotypicEval] using iSupIndep_isotypicComponent A M S hS
  rw [directSumIsotypicEval_eq_toModule]
  exact hind.directSum_toModule_injective fun j ↦
    isotypicEval_injective_of_surjective_algebraMap k (hEnd j)

/-- **The isotypic decomposition of a semisimple module.** Let `S j` be pairwise non-isomorphic
simple modules whose endomorphisms are scalars, such that every simple submodule of the semisimple
module `M` is isomorphic to one of them. Then evaluation `s ⊗ f ↦ f s` is an isomorphism
`⨁ⱼ S j ⊗[k] (S j →ₗ[A] M) ≃ M` of `A`-modules. For `S j` finite-dimensional over an algebraically
closed `k`, the hypothesis `hEnd` is
`fun _ ↦ (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2`. -/
noncomputable def directSumIsotypicTensorEquiv [IsSemisimpleModule A M]
    (hEnd : ∀ j, Function.Surjective (algebraMap k (Module.End A (S j))))
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m)) :
    (Π₀ j, S j ⊗[k] (S j →ₗ[A] M)) ≃ₗ[A] M :=
  .ofBijective (directSumIsotypicEval k A S M)
    ⟨directSumIsotypicEval_injective_of_surjective_algebraMap k S hEnd hS,
      directSumIsotypicEval_surjective k S hcover⟩

/-- `directSumIsotypicTensorEquiv` is the summed evaluation map. -/
@[simp]
theorem directSumIsotypicTensorEquiv_apply [IsSemisimpleModule A M]
    (hEnd : ∀ j, Function.Surjective (algebraMap k (Module.End A (S j))))
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (x : Π₀ j, S j ⊗[k] (S j →ₗ[A] M)) :
    directSumIsotypicTensorEquiv k S hEnd hS hcover x = directSumIsotypicEval k A S M x :=
  (rfl)

-- Not `@[simp]`: `directSumIsotypicTensorEquiv_apply` and `DFinsupp.mapRange.linearMap_apply`
-- already rewrite the left-hand side.
/-- **The isotypic decomposition is natural in the target.** An `A`-linear map `g : M →ₗ[A] N`
between semisimple modules acts on each multiplicity space `S j →ₗ[A] M` by postcomposition, and
on nothing else: this is `TauCeti.directSumIsotypicEval_comp` read through the equivalences. -/
theorem directSumIsotypicTensorEquiv_map [IsSemisimpleModule A M] [IsSemisimpleModule A N]
    (hEnd : ∀ j, Function.Surjective (algebraMap k (Module.End A (S j))))
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcoverM : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (hcoverN : ∀ m : Submodule A N, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (g : M →ₗ[A] N) (x : Π₀ j, S j ⊗[k] (S j →ₗ[A] M)) :
    directSumIsotypicTensorEquiv k S hEnd hS hcoverN
        (DFinsupp.mapRange.linearMap (fun j =>
          AlgebraTensorModule.map (LinearMap.id (R := A) (M := S j))
            (LinearMap.compRight (M := S j) k g)) x) =
      g (directSumIsotypicTensorEquiv k S hEnd hS hcoverM x) := by
  rw [directSumIsotypicTensorEquiv_apply, directSumIsotypicTensorEquiv_apply,
    directSumIsotypicEval_map_apply]

/-- **Transporting a map to the multiplicity spaces.** Reading
`TauCeti.directSumIsotypicTensorEquiv_map` backwards: the inverse equivalences carry an
`A`-linear map `g : M →ₗ[A] N` to `1 ⊗ (g ∘ ·)` on every summand. For `N = M` this says that
under the decomposition the commutant of `A` acts on the multiplicity spaces and trivially on the
`S j`. -/
@[simp]
theorem directSumIsotypicTensorEquiv_symm_apply_map [IsSemisimpleModule A M]
    [IsSemisimpleModule A N]
    (hEnd : ∀ j, Function.Surjective (algebraMap k (Module.End A (S j))))
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcoverM : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (hcoverN : ∀ m : Submodule A N, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (g : M →ₗ[A] N) (y : M) :
    (directSumIsotypicTensorEquiv k S hEnd hS hcoverN).symm (g y) =
      DFinsupp.mapRange.linearMap (fun j =>
        AlgebraTensorModule.map (LinearMap.id (R := A) (M := S j))
          (LinearMap.compRight (M := S j) k g))
        ((directSumIsotypicTensorEquiv k S hEnd hS hcoverM).symm y) := by
  apply (directSumIsotypicTensorEquiv k S hEnd hS hcoverN).injective
  rw [LinearEquiv.apply_symm_apply, directSumIsotypicTensorEquiv_map k S hEnd hS hcoverM hcoverN,
    LinearEquiv.apply_symm_apply]

/-- The inverse of the isotypic decomposition sends the value `φ s` of a map `φ : S j →ₗ[A] M` to
the elementary tensor `s ⊗ φ` in the `j`-th summand. -/
@[simp]
theorem directSumIsotypicTensorEquiv_symm_apply_apply [IsSemisimpleModule A M]
    (hEnd : ∀ j, Function.Surjective (algebraMap k (Module.End A (S j))))
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    {j : κ} (φ : S j →ₗ[A] M) (s : S j) :
    (directSumIsotypicTensorEquiv k S hEnd hS hcover).symm (φ s) = DFinsupp.single j (s ⊗ₜ φ) := by
  rw [LinearEquiv.symm_apply_eq, directSumIsotypicTensorEquiv_apply, directSumIsotypicEval_single,
    isotypicEval_tmul]

/-- An element of `M` lies in the sum of the isotypic components of the `S j` with `p j` if and only
if its coordinates in the other summands of the isotypic decomposition are zero. -/
theorem mem_iSup_isotypicComponent_iff [IsSemisimpleModule A M]
    (hEnd : ∀ j, Function.Surjective (algebraMap k (Module.End A (S j))))
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (p : κ → Prop) {m : M} : m ∈ ⨆ j, ⨆ _ : p j, isotypicComponent A M (S j) ↔
      ∀ j, ¬ p j → (directSumIsotypicTensorEquiv k S hEnd hS hcover).symm m j = 0 := by
  classical
  let e := directSumIsotypicTensorEquiv k S hEnd hS hcover
  refine ⟨fun hm j hj => ?_, fun h => ?_⟩
  · suffices h : (⨆ i, ⨆ _ : p i, isotypicComponent A M (S i)) ≤
        LinearMap.ker ((DFinsupp.lapply (R := A) j).comp e.symm.toLinearMap) from h hm
    refine iSup₂_le fun i hi x hx => ?_
    rw [← range_isotypicEval k] at hx
    obtain ⟨y, rfl⟩ := hx
    have he : e.symm (isotypicEval k y) = DFinsupp.single i y := by
      rw [LinearEquiv.symm_apply_eq, directSumIsotypicTensorEquiv_apply,
        directSumIsotypicEval_single]
    have hji : j ≠ i := fun hij => hj (hij ▸ hi)
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he,
      DFinsupp.lapply_apply, DFinsupp.single_eq_of_ne hji]
  · have key (x : Π₀ j, S j ⊗[k] (S j →ₗ[A] M)) (hx : ∀ j, ¬ p j → x j = 0) :
        directSumIsotypicEval k A S M x ∈ ⨆ j, ⨆ _ : p j, isotypicComponent A M (S j) := by
      rw [← DFinsupp.sum_single (f := x), DFinsupp.sum, map_sum]
      refine sum_mem fun i hi => ?_
      have hp : p i := by_contra fun hp => DFinsupp.mem_support_iff.mp hi (hx i hp)
      rw [directSumIsotypicEval_single]
      refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hp ?_)
      rw [← range_isotypicEval k]
      exact LinearMap.mem_range_self _ _
    have hm := key _ h
    rwa [← directSumIsotypicTensorEquiv_apply k S hEnd hS hcover, LinearEquiv.apply_symm_apply]
      at hm

end DirectSumEquiv

section MultiplicitySpaces

variable (k : Type*) {A : Type*} [Field k] [Ring A] [Algebra k A]
  {κ : Type*} (S : κ → Type*) [∀ j, AddCommGroup (S j)] [∀ j, Module k (S j)]
  [∀ j, Module A (S j)] [∀ j, IsScalarTower k A (S j)] [∀ j, IsSimpleModule A (S j)]
  {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  (hEnd : ∀ j, Function.Surjective (algebraMap k (Module.End A (S j))))

/-! ### Hom spaces and endomorphism algebras through multiplicity spaces -/

open scoped Classical in
/-- **Maps out of a semisimple module are families of maps between multiplicity spaces.** Let
the `S j` be pairwise non-isomorphic simple modules whose endomorphisms are scalars, representing
every simple submodule of the semisimple module `M`. For every module `N`, postcomposition
`g ↦ (φ ↦ g ∘ φ)` identifies `M →ₗ[A] N` with the families of `k`-linear maps
`(S j →ₗ[A] M) →ₗ[k] (S j →ₗ[A] N)`. Nothing is asked of `N`, and the multiplicity spaces may be
infinite-dimensional. -/
noncomputable def linearMapEquivPiLinearMap [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m)) :
    (M →ₗ[A] N) ≃ₗ[k] Π j, (S j →ₗ[A] M) →ₗ[k] (S j →ₗ[A] N) where
  toFun g _ := LinearMap.compRight k g
  map_add' _ _ := by
    ext
    simp
  map_smul' _ _ := by
    ext
    simp
  invFun T := directSumIsotypicEval k A S N ∘ₗ
    DFinsupp.mapRange.linearMap (fun j => AlgebraTensorModule.map LinearMap.id (T j)) ∘ₗ
      (directSumIsotypicTensorEquiv k S hEnd hS hcover).symm.toLinearMap
  left_inv g := by
    ext y
    have hy := (directSumIsotypicTensorEquiv k S hEnd hS hcover).apply_symm_apply y
    rw [directSumIsotypicTensorEquiv_apply] at hy
    simpa [hy] using directSumIsotypicEval_map_apply k S g
      ((directSumIsotypicTensorEquiv k S hEnd hS hcover).symm y)
  right_inv T := by
    ext
    simp

/-- `linearMapEquivPiLinearMap` sends `g` to postcomposition by `g` on every multiplicity
space. -/
@[simp]
theorem linearMapEquivPiLinearMap_apply [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (g : M →ₗ[A] N) (j : κ) (φ : S j →ₗ[A] M) :
    linearMapEquivPiLinearMap k S hEnd hS hcover g j φ = g ∘ₗ φ :=
  (rfl)

/-- The map with prescribed action `T` on the multiplicity spaces sends the value `φ s` of
`φ : S j →ₗ[A] M` to `T j φ s`. -/
@[simp]
theorem linearMapEquivPiLinearMap_symm_apply_apply [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (T : Π j, (S j →ₗ[A] M) →ₗ[k] (S j →ₗ[A] N)) {j : κ} (φ : S j →ₗ[A] M) (s : S j) :
    (linearMapEquivPiLinearMap k S hEnd hS hcover).symm T (φ s) = T j φ s := by
  classical
  simp [linearMapEquivPiLinearMap]

/-- **The endomorphism algebra of a semisimple module is a product of full endomorphism
algebras of its multiplicity spaces.** With the `S j` as in
`TauCeti.linearMapEquivPiLinearMap`, postcomposition is an isomorphism of `k`-algebras
`Module.End A M ≃ₐ[k] Π j, Module.End k (S j →ₗ[A] M)`. -/
noncomputable def endAlgEquivPiEnd [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m)) :
    Module.End A M ≃ₐ[k] Π j, Module.End k (S j →ₗ[A] M) :=
  .ofLinearEquiv (linearMapEquivPiLinearMap k S hEnd hS hcover)
    fun _ _ => by ext; rfl

/-- `endAlgEquivPiEnd` sends `g` to postcomposition by `g` on every multiplicity
space. -/
@[simp]
theorem endAlgEquivPiEnd_apply [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (g : Module.End A M) (j : κ) (φ : S j →ₗ[A] M) :
    endAlgEquivPiEnd k S hEnd hS hcover g j φ = g ∘ₗ φ :=
  (rfl)

/-- The endomorphism with prescribed action `T` on the multiplicity spaces sends the value `φ s`
of `φ : S j →ₗ[A] M` to `T j φ s`. -/
@[simp]
theorem endAlgEquivPiEnd_symm_apply_apply [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (T : Π j, Module.End k (S j →ₗ[A] M)) {j : κ} (φ : S j →ₗ[A] M) (s : S j) :
    (endAlgEquivPiEnd k S hEnd hS hcover).symm T (φ s) = T j φ s :=
  linearMapEquivPiLinearMap_symm_apply_apply k S hEnd hS hcover T φ s

include hEnd in
/-- **The dimension of a hom space with supported finite-dimensional multiplicities.** With the
`S j` as in `TauCeti.linearMapEquivPiLinearMap` for the semisimple module `M`,
`dim Hom_A(M, N) = ∑ⱼ dim Hom_A(S j, M) · dim Hom_A(S j, N)` for finite-dimensional `M`.
Only multiplicity spaces of `N` where `M` has nonzero multiplicity need to be finite-dimensional;
only finitely many terms of the sum are nonzero. -/
theorem finrank_linearMap_eq_finsum [IsSemisimpleModule A M] [FiniteDimensional k M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (hN : ∀ j, Module.finrank k (S j →ₗ[A] M) ≠ 0 →
      FiniteDimensional k (S j →ₗ[A] N)) :
    Module.finrank k (M →ₗ[A] N) =
      ∑ᶠ j, Module.finrank k (S j →ₗ[A] M) * Module.finrank k (S j →ₗ[A] N) := by
  classical
  -- A simple module with a nonzero map to `M` embeds in `M`, so it is finite-dimensional.
  have (j : κ) : FiniteDimensional k (S j →ₗ[A] M) := by
    rcases subsingleton_or_nontrivial (S j →ₗ[A] M) with _ | _
    · infer_instance
    · obtain ⟨f, hf⟩ := exists_ne (0 : S j →ₗ[A] M)
      have : FiniteDimensional k (S j) :=
        .of_injective (f.restrictScalars k) (by simpa using LinearMap.injective_of_ne_zero hf)
      exact .of_injective (LinearMap.restrictScalarsₗ k A (S j) M k)
        (LinearMap.restrictScalars_injective _)
  have (j : κ) : FiniteDimensional k ((S j →ₗ[A] M) →ₗ[k] (S j →ₗ[A] N)) :=
    Module.finite_linearMap_of_finrank_ne_zero_imp_finite (hN j)
  rw [(linearMapEquivPiLinearMap k S hEnd hS hcover).finrank_eq, finrank_pi_eq_finsum]
  · simp_rw [Module.finrank_linearMap]
  · have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
    refine (finite_setOf_nontrivial_linearMap A M S hS).subset
      fun j (hj : Nontrivial (_ →ₗ[k] _)) => ?_
    -- A nonzero map between multiplicity spaces needs a nonzero source.
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    exact not_nontrivial _ hj

include hEnd in
/-- **The endomorphism algebra of a semisimple module with finite-dimensional multiplicity
spaces is a product of full matrix algebras.** With the `S j` as in
`TauCeti.linearMapEquivPiLinearMap`, the size of the `j`-th factor is the multiplicity
`dim Hom_A(S j, M)` of `S j` in `M`. If `M` itself is
finite-dimensional, all but finitely many factors are the zero ring. -/
theorem nonempty_end_algEquiv_pi_matrix [IsSemisimpleModule A M]
    [∀ j, FiniteDimensional k (S j →ₗ[A] M)]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m)) :
    Nonempty (Module.End A M ≃ₐ[k] Π j, Matrix (Fin (Module.finrank k (S j →ₗ[A] M)))
      (Fin (Module.finrank k (S j →ₗ[A] M))) k) := by
  classical
  exact ⟨(endAlgEquivPiEnd k S hEnd hS hcover).trans
    (AlgEquiv.piCongrRight fun _ => LinearMap.toMatrixAlgEquiv (Module.finBasis k _))⟩

end MultiplicitySpaces

/-! ### Two commuting actions with no common invariant subspace -/

section Commuting

open Module

variable {k A B M : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [Module k M]
variable [Module A M] [Module B M] [SMulCommClass A B M] [IsScalarTower k A M]
variable {S : Type*} [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S]

omit [Algebra k B] in
/-- Let `A` and `B` act on `M` by commuting actions with no common invariant `k`-subspace other
than `⊥` and `⊤`. Then the isotypic component of any simple `A`-submodule `V` is stable under `B`,
so it is all of `M`. -/
theorem isotypicComponent_eq_top_of_commuting
    (hM : ∀ p : Submodule k M, (∀ (a : A), ∀ m ∈ p, a • m ∈ p) →
      (∀ (b : B), ∀ m ∈ p, b • m ∈ p) → p = ⊥ ∨ p = ⊤)
    (V : Submodule A M) [IsSimpleModule A V] : isotypicComponent A M V = ⊤ := by
  have : SMulCommClass B A M := SMulCommClass.symm A B M
  have h := hM ((isotypicComponent A M V).restrictScalars k)
    (fun a m hm ↦ (isotypicComponent A M V).smul_mem a hm)
    (fun b m hm ↦ (DistribSMul.toLinearMap A M b).le_comap_isotypicComponent V hm)
  refine (Submodule.restrictScalars_eq_top_iff k A M).mp
    (h.resolve_left fun h ↦ ?_)
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  rw [Submodule.restrictScalars_eq_bot_iff k A M] at h
  exact (Submodule.nontrivial_iff_ne_bot.mp this) (eq_bot_iff.mpr (h ▸ V.le_isotypicComponent))

/-- Evaluation `S ⊗ W' → M` on a subspace `W'` of the multiplicity space has range stable under
both actions when `W'` is stable under `B`. -/
private theorem range_lTensor_eval_stable [IsScalarTower k B M] (W' : Submodule B (S →ₗ[A] M)) :
    let r := (isotypicEval k).restrictScalars k ∘ₗ (W'.restrictScalars k).subtype.lTensor S
    (∀ (a : A), ∀ m ∈ LinearMap.range r, a • m ∈ LinearMap.range r) ∧
      ∀ (b : B), ∀ m ∈ LinearMap.range r, b • m ∈ LinearMap.range r := by
  intro r
  have hr_tmul : ∀ (v : S) (f : W'.restrictScalars k), r (v ⊗ₜ f) = (f : S →ₗ[A] M) v :=
    fun v f ↦ isotypicEval_tmul k v (f : S →ₗ[A] M)
  constructor
  · rintro a _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul v f => exact ⟨(a • v) ⊗ₜ f, by rw [hr_tmul, hr_tmul, map_smul]⟩
    | add x y hx hy => rw [map_add, smul_add]; exact add_mem hx hy
  · rintro b _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul v f =>
      exact ⟨v ⊗ₜ ⟨b • (f : S →ₗ[A] M), W'.smul_mem b f.property⟩, by rw [hr_tmul, hr_tmul]; rfl⟩
    | add x y hx hy => rw [map_add, smul_add]; exact add_mem hx hy

/-- Let `A` and `B` act on a nonzero module `M` by commuting actions with no common invariant
`k`-subspace other than `⊥` and `⊤`. If `M` is `S`-isotypic for a simple `A`-module `S` whose
endomorphisms are scalars, then the multiplicity space `S →ₗ[A] M`, with `B` acting on the target,
is a simple `B`-module. -/
theorem isSimpleModule_linearMap_of_commuting [IsScalarTower k B M] [IsSimpleModule A S]
    [Nontrivial M] (hEnd : Function.Surjective (algebraMap k (Module.End A S)))
    (hM : ∀ p : Submodule k M, (∀ (a : A), ∀ m ∈ p, a • m ∈ p) →
      (∀ (b : B), ∀ m ∈ p, b • m ∈ p) → p = ⊥ ∨ p = ⊤)
    (htop : isotypicComponent A M S = ⊤) : IsSimpleModule B (S →ₗ[A] M) := by
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  have : Nontrivial (S →ₗ[A] M) := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    refine bot_ne_top (α := Submodule A M) (Eq.trans ?_ htop)
    rw [← range_isotypicEval k, eq_comm, LinearMap.range_eq_bot]
    ext s g
    simp [Subsingleton.elim g 0]
  refine { eq_bot_or_eq_top := fun W' ↦ ?_ }
  obtain ⟨hA, hB⟩ := range_lTensor_eval_stable (k := k) W'
  rcases hM _ hA hB with h | h
  · left
    refine (Submodule.eq_bot_iff _).mpr fun g hg ↦ LinearMap.ext fun s ↦ ?_
    simpa using LinearMap.congr_fun (LinearMap.range_eq_bot.mp h)
      (s ⊗ₜ (⟨g, hg⟩ : W'.restrictScalars k))
  · right
    -- Evaluation is injective, so already `S ⊗ W'` is all of `S ⊗ (S →ₗ[A] M)`.
    have hsurj : Function.Surjective ((W'.restrictScalars k).subtype.lTensor S) := fun z ↦ by
      obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp h (isotypicEval k z)
      exact ⟨x, isotypicEval_injective_of_surjective_algebraMap k hEnd (by simpa using hx)⟩
    have hW' := LinearMap.range_eq_top.mpr
      ((Module.FaithfullyFlat.lTensor_surjective_iff_surjective k S _).mp hsurj)
    rw [Submodule.range_subtype] at hW'
    exact (Submodule.restrictScalars_eq_top_iff k B _).mp hW'

end Commuting

end TauCeti
