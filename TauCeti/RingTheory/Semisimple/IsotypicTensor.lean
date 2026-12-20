/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import TauCeti.RingTheory.Semisimple.Multiplicity
-- Non-public: the rank criterion for a self-map to be injective is used only inside the proof of
-- injectivity on a finite-dimensional target.
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.DirectSum.Finsupp
-- Non-public: the rank of a product with finitely many nontrivial factors is used only inside the
-- proof of the hom-space dimension formula.
import TauCeti.LinearAlgebra.Pi
-- Non-public: flatness of a vector space is used only inside the proof that a multiplicity space
-- is simple for a commuting action.
import Mathlib.RingTheory.Flat.Basic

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

Injectivity asks that `S` be simple and finite-dimensional over an algebraically closed `k`, and
nothing at all of `M`.

This is the *uncounted* form of the isotypic decomposition.  A counted form is already available
— `TauCeti.nonempty_linearEquiv_isotypicComponent` writes the component as `S ^ m` with
`m = finrank k (S →ₗ[A] M)` — but it asks `M` itself to be finite-dimensional over `k`, and it
produces only an unspecified isomorphism, so it destroys any structure the multiplicity space
carries.  The tensor form asks nothing of `M` and keeps that structure: every `A`-linear map out
of `M` acts on the second factor and on nothing else (`TauCeti.isotypicEval_comp`), which is
exactly what a double-centralizer decomposition consumes.

Summing over components gives the uncounted form of the whole decomposition of a semisimple
module. For pairwise non-isomorphic simple modules `S j` that represent every simple submodule of a
semisimple `M`, evaluation is an isomorphism `⨁ⱼ S j ⊗[k] (S j →ₗ[A] M) ≃ₗ[A] M`. Injectivity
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

* `TauCeti.isotypicEval_injective`: **evaluation is injective**, for `S` simple and
  finite-dimensional over an algebraically closed `k`, with no finiteness asked of the target.
* `TauCeti.isotypicComponentTensorEquiv_map_coe` and `TauCeti.isotypicTensorEquiv_map`:
  **naturality in the target** — an `A`-linear map `M →ₗ[A] N` acts on the multiplicity space and
  on nothing else, read on the equivalences.
* `TauCeti.isotypicTensorEquiv_symm_apply_map`: the same read on the inverse — the form that,
  taking `N = M`, transports the commutant of `A` onto the multiplicity space.
* `TauCeti.range_directSumIsotypicEval`: the range of the summed evaluation is the sum of the
  isotypic components; `TauCeti.directSumIsotypicEval_surjective` and
  `TauCeti.directSumIsotypicEval_injective` give the two halves of the decomposition.
* `TauCeti.directSumIsotypicEval_comp`, `TauCeti.directSumIsotypicTensorEquiv_map` and
  `TauCeti.directSumIsotypicTensorEquiv_symm_apply_map`: naturality of the decomposition in the
  target, so that `A`-linear maps act on the multiplicity spaces alone.
* `TauCeti.finrank_linearMap_eq_finsum`: for finite-dimensional `M` and supported finite-dimensional
  multiplicity spaces of `N`,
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
variable [IsSimpleModule A S] [IsAlgClosed k] [FiniteDimensional k S]

private theorem finrank_tensor_eq_finrank_isotypicComponent [FiniteDimensional k M] :
    finrank k (S ⊗[k] (S →ₗ[A] M)) = finrank k (isotypicComponent A M S) := by
  rw [Module.finrank_tensorProduct, finrank_isotypicComponent (k := k), mul_comm]

/-- Evaluation is injective on a finite-dimensional target: it is onto the isotypic component,
and the two have the same dimension by the multiplicity theorem.  The general case reduces to
this one. -/
private theorem isotypicEval_injective_of_finiteDimensional [FiniteDimensional k M] :
    Function.Injective (isotypicEval k (A := A) (S := S) (M := M)) := by
  have : FiniteDimensional k (isotypicComponent A M S) :=
    .of_injective ((isotypicComponent A M S).subtype.restrictScalars k) Subtype.val_injective
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (isotypicEvalCodRestrict k (A := A) (S := S) (M := M)).restrictScalars k)
    (finrank_tensor_eq_finrank_isotypicComponent k)).2
      (isotypicEvalCodRestrict_surjective k (A := A) (S := S) (M := M))
  exact fun _ _ h ↦ hinj (Subtype.ext h)

/-- **Evaluation is injective.**  Only `S` is asked to be simple and finite-dimensional over the
algebraically closed field `k`; the target `M` is arbitrary. -/
theorem isotypicEval_injective :
    Function.Injective (isotypicEval k (A := A) (S := S) (M := M)) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨t, rfl⟩ := TensorProduct.exists_finset x
  -- Collect the ranges of the maps occurring in the sum into one finite-dimensional submodule.
  obtain ⟨F, hF⟩ : ∃ F : (t → S) →ₗ[A] M,
      ∀ (p : t) (s : S), F (Pi.single p s) = (p : S × (S →ₗ[A] M)).2 s :=
    ⟨LinearMap.lsum A (fun _ : t ↦ S) ℕ (fun p ↦ (p : S × (S →ₗ[A] M)).2),
      LinearMap.lsum_piSingle A _ ℕ _⟩
  have hFD : FiniteDimensional k (LinearMap.range F) :=
    Module.Finite.of_surjective (F.rangeRestrict.restrictScalars k) F.surjective_rangeRestrict
  have hmem : ∀ (p : t) (s : S), (p : S × (S →ₗ[A] M)).2 s ∈ LinearMap.range F :=
    fun p s ↦ ⟨Pi.single p s, hF p s⟩
  -- Over that submodule the sum vanishes, hence is zero by the finite-dimensional case.
  have hzero : ∑ p : t, (p : S × (S →ₗ[A] M)).1 ⊗ₜ[k]
      ((p : S × (S →ₗ[A] M)).2.codRestrict (LinearMap.range F) (hmem p)) = 0 := by
    refine (injective_iff_map_eq_zero _).mp
      (isotypicEval_injective_of_finiteDimensional k (A := A) (S := S)
        (M := LinearMap.range F)) _ ?_
    rw [← Submodule.coe_eq_zero]
    simp only [map_sum, isotypicEval_tmul, Submodule.coe_sum, LinearMap.codRestrict_apply]
    rw [Finset.sum_coe_sort t fun q : S × (S →ₗ[A] M) ↦ q.2 q.1]
    simpa using hx
  -- Pushing back along the inclusion recovers the original sum.
  have := congrArg (AlgebraTensorModule.map (LinearMap.id (R := A) (M := S))
    (LinearMap.compRight (M := S) k (LinearMap.range F).subtype)) hzero
  rw [← Finset.sum_coe_sort t fun q : S × (S →ₗ[A] M) ↦ q.1 ⊗ₜ[k] q.2]
  simpa using this

private theorem isotypicEvalCodRestrict_bijective :
    Function.Bijective (isotypicEvalCodRestrict k (A := A) (S := S) (M := M)) :=
  ⟨fun _ _ h ↦ isotypicEval_injective k (congrArg Subtype.val h),
    isotypicEvalCodRestrict_surjective k⟩

/-! ### The tensor decomposition -/

/-- **An isotypic component is its type tensored with its multiplicity space.**  Evaluation
`s ⊗ f ↦ f s` is an isomorphism of `A`-modules from `S ⊗[k] (S →ₗ[A] M)` onto the `S`-isotypic
component of `M`.  The `A`-action is on the left factor only, so the multiplicity space carries
whatever commutes with `A`. -/
noncomputable def isotypicComponentTensorEquiv :
    S ⊗[k] (S →ₗ[A] M) ≃ₗ[A] isotypicComponent A M S :=
  .ofBijective _ (isotypicEvalCodRestrict_bijective k (A := A) (S := S) (M := M))

@[simp]
theorem isotypicComponentTensorEquiv_apply_coe (x : S ⊗[k] (S →ₗ[A] M)) :
    (isotypicComponentTensorEquiv k x : M) = isotypicEval k x := by
  rw [isotypicComponentTensorEquiv, LinearEquiv.ofBijective_apply, isotypicEvalCodRestrict,
    LinearMap.codRestrict_apply]

/-- **The component decomposition is natural in the target.**  An `A`-linear map `g : M →ₗ[A] N`
carries the `S`-isotypic component of `M` into that of `N`, and through the equivalences it is the
map `g` induces on multiplicity spaces: it acts on the second factor and on nothing else. -/
theorem isotypicComponentTensorEquiv_map_coe (g : M →ₗ[A] N) (x : S ⊗[k] (S →ₗ[A] M)) :
    (isotypicComponentTensorEquiv k (M := N)
        (AlgebraTensorModule.map (LinearMap.id (R := A) (M := S))
          (LinearMap.compRight (M := S) k g) x) : N) =
      g (isotypicComponentTensorEquiv k x : M) := by
  rw [isotypicComponentTensorEquiv_apply_coe, isotypicComponentTensorEquiv_apply_coe,
    isotypicEval_map_apply]

/-- **A module that is its own `S`-isotypic component is `S` tensored with its multiplicity
space.**  For a semisimple `M` the hypothesis is `IsIsotypicOfType A M S`, through
`isotypicComponent_eq_top_iff`. -/
noncomputable def isotypicTensorEquiv (h : isotypicComponent A M S = ⊤) :
    S ⊗[k] (S →ₗ[A] M) ≃ₗ[A] M :=
  (isotypicComponentTensorEquiv k (A := A) (S := S) (M := M)).trans (LinearEquiv.ofTop _ h)

@[simp]
theorem isotypicTensorEquiv_apply (h : isotypicComponent A M S = ⊤)
    (x : S ⊗[k] (S →ₗ[A] M)) : isotypicTensorEquiv k h x = isotypicEval k x := by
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
    isotypicTensorEquiv k hN
        (AlgebraTensorModule.map (LinearMap.id (R := A) (M := S))
          (LinearMap.compRight (M := S) k g) x) = g (isotypicTensorEquiv k hM x) := by
  rw [isotypicTensorEquiv_apply, isotypicTensorEquiv_apply, isotypicEval_map_apply]

/-- **Transporting a map to the multiplicity space.**  Reading
`TauCeti.isotypicTensorEquiv_map` backwards: the inverse equivalences carry an `A`-linear map
`g : M →ₗ[A] N` to `1 ⊗ (g ∘ ·)`.  For `N = M` this says that under the decomposition the
commutant of `A` in `Module.End k M` acts on the multiplicity space and trivially on `S`. -/
@[simp]
theorem isotypicTensorEquiv_symm_apply_map (hM : isotypicComponent A M S = ⊤)
    (hN : isotypicComponent A N S = ⊤) (g : M →ₗ[A] N) (y : M) :
    (isotypicTensorEquiv k hN).symm (g y) =
      AlgebraTensorModule.map (LinearMap.id (R := A) (M := S))
        (LinearMap.compRight (M := S) k g) ((isotypicTensorEquiv k hM).symm y) := by
  apply (isotypicTensorEquiv k hN).injective
  rw [LinearEquiv.apply_symm_apply, isotypicTensorEquiv_map k hM hN, LinearEquiv.apply_symm_apply]

end TauCeti

/-! ### A basis of the multiplicity space -/

namespace Module.Basis

open TauCeti TensorProduct

variable {k A S M ι : Type*} [Field k] [Ring A] [Algebra k A]
variable [AddCommGroup S] [Module k S] [Module A S] [IsScalarTower k A S]
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [IsSimpleModule A S] [IsAlgClosed k] [FiniteDimensional k S]

open scoped Classical in
/-- **A basis of the multiplicity space splits the isotypic component into copies of `S`.**  For
`S` simple and finite-dimensional over the algebraically closed field `k` and a finite basis `b` of
the multiplicity space `S →ₗ[A] M`, the map `v ↦ ∑ i, b i (v i)` is an isomorphism of `A`-modules
from `ι → S` onto the `S`-isotypic component of `M`.  This is
`TauCeti.isotypicComponentTensorEquiv` read through the coordinates of `b`, and the explicit form
of `TauCeti.nonempty_linearEquiv_isotypicComponent`: the copies of `S` are the ranges of the basis
maps, and nothing is asked of `M`. -/
noncomputable def isotypicComponentEquiv [Finite ι] (b : Basis ι k (S →ₗ[A] M)) :
    (ι → S) ≃ₗ[A] isotypicComponent A M S :=
  (Finsupp.linearEquivFunOnFinite A S ι).symm ≪≫ₗ (finsuppScalarRight k A S ι).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl A S) b.repr.symm ≪≫ₗ
    isotypicComponentTensorEquiv k

@[simp]
theorem isotypicComponentEquiv_apply_coe [Fintype ι] (b : Basis ι k (S →ₗ[A] M)) (v : ι → S) :
    (b.isotypicComponentEquiv v : M) = ∑ i, b i (v i) := by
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

variable (k : Type*) {A : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  {κ : Type*} [DecidableEq κ] (S : κ → Type*) [∀ j, AddCommGroup (S j)] [∀ j, Module k (S j)]
  [∀ j, Module A (S j)] [∀ j, IsScalarTower k A (S j)] [∀ j, IsSimpleModule A (S j)]
  [∀ j, FiniteDimensional k (S j)]
  {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- For pairwise non-isomorphic simple modules `S j`, finite-dimensional over the algebraically
closed field `k`, evaluation `⨁ⱼ S j ⊗[k] (S j →ₗ[A] M) → M` is injective. No finiteness is asked
of `M`. -/
theorem directSumIsotypicEval_injective (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) :
    Function.Injective (directSumIsotypicEval k A S M) := by
  -- Each summand maps injectively onto its isotypic component, and these are independent.
  have hind : iSupIndep fun j => LinearMap.range (isotypicEval k (A := A) (S := S j) (M := M)) := by
    simpa only [range_isotypicEval] using iSupIndep_isotypicComponent A M S hS
  rw [directSumIsotypicEval_eq_lsum_comp, LinearMap.coe_comp]
  exact hind.dfinsupp_lsum_injective.comp <|
    (DFinsupp.mapRange_injective _ fun _ => map_zero _).mpr fun _ =>
      (LinearMap.injective_rangeRestrict_iff _).mpr (isotypicEval_injective k)

/-- **The isotypic decomposition of a semisimple module.** Let `S j` be pairwise non-isomorphic
simple modules, finite-dimensional over the algebraically closed field `k`, such that every simple
submodule of the semisimple module `M` is isomorphic to one of them. Then evaluation
`s ⊗ f ↦ f s` is an isomorphism `⨁ⱼ S j ⊗[k] (S j →ₗ[A] M) ≃ M` of `A`-modules. -/
noncomputable def directSumIsotypicTensorEquiv [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m)) :
    (Π₀ j, S j ⊗[k] (S j →ₗ[A] M)) ≃ₗ[A] M :=
  .ofBijective (directSumIsotypicEval k A S M)
    ⟨directSumIsotypicEval_injective k S hS, directSumIsotypicEval_surjective k S hcover⟩

/-- `directSumIsotypicTensorEquiv` is the summed evaluation map. -/
@[simp]
theorem directSumIsotypicTensorEquiv_apply [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (x : Π₀ j, S j ⊗[k] (S j →ₗ[A] M)) :
    directSumIsotypicTensorEquiv k S hS hcover x = directSumIsotypicEval k A S M x :=
  (rfl)

-- Not `@[simp]`: `directSumIsotypicTensorEquiv_apply` and `DFinsupp.mapRange.linearMap_apply`
-- already rewrite the left-hand side.
/-- **The isotypic decomposition is natural in the target.** An `A`-linear map `g : M →ₗ[A] N`
between semisimple modules acts on each multiplicity space `S j →ₗ[A] M` by postcomposition, and
on nothing else: this is `TauCeti.directSumIsotypicEval_comp` read through the equivalences. -/
theorem directSumIsotypicTensorEquiv_map [IsSemisimpleModule A M] [IsSemisimpleModule A N]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcoverM : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (hcoverN : ∀ m : Submodule A N, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (g : M →ₗ[A] N) (x : Π₀ j, S j ⊗[k] (S j →ₗ[A] M)) :
    directSumIsotypicTensorEquiv k S hS hcoverN
        (DFinsupp.mapRange.linearMap (fun j =>
          AlgebraTensorModule.map (LinearMap.id (R := A) (M := S j))
            (LinearMap.compRight (M := S j) k g)) x) =
      g (directSumIsotypicTensorEquiv k S hS hcoverM x) := by
  rw [directSumIsotypicTensorEquiv_apply, directSumIsotypicTensorEquiv_apply,
    directSumIsotypicEval_map_apply]

/-- **Transporting a map to the multiplicity spaces.** Reading
`TauCeti.directSumIsotypicTensorEquiv_map` backwards: the inverse equivalences carry an
`A`-linear map `g : M →ₗ[A] N` to `1 ⊗ (g ∘ ·)` on every summand. For `N = M` this says that
under the decomposition the commutant of `A` acts on the multiplicity spaces and trivially on the
`S j`. -/
@[simp]
theorem directSumIsotypicTensorEquiv_symm_apply_map [IsSemisimpleModule A M]
    [IsSemisimpleModule A N] (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcoverM : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (hcoverN : ∀ m : Submodule A N, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (g : M →ₗ[A] N) (y : M) :
    (directSumIsotypicTensorEquiv k S hS hcoverN).symm (g y) =
      DFinsupp.mapRange.linearMap (fun j =>
        AlgebraTensorModule.map (LinearMap.id (R := A) (M := S j))
          (LinearMap.compRight (M := S j) k g))
        ((directSumIsotypicTensorEquiv k S hS hcoverM).symm y) := by
  apply (directSumIsotypicTensorEquiv k S hS hcoverN).injective
  rw [LinearEquiv.apply_symm_apply, directSumIsotypicTensorEquiv_map k S hS hcoverM hcoverN,
    LinearEquiv.apply_symm_apply]

/-- The inverse of the isotypic decomposition sends the value `φ s` of a map `φ : S j →ₗ[A] M` to
the elementary tensor `s ⊗ φ` in the `j`-th summand. -/
@[simp]
theorem directSumIsotypicTensorEquiv_symm_apply_apply [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    {j : κ} (φ : S j →ₗ[A] M) (s : S j) :
    (directSumIsotypicTensorEquiv k S hS hcover).symm (φ s) = DFinsupp.single j (s ⊗ₜ φ) := by
  rw [LinearEquiv.symm_apply_eq, directSumIsotypicTensorEquiv_apply, directSumIsotypicEval_single,
    isotypicEval_tmul]

end DirectSumEquiv

private theorem finiteDimensional_linearMap_of_finrank_ne_zero {k X Y : Type*} [Field k]
    [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    [AddCommGroup Y] [Module k Y]
    (hY : Module.finrank k X ≠ 0 → FiniteDimensional k Y) :
    FiniteDimensional k (X →ₗ[k] Y) := by
  by_cases hX : Module.finrank k X = 0
  · have : Subsingleton X := Module.finrank_zero_iff.mp hX
    infer_instance
  · have := hY hX
    infer_instance

section MultiplicitySpaces

variable (k : Type*) {A : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  {κ : Type*} (S : κ → Type*) [∀ j, AddCommGroup (S j)] [∀ j, Module k (S j)]
  [∀ j, Module A (S j)] [∀ j, IsScalarTower k A (S j)] [∀ j, IsSimpleModule A (S j)]
  [∀ j, FiniteDimensional k (S j)]
  {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-! ### Hom spaces and endomorphism algebras through multiplicity spaces -/

open scoped Classical in
/-- **Maps out of a semisimple module are families of maps between multiplicity spaces.** Let
the `S j` be pairwise non-isomorphic simple modules, finite-dimensional over the algebraically
closed field `k`, representing every simple submodule of the semisimple module `M`. For every
module `N`, postcomposition `g ↦ (φ ↦ g ∘ φ)` identifies `M →ₗ[A] N` with the families of
`k`-linear maps `(S j →ₗ[A] M) →ₗ[k] (S j →ₗ[A] N)`. Nothing is asked of `N`, and the multiplicity
spaces may be infinite-dimensional. -/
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
      (directSumIsotypicTensorEquiv k S hS hcover).symm.toLinearMap
  left_inv g := by
    ext y
    have hy := (directSumIsotypicTensorEquiv k S hS hcover).apply_symm_apply y
    rw [directSumIsotypicTensorEquiv_apply] at hy
    simpa [hy] using directSumIsotypicEval_map_apply k S g
      ((directSumIsotypicTensorEquiv k S hS hcover).symm y)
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
    linearMapEquivPiLinearMap k S hS hcover g j φ = g ∘ₗ φ :=
  (rfl)

/-- The map with prescribed action `T` on the multiplicity spaces sends the value `φ s` of
`φ : S j →ₗ[A] M` to `T j φ s`. -/
@[simp]
theorem linearMapEquivPiLinearMap_symm_apply_apply [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (T : Π j, (S j →ₗ[A] M) →ₗ[k] (S j →ₗ[A] N)) {j : κ} (φ : S j →ₗ[A] M) (s : S j) :
    (linearMapEquivPiLinearMap k S hS hcover).symm T (φ s) = T j φ s := by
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
  .ofLinearEquiv (linearMapEquivPiLinearMap k S hS hcover)
    fun _ _ => by ext; rfl

/-- `endAlgEquivPiEnd` sends `g` to postcomposition by `g` on every multiplicity
space. -/
@[simp]
theorem endAlgEquivPiEnd_apply [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (g : Module.End A M) (j : κ) (φ : S j →ₗ[A] M) :
    endAlgEquivPiEnd k S hS hcover g j φ = g ∘ₗ φ :=
  (rfl)

/-- The endomorphism with prescribed action `T` on the multiplicity spaces sends the value `φ s`
of `φ : S j →ₗ[A] M` to `T j φ s`. -/
@[simp]
theorem endAlgEquivPiEnd_symm_apply_apply [IsSemisimpleModule A M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (T : Π j, Module.End k (S j →ₗ[A] M)) {j : κ} (φ : S j →ₗ[A] M) (s : S j) :
    (endAlgEquivPiEnd k S hS hcover).symm T (φ s) = T j φ s :=
  linearMapEquivPiLinearMap_symm_apply_apply k S hS hcover T φ s

/-- Maps out of a finite-dimensional semisimple module are finite-dimensional when the target
multiplicities are finite-dimensional on the support of the source multiplicities. -/
theorem finiteDimensional_linearMap_of_supported
    [IsSemisimpleModule A M] [FiniteDimensional k M]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (hcover : ∀ m : Submodule A M, IsSimpleModule A m → ∃ j, Nonempty (S j ≃ₗ[A] m))
    (hN : ∀ j, Module.finrank k (S j →ₗ[A] M) ≠ 0 →
      FiniteDimensional k (S j →ₗ[A] N)) : FiniteDimensional k (M →ₗ[A] N) := by
  classical
  have (j : κ) : FiniteDimensional k ((S j →ₗ[A] M) →ₗ[k] (S j →ₗ[A] N)) :=
    finiteDimensional_linearMap_of_finrank_ne_zero (hN j)
  have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  let s := (finite_setOf_nontrivial_linearMap A M S hS).toFinset
  have (j : {j // j ∉ s}) : Subsingleton (S j →ₗ[A] M) :=
    not_nontrivial_iff_subsingleton.mp (by simpa [s] using j.property)
  exact Module.Finite.equiv ((linearMapEquivPiLinearMap k S hS hcover).trans
    (LinearEquiv.piEquivPiSubtypeProd k (· ∈ s)
      (fun j => (S j →ₗ[A] M) →ₗ[k] (S j →ₗ[A] N)))).symm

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
  have (j : κ) : FiniteDimensional k ((S j →ₗ[A] M) →ₗ[k] (S j →ₗ[A] N)) :=
    finiteDimensional_linearMap_of_finrank_ne_zero (hN j)
  rw [(linearMapEquivPiLinearMap k S hS hcover).finrank_eq, finrank_pi_eq_finsum]
  · apply finsum_congr
    intro j
    by_cases hM : Module.finrank k (S j →ₗ[A] M) = 0
    · have : Subsingleton (S j →ₗ[A] M) := Module.finrank_zero_iff.mp hM
      simp only [Module.finrank_zero_of_subsingleton, zero_mul]
    · have := hN j hM
      exact Module.finrank_linearMap k k _ _
  · have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
    refine (finite_setOf_nontrivial_linearMap A M S hS).subset
      fun j (hj : Nontrivial (_ →ₗ[k] _)) => ?_
    -- A nonzero map between multiplicity spaces needs a nonzero source.
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    exact not_nontrivial _ hj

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
  exact ⟨(endAlgEquivPiEnd k S hS hcover).trans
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

/-- Let `A` and `B` act on a finite-dimensional `M` by commuting actions with no common invariant
`k`-subspace other than `⊥` and `⊤`, over an algebraically closed field `k`. If `M` is
`S`-isotypic for a finite-dimensional simple `A`-module `S`, then the multiplicity space
`S →ₗ[A] M`, with `B` acting on the target, is a simple `B`-module. -/
theorem isSimpleModule_linearMap_of_commuting [IsScalarTower k B M] [IsSimpleModule A S]
    [IsAlgClosed k] [FiniteDimensional k S]
    [FiniteDimensional k M] [Nontrivial M]
    (hM : ∀ p : Submodule k M, (∀ (a : A), ∀ m ∈ p, a • m ∈ p) →
      (∀ (b : B), ∀ m ∈ p, b • m ∈ p) → p = ⊥ ∨ p = ⊤)
    (htop : isotypicComponent A M S = ⊤) : IsSimpleModule B (S →ₗ[A] M) := by
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  have : FiniteDimensional k (S →ₗ[A] M) :=
    Module.Finite.of_injective (LinearMap.restrictScalarsₗ k A S M k)
      (LinearMap.restrictScalars_injective _)
  have hM_rank : finrank k M = finrank k S * finrank k (S →ₗ[A] M) := by
    rw [← ((isotypicTensorEquiv k htop).restrictScalars k).finrank_eq,
      Module.finrank_tensorProduct]
  have : Nontrivial (S →ₗ[A] M) := Module.finrank_pos_iff.mp
    (Nat.pos_of_mul_pos_left (hM_rank ▸ Module.finrank_pos : 0 < _))
  refine { eq_bot_or_eq_top := fun W' ↦ ?_ }
  have hr : Function.Injective
      ((isotypicEval k).restrictScalars k ∘ₗ (W'.restrictScalars k).subtype.lTensor S) :=
    (isotypicEval_injective k).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
  have hrank := LinearMap.finrank_range_of_inj hr
  rw [Module.finrank_tensorProduct] at hrank
  have hS0 : 0 < finrank k S := Module.finrank_pos
  obtain ⟨hA, hB⟩ := range_lTensor_eval_stable (k := k) W'
  rcases hM _ hA hB with h | h
  · left
    rw [h, finrank_bot, eq_comm, mul_eq_zero, Submodule.finrank_eq_zero] at hrank
    exact (Submodule.restrictScalars_eq_bot_iff k B _).mp (hrank.resolve_left hS0.ne')
  · right
    rw [h, finrank_top, hM_rank] at hrank
    exact (Submodule.restrictScalars_eq_top_iff k B _).mp
      (Submodule.eq_top_of_finrank_eq (Nat.eq_of_mul_eq_mul_left hS0 hrank).symm)

end Commuting

end TauCeti
