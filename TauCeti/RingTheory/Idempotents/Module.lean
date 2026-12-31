/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Projection
public import TauCeti.Algebra.Module.Submodule.Pointwise
public import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
public import TauCeti.Algebra.Star.Projection.Family
public import TauCeti.LinearAlgebra.Dimension.DirectSum
public import TauCeti.LinearAlgebra.Pi.Decomposition
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# A complete family of orthogonal idempotents decomposes every module

Let `R` be a semiring and let `e : ι → R` be a *complete orthogonal family of idempotents*:
`eᵢ eⱼ = 0` for `i ≠ j` and `∑ᵢ eᵢ = 1`. Then every left `R`-module `M` splits as an internal
direct sum of the `S`-submodules `eᵢ • M`,

`M = ⨁ᵢ eᵢ M`,

the component of `x` in position `i` being `eᵢ • x`. This file proves that
(`TauCeti.isInternal_smul_top`) and records the dimension count `dim M = ∑ᵢ dim (eᵢ M)` that
follows over a division ring.

For families of module endomorphisms it also records `TauCeti.ProjectionFamilyNondegenerate` and
`TauCeti.projectionFamilyOverlap_injective`: an orthogonal target family and a source family
summing to the identity have injective overlap when every matched target map is injective on the
source range. The source maps need not be idempotent or orthogonal.

Mathlib has the family (`CompleteOrthogonalIdempotents`) and the converse direction — a
decomposition of `R` itself into left ideals produces such a family
(`DirectSum.completeOrthogonalIdempotents_idempotent`) — but not the decomposition of an arbitrary
module that the family induces.

## The pieces

The piece `eᵢ M` is Mathlib's pointwise action `e i • (⊤ : Submodule S M)` (scoped in `Pointwise`),
so no new definition is introduced for it and Mathlib's pointwise API —
`Submodule.pointwise_smul_def`, `Submodule.mem_smul_pointwise_iff_exists`,
`Submodule.smul_mem_pointwise_smul` — applies to the statements below as it stands.

## The two scalar rings

The pieces `eᵢ • M` are *not* `R`-submodules: `R` is noncommutative in the intended applications,
and `r • (eᵢ • x)` need not lie in `eᵢ • M`. They are submodules over any second ring `S` whose
action on `M` commutes with that of `R`, that is, under `SMulCommClass R S M`, which is exactly
what makes multiplication by `e` an `S`-linear map (`DistribSMul.toLinearMap`) and is exactly the
hypothesis of Mathlib's pointwise action on `Submodule S M`; carrying that ambient `S` is what
makes the dimension count below available. Taking `S = ℕ` recovers the decomposition as additive
submonoids, and an `S`-algebra structure on `R` together with `IsScalarTower S R M` supplies the
hypothesis in the intended applications.

## Main definitions

* `CompleteOrthogonalIdempotents.smulTopPiEquiv` identifies the module with the product of
  the pieces `eᵢ • M`. Its inverse adds the coordinates.
* `TauCeti.smulTopMap S e f`: the restriction of an `R`-linear map `f : M →ₗ[R] N` to
  `e • M →ₗ[S] e • N`.
* `IsIdempotentElem.smulTopSubmoduleEquiv`: for an idempotent `e` of a ring `A`, the
  corner of an `A`-submodule containing `eM` is `eM`.

## Main results

* `CompleteOrthogonalIdempotents.isPiDecomposition_smulTopRetraction`: for a finite complete
  orthogonal family, the inclusions of the pieces `eᵢ • M` and the retractions onto them form a
  `LinearMap.IsPiDecomposition`.
* `IsIdempotentElem.smulTopRetraction_comp_subtype`: for an idempotent `e`, multiplication by `e`
  as a map `M → e • M` (`TauCeti.smulTopRetraction`) retracts `M` onto the piece `e • M`.
* `IsIdempotentElem.mem_smul_top_iff_smul_eq_self`: for an idempotent `e`, membership in
  `e • M` is the fixed-point condition `e • x = x`. The scalar `e` needs only a distributive
  monoid action on `M`.
* `Module.End.smul_top_eq_range`: for an endomorphism `f`, the piece `f • M` is `range f`.
* `TauCeti.isInternal_smul_top`: **the decomposition** `M = ⨁ᵢ eᵢ M`, with the component of `x` at
  `i` being `eᵢ • x` (`TauCeti.coe_ofBijective_coeLinearMap_symm_apply_smul_top`).
  `TauCeti.isInternal_smul_top_of_sum_eq_one` is the form for an arbitrary index type, where the
  `eᵢ` over a finite set add up to `1`, and `TauCeti.isInternal_range_of_sum_eq` its case of
  endomorphisms, whose pieces are their ranges.
* `TauCeti.smul_coeLinearMap_smul_top`: multiplying by `eᵢ` reads off the `i`-th component of a
  sum. This is what makes the sum direct.
* `IsIdempotentElem.isCompl_smul_top_one_sub_smul_top`: a single idempotent splits `M` as
  `e • M ⊕ (1 - e) • M`.
* `IsIdempotentElem.projective_smul_top`, `IsIdempotentElem.flat_smul_top`: the piece `e • M` is
  a direct summand, so it inherits projectivity and flatness from `M`. Finiteness holds for any
  scalar `e` (`Submodule.finite_smul_top`).
* `TauCeti.finrank_eq_sum_finrank_smul_top`: for a module finite-dimensional over a division
  ring `S`, the dimensions of the pieces add up to the dimension of the module.
* `IsIdempotentElem.instModuleCornerSmulTop`: for a single idempotent `e`, the piece `e • M` is a
  module over the corner ring `eAe` (`IsIdempotentElem.Corner`), which acts by restricting the
  action of `A`, as recorded by `IsIdempotentElem.Corner.coe_smul`. This is the module structure the
  corner functor `M ↦ eM` of Morita theory is built on.
* `IsIdempotentElem.finite_corner_smul_top`: the piece `e • M` is finitely generated over `eAe` when
  `M` is finitely generated over `A` and `A` is a finite algebra over a commutative semiring. Some
  finiteness of `A` is needed: over an arbitrary ring, `eA` need not be finitely generated as a left
  module over `eAe`.
* `TauCeti.isIdempotentElem_of_smul_eq_self`: an element `e ∈ A` that fixes `S` pointwise and
  annihilates the kernel of `Algebra.lsmul` is automatically idempotent.
* `TauCeti.IsIndecomposableModule.forall_smul_eq_zero_or_forall_smul_eq_self`: a central
  idempotent acts on a module by an idempotent endomorphism, so it acts on an indecomposable module
  as `0` or as `1`.
* `TauCeti.IsIndecomposableModule.existsUnique_forall_smul_eq_self`: hence an indecomposable module
  is fixed by exactly one term of a complete orthogonal family of central idempotents and killed by
  the others.

## References

The decomposition of a module along a complete orthogonal family of idempotents is the classical
*Peirce decomposition*; see T. Y. Lam, *A First Course in Noncommutative Rings*, §21, or
Assem--Simson--Skowroński, *Elements of the Representation Theory of Associative Algebras I*,
Ch. I.4.
-/

public section

open scoped DirectSum Pointwise

namespace IsIdempotentElem

variable {S M R : Type*} [Semiring S] [Monoid R]
  [AddCommMonoid M] [Module S M] [DistribMulAction R M] [SMulCommClass R S M]

/-- **Membership in `e • M` for an idempotent `e` is a fixed-point condition.** This is Mathlib's
`LinearMap.IsIdempotentElem.mem_range_iff` for the idempotent endomorphism `x ↦ e • x`, whose range
is the piece `e • M`. -/
theorem mem_smul_top_iff_smul_eq_self {e : R} (he : IsIdempotentElem e) {x : M} :
    x ∈ e • (⊤ : Submodule S M) ↔ e • x = x := by
  rw [Submodule.pointwise_smul_def, Submodule.map_top]
  exact LinearMap.IsIdempotentElem.mem_range_iff (he.map (DistribMulAction.toModuleEnd S M))

/-- Multiplication by an idempotent `e` fixes `e • M` pointwise. -/
theorem smul_eq_self_of_mem_smul_top {e : R} (he : IsIdempotentElem e) {x : M}
    (hx : x ∈ e • (⊤ : Submodule S M)) : e • x = x :=
  he.mem_smul_top_iff_smul_eq_self.1 hx

end IsIdempotentElem

namespace Module.End

variable {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M]

/-- **An endomorphism acting on `⊤` gives its range**: the piece `f • M` cut out by an
endomorphism `f : Module.End S M`, acting through Mathlib's pointwise action, is `range f`. -/
theorem smul_top_eq_range (f : Module.End S M) :
    f • (⊤ : Submodule S M) = LinearMap.range f := by
  rw [Submodule.pointwise_smul_def, Submodule.map_top]
  exact congrArg LinearMap.range <| LinearMap.ext fun x ↦ by
    rw [DistribSMul.toLinearMap_apply, Module.End.smul_def]

end Module.End

namespace TauCeti

section Map

variable (S : Type*) {M N P R : Type*} [Semiring S] [Semiring R]
  [AddCommMonoid M] [Module S M] [Module R M] [SMulCommClass R S M]
  [AddCommMonoid N] [Module S N] [Module R N] [SMulCommClass R S N]
  [AddCommMonoid P] [Module S P] [Module R P] [SMulCommClass R S P]
  [LinearMap.CompatibleSMul M N S R]

/-- **The pieces are natural in the module**: an `R`-linear map carries `e • M` into `e • N`. -/
theorem smul_top_le_comap_smul_top (e : R) (f : M →ₗ[R] N) :
    e • (⊤ : Submodule S M) ≤ (e • (⊤ : Submodule S N)).comap (f.restrictScalars S) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, map_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ trivial

/-- The restriction of an `R`-linear map `M → N` to the pieces cut out by `e`, an `S`-linear map
`e • M → e • N`. This is `TauCeti.smul_top_le_comap_smul_top` promoted to the map it describes. -/
def smulTopMap (e : R) (f : M →ₗ[R] N) :
    ↥(e • (⊤ : Submodule S M)) →ₗ[S] ↥(e • (⊤ : Submodule S N)) :=
  (f.restrictScalars S).restrict (smul_top_le_comap_smul_top S e f)

variable {S}

@[simp]
theorem coe_smulTopMap_apply (e : R) (f : M →ₗ[R] N) (x : ↥(e • (⊤ : Submodule S M))) :
    (smulTopMap S e f x : N) = f (x : M) :=
  LinearMap.coe_restrict_apply _ x

/-- **The restriction to the pieces is functorial**: the identity restricts to the identity. -/
@[simp]
theorem smulTopMap_id [LinearMap.CompatibleSMul M M S R] (e : R) :
    smulTopMap S e (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  ext x
  simp

/-- **The restriction to the pieces is functorial**: a composite restricts to the composite of the
restrictions. -/
@[simp]
theorem smulTopMap_comp [LinearMap.CompatibleSMul N P S R] [LinearMap.CompatibleSMul M P S R]
    (e : R) (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    smulTopMap S e (g.comp f) = (smulTopMap S e g).comp (smulTopMap S e f) := by
  ext x
  simp

end Map

section Equiv

variable {M N R : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- An `R`-linear equivalence restricts to an `S`-linear equivalence on the pieces cut out by a
scalar `e`. -/
def _root_.LinearEquiv.smulTopCongr (f : M ≃ₗ[R] N) (S : Type*) [Semiring S]
    [Module S M] [Module S N] [SMulCommClass R S M] [SMulCommClass R S N]
    [LinearMap.CompatibleSMul M N S R] [LinearMap.CompatibleSMul N M S R] (e : R) :
    ↥(e • (⊤ : Submodule S M)) ≃ₗ[S] ↥(e • (⊤ : Submodule S N)) :=
  LinearEquiv.ofLinearMap (smulTopMap S e f.toLinearMap) (smulTopMap S e f.symm.toLinearMap)
    (by ext x; simp) (by ext x; simp)

variable {S : Type*} [Semiring S] [Module S M] [Module S N]
  [SMulCommClass R S M] [SMulCommClass R S N]
  [LinearMap.CompatibleSMul M N S R] [LinearMap.CompatibleSMul N M S R]

/-- On the underlying modules, the restricted equivalence acts by the original equivalence. -/
@[simp]
theorem _root_.LinearEquiv.coe_smulTopCongr_apply (f : M ≃ₗ[R] N) (e : R)
    (x : ↥(e • (⊤ : Submodule S M))) :
    (f.smulTopCongr S e x : N) = f (x : M) :=
  coe_smulTopMap_apply e f.toLinearMap x

/-- The inverse of a restricted equivalence is the restriction of the inverse equivalence. -/
@[simp]
theorem _root_.LinearEquiv.smulTopCongr_symm (f : M ≃ₗ[R] N) (e : R) :
    (f.smulTopCongr S e).symm = f.symm.smulTopCongr S e :=
  (rfl)

end Equiv

section Orthogonal

variable {S M R ι : Type*} [Semiring S] [Semiring R]
  [AddCommMonoid M] [Module S M] [Module R M] [SMulCommClass R S M] {e : ι → R}

/-- An orthogonal idempotent annihilates the piece cut out by any of the others. -/
theorem smul_eq_zero_of_ne_of_mem_smul_top (he : OrthogonalIdempotents e)
    {i j : ι} (hij : i ≠ j) {x : M} (hx : x ∈ e j • (⊤ : Submodule S M)) : e i • x = 0 :=
  smul_eq_zero_of_mul_eq_zero_of_mem_smul (he.ortho hij) hx

/-- The pieces cut out by an orthogonal family are independent: the piece at `i` meets the
supremum of the others only in `0`, because `eᵢ` fixes the former and kills the latter. -/
theorem iSupIndep_smul_top (he : OrthogonalIdempotents e) :
    iSupIndep fun i => e i • (⊤ : Submodule S M) := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hker : (⨆ j, ⨆ _ : j ≠ i, e j • (⊤ : Submodule S M))
      ≤ LinearMap.ker (DistribSMul.toLinearMap S M (e i)) :=
    iSup_le fun j => iSup_le fun hj y hy =>
      LinearMap.mem_ker.2 (smul_eq_zero_of_ne_of_mem_smul_top he (Ne.symm hj) hy)
  have hx0 : e i • x = 0 := LinearMap.mem_ker.1 (hker hx')
  rw [← (he.idem i).smul_eq_self_of_mem_smul_top hx, hx0]

/-- **A decomposition of the unit decomposes every element**: if `∑ᵢ eᵢ = 1` over a finite set,
then `x = ∑ᵢ eᵢ • x`. Neither idempotency nor orthogonality is needed. -/
theorem sum_smul_eq_self_of_sum_eq_one {s : Finset ι} (he : ∑ i ∈ s, e i = 1) (x : M) :
    ∑ i ∈ s, e i • x = x := by
  rw [← Finset.sum_smul, he, one_smul]

/-- The pieces cut out by a decomposition of the unit over a finite set span the module. -/
theorem iSup_smul_top_eq_top_of_sum_eq_one {s : Finset ι} (he : ∑ i ∈ s, e i = 1) :
    (⨆ i, e i • (⊤ : Submodule S M)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [← sum_smul_eq_self_of_sum_eq_one he x]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.mem_iSup_of_mem i (Submodule.smul_mem_pointwise_smul _ _ _ trivial)

end Orthogonal

section Internal

variable {S M R ι : Type*} [Semiring S] [Semiring R]
  [AddCommMonoid M] [Module S M] [Module R M] [SMulCommClass R S M] {e : ι → R}
  [DecidableEq ι]

/-- **Multiplying by `eⱼ` reads off the `j`-th component of a sum**: in `∑ᵢ zᵢ` with `zᵢ ∈ eᵢ M`,
the idempotent `eⱼ` fixes the term at `j` and annihilates all the others. This is what makes the
sum direct. -/
theorem smul_coeLinearMap_smul_top (he : OrthogonalIdempotents e)
    (z : ⨁ i, ↥(e i • (⊤ : Submodule S M))) (j : ι) :
    e j • DirectSum.coeLinearMap (fun i => e i • (⊤ : Submodule S M)) z = (z j : M) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rcases eq_or_ne j i with rfl | hji
    · rw [DirectSum.coeLinearMap_of, DirectSum.of_eq_same,
        (he.idem j).smul_eq_self_of_mem_smul_top x.property]
    · rw [DirectSum.coeLinearMap_of, DirectSum.of_eq_of_ne _ _ _ hji,
        smul_eq_zero_of_ne_of_mem_smul_top he hji x.property, ZeroMemClass.coe_zero]
  | add z w hz hw =>
    rw [map_add, smul_add, hz, hw, DFinsupp.add_apply, Submodule.coe_add]

/-- **Pairwise orthogonal elements adding up to `1` decompose every module**: if `eᵢ eⱼ = 0` for
`i ≠ j` and the `eᵢ` over a finite set `s` add up to `1` (so that each `eᵢ` is idempotent, and is
`0` for `i ∉ s`), then `M = ⨁ᵢ eᵢ M`. The index type need not be finite. -/
theorem isInternal_smul_top_of_sum_eq_one (s : Finset ι) (ho : Pairwise (e · * e · = 0))
    (hs : ∑ i ∈ s, e i = 1) :
    DirectSum.IsInternal fun i => e i • (⊤ : Submodule S M) := by
  have he : OrthogonalIdempotents e := by
    refine ⟨fun i => ?_, ho⟩
    by_cases hi : i ∈ s
    · exact isIdempotentElem_of_pairwise_mul_eq_zero_of_sum_eq_one (ho.set_pairwise _) hs hi
    · have h0 : e i = 0 := by
        rw [← mul_one (e i), ← hs, Finset.mul_sum]
        exact Finset.sum_eq_zero fun j hj => ho (ne_of_mem_of_not_mem hj hi).symm
      rw [h0]
      exact .zero
  -- `DirectSum.IsInternal` is bijectivity of `DirectSum.coeAddMonoidHom`, which is the underlying
  -- function of `DirectSum.coeLinearMap`. Mathlib's
  -- `DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top` cannot be used to assemble it from
  -- `TauCeti.iSupIndep_smul_top` and `TauCeti.iSup_smul_top_eq_top_of_sum_eq_one`: it lives in the
  -- `Ring` section of `Mathlib/Algebra/DirectSum/Module.lean` and, as its own note there records,
  -- "is not generally true for `[Semiring R]`", while `S` is only a semiring here. Independence is
  -- therefore replaced by the stronger `TauCeti.smul_coeLinearMap_smul_top`, which recovers each
  -- component of a sum outright; only surjectivity goes through Mathlib.
  refine ⟨fun z w hzw => DFinsupp.ext fun j => Subtype.ext ?_, ?_⟩
  · replace hzw : DirectSum.coeLinearMap (fun i => e i • (⊤ : Submodule S M)) z
        = DirectSum.coeLinearMap (fun i => e i • (⊤ : Submodule S M)) w := hzw
    rw [← smul_coeLinearMap_smul_top he z j, ← smul_coeLinearMap_smul_top he w j, hzw]
  · exact (LinearMap.range_eq_top
      (f := DirectSum.coeLinearMap fun i => e i • (⊤ : Submodule S M))).1 (by
        rw [DirectSum.range_coeLinearMap, iSup_smul_top_eq_top_of_sum_eq_one hs])

/-- **Orthogonal idempotents adding up to the identity split a module.** If the endomorphisms `p i`
satisfy `p i ∘ p j = 0` for `i ≠ j`, and the `p i` over a finite set `s` add up to the identity
(so that each `p i` is idempotent), then the ranges of the `p i` form an internal direct sum. This
is `TauCeti.isInternal_smul_top_of_sum_eq_one` for the action of the endomorphisms on `M`. -/
theorem isInternal_range_of_sum_eq {p : ι → M →ₗ[S] M} (s : Finset ι)
    (hpq : ∀ i j, i ≠ j → ∀ y, p i (p j y) = 0)
    (hsum : ∀ y, ∑ i ∈ s, p i y = y) : DirectSum.IsInternal fun i => LinearMap.range (p i) := by
  simp_rw [← Module.End.smul_top_eq_range]
  exact isInternal_smul_top_of_sum_eq_one (R := Module.End S M) s
    (fun i j hij => LinearMap.ext (hpq i j hij))
    (LinearMap.ext fun y => by rw [LinearMap.sum_apply, hsum, one_apply_eq_self])

variable [Fintype ι]

/-- **A complete orthogonal family of idempotents decomposes every module**: `M = ⨁ᵢ eᵢ M`.

The `S`-submodule at `i` is `eᵢ • M`, and the component of `x` there is `eᵢ • x`. -/
theorem isInternal_smul_top (he : CompleteOrthogonalIdempotents e) :
    DirectSum.IsInternal fun i => e i • (⊤ : Submodule S M) :=
  isInternal_smul_top_of_sum_eq_one Finset.univ he.ortho he.complete

/-- **The component of `x` at `i` is `eᵢ • x`**: this is the inverse of the decomposition, read
off one index at a time. The isomorphism `⨁ᵢ eᵢ M ≃ₗ[S] M` is the canonical
`LinearEquiv.ofBijective (DirectSum.coeLinearMap _)` of an internal direct sum, so Mathlib's
`DirectSum.IsInternal.ofBijective_coeLinearMap_same` and friends apply to it as well. -/
@[simp]
theorem coe_ofBijective_coeLinearMap_symm_apply_smul_top (he : CompleteOrthogonalIdempotents e)
    (x : M) (i : ι) :
    (((LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => e i • (⊤ : Submodule S M))
      (isInternal_smul_top he)).symm x i : ↥(e i • (⊤ : Submodule S M))) : M)
      = e i • x := by
  have h : DirectSum.coeLinearMap (fun i => e i • (⊤ : Submodule S M))
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => e i • (⊤ : Submodule S M))
        (isInternal_smul_top he)).symm x) = x :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => e i • (⊤ : Submodule S M))
      (isInternal_smul_top he)).apply_symm_apply x
  rw [← smul_coeLinearMap_smul_top he.toOrthogonalIdempotents _ i, h]

end Internal

section Finrank

variable {S M R ι : Type*} [DivisionRing S] [Semiring R]
  [AddCommMonoid M] [Module S M] [Module R M] [SMulCommClass R S M] {e : ι → R} [Fintype ι]

/-- **The dimension count**: for a module finite-dimensional over a division ring `S`, the
dimensions of the pieces add up to the dimension of the module. -/
theorem finrank_eq_sum_finrank_smul_top [Module.Finite S M]
    (he : CompleteOrthogonalIdempotents e) :
    Module.finrank S M
      = ∑ i, Module.finrank S ↥(e i • (⊤ : Submodule S M)) := by
  classical
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup S
  exact finrank_eq_sum_finrank_of_isInternal (isInternal_smul_top he)

end Finrank

section ProjectionFamily

variable {𝕜 E ι : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- Davis nondegeneracy: every target map is injective on the matching source range. -/
def ProjectionFamilyNondegenerate (P Q : ι → E →ₗ[𝕜] E) : Prop :=
  ∀ i, Set.InjOn (Q i) (P i).range

/-- Pointwise characterization of nondegeneracy of matched projection blocks. -/
theorem projectionFamilyNondegenerate_iff (P Q : ι → E →ₗ[𝕜] E) :
    ProjectionFamilyNondegenerate P Q ↔ ∀ i, Set.InjOn (Q i) (P i).range := Iff.rfl

variable [Fintype ι] {P Q : ι → E →ₗ[𝕜] E}

/-- Nondegenerate matched overlaps give an injective overlap operator when the source maps
sum to the identity; source idempotency and orthogonality are not required. -/
theorem projectionFamilyOverlap_injective (hPsum : ∑ i, P i = 1)
    (hQ : OrthogonalIdempotents Q) (hPQ : ProjectionFamilyNondegenerate P Q) :
    Function.Injective (projectionFamilyOverlap P Q : E →ₗ[𝕜] E) := by
  intro x y hxy
  have hcomponents (i : ι) : P i x = P i y := by
    apply hPQ i (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
    rw [← _root_.mul_apply_eq_comp, ← _root_.mul_apply_eq_comp,
      ← hQ.mul_projectionFamilyOverlap P i]
    simpa only [_root_.mul_apply_eq_comp] using congrArg (Q i) hxy
  rw [← sum_smul_eq_self_of_sum_eq_one hPsum x,
    ← sum_smul_eq_self_of_sum_eq_one hPsum y]
  simp only [Module.End.smul_def]
  exact Finset.sum_congr rfl fun i _ ↦ hcomponents i

end ProjectionFamily

/-! ### Idempotence from an algebra action -/

/-- An element `e ∈ A` that fixes `S` pointwise and kills the kernel of `lsmul` is automatically
idempotent: `e` and `1` have the same image in `End_k S`, so `e * e = e * 1 = e`. -/
theorem isIdempotentElem_of_smul_eq_self {k A S : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [AddCommMonoid S] [Module k S] [Module A S] [IsScalarTower k A S] {e : A}
    (heS : ∀ s : S, e • s = s)
    (hker : ∀ a b : A, Algebra.lsmul k k S a = Algebra.lsmul k k S b → e * a = e * b) :
    IsIdempotentElem e := by
  have he1 : Algebra.lsmul k k S e = Algebra.lsmul k k S (1 : A) := by
    ext s
    simp [heS s]
  simpa only [IsIdempotentElem, mul_one] using hker e 1 he1

section Indecomposable

variable {A : Type*} [Ring A] {M : Type*} [AddCommGroup M] [Module A M]

/-- **A central idempotent acts on an indecomposable module as `0` or as `1`**: its action is an
idempotent module endomorphism, and the only idempotent endomorphisms of an indecomposable module
are `0` and `1`. -/
theorem IsIndecomposableModule.forall_smul_eq_zero_or_forall_smul_eq_self
    (hM : IsIndecomposableModule A M) {z : A} (hz : z ∈ Set.center A) (hi : IsIdempotentElem z) :
    (∀ m : M, z • m = 0) ∨ ∀ m : M, z • m = m := by
  refine (hM.eq_zero_or_eq_one_of_isIdempotentElem (f := .smulLeft z hz) <|
    LinearMap.ext fun m ↦ by simp [Module.End.smulLeft_apply, smul_smul, hi.eq]).imp
    (fun h m ↦ ?_) fun h m ↦ ?_ <;>
  simpa [Module.End.smulLeft_apply] using LinearMap.congr_fun h m

/-- **An indecomposable module lies over exactly one central idempotent of a decomposition.**
Each central idempotent `e i` acts on `M` as `0` or as `1`, because `M` is indecomposable. Not all
of them act by `0`, because they sum to `1` and `M` is nonzero, and two of them cannot act by `1`,
because their product is `0` (P. Webb, *A Course in Finite Group Representation Theory*,
Corollary 12.1.3). -/
theorem IsIndecomposableModule.existsUnique_forall_smul_eq_self (hM : IsIndecomposableModule A M)
    {ι : Type*} [Fintype ι] {e : ι → A} (he : CompleteOrthogonalIdempotents e)
    (hc : ∀ i, e i ∈ Set.center A) :
    ∃! i, ∀ m : M, e i • m = m := by
  have : Nontrivial M := hM.nontrivial
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hex : ∃ i, ∀ m : M, e i • m = m := by
    by_contra h
    refine hm ?_
    calc m = (∑ i, e i) • m := by rw [he.complete, one_smul]
      _ = ∑ i, e i • m := Finset.sum_smul ..
      _ = 0 := Finset.sum_eq_zero fun i _ ↦
        ((hM.forall_smul_eq_zero_or_forall_smul_eq_self (hc i) (he.idem i)).resolve_right
          fun hi ↦ h ⟨i, hi⟩) m
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ hm ?_⟩
  calc m = e j • e i • m := by rw [hi, hj]
    _ = 0 := by rw [smul_smul, he.ortho hji, zero_smul]

end Indecomposable

end TauCeti

/-! ### The pieces as modules over the corner ring -/

namespace IsIdempotentElem

variable {S M A : Type*} [Semiring S] [Semiring A] [AddCommMonoid M] [Module S M] [Module A M]
  [SMulCommClass A S M] {e : A} (he : IsIdempotentElem e)

/-- The corner ring `eAe` acts on the piece `e • M` by restricting the action of `A`. -/
instance instSMulCornerSmulTop : SMul he.Corner ↥(e • (⊤ : Submodule S M)) where
  smul b x := ⟨b.val • x.val, TauCeti.smul_mem_smul_top_of_mul_eq_self (he.mul_corner_val b) _⟩

@[simp]
theorem Corner.coe_smul (b : he.Corner) (x : ↥(e • (⊤ : Submodule S M))) :
    ((b • x : ↥(e • (⊤ : Submodule S M))) : M) = b.val • (x : M) := (rfl)

/-- **The piece `e • M` of an `A`-module is a module over the corner ring `eAe`.** Its unit `e`
acts trivially because `e` fixes `e • M` pointwise. -/
instance instModuleCornerSmulTop : Module he.Corner ↥(e • (⊤ : Submodule S M)) where
  one_smul x := Subtype.ext (he.smul_eq_self_of_mem_smul_top x.property)
  mul_smul b c x := Subtype.ext (mul_smul b.val c.val x.val)
  smul_zero b := Subtype.ext (smul_zero b.val)
  smul_add b x y := Subtype.ext (smul_add b.val x.val y.val)
  add_smul b c x := Subtype.ext (add_smul b.val c.val x.val)
  zero_smul x := Subtype.ext (zero_smul A x.val)

/-- Scalars compatible with the actions of `A` act compatibly with the corner ring on the piece
`e • M`. -/
instance instIsScalarTowerCornerSmulTop [SMul S A] [SMulCommClass S A A] [IsScalarTower S A A]
    [IsScalarTower S A M] : IsScalarTower S he.Corner ↥(e • (⊤ : Submodule S M)) :=
  ⟨fun c b x ↦ Subtype.ext (smul_assoc c b.val (x : M))⟩

/-- On the piece `e • M`, the scalar `r • e` of the corner ring acts as `r` does on `M`. -/
theorem coe_algebraMap_corner_smul {R : Type*} [CommSemiring R] [Algebra R A] (r : R)
    (x : ↥(e • (⊤ : Submodule S M))) :
    ((algebraMap R he.Corner r • x : ↥(e • (⊤ : Submodule S M))) : M) =
      algebraMap R A r • (x : M) := by
  rw [Corner.coe_smul, Corner.val_algebraMap, Algebra.smul_def, mul_smul,
    he.smul_eq_self_of_mem_smul_top x.property]

/-- **The corner of a finitely generated module over a finite algebra is finitely generated** over
the corner ring. -/
theorem finite_corner_smul_top (R : Type*) [CommSemiring R] [Algebra R A] [Module.Finite R A]
    [Module.Finite A M] : Module.Finite he.Corner ↥(e • (⊤ : Submodule S M)) := by
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := .of_compHom R A M
  have : Module.Finite R M := .trans A M
  have : Module.Finite R ↥(e • (⊤ : Submodule R M)) := Submodule.finite_smul_top e
  have : Module.Finite he.Corner ↥(e • (⊤ : Submodule R M)) := .of_restrictScalars_finite R _ _
  -- the pieces formed with `R`-submodules and with `S`-submodules have the same elements
  let f : ↥(e • (⊤ : Submodule R M)) →ₗ[he.Corner] ↥(e • (⊤ : Submodule S M)) :=
    { toFun := fun x ↦ ⟨x.val, he.mem_smul_top_iff_smul_eq_self.2
        (he.smul_eq_self_of_mem_smul_top x.property)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact .of_surjective f fun x ↦ ⟨⟨x.val, he.mem_smul_top_iff_smul_eq_self.2
    (he.smul_eq_self_of_mem_smul_top x.property)⟩, rfl⟩

section Semiring

variable {R' : Type*} [Semiring R'] {e' f' : R'}

/-- For orthogonal idempotents `e` and `f` in a semiring, the principal left ideal `R(e + f)`
splits as the product `Re × Rf`. -/
def spanSingletonAddEquivProd (he : IsIdempotentElem e') (hf : IsIdempotentElem f')
    (hef : e' * f' = 0) (hfe : f' * e' = 0) :
    (Ideal.span {e' + f'} : Ideal R') ≃ₗ[R']
      (Ideal.span {e'} : Ideal R') × (Ideal.span {f'} : Ideal R') where
  toFun x :=
    (⟨x.val * e', Ideal.mem_span_singleton'.2 ⟨x.val, rfl⟩⟩,
     ⟨x.val * f', Ideal.mem_span_singleton'.2 ⟨x.val, rfl⟩⟩)
  map_add' x y :=
    Prod.ext (Subtype.ext (add_mul x.val y.val e')) (Subtype.ext (add_mul x.val y.val f'))
  map_smul' r x :=
    Prod.ext (Subtype.ext (mul_assoc r x.val e')) (Subtype.ext (mul_assoc r x.val f'))
  invFun p :=
    ⟨p.1.val + p.2.val, (TauCeti.mem_span_singleton_iff_mul_eq_self
      (he.add hf (by rw [hef, hfe, add_zero]))).2 <| by
        have h1 := (TauCeti.mem_span_singleton_iff_mul_eq_self he).1 p.1.property
        have h2 := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).1 p.2.property
        rw [add_mul, mul_add, mul_add, ← h1, ← h2]
        simp [mul_assoc, he.eq, hf.eq, hef, hfe]⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [← mul_add, (TauCeti.mem_span_singleton_iff_mul_eq_self
      (he.add hf (by rw [hef, hfe, add_zero]))).1 x.property]
  right_inv p := by
    have h1 := (TauCeti.mem_span_singleton_iff_mul_eq_self he).1 p.1.property
    have h2 := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).1 p.2.property
    exact Prod.ext
      (Subtype.ext <| by dsimp only; rw [add_mul, h1, ← h2, mul_assoc, hfe, mul_zero, add_zero])
      (Subtype.ext <| by dsimp only; rw [add_mul, ← h1, mul_assoc, hef, mul_zero, zero_add, h2])

@[simp]
theorem coe_spanSingletonAddEquivProd_fst (he : IsIdempotentElem e') (hf : IsIdempotentElem f')
    (hef : e' * f' = 0) (hfe : f' * e' = 0) (x : (Ideal.span {e' + f'} : Ideal R')) :
    ((he.spanSingletonAddEquivProd hf hef hfe x).1 : R') = x.val * e' := (rfl)

@[simp]
theorem coe_spanSingletonAddEquivProd_snd (he : IsIdempotentElem e') (hf : IsIdempotentElem f')
    (hef : e' * f' = 0) (hfe : f' * e' = 0) (x : (Ideal.span {e' + f'} : Ideal R')) :
    ((he.spanSingletonAddEquivProd hf hef hfe x).2 : R') = x.val * f' := (rfl)

@[simp]
theorem coe_spanSingletonAddEquivProd_symm (he : IsIdempotentElem e') (hf : IsIdempotentElem f')
    (hef : e' * f' = 0) (hfe : f' * e' = 0)
    (p : (Ideal.span {e'} : Ideal R') × (Ideal.span {f'} : Ideal R')) :
    ((he.spanSingletonAddEquivProd hf hef hfe).symm p : R') = p.1.val + p.2.val := (rfl)

end Semiring

end IsIdempotentElem

namespace OrthogonalIdempotents

variable {A ι : Type*} [Semiring A] [Fintype ι] {e : ι → A}

/-- The principal left ideal of a finite sum of orthogonal idempotents is the product
of their principal left ideals. The components are right multiplication by the idempotents. -/
noncomputable def spanSingletonSumEquivPi (he : OrthogonalIdempotents e) :
    (Ideal.span {∑ i, e i} : Ideal A) ≃ₗ[A] ∀ i, (Ideal.span {e i} : Ideal A) where
  toFun x i := ⟨x.val * e i, Ideal.mem_span_singleton'.mpr ⟨x.val, rfl⟩⟩
  map_add' x y := funext fun i ↦ Subtype.ext (add_mul x.val y.val (e i))
  map_smul' a x := funext fun i ↦ Subtype.ext (mul_assoc a x.val (e i))
  invFun y := ⟨∑ i, (y i).val, by
    apply (TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem_sum).mpr
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hy := (TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem i)).mp (y i).property
    rw [← hy, mul_assoc, he.mul_sum_of_mem (Finset.mem_univ i), hy]⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [← Finset.mul_sum]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem_sum).mp x.property
  right_inv y := funext fun j ↦ Subtype.ext <| by
    classical
    dsimp only
    rw [Finset.sum_mul, Finset.sum_eq_single j]
    · exact (TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem j)).mp (y j).property
    · intro i _ hij
      have hy := (TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem i)).mp (y i).property
      rw [← hy, mul_assoc, he.ortho hij, mul_zero]
    · simp

/-- The component of the finite ideal decomposition is right multiplication by `e i`. -/
@[simp]
theorem coe_spanSingletonSumEquivPi_apply (he : OrthogonalIdempotents e)
    (x : (Ideal.span {∑ i, e i} : Ideal A)) (i : ι) :
    (he.spanSingletonSumEquivPi x i : A) = x.val * e i :=
  (rfl)

/-- The inverse finite ideal decomposition adds the components in the ambient ring. -/
@[simp]
theorem coe_spanSingletonSumEquivPi_symm_apply (he : OrthogonalIdempotents e)
    (y : ∀ i, (Ideal.span {e i} : Ideal A)) :
    ((he.spanSingletonSumEquivPi).symm y : A) = ∑ i, (y i).val :=
  (rfl)

end OrthogonalIdempotents

namespace IsIdempotentElem

section Submodule

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] {e : A} (he : IsIdempotentElem e)

/-- **The corner of a submodule containing `eM` is `eM`.** If an `A`-submodule `X` of `M`
contains every `e • m`, then the corner `eX` is identified with `eM` by the inclusion `X ⊆ M`. -/
def smulTopSubmoduleEquiv (X : Submodule A M) (hX : ∀ m : M, e • m ∈ X) :
    ↥(e • (⊤ : Submodule ℤ X)) ≃ₗ[he.Corner] ↥(e • (⊤ : Submodule ℤ M)) where
  toFun y := ⟨y.val.val, he.mem_smul_top_iff_smul_eq_self.2
    (congrArg Subtype.val (he.smul_eq_self_of_mem_smul_top y.property))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨⟨z.val, he.smul_eq_self_of_mem_smul_top z.property ▸ hX z.val⟩,
    he.mem_smul_top_iff_smul_eq_self.2 (Subtype.ext (he.smul_eq_self_of_mem_smul_top z.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_smulTopSubmoduleEquiv_apply (X : Submodule A M) (hX : ∀ m : M, e • m ∈ X)
    (y : ↥(e • (⊤ : Submodule ℤ X))) :
    (he.smulTopSubmoduleEquiv X hX y : M) = y.val.val :=
  (rfl)

@[simp]
theorem coe_coe_smulTopSubmoduleEquiv_symm_apply (X : Submodule A M) (hX : ∀ m : M, e • m ∈ X)
    (z : ↥(e • (⊤ : Submodule ℤ M))) :
    (((he.smulTopSubmoduleEquiv X hX).symm z : X) : M) = z.val :=
  (rfl)

end Submodule

end IsIdempotentElem

/-! ### The piece `e • M` as a direct summand -/

namespace IsIdempotentElem

section Summand

variable {S M A : Type*} [Semiring S] [Monoid A] [AddCommMonoid M] [Module S M]
  [DistribMulAction A M] [SMulCommClass A S M] {e : A}

/-- Multiplication by an idempotent `e` restricts to the identity of the piece `e • M`. -/
theorem smulTopRetraction_comp_subtype (he : IsIdempotentElem e) :
    TauCeti.smulTopRetraction e ∘ₗ (e • (⊤ : Submodule S M)).subtype = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| (TauCeti.coe_smulTopRetraction_apply e (x : M)).trans
    (he.smul_eq_self_of_mem_smul_top x.property)

/-- **The piece `e • M` of a projective module is projective**: multiplication by the idempotent
`e` retracts `M` onto it. -/
theorem projective_smul_top [Module.Projective S M] (he : IsIdempotentElem e) :
    Module.Projective S ↥(e • (⊤ : Submodule S M)) :=
  .of_split _ _ he.smulTopRetraction_comp_subtype

end Summand

section Flat

variable {S M A : Type*} [CommSemiring S] [Monoid A] [AddCommMonoid M] [Module S M]
  [DistribMulAction A M] [SMulCommClass A S M] {e : A}

/-- **The piece `e • M` of a flat module is flat**: multiplication by the idempotent `e` retracts
`M` onto it. -/
theorem flat_smul_top [Module.Flat S M] (he : IsIdempotentElem e) :
    Module.Flat S ↥(e • (⊤ : Submodule S M)) :=
  .of_retract _ _ he.smulTopRetraction_comp_subtype

end Flat

section IsCompl

variable {S M A : Type*} [Semiring S] [Ring A] [AddCommMonoid M] [Module S M] [Module A M]
  [SMulCommClass A S M] {e : A}

/-- **An idempotent splits a module in two**: `M` is the direct sum of `e • M` and `(1 - e) • M`. -/
theorem isCompl_smul_top_one_sub_smul_top (he : IsIdempotentElem e) :
    IsCompl (e • (⊤ : Submodule S M)) ((1 - e) • (⊤ : Submodule S M)) :=
  (TauCeti.isInternal_smul_top (CompleteOrthogonalIdempotents.of_isIdempotentElem he)).isCompl
    (i := 0) (j := 1) zero_ne_one
    (by ext i; fin_cases i <;> simp)

end IsCompl

section ProdEquiv

variable {S M A : Type*} [Semiring S] [Ring A] [AddCommMonoid M] [Module S M] [Module A M]
  [SMulCommClass A S M] {e : A}

/-- An idempotent `e` and its complement `f` give product coordinates on `M` by projection onto
the two summands `e • M` and `f • M`. -/
def smulTopProdEquiv (he : IsIdempotentElem e) {f : A} (hsum : e + f = 1) :
    M ≃ₗ[S] ↥(e • (⊤ : Submodule S M)) × ↥(f • (⊤ : Submodule S M)) := by
  have hcompl : f = 1 - e := eq_sub_of_add_eq' hsum
  have hf : IsIdempotentElem f := hcompl.symm ▸ he.one_sub
  refine LinearEquiv.ofLinearMap ((TauCeti.smulTopRetraction e).prod (TauCeti.smulTopRetraction f))
    ((e • (⊤ : Submodule S M)).subtype.coprod (f • (⊤ : Submodule S M)).subtype)
    (LinearMap.ext ?_) (LinearMap.ext ?_)
  · rintro ⟨x, y⟩
    have hx : f • (x : M) = 0 := TauCeti.smul_eq_zero_of_mul_eq_zero_of_mem_smul
      (hcompl.symm ▸ he.one_sub_mul_self) x.property
    have hy : e • (y : M) = 0 := TauCeti.smul_eq_zero_of_mul_eq_zero_of_mem_smul
      (hcompl.symm ▸ he.mul_one_sub_self) y.property
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
      simp [he.smul_eq_self_of_mem_smul_top x.property, hf.smul_eq_self_of_mem_smul_top y.property,
        hx, hy]
  · intro x
    simp [← add_smul, hsum]

/-- The product coordinates are obtained by multiplication by the two complementary scalars. -/
@[simp]
theorem smulTopProdEquiv_apply (he : IsIdempotentElem e) {f : A} (hsum : e + f = 1) (x : M) :
    he.smulTopProdEquiv (S := S) hsum x =
      (TauCeti.smulTopRetraction e x, TauCeti.smulTopRetraction f x) :=
  (rfl)

/-- The inverse of the product coordinates adds the two summand vectors. -/
@[simp]
theorem smulTopProdEquiv_symm_apply (he : IsIdempotentElem e) {f : A} (hsum : e + f = 1)
    (x : ↥(e • (⊤ : Submodule S M)) × ↥(f • (⊤ : Submodule S M))) :
    (he.smulTopProdEquiv (S := S) hsum).symm x = (x.1 : M) + (x.2 : M) :=
  (rfl)

end ProdEquiv

end IsIdempotentElem

/-! ### Product coordinates for the Peirce decomposition -/

namespace CompleteOrthogonalIdempotents

open TauCeti

variable {S M R ι : Type*} [Semiring S] [Semiring R]
  [AddCommMonoid M] [Module S M] [Module R M] [SMulCommClass R S M]
  [Fintype ι] {e : ι → R} (he : CompleteOrthogonalIdempotents e)

include he in
/-- **A complete orthogonal family gives a finite product decomposition.** The inclusions of the
images `e i • M` and the retractions `x ↦ e i • x` onto them satisfy
`LinearMap.IsPiDecomposition`, linearly over any semiring `S` whose action commutes with that
of `R`. -/
theorem isPiDecomposition_smulTopRetraction :
    LinearMap.IsPiDecomposition (fun i ↦ (e i • (⊤ : Submodule S M)).subtype)
      (fun i ↦ smulTopRetraction (e i)) where
  comp_self i := (he.idem i).smulTopRetraction_comp_subtype
  comp_of_ne _ _ h := LinearMap.ext fun x ↦ Subtype.ext <|
    (coe_smulTopRetraction_apply _ (x : M)).trans
      (smul_eq_zero_of_ne_of_mem_smul_top he.toOrthogonalIdempotents h x.property)
  sum_comp := LinearMap.ext fun x ↦ by
    simpa [LinearMap.sum_apply] using sum_smul_eq_self_of_sum_eq_one he.complete x

/-- A complete orthogonal family decomposes an `R`-module into the product of its images,
linearly over any semiring `S` whose action commutes with that of `R`. -/
def smulTopPiEquiv : M ≃ₗ[S] ∀ i, ↥(e i • (⊤ : Submodule S M)) :=
  LinearEquiv.ofPiDecomposition he.isPiDecomposition_smulTopRetraction

/-- The coordinate at `i` is multiplication by the idempotent `e i`. -/
@[simp]
theorem coe_smulTopPiEquiv_apply (x : M) (i : ι) :
    (he.smulTopPiEquiv (S := S) x i : M) = e i • x := by
  rw [smulTopPiEquiv, LinearEquiv.ofPiDecomposition_apply, coe_smulTopRetraction_apply]

-- Reduce the outer projection before an inner coordinate expands to a scalar action.
/-- The projection at `i` fixes vectors in the image of `e i`. -/
@[simp↓]
theorem smulTopPiEquiv_apply_coe {i : ι} (x : ↥(e i • (⊤ : Submodule S M))) :
    he.smulTopPiEquiv (S := S) (x : M) i = x := by
  rw [smulTopPiEquiv, LinearEquiv.ofPiDecomposition_apply]
  exact LinearMap.congr_fun (he.isPiDecomposition_smulTopRetraction.comp_self i) x

/-- The projection at `j` kills vectors in the image of a different idempotent `e i`. -/
@[simp↓]
theorem smulTopPiEquiv_apply_coe_of_ne {i j : ι} (h : i ≠ j)
    (x : ↥(e i • (⊤ : Submodule S M))) :
    he.smulTopPiEquiv (S := S) (x : M) j = 0 := by
  rw [smulTopPiEquiv, LinearEquiv.ofPiDecomposition_apply]
  exact LinearMap.congr_fun (he.isPiDecomposition_smulTopRetraction.comp_of_ne j i h.symm) x

/-- A tuple supported at a single index maps back to the given vector in that piece. -/
@[simp]
theorem smulTopPiEquiv_symm_single [DecidableEq ι] {i : ι}
    (x : ↥(e i • (⊤ : Submodule S M))) :
    (he.smulTopPiEquiv (S := S)).symm (Pi.single i x) = (x : M) := by
  rw [LinearEquiv.symm_apply_eq]
  funext j
  rcases eq_or_ne i j with rfl | h
  · rw [Pi.single_eq_same, he.smulTopPiEquiv_apply_coe]
  · rw [Pi.single_eq_of_ne h.symm, he.smulTopPiEquiv_apply_coe_of_ne h]

-- Keep the sum explicit so that `LinearEquiv.apply_symm_apply` can simplify round trips.
/-- The inverse Peirce decomposition adds the coordinates in the ambient module. -/
theorem smulTopPiEquiv_symm_apply (x : ∀ i, ↥(e i • (⊤ : Submodule S M))) :
    (he.smulTopPiEquiv (S := S)).symm x = ∑ i, (x i : M) :=
  LinearEquiv.ofPiDecomposition_symm_apply x

end CompleteOrthogonalIdempotents
