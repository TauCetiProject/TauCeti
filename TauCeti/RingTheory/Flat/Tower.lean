/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Detecting flatness and exactness in a tower

Let `R` be a commutative semiring and `S` a commutative ring with an `R`-algebra structure.
Let `M` be a faithfully flat `S`-module whose `R`-action comes from its `S`-action via `R → S`
(`IsScalarTower R S M`). Then `S` is flat over `R` if and only if `M` is flat over `R`.

In particular, flatness of a composite `R → S → T` descends to `R → S` when `S → T` is faithfully
flat. This is useful when `T` is a completion whose flatness over `R` can be proved from an
explicit presentation. The descent requires neither Noetherianity nor finiteness.

Tensoring over `R` with `M` or with `S` also gives the same test for exactness. For example,
over a Dedekind domain a sequence becomes exact after tensoring with the completion at a
nonzero prime if and only if it becomes exact after localization there.

## Main results

All results assume `IsScalarTower R S M`; the first two and last additionally assume faithful
flatness of `M` over `S`.

* `Module.Flat.of_faithfullyFlat_of_flat`: if `M` is flat over `R`, then `S` is flat over `R`.
* `Module.Flat.iff_of_faithfullyFlat`: `S` is flat over `R` if and only if `M` is flat over `R`.
* `Module.Flat.lTensor_subtype_map_injective` and `Module.Flat.rTensor_subtype_map_injective`:
  if `M` is flat over `R`, then tensoring the inclusion of an extended ideal
  `I.map (algebraMap R S)` over `S` with `M` is injective (no faithful flatness over `S` needed).
* `Module.FaithfullyFlat.lTensor_exact_iff_lTensor_exact`: a sequence of `R`-modules is exact
  after tensoring with `M` over `R` if and only if it is exact after tensoring with `S`.

## Proofs

Mathlib's `Module.FaithfullyFlat.lTensor_injective_iff_injective` and
`Module.FaithfullyFlat.lTensor_exact_iff_exact` let us test injectivity and exactness after
tensoring over `S` with `M`. Mathlib's `TensorProduct.AlgebraTensorModule.cancelBaseChange`
identifies `M ⊗[S] (S ⊗[R] N)` with `M ⊗[R] N` naturally in `N`. The exactness proof uses
this equivalence directly. For flatness descent, Tau Ceti's
`LinearMap.injective_lTensor_baseChange_iff` gives the resulting injectivity comparison.

## References

* [Stacks Project, Lemma 10.39.10, Tag 039V](https://stacks.math.columbia.edu/tag/039V)
  for flatness descent over a commutative ring.
-/

public section

open TensorProduct

namespace Module.Flat

variable (R S M : Type*) [CommSemiring R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Let `M` be a faithfully flat `S`-module with `R`-action induced by `R → S`.
If `M` is flat over `R`, then `S` is flat over `R`. For an `S`-algebra `M`, this descends
flatness from the composite `R → S → M`. -/
theorem of_faithfullyFlat_of_flat [FaithfullyFlat S M] [Flat R M] : Flat R S := by
  rw [iff_lTensor_injectiveₛ]
  intro P _ _ N
  rw [← LinearMap.baseChange_eq_lTensor, ← FaithfullyFlat.lTensor_injective_iff_injective S M,
    LinearMap.injective_lTensor_baseChange_iff]
  exact lTensor_preserves_injective_linearMap N.subtype Subtype.val_injective

/-- Let `M` be a faithfully flat `S`-module with `R`-action induced by `R → S`.
Then `S` is flat over `R` if and only if `M` is flat over `R`. -/
theorem iff_of_faithfullyFlat [FaithfullyFlat S M] : Flat R S ↔ Flat R M :=
  ⟨fun _ ↦ .trans R S M, fun _ ↦ .of_faithfullyFlat_of_flat R S M⟩

end Module.Flat

namespace Module.Flat

/-- If `M` is an `S`-module that is flat over `R`, then for any ideal `I` of `R`, tensoring the
inclusion of the extended ideal `I.map (algebraMap R S) ↪ S` on the left with `M` over `S` is
injective.

Adapted from `rTensor_subtype_maximalIdeal_injective_of_map_eq_of_flat` in
`grh/src/Lib/Shimura/AbelianScheme/IsogenyFlatness.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem lTensor_subtype_map_injective {R S M : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M] [Flat R M]
    (I : Ideal R) :
    Function.Injective ((I.map (algebraMap R S)).subtype.lTensor M) := by
  let a : S ⊗[R] I →ₗ[S] S := LinearMap.liftBaseChange S ((Algebra.linearMap R S).domRestrict I)
  have hrange : I.map (algebraMap R S) = LinearMap.range a := by
    simp [a, Ideal.map, Ideal.span, Algebra.coe_linearMap]
  let e := (AlgebraTensorModule.cancelBaseChange R S S M I).symm
  rw [hrange]
  have honto : Function.Surjective (a.rangeRestrict.lTensor M ∘ e) :=
    (LinearMap.lTensor_surjective M a.surjective_rangeRestrict).comp e.surjective
  suffices hinj : Function.Injective (⇑(TensorProduct.rid S M) ∘
      ⇑((LinearMap.range a).subtype.lTensor M) ∘ ⇑(a.rangeRestrict.lTensor M) ∘ ⇑e) from
    Function.Injective.of_comp_right (Function.Injective.of_comp hinj) honto
  have hcomp : (⇑(TensorProduct.rid S M) ∘ ⇑((LinearMap.range a).subtype.lTensor M) ∘
      ⇑(a.rangeRestrict.lTensor M) ∘ ⇑e) =
      ⇑(TensorProduct.rid R M) ∘ ⇑(I.subtype.lTensor M) := by
    funext x
    refine x.inductionOn (fun m r ↦ by simp [a, e]) fun x y hx hy ↦ ?_
    simp only [Function.comp_apply, map_add] at hx hy ⊢
    rw [hx, hy]
  rw [hcomp]
  exact (TensorProduct.rid R M).injective.comp
    (Flat.lTensor_preserves_injective_linearMap I.subtype Subtype.val_injective)

/-- If `M` is an `S`-module that is flat over `R`, then for any ideal `I` of `R`, tensoring the
inclusion of the extended ideal `I.map (algebraMap R S) ↪ S` on the right with `M` over `S` is
injective.

Adapted from `rTensor_subtype_maximalIdeal_injective_of_map_eq_of_flat` in
`grh/src/Lib/Shimura/AbelianScheme/IsogenyFlatness.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem rTensor_subtype_map_injective {R S M : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M] [Flat R M]
    (I : Ideal R) :
    Function.Injective ((I.map (algebraMap R S)).subtype.rTensor M) :=
  (LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp (lTensor_subtype_map_injective I)

end Module.Flat

namespace Module.FaithfullyFlat

variable {R S M : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Let `M` be a faithfully flat `S`-module with `R`-action induced by `R → S`.
A sequence of `R`-modules becomes exact after tensoring over `R` with `M` if and only if
it becomes exact after tensoring over `R` with `S`. -/
theorem lTensor_exact_iff_lTensor_exact [FaithfullyFlat S M]
    {N₁ N₂ N₃ : Type*} [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    [AddCommMonoid N₃] [Module R N₃] (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃) :
    Function.Exact (f.lTensor M) (g.lTensor M) ↔ Function.Exact (f.lTensor S) (g.lTensor S) := by
  rw [← AlgebraTensorModule.coe_lTensor (A := S) (M := S) f,
    ← AlgebraTensorModule.coe_lTensor (A := S) (M := S) g, ← lTensor_exact_iff_exact S M]
  simp_rw [← AlgebraTensorModule.coe_lTensor (A := S) (M := M)]
  exact Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := AlgebraTensorModule.cancelBaseChange R S S M N₁)
    (e₂ := AlgebraTensorModule.cancelBaseChange R S S M N₂)
    (e₃ := AlgebraTensorModule.cancelBaseChange R S S M N₃)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R S S (M := M) f)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R S S (M := M) g)

end Module.FaithfullyFlat
