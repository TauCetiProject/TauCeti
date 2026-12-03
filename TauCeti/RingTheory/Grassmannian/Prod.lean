/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.RingTheory.Grassmannian.Basic

/-!
# Direct sums of points of Grassmannians

Let `M` and `N` be modules over a commutative ring `R`. A point `N₁` of `G(k, M; R)` is a
submodule of `M` whose quotient is finite projective of constant rank `k`. For points `N₁` of
`G(k, M; R)` and `N₂` of `G(l, N; R)`, the product submodule `N₁ × N₂` of `M × N` has quotient
`(M ⧸ N₁) × (N ⧸ N₂)`, which is finite projective of constant rank `k + l`. This gives the
direct-sum map

```text
G(k, M; R) × G(l, N; R) → G(k + l, M × N; R),  (N₁, N₂) ↦ N₁ × N₂,
```

which is injective. Over an `R`-algebra `A`, the same construction, transported along
`A ⊗[R] (M × N) ≃ (A ⊗[R] M) × (A ⊗[R] N)`, gives a map
`G(k, A ⊗[R] M; A) × G(l, A ⊗[R] N; A) → G(k + l, A ⊗[R] (M × N); A)` which commutes with base
change along `R`-algebra maps `A → B`. This is the natural transformation of Grassmannian functors
underlying the direct-sum morphism of Grassmannian schemes
(`Module.Grassmannian.schemeProdHom`).

## Main definitions

* `Module.Grassmannian.prod`: the direct sum `N₁ × N₂` of points, a point of
  `G(k + l, M × N; R)`.
* `Module.Grassmannian.prodBaseChange`: the direct sum of points over an `R`-algebra `A`, a
  point of `G(k + l, A ⊗[R] (M × N); A)`.

## Main results

* `Module.Grassmannian.prod_inj`, `Module.Grassmannian.prodBaseChange_inj`: the direct-sum maps
  are injective.
* `Module.Grassmannian.map_prodBaseChange`: the direct sum of points commutes with base change.

## References

* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
* M. Kisin and G. Pappas, *Integral models of Shimura varieties with parahoric level structure*,
  Publ. Math. IHÉS 128 (2018), §2.3.15, for the direct-sum embedding of products of
  Grassmannians of lattices.
-/

public section

universe u v w w'

open TensorProduct

namespace Module.Grassmannian

variable {R : Type u} [CommRing R] {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {k l : ℕ}

section Prod

/-- **The direct sum of points.** For points `N₁` of `G(k, M; R)` and `N₂` of `G(l, N; R)`, the
product submodule `N₁ × N₂ ⊆ M × N`, whose quotient `(M ⧸ N₁) × (N ⧸ N₂)` has rank `k + l`. -/
noncomputable def prod (N₁ : G(k, M; R)) (N₂ : G(l, N; R)) : G(k + l, M × N; R) :=
  ofSurjective (N₁.toSubmodule.mkQ.prodMap N₂.toSubmodule.mkQ)
    (by
      rw [LinearMap.coe_prodMap]
      exact N₁.toSubmodule.mkQ_surjective.prodMap N₂.toSubmodule.mkQ_surjective) fun p ↦ by
      rw [rankAtStalk_prod, Pi.add_apply, N₁.rankAtStalk_eq, N₂.rankAtStalk_eq]

/-- The direct sum of points is the product submodule. -/
@[simp]
theorem toSubmodule_prod (N₁ : G(k, M; R)) (N₂ : G(l, N; R)) :
    (N₁.prod N₂).toSubmodule = N₁.toSubmodule.prod N₂.toSubmodule := by
  rw [prod, toSubmodule_ofSurjective, LinearMap.ker_prodMap, Submodule.ker_mkQ,
    Submodule.ker_mkQ]

/-- **The direct-sum map is injective.** -/
@[simp]
theorem prod_inj {N₁ N₁' : G(k, M; R)} {N₂ N₂' : G(l, N; R)} :
    N₁.prod N₂ = N₁'.prod N₂' ↔ N₁ = N₁' ∧ N₂ = N₂' := by
  refine ⟨fun h ↦ ⟨Grassmannian.ext ?_, Grassmannian.ext ?_⟩, fun h ↦ h.1 ▸ h.2 ▸ rfl⟩
  · simpa using congrArg (fun T : G(k + l, M × N; R) ↦
      T.toSubmodule.comap (LinearMap.inl R M N)) h
  · simpa using congrArg (fun T : G(k + l, M × N; R) ↦
      T.toSubmodule.comap (LinearMap.inr R M N)) h

end Prod

section BaseChange

variable {A : Type w'} [CommRing A] [Algebra R A]

/-- **The direct sum of points over an `R`-algebra `A`.** For points `N₁` of
`G(k, A ⊗[R] M; A)` and `N₂` of `G(l, A ⊗[R] N; A)`, the direct sum `N₁ × N₂`, transported to a
point of `G(k + l, A ⊗[R] (M × N); A)` along `A ⊗[R] (M × N) ≃ (A ⊗[R] M) × (A ⊗[R] N)`. -/
noncomputable def prodBaseChange (N₁ : G(k, A ⊗[R] M; A)) (N₂ : G(l, A ⊗[R] N; A)) :
    G(k + l, A ⊗[R] (M × N); A) :=
  (prodRight R A A M N).symm.grassmannianCongr (N₁.prod N₂)

/-- The direct sum of points over `A` is the inverse image of the product submodule under
`A ⊗[R] (M × N) ≃ (A ⊗[R] M) × (A ⊗[R] N)`. -/
theorem toSubmodule_prodBaseChange (N₁ : G(k, A ⊗[R] M; A)) (N₂ : G(l, A ⊗[R] N; A)) :
    (prodBaseChange N₁ N₂).toSubmodule =
      (N₁.toSubmodule.prod N₂.toSubmodule).comap (prodRight R A A M N).toLinearMap := by
  rw [prodBaseChange, LinearEquiv.toSubmodule_grassmannianCongr_apply, toSubmodule_prod,
    Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]

/-- A vector of `A ⊗[R] (M × N)` lies in the direct sum of `N₁` and `N₂` exactly when its two
components do. -/
@[simp]
theorem mem_prodBaseChange_iff {N₁ : G(k, A ⊗[R] M; A)} {N₂ : G(l, A ⊗[R] N; A)}
    {x : A ⊗[R] (M × N)} :
    x ∈ (prodBaseChange N₁ N₂).toSubmodule ↔
      (prodRight R A A M N x).1 ∈ N₁.toSubmodule ∧ (prodRight R A A M N x).2 ∈ N₂.toSubmodule := by
  simp [toSubmodule_prodBaseChange]

/-- **The direct-sum map over `A` is injective.** -/
@[simp]
theorem prodBaseChange_inj {N₁ N₁' : G(k, A ⊗[R] M; A)} {N₂ N₂' : G(l, A ⊗[R] N; A)} :
    prodBaseChange N₁ N₂ = prodBaseChange N₁' N₂' ↔ N₁ = N₁' ∧ N₂ = N₂' := by
  rw [prodBaseChange, prodBaseChange, Equiv.apply_eq_iff_eq, prod_inj]

variable {B : Type w'} [CommRing B] [Algebra R B]

/-- **Naturality of the direct sum of points.** The direct sum of points commutes with base
change along an `R`-algebra map `f : A → B`. -/
@[simp]
theorem map_prodBaseChange (f : A →ₐ[R] B) (N₁ : G(k, A ⊗[R] M; A))
    (N₂ : G(l, A ⊗[R] N; A)) :
    map f (prodBaseChange N₁ N₂) = prodBaseChange (map f N₁) (map f N₂) := by
  -- distributing the tensor product over `M × N` commutes with extension of scalars along `f`
  have key (x : A ⊗[R] (M × N)) : prodRight R B B M N (f.toLinearMap.rTensor (M × N) x) =
      (f.toLinearMap.rTensor M (prodRight R A A M N x).1,
        f.toLinearMap.rTensor N (prodRight R A A M N x).2) := by
    induction x with
    | tmul a m => simp
    | add x y hx hy => simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  -- both are points of the same Grassmannian, so one inclusion suffices
  refine eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_prodBaseChange_iff] at hx ⊢
  rw [key]
  exact ⟨rTensor_mem_map f hx.1, rTensor_mem_map f hx.2⟩

end BaseChange

end Module.Grassmannian
