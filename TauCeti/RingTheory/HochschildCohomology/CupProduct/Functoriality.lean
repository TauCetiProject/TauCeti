/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.CupProduct.Basic
public import TauCeti.RingTheory.HochschildCohomology.Functoriality

/-!
# Naturality of the cup product on Hochschild cohomology

Let `A` and `B` be algebras over a commutative ring `R`. Hochschild cochains with coefficients in
the algebra itself are contravariant in their arguments and covariant in their values, so a
homomorphism `A → B` does not induce a map between `C^•(A, A)` and `C^•(B, B)` in general. A linear
map `φ : A → B` and a multiplicative map `f : B → A` do give the map

`C^•(B, B) → C^•(A, A)`, `ψ ↦ f ∘ ψ ∘ (φ × ⋯ × φ)`,

and it preserves cup products, since the value of `ψ ∪ χ` is a product of values of `ψ` and `χ`.
When `φ` is multiplicative and `f (φ(a) b) = a f(b)` and `f (b φ(a)) = f(b) a`, as for a
homomorphism `f` with a multiplicative section `φ`, it induces a map on cohomology, which also
preserves cup products. In particular an isomorphism `e : A ≃ B`, with `φ = e⁻¹` and `f = e`,
induces isomorphisms `HHⁿ(A, A) ≃ HHⁿ(B, B)` which preserve the cup product and the unit class.

## Main results

* `TauCeti.mapLinearMap_hochschildCupProduct`: naturality of the cup product of cochains.
* `NonUnitalAlgHom.hochschildBimoduleCohomologyMap_cup`: naturality of the cup product on
  cohomology.
* `AlgEquiv.hochschildBimoduleCohomologyCongr_cup`,
  `AlgEquiv.hochschildBimoduleCohomologyCongr_one`:
  an isomorphism of algebras preserves the cup product and the unit class.

## References

* J.-L. Loday, *Cyclic Homology*, §1.5.
-/

public section

open MulOpposite

namespace TauCeti

/-- **Naturality of the cup product of Hochschild cochains**: for a linear map `φ : A → B` and a
multiplicative map `f : B → A`, the map `ψ ↦ f ∘ ψ ∘ (φ × ⋯ × φ)` preserves cup products. -/
theorem mapLinearMap_hochschildCupProduct {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring B] [Algebra R B] {p q n : ℕ} (h : p + q = n) (φ : A →ₗ[R] B)
    (f : B →ₙₐ[R] A) (ψ : (Fin p → B) →ₘₗ[R] B) (χ : (Fin q → B) →ₘₗ[R] B) :
    MultilinearMap.mapLinearMap (fun _ ↦ φ) f.toLinearMap (hochschildCupProduct R B p q n h ψ χ) =
      hochschildCupProduct R A p q n h
        (MultilinearMap.mapLinearMap (fun _ ↦ φ) f.toLinearMap ψ)
        (MultilinearMap.mapLinearMap (fun _ ↦ φ) f.toLinearMap χ) := by
  ext a
  simp

end TauCeti

section Cohomology

open TauCeti TauCeti.hochschildBimoduleCohomology

universe u v

variable {R : Type u} {A B : Type v} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {p q n : ℕ}

/-- **Naturality of the cup product on Hochschild cohomology**: if `f : B → A` is multiplicative
and intertwines the actions through `φ : A → B`, then the map `HH^•(B, B) → HH^•(A, A)` that they
induce preserves the cup product. -/
@[simp]
theorem NonUnitalAlgHom.hochschildBimoduleCohomologyMap_cup (φ : A →ₙₐ[R] B) (f : B →ₙₐ[R] A)
    (hl : ∀ (a : A) (x : B), f.toLinearMap (φ a • x) = a • f.toLinearMap x)
    (hr : ∀ (a : A) (x : B), f.toLinearMap (op (φ a) • x) = op a • f.toLinearMap x)
    (h : p + q = n) (α : hochschildBimoduleCohomology R B B p)
    (β : hochschildBimoduleCohomology R B B q) :
    φ.hochschildBimoduleCohomologyMap f.toLinearMap hl hr n (cup R B p q n h α β) =
      cup R A p q n h (φ.hochschildBimoduleCohomologyMap f.toLinearMap hl hr p α)
        (φ.hochschildBimoduleCohomologyMap f.toLinearMap hl hr q β) := by
  obtain ⟨ψ, rfl⟩ := mk_surjective R B B p α
  obtain ⟨χ, rfl⟩ := mk_surjective R B B q β
  simp only [cup_mk_mk, NonUnitalAlgHom.hochschildBimoduleCohomologyMap_mk,
    mapLinearMap_hochschildCupProduct]

namespace AlgEquiv

/-- **An isomorphism of algebras preserves the cup product on Hochschild cohomology.** -/
@[simp]
theorem hochschildBimoduleCohomologyCongr_cup (e : A ≃ₐ[R] B) (h : p + q = n)
    (α : hochschildBimoduleCohomology R A A p) (β : hochschildBimoduleCohomology R A A q) :
    e.hochschildBimoduleCohomologyCongr e.toLinearEquiv (fun a x ↦ by simp) (fun a x ↦ by simp) n
        (cup R A p q n h α β) =
      cup R B p q n h
        (e.hochschildBimoduleCohomologyCongr e.toLinearEquiv (fun a x ↦ by simp)
          (fun a x ↦ by simp) p α)
        (e.hochschildBimoduleCohomologyCongr e.toLinearEquiv (fun a x ↦ by simp)
          (fun a x ↦ by simp) q β) := by
  have hf : e.toLinearEquiv.toLinearMap = e.toAlgHom.toNonUnitalAlgHom.toLinearMap := by
    ext
    simp
  simp only [← LinearEquiv.coe_toLinearMap, toLinearMap_hochschildBimoduleCohomologyCongr, hf]
  exact NonUnitalAlgHom.hochschildBimoduleCohomologyMap_cup ..

/-- **An isomorphism of algebras preserves the unit class of Hochschild cohomology.** -/
@[simp]
theorem hochschildBimoduleCohomologyCongr_one (e : A ≃ₐ[R] B) :
    e.hochschildBimoduleCohomologyCongr e.toLinearEquiv (fun a x ↦ by simp) (fun a x ↦ by simp) 0
      (one R A) = one R B := by
  rw [one_def, one_def, hochschildBimoduleCohomologyCongr_mk]
  congr 2
  ext
  simp

end AlgEquiv

end Cohomology
