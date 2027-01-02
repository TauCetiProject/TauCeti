/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Nonisomorphic field quotients as geometric points

Let `A` be a commutative algebra over a field `k`. A field quotient `A → K` is determined up to
isomorphism by its kernel, and if `K` is algebraic over `k`, composing the quotient map with an
embedding of `K` into an algebraically closed extension `Ω` of `k` gives a `k`-algebra map
`A → Ω` with the same kernel. So a family of pairwise nonisomorphic algebraic field quotients of
`A` injects into the `Ω`-points of `A`
(`TauCeti.exists_injective_algHom_of_pairwise_not_nonempty_algEquiv`). When `A` has finitely many
`Ω`-points, this bounds the number of isomorphism classes of fields that are quotients of `A`,
which is how field classes are counted through the geometric points of the algebras presenting
them.
-/

public section

namespace TauCeti

/-- **Nonisomorphic field quotients give distinct geometric points.** Let `A` be a commutative
algebra over a field `k`, and `K i` a family of pairwise nonisomorphic fields, algebraic over `k`,
each a quotient of `A` by a surjective `k`-algebra map. Then there is an injective family of
`k`-algebra maps from `A` to any algebraically closed extension `Ω` of `k`, indexed by the same
set as the `K i`. -/
theorem exists_injective_algHom_of_pairwise_not_nonempty_algEquiv (k Ω : Type*) {A ι : Type*}
    [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [CommRing A] [Algebra k A]
    {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Algebra k (K i)] [∀ i, Algebra.IsAlgebraic k (K i)]
    (hK : Pairwise fun i j ↦ ¬Nonempty (K i ≃ₐ[k] K j))
    (h : ∀ i, ∃ φ : A →ₐ[k] K i, Function.Surjective φ) :
    ∃ χ : ι → (A →ₐ[k] Ω), Function.Injective χ := by
  choose φ hφ using h
  -- Embed each `K i` in `Ω`; the composite with the quotient map has the same kernel.
  let χ (i : ι) : A →ₐ[k] Ω := (IsAlgClosed.lift : K i →ₐ[k] Ω).comp (φ i)
  have hχ (i : ι) : RingHom.ker (χ i : A →+* Ω) = RingHom.ker (φ i : A →+* K i) := by
    rw [AlgHom.comp_toRingHom, RingHom.ker_comp_of_injective _ (RingHom.injective _)]
  refine ⟨χ, fun i j hij ↦ by_contra fun hne ↦ hK hne ⟨?_⟩⟩
  have hij' : RingHom.ker (φ i : A →+* K i) = RingHom.ker (φ j : A →+* K j) := by
    rw [← hχ, ← hχ, hij]
  exact (Ideal.quotientKerAlgEquivOfSurjective (hφ i)).symm.trans
    ((Ideal.quotientEquivAlgOfEq k hij').trans (Ideal.quotientKerAlgEquivOfSurjective (hφ j)))

end TauCeti
