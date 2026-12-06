/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Algebra.GroupWithZero.Basic

/-!
# Norms as products of embeddings

For a finite separable extension `L / K` and an embedding `σ : K →+* E` into an algebraically
closed field, `σ (N_{L/K} x)` is the product of `τ x` over the embeddings `τ : L →+* E` that
restrict to `σ` (`Algebra.apply_norm_eq_prod_comp_algebraMap_eq`). This is Mathlib's
`Algebra.norm_eq_prod_embeddings` with the `K`-algebra structure on `E` given by `σ`, stated for
ring embeddings; it computes norm pullbacks of monomials in the embeddings.

An infinity type is a product of conjugates with possibly different integer exponents. On a root
of unity, if those exponents are all congruent to one integer modulo its order, the product is
the corresponding power of the relative norm. In particular, the infinity type is trivial on
such roots of relative norm one.

For the cyclotomic application, see `New.Data.prod_phi_zeta_pow_pow_liftWeight_zero_eq_one`
in lsernau/grh-lean, `grh/src/New/Derivatives/Field/ChosenPlaces.lean` (`72fead1`).
-/

public section

namespace Algebra

open scoped Classical in
/-- **The image of a norm under an embedding is the product of the embeddings above it**: for a
finite separable `L / K` and `σ : K →+* E` with `E` algebraically closed,
`σ (N_{L/K} x) = ∏_{τ ∘ (K → L) = σ} τ x`. -/
theorem apply_norm_eq_prod_comp_algebraMap_eq {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
    [Fintype (L →+* E)] (σ : K →+* E) (x : L) :
    σ (Algebra.norm K x) = ∏ τ : L →+* E with τ.comp (algebraMap K L) = σ, τ x := by
  let _ := σ.toAlgebra
  have h := Algebra.norm_eq_prod_embeddings K E x
  rw [RingHom.algebraMap_toAlgebra] at h
  rw [h, Finset.prod_subtype _ fun _ ↦ Finset.mem_filter_univ _]
  -- The `K`-algebra maps `L →ₐ[K] E` are the ring embeddings restricting to `σ`.
  refine Fintype.prod_equiv
    { toFun φ := ⟨(φ : L →+* E), RingHom.ext fun k ↦ by simp [RingHom.algebraMap_toAlgebra]⟩
      invFun τ := { τ.val with
        commutes' k := by simpa [RingHom.algebraMap_toAlgebra] using congr($(τ.property) k) }
      left_inv _ := rfl
      right_inv _ := rfl } _ _ fun _ ↦ rfl

/-- A weighted product of conjugates of an `n`-th root of unity, with all exponents congruent
modulo `n`, is the corresponding power of the relative norm. -/
theorem prod_embeddings_zpow_eq_norm_zpow_of_modEq
    {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
    {x : L} {n : ℕ} (hx : x ^ n = 1) {w : (L →ₐ[K] E) → ℤ} {a : ℤ}
    (hw : ∀ σ, w σ ≡ a [ZMOD (n : ℤ)]) :
    (∏ σ : L →ₐ[K] E, σ x ^ w σ) = algebraMap K E (Algebra.norm K x ^ a) := by
  calc
    _ = ∏ σ : L →ₐ[K] E, σ x ^ a := by
      refine Finset.prod_congr rfl fun σ _ ↦ TauCeti.zpow_eq_zpow_of_modEq ?_ (hw σ)
      rw [← map_pow, hx, map_one]
    _ = algebraMap K E (Algebra.norm K x ^ a) := by
      rw [map_zpow₀, Algebra.norm_eq_prod_embeddings, Finset.prod_zpow]

end Algebra
