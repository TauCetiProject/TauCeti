/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.Algebra.GroupWithZero.Basic

/-!
# Norms as products of embeddings

For a finite separable extension `L / K` and an embedding `σ : K →+* E` into an algebraically
closed field, `σ (N_{L/K} x)` is the product of `τ x` over the embeddings `τ : L →+* E` that
restrict to `σ` (`RingHom.apply_norm_eq_finprod_comp_algebraMap_eq`). There are finitely many
such `τ`, although there may be infinitely many embeddings `L →+* E`. This is Mathlib's
`Algebra.norm_eq_prod_embeddings` with the `K`-algebra structure on `E` given by `σ`, stated for
ring embeddings; it computes norm pullbacks of monomials in the embeddings. Its product over a
set of embeddings `σ` is `RingHom.finprod_mem_apply_norm_eq`.

The field `E` need not be algebraically closed: it suffices that it receives `[L : K]` embeddings
of `L` over `K`, which forces `L / K` to be separable, as a coefficient field containing the
images of all embeddings of a finite extension of `ℚ_p` does
(`Algebra.algebraMap_norm_eq_prod_algHom_of_card_eq`).

An infinity type is a product of conjugates with possibly different integer exponents. On a root
of unity, if those exponents are all congruent to one integer modulo its order, the product is
the corresponding power of the relative norm. In particular, the infinity type is trivial on
such roots of relative norm one.

For the cyclotomic application, see `New.Data.prod_phi_zeta_pow_pow_liftWeight_zero_eq_one`
in lsernau/grh-lean, `grh/src/New/Derivatives/Field/ChosenPlaces.lean` (`72fead1`).
-/

public section

namespace RingHom

/-- **The image of a norm under an embedding is the product of the embeddings above it**: for a
finite separable `L / K` and `σ : K →+* E` with `E` algebraically closed,
`σ (N_{L/K} x) = ∏_{τ ∘ (K → L) = σ} τ x`. Only finitely many `τ` restrict to `σ`, so this is a
finite product even when `L →+* E` is infinite. -/
theorem apply_norm_eq_finprod_comp_algebraMap_eq {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
    (σ : K →+* E) (x : L) :
    σ (Algebra.norm K x) = ∏ᶠ (τ : L →+* E) (_ : τ.comp (algebraMap K L) = σ), τ x := by
  let _ := σ.toAlgebra
  have h := Algebra.norm_eq_prod_embeddings K E x
  rw [RingHom.algebraMap_toAlgebra] at h
  rw [h, ← finprod_eq_prod_of_fintype, ← finprod_subtype_eq_finprod_cond]
  -- The `K`-algebra maps `L →ₐ[K] E` are the ring embeddings restricting to `σ`.
  let e : (L →ₐ[K] E) ≃ {τ : L →+* E // τ.comp (algebraMap K L) = σ} :=
    { toFun φ := ⟨(φ : L →+* E), RingHom.ext fun k ↦ by simp [RingHom.algebraMap_toAlgebra]⟩
      invFun τ := { τ.val with
        commutes' k := by simpa [RingHom.algebraMap_toAlgebra] using congr($(τ.property) k) }
      left_inv _ := rfl
      right_inv _ := rfl }
  exact finprod_comp_equiv e (f := fun τ ↦ τ.val x)

/-- The product of `σ x` over an infinite set of embeddings `σ` of a field is the junk value `1`:
for `x ≠ 1` every factor differs from `1`. -/
private theorem finprod_mem_apply_eq_one_of_infinite {K E : Type*} [Field K] [Field E]
    {S : Set (K →+* E)} (hS : S.Infinite) (x : K) : ∏ᶠ σ ∈ S, σ x = 1 := by
  rcases eq_or_ne x 1 with rfl | hx
  · simp
  refine finprod_mem_eq_one_of_infinite fun h ↦ hS (h.subset fun σ hσ ↦ ⟨hσ, ?_⟩)
  rwa [Function.mem_mulSupport, map_ne_one_iff σ σ.injective]

/-- **Products of images of a norm.** For a finite separable `L / K` and a set `S` of embeddings of
`K` into an algebraically closed field, `∏_{σ ∈ S} σ (N_{L/K} x)` is the product of `τ x` over the
embeddings `τ` of `L` whose restriction to `K` lies in `S`. If `S` is infinite, both sides are the
junk value `1`. -/
theorem finprod_mem_apply_norm_eq {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsAlgClosed E]
    (S : Set (K →+* E)) (x : L) :
    ∏ᶠ σ ∈ S, σ (Algebra.norm K x) =
      ∏ᶠ (τ : L →+* E) (_ : τ.comp (algebraMap K L) ∈ S), τ x := by
  by_cases hS : S.Finite
  case neg =>
    rw [finprod_mem_apply_eq_one_of_infinite hS]
    refine (finprod_mem_apply_eq_one_of_infinite
      (S := {τ : L →+* E | τ.comp (algebraMap K L) ∈ S}) (fun h ↦ hS ?_) x).symm
    -- Every `σ ∈ S` extends to `L`.
    refine (h.image fun τ ↦ τ.comp (algebraMap K L)).subset fun σ hσ ↦ ?_
    let _ := σ.toAlgebra
    have e : ((IsAlgClosed.lift : L →ₐ[K] E) : L →+* E).comp (algebraMap K L) = σ :=
      RingHom.ext fun k ↦ (IsAlgClosed.lift : L →ₐ[K] E).commutes k
    exact ⟨_, by rwa [Set.mem_ofPred_eq, e], e⟩
  have hfin (σ : K →+* E) : {τ : L →+* E | τ.comp (algebraMap K L) = σ}.Finite := by
    let _ := σ.toAlgebra
    refine (Set.finite_range fun φ : L →ₐ[K] E ↦ (φ : L →+* E)).subset fun τ hτ ↦ ?_
    exact ⟨{ τ with commutes' k := congr($hτ k) }, rfl⟩
  have hdisj : S.PairwiseDisjoint fun σ ↦ {τ : L →+* E | τ.comp (algebraMap K L) = σ} :=
    fun σ _ σ' _ hne ↦ Set.disjoint_left.mpr fun τ h h' ↦ hne (h.symm.trans h')
  calc
    _ = ∏ᶠ σ ∈ S, ∏ᶠ τ ∈ {τ : L →+* E | τ.comp (algebraMap K L) = σ}, τ x :=
      finprod_mem_congr rfl fun σ _ ↦ apply_norm_eq_finprod_comp_algebraMap_eq σ x
    _ = ∏ᶠ τ ∈ ⋃ σ ∈ S, {τ : L →+* E | τ.comp (algebraMap K L) = σ}, τ x :=
      (finprod_mem_biUnion hdisj hS fun σ _ ↦ hfin σ).symm
    _ = _ := finprod_mem_congr (t := {τ : L →+* E | τ.comp (algebraMap K L) ∈ S})
      (by ext τ; simp) fun _ _ ↦ rfl

end RingHom

namespace Algebra

/-- **The norm is the product of the embeddings into a field receiving all of them**: if a field
`E` admits `[L : K]` embeddings of a finite extension `L / K`, then the image of `N_{L/K} x` in
`E` is the product of the images of `x` under these embeddings. Such an `E` forces `L / K` to be
separable. This is `Algebra.norm_eq_prod_embeddings` without assuming `E` algebraically
closed. -/
theorem algebraMap_norm_eq_prod_algHom_of_card_eq {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [FiniteDimensional K L]
    [Fintype (L →ₐ[K] E)] (hE : Fintype.card (L →ₐ[K] E) = Module.finrank K L) (x : L) :
    algebraMap K E (Algebra.norm K x) = ∏ σ : L →ₐ[K] E, σ x := by
  -- Composing with `E → Ē` is injective on embeddings into an algebraic closure `Ē` of `E`.
  let ι : (L →ₐ[K] E) → (L →ₐ[K] AlgebraicClosure E) :=
    fun σ ↦ (IsScalarTower.toAlgHom K E (AlgebraicClosure E)).comp σ
  have hι : Function.Injective ι := fun σ τ hστ ↦ by
    ext y
    exact (algebraMap E (AlgebraicClosure E)).injective (AlgHom.congr_fun hστ y)
  -- So `L / K` has `[L : K]` embeddings into `Ē`, hence is separable.
  have : Algebra.IsSeparable K L := (Field.finSepDegree_eq_finrank_iff K L).1 <|
    (Field.finSepDegree_le_finrank K L).antisymm <| by
      rw [Field.finSepDegree_eq_of_isAlgClosed K L (AlgebraicClosure E), ← hE,
        ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective ι hι
  -- Then `ι` is onto the `[L : K]` embeddings into `Ē`.
  have hι' : Function.Bijective ι :=
    (Fintype.bijective_iff_injective_and_card ι).2 ⟨hι, by rw [hE, AlgHom.card]⟩
  refine (algebraMap E (AlgebraicClosure E)).injective ?_
  rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings, map_prod]
  exact (Fintype.prod_bijective ι hι' _ _ fun _ ↦ by simp [ι]).symm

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
