/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Delta
import Mathlib.Algebra.FiveLemma

/-!
# The five lemma for Tate cup products

Let `T` and `U` be short exact sequences of representations of a finite group `G`, let
`ψᵢ : Tᵢ ⊗ H ⟶ Uᵢ` be a morphism of sequences, and let `β` be a class in the Tate cohomology of `H`.
If `x ↦ ψᵢ (x ∪ β)` is bijective in all degrees for two of the three terms, it is bijective in all
degrees for the third one. These maps commute with the connecting maps of `T` and `U`
(`TauCeti.TateCohomology.δ_map_cup`), so this is the five lemma for the two long exact sequences.
Neither sequence has to split over the coefficient ring.

## Main statements

* `TauCeti.TateCohomology.map_cup_bijective₁`, `TauCeti.TateCohomology.map_cup_bijective₂`,
  `TauCeti.TateCohomology.map_cup_bijective₃`: two terms give the third one.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI, §5.
* J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter IV (Atiyah–Wall),
  §7.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Rep

namespace TauCeti.TateCohomology

section FiveLemma

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- The map `x ↦ ψ (x ∪ β)` on Tate cohomology. -/
private def cupMap {Y H B : Rep k G} (ψ : Y ⊗ H ⟶ B) {q : ℤ} (β : tateCohomology H q) (p n : ℤ)
    (h : p + q = n) : tateCohomology Y p →ₗ[k] tateCohomology B n :=
  ((tateCohomologyFunctor n).map ψ).hom ∘ₗ (cup Y H p q n h).flip β

/-- The map `cupMap ψ β` is the cup product with `β`, followed by `ψ`. -/
private theorem cupMap_apply {Y H B : Rep k G} (ψ : Y ⊗ H ⟶ B) {q : ℤ} (β : tateCohomology H q)
    (p n : ℤ) (h : p + q = n) (x : tateCohomology Y p) :
    cupMap ψ β p n h x = (tateCohomologyFunctor n).map ψ (cup Y H p q n h x β) :=
  (rfl)

/-- The map `x ↦ ψ (x ∪ β)` is natural in `ψ`. -/
private theorem cupMap_naturality {Y Y' H B B' : Rep k G} {ψ : Y ⊗ H ⟶ B} {ψ' : Y' ⊗ H ⟶ B'}
    {f : Y ⟶ Y'} {g : B ⟶ B'} (c : f ▷ H ≫ ψ' = ψ ≫ g) {q : ℤ} (β : tateCohomology H q) (p n : ℤ)
    (h : p + q = n) :
    ((tateCohomologyFunctor n).map g).hom ∘ₗ cupMap ψ β p n h =
      cupMap ψ' β p n h ∘ₗ ((tateCohomologyFunctor p).map f).hom := by
  refine LinearMap.ext fun x ↦ ?_
  have hl : (tateCohomologyFunctor n).map g (cupMap ψ β p n h x) =
      (tateCohomologyFunctor n).map (ψ ≫ g) (cup Y H p q n h x β) := by
    rw [cupMap_apply, ← ModuleCat.comp_apply, ← Functor.map_comp]
  have hr : cupMap ψ' β p n h ((tateCohomologyFunctor p).map f x) =
      (tateCohomologyFunctor n).map (f ▷ H ≫ ψ') (cup Y H p q n h x β) := by
    rw [cupMap_apply, cup_map_left, ← ModuleCat.comp_apply, ← Functor.map_comp]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hl, hr, c]

variable {T U : ShortComplex (Rep k G)} (hT : T.ShortExact) (hU : U.ShortExact)
  {H : Rep k G} {ψ₁ : T.X₁ ⊗ H ⟶ U.X₁} {ψ₂ : T.X₂ ⊗ H ⟶ U.X₂} {ψ₃ : T.X₃ ⊗ H ⟶ U.X₃}
  (c₁ : T.f ▷ H ≫ ψ₂ = ψ₁ ≫ U.f) (c₂ : T.g ▷ H ≫ ψ₃ = ψ₂ ≫ U.g) {q : ℤ} (β : tateCohomology H q)

include c₁ c₂ in
/-- The map `x ↦ ψᵢ (x ∪ β)` commutes with the connecting maps. -/
private theorem cupMap_δ (p n : ℤ) (h : p + q = n) :
    (_root_.TateCohomology.δ hU n).hom ∘ₗ cupMap ψ₃ β p n h =
      cupMap ψ₁ β (p + 1) (n + 1) (by omega) ∘ₗ (_root_.TateCohomology.δ hT p).hom := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cupMap_apply, cupMap_apply]
  exact δ_map_cup hT hU c₁ c₂ h x β

include hT hU c₁ c₂

/-- **The five lemma for cup products**, first terms. Let `T` and `U` be short exact sequences and
`ψᵢ : Tᵢ ⊗ H ⟶ Uᵢ` a morphism of sequences. If `x ↦ ψᵢ (x ∪ β)` is bijective in all degrees for
`i = 2, 3`, it is for `i = 1`. Fewer hypotheses would suffice: the proof of one degree uses only
that degree and the one below, some of them only as surjectivity or injectivity. -/
theorem map_cup_bijective₁
    (h₂ : ∀ (p n : ℤ) (h : p + q = n), Function.Bijective fun x : tateCohomology T.X₂ p ↦
      (tateCohomologyFunctor n).map ψ₂ (cup T.X₂ H p q n h x β))
    (h₃ : ∀ (p n : ℤ) (h : p + q = n), Function.Bijective fun x : tateCohomology T.X₃ p ↦
      (tateCohomologyFunctor n).map ψ₃ (cup T.X₃ H p q n h x β))
    (p n : ℤ) (h : p + q = n) : Function.Bijective fun x : tateCohomology T.X₁ p ↦
      (tateCohomologyFunctor n).map ψ₁ (cup T.X₁ H p q n h x β) := by
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h' : p + q = n := by omega
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ (cupMap ψ₂ β p n h') (cupMap ψ₃ β p n h') (cupMap ψ₁ β (p + 1) (n + 1) h)
    (cupMap ψ₂ β (p + 1) (n + 1) h) (cupMap ψ₃ β (p + 1) (n + 1) h)
    (cupMap_naturality c₂ β p n h') (cupMap_δ hT hU c₁ c₂ β p n h')
    (cupMap_naturality c₁ β _ _ h) (cupMap_naturality c₂ β _ _ h)
    (exact_map_δ hT p) (exact_δ_map hT p) (exact_map_map hT (p + 1))
    (exact_map_δ hU n) (exact_δ_map hU n) (exact_map_map hU (n + 1))
    (h₂ p n h').2 (h₃ p n h') (h₂ _ _ h) (h₃ _ _ h).1

/-- **The five lemma for cup products**, second terms. Let `T` and `U` be short exact sequences and
`ψᵢ : Tᵢ ⊗ H ⟶ Uᵢ` a morphism of sequences. If `x ↦ ψᵢ (x ∪ β)` is bijective in all degrees for
`i = 1, 3`, it is for `i = 2`. Fewer hypotheses would suffice: the proof of one degree uses only
that degree and its two neighbours, some of them only as surjectivity or injectivity. -/
theorem map_cup_bijective₂
    (h₁ : ∀ (p n : ℤ) (h : p + q = n), Function.Bijective fun x : tateCohomology T.X₁ p ↦
      (tateCohomologyFunctor n).map ψ₁ (cup T.X₁ H p q n h x β))
    (h₃ : ∀ (p n : ℤ) (h : p + q = n), Function.Bijective fun x : tateCohomology T.X₃ p ↦
      (tateCohomologyFunctor n).map ψ₃ (cup T.X₃ H p q n h x β))
    (p n : ℤ) (h : p + q = n) : Function.Bijective fun x : tateCohomology T.X₂ p ↦
      (tateCohomologyFunctor n).map ψ₂ (cup T.X₂ H p q n h x β) := by
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h' : p + q = n := by omega
  have h'' : p + 1 + 1 + q = n + 1 + 1 := by omega
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ (cupMap ψ₃ β p n h') (cupMap ψ₁ β (p + 1) (n + 1) h)
    (cupMap ψ₂ β (p + 1) (n + 1) h) (cupMap ψ₃ β (p + 1) (n + 1) h)
    (cupMap ψ₁ β (p + 1 + 1) (n + 1 + 1) h'')
    (cupMap_δ hT hU c₁ c₂ β p n h') (cupMap_naturality c₁ β _ _ h)
    (cupMap_naturality c₂ β _ _ h) (cupMap_δ hT hU c₁ c₂ β _ _ h)
    (exact_δ_map hT p) (exact_map_map hT (p + 1)) (exact_map_δ hT (p + 1))
    (exact_δ_map hU n) (exact_map_map hU (n + 1)) (exact_map_δ hU (n + 1))
    (h₃ p n h').2 (h₁ _ _ h) (h₃ _ _ h) (h₁ _ _ h'').1

/-- **The five lemma for cup products**, third terms. Let `T` and `U` be short exact sequences and
`ψᵢ : Tᵢ ⊗ H ⟶ Uᵢ` a morphism of sequences. If `x ↦ ψᵢ (x ∪ β)` is bijective in all degrees for
`i = 1, 2`, it is for `i = 3`. Fewer hypotheses would suffice: the proof of one degree uses only
that degree and the one above, some of them only as surjectivity or injectivity. -/
theorem map_cup_bijective₃
    (h₁ : ∀ (p n : ℤ) (h : p + q = n), Function.Bijective fun x : tateCohomology T.X₁ p ↦
      (tateCohomologyFunctor n).map ψ₁ (cup T.X₁ H p q n h x β))
    (h₂ : ∀ (p n : ℤ) (h : p + q = n), Function.Bijective fun x : tateCohomology T.X₂ p ↦
      (tateCohomologyFunctor n).map ψ₂ (cup T.X₂ H p q n h x β))
    (p n : ℤ) (h : p + q = n) : Function.Bijective fun x : tateCohomology T.X₃ p ↦
      (tateCohomologyFunctor n).map ψ₃ (cup T.X₃ H p q n h x β) := by
  have h' : p + 1 + q = n + 1 := by omega
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ (cupMap ψ₁ β p n h) (cupMap ψ₂ β p n h) (cupMap ψ₃ β p n h)
    (cupMap ψ₁ β (p + 1) (n + 1) h') (cupMap ψ₂ β (p + 1) (n + 1) h')
    (cupMap_naturality c₁ β p n h) (cupMap_naturality c₂ β p n h)
    (cupMap_δ hT hU c₁ c₂ β p n h) (cupMap_naturality c₁ β _ _ h')
    (exact_map_map hT p) (exact_map_δ hT p) (exact_δ_map hT p)
    (exact_map_map hU n) (exact_map_δ hU n) (exact_δ_map hU n)
    (h₁ p n h).2 (h₂ p n h) (h₁ _ _ h') (h₂ _ _ h').1

end FiveLemma

end TauCeti.TateCohomology
