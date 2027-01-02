/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Linear
import TauCeti.GroupTheory.Index.Exact

/-!
# Consequences of the long exact sequence in Tate cohomology

For a short exact sequence of representations `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of a finite group `G`,
the Tate cohomology groups form a long exact sequence

```
⋯ ⟶ Ĥⁿ(G, X₁) ⟶ Ĥⁿ(G, X₂) ⟶ Ĥⁿ(G, X₃) ⟶ Ĥⁿ⁺¹(G, X₁) ⟶ Ĥⁿ⁺¹(G, X₂) ⟶ ⋯
```

`TateCohomology.exact₂` gives exactness at the middle term alongside Mathlib's
`TateCohomology.exact₁` and `TateCohomology.exact₃` at the outer terms.

## Exactness as functions

* `TauCeti.TateCohomology.exact_map_map`, `TauCeti.TateCohomology.exact_map_δ` and
  `TauCeti.TateCohomology.exact_δ_map` state exactness at the three kinds of terms as
  `Function.Exact` of the underlying linear maps.

## Vanishing and orders

* `TauCeti.TateCohomology.map_f_surjective_of_isZero_X₃`,
  `TauCeti.TateCohomology.map_f_injective_of_isZero_X₃` and
  `TauCeti.TateCohomology.isZero_X₃_of_surjective_of_injective` characterize the vanishing of
  `Ĥⁿ(G, X₃)` by surjectivity in degree `n` and injectivity in degree `n + 1` of the map induced by
  `X₁ ⟶ X₂`. This is used in the three-degree isomorphism criterion.
* `TauCeti.TateCohomology.isZero_X₁_of_surjective_of_injective` gives the analogous vanishing
  result for `Ĥⁿ⁺¹(G, X₁)` from the map induced by `X₂ ⟶ X₃`.
* If two terms surrounding a third in the long exact sequence vanish, so does the third.
* `TauCeti.TateCohomology.natCard_tateCohomology_dvd_of_shortExact` bounds the order of the
  middle group by divisibility.

## Connecting maps

* `TauCeti.TateCohomology.δ_bijective_of_isZero_X₂` gives bijectivity when the middle term
  vanishes in consecutive degrees.
* `TauCeti.TateCohomology.isIso_map_τ₁_of_isIso_δ` transports isomorphisms along connecting maps.
* `TauCeti.TateCohomology.δ_comp_δ_eq_neg` gives the sign rule for a `3 × 3` diagram with short
  exact rows and short exact outer columns. This sign appears in the cup product rule.
* `TauCeti.TateCohomology.map_δ_add_map_δ_eq_zero` compares the connecting maps of two sequences
  that receive a morphism from a common sequence.
-/

public section

universe u

open CategoryTheory Limits TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- Exactness at the middle term `Ĥⁿ(G, X₂)` in the long exact sequence of Tate cohomology. -/
theorem TateCohomology.exact₂ {S : ShortComplex (Rep k G)} (hS : S.ShortExact) (n : ℤ) :
    (S.map (tateCohomologyFunctor n)).Exact :=
  (map_tateComplexFunctor_shortExact hS).homology_exact₂ n

namespace TauCeti.TateCohomology

section ShortExact

variable {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
include hS

/-! ### Exactness as functions -/

/-- The long exact sequence of Tate cohomology is exact at `Ĥⁿ(G, X₂)`, as functions. -/
theorem exact_map_map (n : ℤ) :
    Function.Exact ((tateCohomologyFunctor n).map S.f).hom
      ((tateCohomologyFunctor n).map S.g).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (exact₂ hS n)

/-- The long exact sequence of Tate cohomology is exact at `Ĥⁿ(G, X₃)`, as functions. -/
theorem exact_map_δ (n : ℤ) :
    Function.Exact ((tateCohomologyFunctor n).map S.g).hom (δ hS n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (exact₃ hS n)

/-- The long exact sequence of Tate cohomology is exact at `Ĥⁿ⁺¹(G, X₁)`, as functions. -/
theorem exact_δ_map (n : ℤ) :
    Function.Exact (δ hS n).hom ((tateCohomologyFunctor (n + 1)).map S.f).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (exact₁ hS n)

/-! ### Vanishing criteria for the outer terms -/

/-- If `Ĥⁿ(G, X₃) = 0`, the map `Ĥⁿ(G, X₁) ⟶ Ĥⁿ(G, X₂)` induced by `X₁ ⟶ X₂` is surjective. -/
theorem map_f_surjective_of_isZero_X₃ (n : ℤ) (h : IsZero (tateCohomology S.X₃ n)) :
    Function.Surjective ((tateCohomologyFunctor n).map S.f) := by
  rw [← ModuleCat.epi_iff_surjective]
  exact (exact₂ hS n).epi_f (h.eq_zero_of_tgt _)

/-- If `Ĥᵐ(G, X₃) = 0`, the map `Ĥⁿ(G, X₁) ⟶ Ĥⁿ(G, X₂)` induced by `X₁ ⟶ X₂` is injective in
the next degree `n = m + 1`. -/
theorem map_f_injective_of_isZero_X₃ (m n : ℤ) (hmn : m + 1 = n)
    (h : IsZero (tateCohomology S.X₃ m)) :
    Function.Injective ((tateCohomologyFunctor n).map S.f) := by
  subst hmn
  rw [← ModuleCat.mono_iff_injective]
  exact (exact₁ hS m).mono_g (h.eq_zero_of_src _)

/-- If the map induced by `X₁ ⟶ X₂` on Tate cohomology is surjective in degree `m` and injective
in degree `n = m + 1`, then `Ĥᵐ(G, X₃) = 0`. -/
theorem isZero_X₃_of_surjective_of_injective (m n : ℤ) (hmn : m + 1 = n)
    (hsurj : Function.Surjective ((tateCohomologyFunctor m).map S.f))
    (hinj : Function.Injective ((tateCohomologyFunctor n).map S.f)) :
    IsZero (tateCohomology S.X₃ m) := by
  subst hmn
  exact (exact₃ hS m).isZero_X₂
    ((exact₂ hS m).epi_f_iff.mp ((ModuleCat.epi_iff_surjective _).mpr hsurj))
    ((exact₁ hS m).mono_g_iff.mp ((ModuleCat.mono_iff_injective _).mpr hinj))

/-- If the map induced by `X₂ ⟶ X₃` on Tate cohomology is surjective in degree `m` and injective
in degree `n = m + 1`, then `Ĥⁿ(G, X₁) = 0`. -/
theorem isZero_X₁_of_surjective_of_injective (m n : ℤ) (hmn : m + 1 = n)
    (hsurj : Function.Surjective ((tateCohomologyFunctor m).map S.g))
    (hinj : Function.Injective ((tateCohomologyFunctor n).map S.g)) :
    IsZero (tateCohomology S.X₁ n) := by
  subst hmn
  exact (exact₁ hS m).isZero_X₂
    ((exact₃ hS m).epi_f_iff.mp ((ModuleCat.epi_iff_surjective _).mpr hsurj))
    ((exact₂ hS (m + 1)).mono_g_iff.mp ((ModuleCat.mono_iff_injective _).mpr hinj))

/-! ### Two-out-of-three vanishing and divisibility -/

/-- If `Ĥⁿ(G, X₁) = 0` and `Ĥⁿ(G, X₃) = 0`, then `Ĥⁿ(G, X₂) = 0`. -/
theorem isZero_X₂_of_isZero_X₁_of_isZero_X₃ (n : ℤ) (h₁ : IsZero (tateCohomology S.X₁ n))
    (h₃ : IsZero (tateCohomology S.X₃ n)) : IsZero (tateCohomology S.X₂ n) :=
  (exact₂ hS n).isZero_of_both_isZero h₁ h₃

/-- If `Ĥᵐ(G, X₂) = 0` and `Ĥⁿ(G, X₁) = 0` in the next degree `n = m + 1`, then
`Ĥᵐ(G, X₃) = 0`. -/
theorem isZero_X₃_of_isZero_X₂_of_isZero_X₁ (m n : ℤ) (hmn : m + 1 = n)
    (h₂ : IsZero (tateCohomology S.X₂ m)) (h₁ : IsZero (tateCohomology S.X₁ n)) :
    IsZero (tateCohomology S.X₃ m) := by
  subst hmn
  exact (exact₃ hS m).isZero_of_both_isZero h₂ h₁

/-- If `Ĥᵐ(G, X₃) = 0` and `Ĥⁿ(G, X₂) = 0` in the next degree `n = m + 1`, then
`Ĥⁿ(G, X₁) = 0`. -/
theorem isZero_X₁_of_isZero_X₃_of_isZero_X₂ (m n : ℤ) (hmn : m + 1 = n)
    (h₃ : IsZero (tateCohomology S.X₃ m)) (h₂ : IsZero (tateCohomology S.X₂ n)) :
    IsZero (tateCohomology S.X₁ n) := by
  subst hmn
  exact (exact₁ hS m).isZero_of_both_isZero h₃ h₂

/-- The order of `Ĥⁿ(G, X₂)` divides the product of the orders of `Ĥⁿ(G, X₁)` and
`Ĥⁿ(G, X₃)`. In particular it is finite whenever both outer groups are finite. -/
theorem natCard_tateCohomology_dvd_of_shortExact (n : ℤ) :
    Nat.card (tateCohomology S.X₂ n) ∣
      Nat.card (tateCohomology S.X₁ n) * Nat.card (tateCohomology S.X₃ n) :=
  AddMonoidHom.card_dvd_card_mul_card_of_ker_le_range
    ((tateCohomologyFunctor n).map S.f).hom.toAddMonoidHom
    ((tateCohomologyFunctor n).map S.g).hom.toAddMonoidHom
    ((ShortComplex.moduleCat_exact_iff_ker_sub_range _).mp (exact₂ hS n))

/-! ### Connecting maps -/

/-- If `Ĥⁿ(G, X₂) = 0` and `Ĥⁿ⁺¹(G, X₂) = 0`, the connecting map
`Ĥⁿ(G, X₃) ⟶ Ĥⁿ⁺¹(G, X₁)` is bijective. -/
theorem δ_bijective_of_isZero_X₂ (n : ℤ) (h₀ : IsZero (tateCohomology S.X₂ n))
    (h₁ : IsZero (tateCohomology S.X₂ (n + 1))) :
    Function.Bijective (δ hS n) :=
  ConcreteCategory.bijective_of_isIso
    ((map_tateComplexFunctor_shortExact hS).δIso n (n + 1) rfl h₀ h₁).hom

end ShortExact

/-- **Isomorphisms transported along connecting maps.** For a morphism `Φ : A ⟶ B` of short exact
sequences of representations whose connecting maps in degree `n` are isomorphisms and which
induces an isomorphism on the third terms in degree `n`, the induced map on the first terms is an
isomorphism in degree `n + 1`. -/
theorem isIso_map_τ₁_of_isIso_δ {A B : ShortComplex (Rep k G)} (hA : A.ShortExact)
    (hB : B.ShortExact) (Φ : A ⟶ B) (n : ℤ) [IsIso (δ hA n)]
    [IsIso (δ hB n)] [IsIso ((tateCohomologyFunctor n).map Φ.τ₃)] :
    IsIso ((tateCohomologyFunctor (n + 1)).map Φ.τ₁) := by
  have : IsIso (δ hA n ≫ (tateCohomologyFunctor (n + 1)).map Φ.τ₁) := by
    rw [δ_naturality hA hB Φ n]
    infer_instance
  exact IsIso.of_isIso_comp_left (δ hA n) _

/-- **The connecting maps of a `3 × 3` diagram anticommute in Tate cohomology.** Let `D` be a
`3 × 3` diagram of representations, presented as a short complex `D.X₁ ⟶ D.X₂ ⟶ D.X₃` of short
complexes, with short exact rows and short exact outer columns. Then the two composites
of connecting maps `Ĥⁿ(G, X₃₃) ⟶ Ĥⁿ⁺²(G, X₁₁)`, through the third row and the first column, and
through the third column and the first row, differ by a sign. -/
theorem δ_comp_δ_eq_neg (D : ShortComplex (ShortComplex (Rep k G)))
    (h₁ : D.X₁.ShortExact) (h₂ : D.X₂.ShortExact) (h₃ : D.X₃.ShortExact)
    (h₁' : (D.map ShortComplex.π₁).ShortExact)
    (h₃' : (D.map ShortComplex.π₃).ShortExact) (n : ℤ) :
    δ h₃ n ≫ δ h₁' (n + 1) = -(δ h₃' n ≫ δ h₁ (n + 1)) := by
  -- The image of `D` under the Tate complex functor, a `3 × 3` diagram of cochain complexes.
  let F := (tateComplexFunctor k G).mapShortComplex
  let D' := ShortComplex.mk (F.map D.f) (F.map D.g) (by
    rw [← F.map_comp, D.zero]
    apply ShortComplex.hom_ext <;> exact (tateComplexFunctor k G).map_zero _ _)
  -- The Tate connecting maps are the homology connecting maps of the rows and columns of D'.
  exact HomologicalComplex.HomologySequence.δ_comp_δ_eq_neg D'
    (map_tateComplexFunctor_shortExact h₁) (map_tateComplexFunctor_shortExact h₂)
    (map_tateComplexFunctor_shortExact h₃) (map_tateComplexFunctor_shortExact h₁')
    (map_tateComplexFunctor_shortExact h₃') n (n + 1) (n + 1 + 1) rfl rfl

/-- Let `a : R ⟶ T₁` and `b : R ⟶ T₂` be morphisms of short exact sequences, and let `u : T₁.X₁ ⟶ N`
and `v : T₂.X₁ ⟶ N` be morphisms. If `a.τ₁ ≫ u + b.τ₁ ≫ v` factors as `R.f ≫ w`, then
`u (δ (a.τ₃ z)) + v (δ (b.τ₃ z)) = 0` for every class `z` of `R.X₃`. -/
theorem map_δ_add_map_δ_eq_zero {R T₁ T₂ : ShortComplex (Rep k G)} (hR : R.ShortExact)
    (h₁ : T₁.ShortExact) (h₂ : T₂.ShortExact) (a : R ⟶ T₁) (b : R ⟶ T₂) {N : Rep k G}
    (u : T₁.X₁ ⟶ N) (v : T₂.X₁ ⟶ N) (w : R.X₂ ⟶ N) (h : a.τ₁ ≫ u + b.τ₁ ≫ v = R.f ≫ w) (n : ℤ)
    {z : tateCohomology R.X₃ n} {z₁ : tateCohomology T₁.X₃ n} {z₂ : tateCohomology T₂.X₃ n}
    (hz₁ : (tateCohomologyFunctor n).map a.τ₃ z = z₁)
    (hz₂ : (tateCohomologyFunctor n).map b.τ₃ z = z₂) :
    (tateCohomologyFunctor (n + 1)).map u (δ h₁ n z₁) +
      (tateCohomologyFunctor (n + 1)).map v (δ h₂ n z₂) = 0 := by
  subst hz₁ hz₂
  have hw : (tateComplexFunctor k G).map a.τ₁ ≫ (tateComplexFunctor k G).map u +
      (tateComplexFunctor k G).map b.τ₁ ≫ (tateComplexFunctor k G).map v =
        (tateComplexFunctor k G).map R.f ≫ (tateComplexFunctor k G).map w := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, h]
  -- The Tate connecting maps are the homology connecting maps of the sequences of Tate complexes.
  have e : (tateCohomologyFunctor n).map a.τ₃ ≫ δ h₁ n ≫ (tateCohomologyFunctor (n + 1)).map u +
      (tateCohomologyFunctor n).map b.τ₃ ≫ δ h₂ n ≫ (tateCohomologyFunctor (n + 1)).map v = 0 :=
    HomologicalComplex.HomologySequence.homologyMap_δ_add_homologyMap_δ_eq_zero
      (map_tateComplexFunctor_shortExact hR) (map_tateComplexFunctor_shortExact h₁)
      (map_tateComplexFunctor_shortExact h₂) ((tateComplexFunctor k G).mapShortComplex.map a)
      ((tateComplexFunctor k G).mapShortComplex.map b) ((tateComplexFunctor k G).map u)
      ((tateComplexFunctor k G).map v) ((tateComplexFunctor k G).map w) hw n (n + 1) rfl
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using ConcreteCategory.congr_hom e z

end TauCeti.TateCohomology
