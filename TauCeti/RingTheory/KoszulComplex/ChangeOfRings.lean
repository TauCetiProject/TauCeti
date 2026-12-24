/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import TauCeti.LinearAlgebra.ExteriorPower.Semilinear
public import TauCeti.RingTheory.KoszulComplex.Basic

/-!
# Naturality of the Koszul complex in the ring

Let `a : R →+* S` be a homomorphism of commutative rings, `φ : M → R` and `ψ : N → S` linear
functionals and `g : M → N` an `a`-semilinear map with `ψ (g m) = a (φ m)`. Then the maps
`⋀ⁿ M → ⋀ⁿ N` induced by `g` commute with the Koszul differentials, so they form a chain map from
`K(φ)` to the restriction of scalars of `K(ψ)`. For a finite sequence `x` in `R` this is the map
`K(x) → K(a(x))` sending each wedge of basis vectors to the same wedge.

## Main definitions

* `TauCeti.koszulComplex.semilinearMap`: the chain map `K(φ) → K(ψ)` over `a`.

## Main results

* `TauCeti.koszulDifferential_semilinearMap`: compatibility with the differentials.
-/

public section

noncomputable section

open CategoryTheory

universe u₁ u₂ v

namespace TauCeti

section Differential

variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {a : R →+* S} {φ : Module.Dual R M} {ψ : Module.Dual S N}

/-- The Koszul differential is natural in the ring: if `ψ ∘ g = a ∘ φ` for an `a`-semilinear map
`g`, then the maps induced by `g` on exterior powers intertwine the Koszul differentials. -/
theorem koszulDifferential_semilinearMap (g : M →ₛₗ[a] N) (h : ∀ m, ψ (g m) = a (φ m)) (n : ℕ)
    (x : ⋀[R]^(n + 1) M) :
    koszulDifferential ψ n (exteriorPower.semilinearMap (n + 1) g x) =
      exteriorPower.semilinearMap n g (koszulDifferential φ n x) :=
  exteriorPower.semilinearMap_ext rfl
    (koszulDifferential ψ n ∘ₛₗ exteriorPower.semilinearMap (n + 1) g)
    (exteriorPower.semilinearMap n g ∘ₛₗ koszulDifferential φ n)
    (fun v ↦ by
      simp only [LinearMap.comp_apply, exteriorPower.semilinearMap_ιMulti,
        koszulDifferential_ιMulti, map_sum, map_smulₛₗ, map_mul, map_pow, map_neg, map_one,
        Function.comp_apply, h]
      -- `g ∘ i.removeNth v` and `i.removeNth (g ∘ v)` unfold to the same function.
      rfl) x

end Differential

namespace koszulComplex

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] {M N : Type (max u₁ u₂ v)}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {a : R →+* S}
  {φ : Module.Dual R M} {ψ : Module.Dual S N}

/-- The chain map from `K(φ)` to the restriction of scalars of `K(ψ)` along `a : R →+* S` induced by
an `a`-semilinear map `g` with `ψ ∘ g = a ∘ φ`. In degree `n` it is the map `⋀ⁿ M → ⋀ⁿ N` induced
by `g`. -/
def semilinearMap (g : M →ₛₗ[a] N) (h : ∀ m, ψ (g m) = a (φ m)) :
    koszulComplex φ ⟶ ((ModuleCat.restrictScalars a).mapHomologicalComplex _).obj
      (koszulComplex ψ) where
  f n := ModuleCat.semilinearMapAddEquiv a (ModuleCat.of R (⋀[R]^n M))
    (ModuleCat.of S (⋀[S]^n N)) (exteriorPower.semilinearMap n g)
  comm' := by
    rintro _ n rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : ⋀[R]^(n + 1) M) ↦ ?_)
    -- Restriction of scalars does not change the underlying maps, so both sides are the
    -- composites in `koszulDifferential_semilinearMap`.
    exact (koszulComplex_d_apply ψ n _).trans <|
      (koszulDifferential_semilinearMap g h n x).trans <|
        congrArg (exteriorPower.semilinearMap n g) (koszulComplex_d_apply φ n x).symm

/-- In degree `n`, the chain map induced by `g` is the map `⋀ⁿ M → ⋀ⁿ N` induced by `g`. -/
-- Not a simp lemma: `Functor.mapHomologicalComplex_obj_X` rewrites the type of the left-hand side.
theorem semilinearMap_f_hom_apply (g : M →ₛₗ[a] N) (h : ∀ m, ψ (g m) = a (φ m)) (n : ℕ)
    (x : ⋀[R]^n M) :
    ((semilinearMap g h).f n).hom x = exteriorPower.semilinearMap n g x :=
  (rfl)

end koszulComplex

end TauCeti
