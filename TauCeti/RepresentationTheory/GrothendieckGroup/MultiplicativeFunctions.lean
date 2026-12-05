/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.RepresentationTheory.GrothendieckGroup.CompositionFactors
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
public import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Additivity of the Jordan–Hölder multiplicity in short exact sequences

Over an Artinian ring, the Jordan–Hölder multiplicity `[M : S] = jordanHolderMultiplicity R M S`
is additive in a short exact sequence of finitely generated modules, and consequently a
product of constants raised to the multiplicities, `M ↦ ∏ i, c i ^ [M : S i]`, is
multiplicative in short exact sequences. The type-level additivity
(`TauCeti.jordanHolderMultiplicity_eq_add_of_exact`) is in
`TauCeti/RingTheory/CompositionSeries/Additivity.lean`; this file is its `FGModuleCat`
form and the multiplicativity consequence. The companion evaluation of a multiplicative
function along a composition series is in
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/MultiplicativeFunctions.lean`.

## Main results

* `TauCeti.jordanHolderMultiplicity_eq_add_of_shortExact`: additivity of the multiplicity
  in a short exact sequence of finitely generated modules over an Artinian ring.
* `TauCeti.prod_pow_jordanHolderMultiplicity_eq_mul_of_shortExact`: multiplicativity of
  `M ↦ ∏ i, c i ^ [M : S i]` in short exact sequences.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject
open scoped MonoidAlgebra

universe u v w

/-! ### Additivity in short exact sequences of finitely generated modules -/

section Artinian

variable {R : Type u} [Ring R] [IsArtinianRing R]

/-- **Additivity of the Jordan–Hölder multiplicity in a short exact sequence** of finitely
generated modules over an Artinian ring: `[X₂ : T] = [X₁ : T] + [X₃ : T]`. This is the
`FGModuleCat` form of `TauCeti.jordanHolderMultiplicity_eq_add_of_exact`: the inclusion of
the finitely generated modules into all modules preserves and reflects short exactness, so
the statement is the type-level additivity applied to the image complex. -/
theorem jordanHolderMultiplicity_eq_add_of_shortExact
    {S : ShortComplex (FGModuleCat.{u} R)} (hS : S.ShortExact) (T : FGModuleCat.{u} R) :
    jordanHolderMultiplicity R S.X₂ T =
      jordanHolderMultiplicity R S.X₁ T + jordanHolderMultiplicity R S.X₃ T := by
  have hι : (ModuleCat.isFG.{u} R).ι = forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R) := rfl
  let _ : PreservesFiniteColimits (ModuleCat.isFG.{u} R).ι :=
    hι.symm ▸ (inferInstance :
      PreservesFiniteColimits (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)))
  let _ : PreservesFiniteLimits (ModuleCat.isFG.{u} R).ι :=
    hι.symm ▸ (inferInstance :
      PreservesFiniteLimits (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)))
  have hS' : (S.map (ModuleCat.isFG R).ι).ShortExact :=
    (ShortExact.shortExact_map_iff (ModuleCat.isFG R).ι).mpr hS
  have hexact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS'.exact
  exact jordanHolderMultiplicity_eq_add_of_exact (S.map (ModuleCat.isFG R).ι).f.hom
    (S.map (ModuleCat.isFG R).ι).g.hom hS'.moduleCat_injective_f
    hS'.moduleCat_surjective_g hexact

/-- **Multiplicativity of a product of powers of multiplicities.** For constants `c i` in a
commutative monoid, the function `M ↦ ∏ i, c i ^ [M : S i]` is multiplicative in short
exact sequences of finitely generated modules over an Artinian ring: its value on the
middle term is the product of its values on the two ends. -/
theorem prod_pow_jordanHolderMultiplicity_eq_mul_of_shortExact {β : Type w} [CommMonoid β]
    {I : Type v} [Fintype I] (c : I → β) (S : I → FGModuleCat.{u} R)
    {T : ShortComplex (FGModuleCat.{u} R)} (hT : T.ShortExact) :
    (∏ i, c i ^ jordanHolderMultiplicity R T.X₂ (S i)) =
      (∏ i, c i ^ jordanHolderMultiplicity R T.X₁ (S i)) *
        ∏ i, c i ^ jordanHolderMultiplicity R T.X₃ (S i) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← pow_add, jordanHolderMultiplicity_eq_add_of_shortExact hT]

end Artinian

end TauCeti
