/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator

/-!
# Applying an exponent to an unnormalized double coset operator

Let `ℓ` be an exponent of a smooth representation `ρ` for a compact subgroup `C` and a submonoid
`T` with character `ξ`. On `C`-fixed vectors, `ℓ` sends the double coset operator of `t ∈ T` to
`ξ t` times the index `[C : C ∩ t C t⁻¹]` times `ℓ`. When that index is `q ^ d` and `ξ t` carries
a compensating factor `b ^ d` with `q * b = 1`, the result is a plain scalar; this is the form used
for the normalized Hecke operators of a local field with residue cardinality `q`.

## Main results

* `Representation.IsExponent.apply_doubleCosetOperator_eq_nsmul`: the general formula.
* `Representation.IsExponent.apply_doubleCosetOperator_eq_smul_of_relIndex`: the index cancels.

Adapted from the degree-one computation in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped Pointwise

namespace Representation

variable {A G V W : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  {ρ : Representation A G V} [IsSmooth ρ] {C : Subgroup G} [CompactSpace C]
  {hC : TauCeti.HasUnitProOrder A C} {T : Submonoid G} {ξ : T →* A} {ℓ : V →ₗ[A] W}

/-- On a vector fixed by the compact subgroup, an exponent evaluates the double coset operator
by its character times the index of the intersection with the conjugate subgroup. -/
theorem IsExponent.apply_doubleCosetOperator_eq_nsmul (hℓ : ρ.IsExponent C hC T ξ ℓ) (t : T)
    (ht : IsOpen (((ConjAct.toConjAct (t : G) • C).subgroupOf C : Subgroup C) : Set C))
    {y : V} (hy : y ∈ invariants (ρ.comp C.subtype)) :
    ℓ (ρ.doubleCosetOperator C t y) = (ConjAct.toConjAct (t : G) • C).relIndex C •
      (ξ t • ℓ y) := by
  rw [doubleCosetOperator_apply_eq_relIndex_smul_uOperator ρ C hC ht hy,
    map_nsmul, hℓ.map_uOperator_apply t hy]

/-- If the relative index of `C ∩ t C t⁻¹` in `C` is `q ^ d`, `ξ t = a * b ^ d` and `q * b = 1`,
then `ℓ (doubleCosetOperator C t y) = a • ℓ y` for every `C`-fixed `y`. In the application `q` is
the residue cardinality of a local field and `b ^ d` the modulus factor of a normalized
operator. -/
theorem IsExponent.apply_doubleCosetOperator_eq_smul_of_relIndex (hℓ : ρ.IsExponent C hC T ξ ℓ)
    (t : T) (ht : IsOpen (((ConjAct.toConjAct (t : G) • C).subgroupOf C : Subgroup C) : Set C))
    {y : V} (hy : y ∈ invariants (ρ.comp C.subtype)) {q d : ℕ}
    (hidx : (ConjAct.toConjAct (t : G) • C).relIndex C = q ^ d)
    {a b : A} (hξ : ξ t = a * b ^ d) (hb : (q : A) * b = 1) :
    ℓ (ρ.doubleCosetOperator C t y) = a • ℓ y := by
  have hscalar : ((q ^ d : ℕ) : A) * (a * b ^ d) = a := by
    rw [Nat.cast_pow, mul_left_comm, ← mul_pow, hb, one_pow, mul_one]
  rw [hℓ.apply_doubleCosetOperator_eq_nsmul t ht hy, hidx, hξ, ← Nat.cast_smul_eq_nsmul A,
    smul_smul, hscalar]

end Representation
