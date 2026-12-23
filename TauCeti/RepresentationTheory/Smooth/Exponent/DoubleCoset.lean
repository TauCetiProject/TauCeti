/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
public import TauCeti.Algebra.Module.NatInt
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Applying an exponent to an unnormalized double coset operator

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
    map_nsmul, uOperator_apply, hℓ.map_smoothAverage]
  simpa only [smoothAverage_apply_of_mem_invariants _ hC hy] using
    congrArg ((ConjAct.toConjAct (t : G) • C).relIndex C • ·) (hℓ.apply t y)

/-- The modulus factor cancels an index equal to a power of the residue cardinality. -/
theorem IsExponent.apply_doubleCosetOperator_eq_smul_of_relIndex (hℓ : ρ.IsExponent C hC T ξ ℓ)
    (t : T) (ht : IsOpen (((ConjAct.toConjAct (t : G) • C).subgroupOf C : Subgroup C) : Set C))
    {y : V} (hy : y ∈ invariants (ρ.comp C.subtype)) {q d : ℕ}
    (hidx : (ConjAct.toConjAct (t : G) • C).relIndex C = q ^ d)
    {a b : A} (hξ : ξ t = a * b ^ d) (hb : (q : A) * b = 1) :
    ℓ (ρ.doubleCosetOperator C t y) = a • ℓ y := by
  rw [hℓ.apply_doubleCosetOperator_eq_nsmul t ht hy, hidx, hξ, ← Nat.cast_smul_eq_nsmul A,
    Nat.cast_pow, smul_smul, mul_left_comm, ← mul_pow, hb, one_pow, mul_one]

end Representation
