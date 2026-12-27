/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.FiniteConvolution
public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandPair
public import TauCeti.RepresentationTheory.Semisimple.Commutant
import Mathlib.RepresentationTheory.Maschke
import TauCeti.GroupTheory.Coset.Card
import TauCeti.RepresentationTheory.HeckeAlgebra.Level
import TauCeti.RepresentationTheory.Semisimple

/-!
# The fixed-dimension criterion for finite Gelfand pairs

Over an algebraically closed field in which the order of the finite group `G` is
nonzero, the following are equivalent for a subgroup `K`:

* counting convolution commutes on the bi-`K`-invariant functions,
* the coset permutation representation on `k[G ⧸ K]` is multiplicity-free,
* the `K`-fixed space of each irreducible has dimension at most one.

`Subgroup.isGelfandPair_iff_finrank_invariants_le_one` states the equivalence of the first and
last conditions for the predicate `Subgroup.IsGelfandPair`.

The Hecke algebra versions need only finite index and semisimplicity of the
permutation representation. Right convolution identifies the Hecke algebra with
the *opposite* commutant via `Subgroup.HeckeFunctionAlgebra.toRightConvolutionAlgEquiv`.
Frobenius reciprocity (`Representation.ofMulActionQuotientMapEquiv`) reads the
multiplicity as the dimension of the fixed space.

See I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., VII.1,
(1.1)–(1.3).
-/

public section

universe u

namespace Subgroup

open Representation TauCeti

variable {G : Type*} [Group G] (K : Subgroup G)

variable {k : Type u} [Field k] [IsAlgClosed k]

section FiniteIndex

variable [K.FiniteIndex] [(ofMulAction k G (G ⧸ K)).IsSemisimpleRepresentation]

/-- The Hecke algebra is commutative exactly when the semisimple coset permutation
representation is multiplicity-free, measured by maps from irreducibles. -/
theorem isMulCommutative_heckeFunctionAlgebra_iff_multiplicity_le_one :
    IsMulCommutative (K.HeckeFunctionAlgebra k) ↔
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (ρ : Representation k G V), ρ.IsIrreducible →
          Module.finrank k (IntertwiningMap ρ (ofMulAction k G (G ⧸ K))) ≤ 1 := by
  let e := HeckeFunctionAlgebra.toRightConvolutionAlgEquiv (K := K) (A := k)
  rw [e.toMulEquiv.isMulCommutative, MulOpposite.isMulCommutative_op_iff,
    isMulCommutative_intertwiningMap_iff_finrank_le_one]

/-- For a finite-index subgroup with semisimple coset permutation representation,
the Hecke algebra is commutative exactly when every irreducible has at most a
line of fixed vectors. -/
theorem isMulCommutative_heckeFunctionAlgebra_iff_finrank_invariants_le_one :
    IsMulCommutative (K.HeckeFunctionAlgebra k) ↔
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (ρ : Representation k G V), ρ.IsIrreducible →
          Module.finrank k (invariants (ρ.comp K.subtype)) ≤ 1 := by
  rw [K.isMulCommutative_heckeFunctionAlgebra_iff_multiplicity_le_one]
  refine forall_congr' fun V ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun ρ ↦ forall_congr' fun hρ ↦ ?_
  rw [ρ.finrank_intertwiningMap_comm_of_isSemisimpleRepresentation,
    (ρ.ofMulActionQuotientMapEquiv K).finrank_eq]

end FiniteIndex

/-- **Finite Gelfand criterion.** In nonmodular characteristic over an algebraically
closed field, counting convolution on bi-invariant functions commutes if and only
if every irreducible has fixed-space dimension at most one. For finite groups the
finite-support condition in `IsHeckeFunction` is automatic. -/
theorem gelfand_iff_fixed_dimension [Fintype G] (hG : (Fintype.card G : k) ≠ 0) :
    (∀ f g : G → k, K.IsHeckeFunction f → K.IsHeckeFunction g →
      countingConvolution f g = countingConvolution g f) ↔
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (ρ : Representation k G V), ρ.IsIrreducible →
          Module.finrank k (invariants (ρ.comp K.subtype)) ≤ 1 := by
  have : NeZero (Nat.card G : k) := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  have hK := K.natCast_card_ne_zero_of_natCast_fintypeCard_group_ne_zero hG
  exact (K.countingConvolution_comm_iff_isMulCommutative hK.isUnit.isRegular.left).trans
    K.isMulCommutative_heckeFunctionAlgebra_iff_finrank_invariants_le_one

/-- **Finite Gelfand criterion** for `Subgroup.IsGelfandPair`. In nonmodular characteristic over
an algebraically closed field, `(G, K)` is a Gelfand pair if and only if every irreducible
representation has a `K`-fixed space of dimension at most one. -/
theorem isGelfandPair_iff_finrank_invariants_le_one [Fintype G]
    (hG : (Fintype.card G : k) ≠ 0) :
    K.IsGelfandPair k ↔
      ∀ (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
        (ρ : Representation k G V), ρ.IsIrreducible →
          Module.finrank k (invariants (ρ.comp K.subtype)) ≤ 1 := by
  refine Iff.trans ?_ (gelfand_iff_fixed_dimension K hG)
  simp only [isGelfandPair_iff, biInvariant_iff_isHeckeFunction]

variable {K} in
/-- In a Gelfand pair over an algebraically closed field in which `|G|` is nonzero, every
irreducible representation has a `K`-fixed space of dimension at most one. -/
theorem IsGelfandPair.finrank_invariants_le_one [Fintype G] (h : K.IsGelfandPair k)
    (hG : (Fintype.card G : k) ≠ 0) {V : Type u} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] :
    Module.finrank k (invariants (ρ.comp K.subtype)) ≤ 1 :=
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  (isGelfandPair_iff_finrank_invariants_le_one K hG).1 h V ρ ‹_›

end Subgroup
