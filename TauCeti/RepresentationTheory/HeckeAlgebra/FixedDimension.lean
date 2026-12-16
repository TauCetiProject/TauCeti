/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.FiniteConvolution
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

/-- Counting convolution commutes on the Hecke functions exactly when the Hecke algebra
is commutative, provided multiplication by the subgroup order is injective. -/
theorem countingConvolution_comm_iff_isMulCommutative [Fintype G] {A : Type*} [CommSemiring A]
    (hK : IsLeftRegular (Nat.card K : A)) :
    (∀ f g : G → A, K.IsHeckeFunction f → K.IsHeckeFunction g →
      countingConvolution f g = countingConvolution g f) ↔
      IsMulCommutative (K.HeckeFunctionAlgebra A) := by
  rw [isMulCommutative_iff]
  constructor
  · intro h f g
    have heq := h f g f.isHeckeFunction g.isHeckeFunction
    rw [f.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv g.isHeckeFunction,
      g.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv f.isHeckeFunction] at heq
    apply DFunLike.coe_injective
    rw [HeckeFunctionAlgebra.coe_mul, HeckeFunctionAlgebra.coe_mul]
    exact funext fun x ↦ hK (congrFun heq x)
  · intro h f g hf hg
    rw [hf.countingConvolution_eq_natCast_card_smul_heckeConv hg,
      hg.countingConvolution_eq_natCast_card_smul_heckeConv hf]
    have heq := congrArg DFunLike.coe (h ⟨f, hf⟩ ⟨g, hg⟩)
    simp only [HeckeFunctionAlgebra.coe_mul, HeckeFunctionAlgebra.coe_mk] at heq
    rw [heq]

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
  have : ρ.IsSemisimpleRepresentation :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mpr inferInstance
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
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
    (ofMulAction k G (G ⧸ K))).mpr inferInstance
  have hK := K.natCast_card_ne_zero_of_natCast_fintypeCard_group_ne_zero hG
  exact (K.countingConvolution_comm_iff_isMulCommutative hK.isUnit.isRegular.left).trans
    K.isMulCommutative_heckeFunctionAlgebra_iff_finrank_invariants_le_one

end Subgroup
