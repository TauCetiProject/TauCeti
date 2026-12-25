/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SymmetricAlgebra.FiniteType
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.RepresentationTheory.SymmetricAlgebra.Reynolds
import TauCeti.LinearAlgebra.SymmetricAlgebra.Regular
import TauCeti.RingTheory.Ideal.Quotient.Finite
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.SplitAlgebra.Basic

/-!
# Homogeneous parameters of an invariant ring

A homogeneous system of parameters of the invariants of a finite linear group is a
regular sequence in the ambient symmetric algebra in every characteristic. Finiteness
over the parameter algebra makes the zero fibre finite dimensional, so the sequence
has the expected codimension.

When the group order is invertible, the Reynolds projection contracts extended ideals
back to the original ideals. Thus regularity descends to the invariant ring itself,
even when the parameters do not generate it as an algebra. This gives the regular
sequence assertion of the Hochster–Eagon theorem for finite groups.

## References

* L. Smith, *Polynomial invariants of finite groups. A survey of recent developments*,
  Bull. Amer. Math. Soc. 34 (1997), Theorem 1.6.
-/

public section

open RingTheory.Sequence TauCeti.SymmetricAlgebra

namespace Representation

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (ρ : Representation K G V)
  {n : ℕ} (f : Fin n → ρ.symmetricAlgebraInvariants)
  (hf : ∀ i, ∃ d, 0 < d ∧ (f i : SymmetricAlgebra K V) ∈ homogeneousSubmodule K V d)
  (hn : n = Module.finrank K V)
  (hfin : Module.Finite (Algebra.adjoin K (Set.range f)) ρ.symmetricAlgebraInvariants)

include hf hn hfin

/-- Homogeneous parameters for the invariant ring form a regular sequence in the
symmetric algebra, including in modular characteristic. -/
theorem isRegular_coe_symmetricAlgebraInvariants_of_finite_adjoin [Finite G] :
    IsRegular (SymmetricAlgebra K V) (List.ofFn fun i ↦ (f i : SymmetricAlgebra K V)) := by
  let A := ρ.symmetricAlgebraInvariants
  let S := SymmetricAlgebra K V
  let I := Ideal.ofList (List.ofFn f)
  let J := I.map (algebraMap A S)
  -- The parameters generate their own algebra and vanish on the zero fibre.
  let B := Algebra.adjoin K (Set.range f)
  have hI : Module.Finite K (A ⧸ I) := by
    have hs := (Set.finite_range f).preimage (Subtype.val_injective (p := (· ∈ B))).injOn
    have hmem : ∀ x ∈ ((↑) : B → A) ⁻¹' Set.range f, algebraMap B A x ∈ I := by
      intro x hx
      unfold I
      rw [Subalgebra.algebraMap_def, Ideal.ofList_ofFn]
      exact Ideal.subset_span hx
    have hpow := TauCeti.finite_quotient_pow_of_algebraMap_mem hs
      (Algebra.adjoin_adjoin_coe_preimage (R := K)) hmem 1
    rw [Submodule.pow_one] at hpow
    exact hpow
  have hJ : Module.Finite K (S ⧸ J) :=
    TauCeti.finite_quotient_of_map_algebraMap_le le_rfl hI
  have hdim : ringKrullDim (S ⧸ J) ≤ 0 :=
    TauCeti.ringKrullDim_le_of_isIntegral.trans_eq (ringKrullDim_eq_zero_of_field K)
  refine isRegular_of_ringKrullDim_quotient_add_length_le ?_ ?_
  · intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact hf i
  · rw [List.length_ofFn, ← hn]
    unfold J I at hdim
    rw [Ideal.map_ofList, List.map_ofFn] at hdim
    exact (add_le_add_left hdim _).trans (zero_add _).le

/-- **Regularity of homogeneous parameters in the nonmodular invariant ring.**
The parameters need only generate a subalgebra over which the invariants are finite. -/
theorem isRegular_symmetricAlgebraInvariants_of_finite_adjoin [Fintype G]
    [Invertible (Fintype.card G : K)] :
    IsRegular ρ.symmetricAlgebraInvariants (List.ofFn f) := by
  let A := ρ.symmetricAlgebraInvariants
  let S := SymmetricAlgebra K V
  have hsplit : TauCeti.SplitAlgebra A S :=
    .of_map_one ρ.symmetricAlgebraReynolds (ρ.symmetricAlgebraReynolds_coe 1)
  have hreg : IsRegular S ((List.ofFn f).map (algebraMap A S)) := by
    rw [List.map_ofFn]
    exact ρ.isRegular_coe_symmetricAlgebraInvariants_of_finite_adjoin f hf hn hfin
  obtain ⟨hw, hp⟩ := isRegular_ring_iff.mp hreg
  refine isRegular_ring_iff.mpr ⟨?_, fun h ↦ hp ?_⟩
  · exact ((isWeaklyRegular_map_algebraMap_iff S S _).mp hw).of_comap_map_eq
      hsplit.comap_map_eq_self
  · rw [← Ideal.map_ofList, h, Ideal.map_top]

end Representation
