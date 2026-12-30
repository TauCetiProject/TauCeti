/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.RepresentationTheory.CharacterTable.Multiplicity
public import TauCeti.RepresentationTheory.RepresentationRing.Basic
import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.GrothendieckGroup
import TauCeti.RepresentationTheory.AsModule

/-!
# The irreducible basis of the representation ring

Let `G` be a finite group and `k` an algebraically closed field in which `|G|` is invertible, and
let `Zᵢ = TauCeti.irreducibleRepresentation k i` be the irreducible representations indexed by the
rows of the character table. They form a split simple family of `FDRep k G`: their endomorphisms
are the scalars, there are no nonzero morphisms between distinct ones, and every representation is
a finite biproduct of them, `Zᵢ` occurring `m_V(i) = dim Hom_G(Zᵢ, V)` times
(`Representation.nonempty_equiv_iff_intrinsicMultiplicity_eq`). Hence their classes `[Zᵢ]` form a
`ℤ`-basis of the representation ring `R(G) = TauCeti.repRing k G`
(`TauCeti.IsSplitSimpleFamily.splitK0Basis`), in which the coordinates of the class of a
representation are its intrinsic multiplicities. The class of the left regular representation is
`[k[G]] = ∑ᵢ δᵢ [Zᵢ]`, where `δᵢ = TauCeti.characterDegree k i`.

## Main definitions

* `TauCeti.repRingBasis k G`: the `ℤ`-basis of `R(G)` given by the classes of the `Zᵢ`.

## Main results

* `TauCeti.isSplitSimpleFamily_irreducibleRepresentation`: the `Zᵢ` are a split simple family.
* `TauCeti.repRingBasis_repr_of`: the coordinates of `[V]` are the intrinsic multiplicities of `V`,
  and `TauCeti.of_eq_sum_intrinsicMultiplicity_nsmul` the resulting expansion of `[V]`.
* `TauCeti.repRingBasis_repr_of_leftRegular` and `TauCeti.of_leftRegular_eq_sum`:
  `[k[G]] = ∑ᵢ δᵢ [Zᵢ]`.
-/

public section

open CategoryTheory CategoryTheory.Limits Module Representation

universe u v

namespace TauCeti

-- `FDRep k G` is abelian, which is how it has the finite biproducts a split simple family is
-- stated with.
attribute [local instance] Abelian.hasFiniteBiproducts

section Basis

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
  [Invertible (Nat.card G : k)]

variable (k G) in
/-- **The irreducible representations are a split simple family** of `FDRep k G`: each `Zᵢ` has
the scalars as endomorphisms, there are no nonzero morphisms `Zᵢ ⟶ Zⱼ` for `i ≠ j`, and every
representation `V` is the biproduct of `m_V(i)` copies of each `Zᵢ`. -/
theorem isSplitSimpleFamily_irreducibleRepresentation :
    IsSplitSimpleFamily k fun i : Fin (Nat.card (ConjClasses G)) ↦
      FDRep.of (irreducibleRepresentation k i) := by
  have hrank (i j : Fin (Nat.card (ConjClasses G))) :
      finrank k (FDRep.of (irreducibleRepresentation k i) ⟶
        FDRep.of (irreducibleRepresentation k j)) = if i = j then 1 else 0 := by
    rw [← FDRep.intrinsicMultiplicity_ρ_eq_finrank_hom, FDRep.of_ρ',
      intrinsicMultiplicity_irreducibleRepresentation]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun X ↦ ?_⟩
  · refine Algebra.finrank_eq_one_iff_bijective_algebraMap.1 ?_
    rw [(End.linearEquiv (R := k)).finrank_eq, hrank]
    simp
  · exact Module.finrank_zero_iff.1 ((hrank i j).trans (by simp [hij]))
  · classical
    -- Both sides have the multiplicities of `X`, so they are isomorphic.
    refine ⟨Σ i, Fin (intrinsicMultiplicity X.ρ i), inferInstance, Sigma.fst,
      nonempty_fdRepIso_iff.2 (nonempty_equiv_iff_intrinsicMultiplicity_eq.2 ?_)⟩
    ext i
    rw [FDRep.intrinsicMultiplicity_ρ_eq_finrank_hom (⨁ _), finrank_homTo_biproduct,
      Fintype.sum_sigma]
    simp [hrank]

variable (k G) in
/-- **The irreducible basis of the representation ring**: the classes `[Zᵢ]` of the irreducible
representations indexed by the rows of the character table form a `ℤ`-basis of `R(G)`. -/
noncomputable def repRingBasis :
    Module.Basis (Fin (Nat.card (ConjClasses G))) ℤ (repRing k G) :=
  (isSplitSimpleFamily_irreducibleRepresentation k G).splitK0Basis

/-- The `i`-th vector of the irreducible basis is the class of `Zᵢ`. -/
@[simp]
theorem repRingBasis_apply (i : Fin (Nat.card (ConjClasses G))) :
    repRingBasis k G i = SplitK0.of (FDRep.of (irreducibleRepresentation k i)) :=
  IsSplitSimpleFamily.splitK0Basis_apply _ i

/-- **The coordinates of a class in the irreducible basis** are the intrinsic multiplicities: the
`i`-th coordinate of `[V]` is the multiplicity `dim Hom_G(Zᵢ, V)` of `Zᵢ` in `V`. -/
@[simp]
theorem repRingBasis_repr_of (V : FDRep k G) (i : Fin (Nat.card (ConjClasses G))) :
    (repRingBasis k G).repr (SplitK0.of V) i = intrinsicMultiplicity V.ρ i := by
  rw [repRingBasis, IsSplitSimpleFamily.splitK0Basis_repr_of,
    FDRep.intrinsicMultiplicity_ρ_eq_finrank_hom]

/-- **The class of a representation in the irreducible basis**: `[V] = ∑ᵢ m_V(i) [Zᵢ]`, where
`m_V(i)` is the intrinsic multiplicity of `Zᵢ` in `V`. -/
theorem of_eq_sum_intrinsicMultiplicity_nsmul (V : FDRep k G) :
    (SplitK0.of V : repRing k G) = ∑ i, intrinsicMultiplicity V.ρ i • repRingBasis k G i := by
  conv_lhs => rw [← (repRingBasis k G).sum_repr (SplitK0.of V)]
  simp_rw [repRingBasis_repr_of, natCast_zsmul]

end Basis

section Regular

variable {k : Type u} {G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  [Invertible (Nat.card G : k)]

/-- **The coordinates of the regular class** in the irreducible basis are the degrees `δᵢ`, each
irreducible representation occurring in the left regular representation with multiplicity its
degree. -/
theorem repRingBasis_repr_of_leftRegular (i : Fin (Nat.card (ConjClasses G))) :
    (repRingBasis k G).repr (SplitK0.of (FDRep.of (leftRegular k G))) i = characterDegree k i := by
  rw [repRingBasis_repr_of]
  -- `(FDRep.of ρ).ρ` is `ρ` acting on the bundled carrier, whose module structure is that of the
  -- carrier of `ρ` only up to unfolding the bundling.
  exact_mod_cast intrinsicMultiplicity_leftRegular i

/-- **The regular class in the irreducible basis**: `[k[G]] = ∑ᵢ δᵢ [Zᵢ]`. -/
theorem of_leftRegular_eq_sum :
    (SplitK0.of (FDRep.of (leftRegular k G)) : repRing k G) =
      ∑ i, characterDegree k i • repRingBasis k G i := by
  refine (repRingBasis k G).repr.injective ?_
  simp_rw [← Nat.cast_smul_eq_nsmul ℤ]
  ext i
  rw [Module.Basis.repr_sum_self, repRingBasis_repr_of_leftRegular]

end Regular

end TauCeti
