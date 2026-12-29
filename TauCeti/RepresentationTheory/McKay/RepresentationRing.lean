/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.McKay.Matrix
public import TauCeti.RepresentationTheory.RepresentationRing.Basic
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.RepresentationRing.Injective
import TauCeti.SetTheory.Cardinal.Finite

/-!
# McKay multiplication on the representation ring

Let `G` be a finite group and `k` an algebraically closed field of characteristic zero, and let
`Zᵢ = TauCeti.irreducibleRepresentation k i` be the irreducible representations indexed by the rows
of the character table, of degrees `δᵢ = TauCeti.characterDegree k i`. This file reads the McKay
matrix `M = Representation.mcKayMatrix` of a representation `V` in the representation ring
`R(G) = TauCeti.repRing k G`.

The classes `[Zᵢ]` form a `ℤ`-basis of `R(G)` (`TauCeti.repRingBasis`), in which the coordinates of
the class of a representation are its intrinsic multiplicities. In this basis multiplication by
`[V]` is the McKay matrix, read with the target vertex first:

`[V] [Zᵢ] = ∑ⱼ Mᵢⱼ [Zⱼ]`,

so the matrix of multiplication by `[V]` is the transpose of `M`. The class of the left regular
representation is `[k[G]] = ∑ᵢ δᵢ [Zᵢ]`, and `[V] [k[G]] = (dim V) [k[G]]`: the regular class is
the degree vector, an eigenvector of multiplication by `[V]`.

Over `ℂ`, if `V` is faithful, these are all the eigenvectors with eigenvalue `dim V`: an element `x`
of `R(G)` satisfies `[V] x = (dim V) x` exactly when it is an integer multiple of `[ℂ[G]]`. Since
`[V]` acts by the transpose of `M`, for a two-dimensional `V` of determinant one, whose McKay
matrix is symmetric, this says that the integral radical of the McKay form `2 • 1 - M` is spanned
by the degree vector: the integral refinement of
`FDRep.finrank_smul_one_sub_mcKayMatrix_mulVec_eq_zero_iff`, possible because the trivial
representation has degree `1`.

## Main definitions

* `TauCeti.repRingBasis k G`: the `ℤ`-basis of `R(G)` given by the classes of the irreducible
  representations `Zᵢ`.

## Main results

* `TauCeti.repRingBasis_repr_of`: the coordinates of `[V]` are the intrinsic multiplicities of `V`,
  and `TauCeti.of_eq_sum_intrinsicMultiplicity_nsmul` the resulting expansion of `[V]`.
* `TauCeti.of_mul_repRingBasis`: `[V] [Zᵢ] = ∑ⱼ Mᵢⱼ [Zⱼ]`; `TauCeti.repRingBasis_equivFun_of_mul`
  gives the coordinates of `[V] x` as the coordinates of `x` times `M`, and
  `TauCeti.leftMulMatrix_repRingBasis_of` says that the matrix of multiplication by `[V]` is the
  transpose of `M`.
* `TauCeti.repRingBasis_repr_of_leftRegular` and `TauCeti.of_leftRegular_eq_sum`:
  `[k[G]] = ∑ᵢ δᵢ [Zᵢ]`.
* `TauCeti.of_mul_of_leftRegular`: `[V] [k[G]] = (dim V) [k[G]]`.
* `TauCeti.finrank_smul_eq_of_mul_iff_mem_zmultiples`: for a faithful complex representation `V`,
  `[V] x = (dim V) x` exactly when `x` is an integer multiple of `[ℂ[G]]`.

## References

* R. Steinberg, *Finite subgroups of `SU₂`, Dynkin diagrams and affine Coxeter elements*,
  Pacific J. Math. 118 (1985), 587–598, §1 (3)–(5).
-/

public section

open CategoryTheory Module Matrix Representation

universe u v

namespace TauCeti

section Basis

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
  [Invertible (Nat.card G : k)]

/-- The class of a representation is the sum of the classes of the `Zᵢ`, each counted with its
intrinsic multiplicity: both sides have the same character. -/
private theorem of_eq_sum_intrinsicMultiplicity_nsmul_of (V : FDRep k G) :
    (SplitK0.of V : repRing k G) =
      ∑ i, intrinsicMultiplicity V.ρ i • SplitK0.of (FDRep.of (irreducibleRepresentation k i)) := by
  have := finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  refine repRingCharacter_injective (k := k) ?_
  ext g
  simp only [map_sum, map_nsmul, repRingCharacter_of, FDRep.character_of,
    character_irreducibleRepresentation, Finset.sum_apply, Pi.smul_apply, ← FDRep.character_ρ]
  rw [character_eq_sum_intrinsicMultiplicity_nsmul V.ρ, Finset.sum_apply]
  simp only [Pi.smul_apply]

/-- The classes of the `Zᵢ` are linearly independent over `ℤ`, since their characters are linearly
independent over `k`, which has characteristic zero. -/
private theorem linearIndependent_of_irreducibleRepresentation :
    LinearIndependent ℤ fun i ↦
      (SplitK0.of (FDRep.of (irreducibleRepresentation k i)) : repRing k G) := by
  refine LinearIndependent.of_comp (repRingCharacter k G).toAddMonoidHom.toIntLinearMap ?_
  have h : (repRingCharacter k G).toAddMonoidHom.toIntLinearMap ∘
      (fun i ↦ (SplitK0.of (FDRep.of (irreducibleRepresentation k i)) : repRing k G)) =
      irreducibleCharacter k := by
    ext i g
    simp
  rw [h]
  exact (linearIndependent_irreducibleCharacter (k := k) (G := G)).restrict_scalars
    (by simpa only [Int.smul_one_eq_cast] using Int.cast_injective)

/-- The classes of the `Zᵢ` span `R(G)` over `ℤ`, every class of a representation being a
combination of them. -/
private theorem top_le_span_of_irreducibleRepresentation :
    ⊤ ≤ Submodule.span ℤ (Set.range fun i ↦
      (SplitK0.of (FDRep.of (irreducibleRepresentation k i)) : repRing k G)) := by
  rintro x -
  induction x using SplitK0.induction_on with
  | zero => exact zero_mem _
  | of V =>
    rw [of_eq_sum_intrinsicMultiplicity_nsmul_of]
    exact sum_mem fun i _ ↦ Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  | add a b ha hb => exact add_mem ha hb
  | neg a ha => exact neg_mem ha

variable (k G) in
/-- **The irreducible basis of the representation ring**: the classes `[Zᵢ]` of the irreducible
representations indexed by the rows of the character table form a `ℤ`-basis of `R(G)`. -/
noncomputable def repRingBasis :
    Module.Basis (Fin (Nat.card (ConjClasses G))) ℤ (repRing k G) :=
  .mk linearIndependent_of_irreducibleRepresentation top_le_span_of_irreducibleRepresentation

/-- The `i`-th vector of the irreducible basis is the class of `Zᵢ`. -/
@[simp]
theorem repRingBasis_apply (i : Fin (Nat.card (ConjClasses G))) :
    repRingBasis k G i = SplitK0.of (FDRep.of (irreducibleRepresentation k i)) :=
  Module.Basis.mk_apply _ _ i

/-- **The class of a representation in the irreducible basis**: `[V] = ∑ᵢ m_V(i) [Zᵢ]`, where
`m_V(i)` is the intrinsic multiplicity of `Zᵢ` in `V`. -/
theorem of_eq_sum_intrinsicMultiplicity_nsmul (V : FDRep k G) :
    (SplitK0.of V : repRing k G) = ∑ i, intrinsicMultiplicity V.ρ i • repRingBasis k G i := by
  simpa only [repRingBasis_apply] using of_eq_sum_intrinsicMultiplicity_nsmul_of V

/-- **The coordinates of a class in the irreducible basis** are the intrinsic multiplicities: the
`i`-th coordinate of `[V]` is the multiplicity `dim Hom_G(Zᵢ, V)` of `Zᵢ` in `V`. -/
@[simp]
theorem repRingBasis_repr_of (V : FDRep k G) (i : Fin (Nat.card (ConjClasses G))) :
    (repRingBasis k G).repr (SplitK0.of V) i = intrinsicMultiplicity V.ρ i := by
  rw [of_eq_sum_intrinsicMultiplicity_nsmul]
  simp_rw [← Nat.cast_smul_eq_nsmul ℤ]
  rw [Module.Basis.repr_sum_self]

/-- **McKay multiplication on the irreducible basis**: `[V] [Zᵢ] = ∑ⱼ Mᵢⱼ [Zⱼ]` for the McKay matrix
`M` of `V`, whose `(i, j)` entry is the multiplicity of `Zⱼ` in `V ⊗ Zᵢ`. -/
theorem of_mul_repRingBasis (V : FDRep k G) (i : Fin (Nat.card (ConjClasses G))) :
    SplitK0.of V * repRingBasis k G i = ∑ j, mcKayMatrix V.ρ i j • repRingBasis k G j := by
  rw [repRingBasis_apply, SplitK0.of_mul_of, of_eq_sum_intrinsicMultiplicity_nsmul,
    Representation.intrinsicMultiplicity_congr (FDRep.tprodEquiv _ _), FDRep.of_ρ']
  simp_rw [mcKayMatrix_apply]

/-- **The matrix of McKay multiplication** in the irreducible basis is the transpose of the McKay
matrix: its `(j, i)` entry is the coefficient `Mᵢⱼ` of `[Zⱼ]` in `[V] [Zᵢ]`. -/
theorem leftMulMatrix_repRingBasis_of (V : FDRep k G) :
    Algebra.leftMulMatrix (repRingBasis k G) (SplitK0.of V) =
      ((mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ))ᵀ := by
  ext j i
  rw [Algebra.leftMulMatrix_eq_repr_mul, of_mul_repRingBasis]
  simp_rw [← Nat.cast_smul_eq_nsmul ℤ]
  rw [Module.Basis.repr_sum_self]
  simp

/-- **McKay multiplication in coordinates**: the coordinate vector of `[V] x` in the irreducible
basis is the coordinate vector of `x` times the McKay matrix of `V`. -/
theorem repRingBasis_equivFun_of_mul (V : FDRep k G) (x : repRing k G) :
    (repRingBasis k G).equivFun (SplitK0.of V * x) =
      (repRingBasis k G).equivFun x ᵥ* (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ) := by
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, ← mulVec_transpose,
    ← leftMulMatrix_repRingBasis_of, Algebra.leftMulMatrix_mulVec_repr]

end Basis

section Regular

variable {k : Type u} {G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]

/-- **The coordinates of the regular class** in the irreducible basis are the degrees `δᵢ`, each
irreducible representation occurring in the left regular representation with multiplicity its
degree. -/
theorem repRingBasis_repr_of_leftRegular [Invertible (Nat.card G : k)]
    (i : Fin (Nat.card (ConjClasses G))) :
    (repRingBasis k G).repr (SplitK0.of (FDRep.of (leftRegular k G))) i = characterDegree k i := by
  rw [repRingBasis_repr_of]
  -- `(FDRep.of ρ).ρ` is `ρ` acting on the bundled carrier, whose module structure is that of the
  -- carrier of `ρ` only up to unfolding the bundling.
  exact_mod_cast intrinsicMultiplicity_leftRegular i

/-- **The regular class in the irreducible basis**: `[k[G]] = ∑ᵢ δᵢ [Zᵢ]`. -/
theorem of_leftRegular_eq_sum [Invertible (Nat.card G : k)] :
    (SplitK0.of (FDRep.of (leftRegular k G)) : repRing k G) =
      ∑ i, characterDegree k i • repRingBasis k G i := by
  refine (repRingBasis k G).repr.injective ?_
  simp_rw [← Nat.cast_smul_eq_nsmul ℤ]
  ext i
  rw [Module.Basis.repr_sum_self, repRingBasis_repr_of_leftRegular]

/-- **The regular class is an eigenvector of McKay multiplication**: `[V] [k[G]] = (dim V) [k[G]]`.
In coordinates this says that the degree vector is a left eigenvector of the McKay matrix,
`Representation.characterDegree_vecMul_mcKayMatrix`. -/
theorem of_mul_of_leftRegular (V : FDRep k G) :
    (SplitK0.of V * SplitK0.of (FDRep.of (leftRegular k G)) : repRing k G) =
      finrank k V • SplitK0.of (FDRep.of (leftRegular k G)) := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : k) ≠ 0)
  refine (repRingBasis k G).equivFun.injective ?_
  have hδ : (repRingBasis k G).equivFun (SplitK0.of (FDRep.of (leftRegular k G))) =
      fun i ↦ (characterDegree k i : ℤ) := by
    ext i
    rw [Module.Basis.equivFun_apply, repRingBasis_repr_of_leftRegular]
  rw [repRingBasis_equivFun_of_mul, map_nsmul, hδ]
  ext j
  have h := (Nat.castRingHom ℤ).map_vecMul (mcKayMatrix V.ρ) (characterDegree k) j
  rw [characterDegree_vecMul_mcKayMatrix V.ρ] at h
  simpa [Function.comp_def] using h.symm

end Regular

section Faithful

variable {G : Type} [Group G] [Finite G]

/-- **The eigenvectors of a faithful McKay multiplication**: for a faithful complex representation
`V`, an element `x` of the representation ring satisfies `[V] x = (dim V) x` exactly when it is an
integer multiple of the regular class `[ℂ[G]]`. When `V` is moreover two-dimensional of
determinant one, so that its McKay matrix `M` is symmetric, this says that the integral radical of
the McKay form `2 • 1 - M` on `R(G)` is spanned by the regular class. -/
theorem finrank_smul_eq_of_mul_iff_mem_zmultiples (V : FDRep ℂ G) (hV : Function.Injective V.ρ)
    (x : repRing ℂ G) :
    finrank ℂ V • x = SplitK0.of V * x ↔
      x ∈ AddSubgroup.zmultiples (SplitK0.of (FDRep.of (leftRegular ℂ G))) := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0)
  constructor
  · intro hx
    set c := (repRingBasis ℂ G).equivFun x
    -- In coordinates, `c` is fixed by the transpose of `M`, the McKay matrix of the dual of `V`.
    have hc : c ᵥ* (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ) = finrank ℂ V • c := by
      rw [← repRingBasis_equivFun_of_mul, ← hx, map_nsmul]
    have hdual : Function.Injective (FDRep.of (Representation.dual V.ρ)).ρ := by
      rw [FDRep.of_ρ']
      exact (Representation.dual_injective_iff _).mpr hV
    have hfin : finrank ℂ (FDRep.of (Representation.dual V.ρ)) = finrank ℂ V :=
      Subspace.dual_finrank_eq
    obtain ⟨n, hn⟩ := (FDRep.finrank_smul_one_sub_mcKayMatrix_mulVec_eq_zero_iff_mem_zmultiples
      _ hdual c).mp <| by
      rw [FDRep.of_ρ', ← transpose_mcKayMatrix, hfin, sub_mulVec, smul_mulVec, one_mulVec,
        transpose_map, mulVec_transpose, hc, natCast_zsmul, sub_self]
    refine ⟨n, (repRingBasis ℂ G).equivFun.injective ?_⟩
    ext i
    rw [map_zsmul, Pi.smul_apply, Module.Basis.equivFun_apply, repRingBasis_repr_of_leftRegular]
    exact congrFun hn i
  · rintro ⟨n, rfl⟩
    rw [mul_smul_comm, of_mul_of_leftRegular, smul_comm]

end Faithful

end TauCeti
