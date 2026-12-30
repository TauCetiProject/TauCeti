/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.McKay.Matrix
public import TauCeti.RepresentationTheory.RepresentationRing.IrreducibleBasis
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.RepresentationRing.Induction

/-!
# McKay multiplication on the representation ring

Let `G` be a finite group and `k` an algebraically closed field in which `|G|` is invertible, and
let `Zᵢ = TauCeti.irreducibleRepresentation k i` be the irreducible representations indexed by the
rows of the character table, of degrees `δᵢ = TauCeti.characterDegree k i`. This file reads the
McKay matrix `M = Representation.mcKayMatrix` of a representation `V` in the representation ring
`R(G) = TauCeti.repRing k G`.

The classes `[Zᵢ]` form a `ℤ`-basis of `R(G)` (`TauCeti.repRingBasis`), in which the coordinates of
the class of a representation are its intrinsic multiplicities. In this basis multiplication by
`[V]` is the McKay matrix, read with the target vertex first:

`[V] [Zᵢ] = ∑ⱼ Mᵢⱼ [Zⱼ]`,

so the matrix of multiplication by `[V]` is the transpose of `M`. The class of the left regular
representation is `[k[G]] = ∑ᵢ δᵢ [Zᵢ]` (`TauCeti.of_leftRegular_eq_sum`), and
`[V] [k[G]] = (dim V) [k[G]]` (`TauCeti.of_leftRegular_mul`, over any field): the regular class is
the degree vector, an eigenvector of multiplication by `[V]`.

Over `ℂ`, if `V` is faithful, these are all the eigenvectors with eigenvalue `dim V`: an element `x`
of `R(G)` satisfies `[V] x = (dim V) x` exactly when it is an integer multiple of `[ℂ[G]]`. Since
`[V]` acts by the transpose of `M`, for a two-dimensional `V` of determinant one, whose McKay
matrix is symmetric, this says that the integral radical of the McKay form `2 • 1 - M` is spanned
by the degree vector: the integral refinement of
`FDRep.finrank_smul_one_sub_mcKayMatrix_mulVec_eq_zero_iff`, possible because the trivial
representation has degree `1`.

## Main results

* `TauCeti.of_mul_repRingBasis`: `[V] [Zᵢ] = ∑ⱼ Mᵢⱼ [Zⱼ]`;
  `TauCeti.repRingBasis_equivFun_splitK0Of_mul` gives the coordinates of `[V] x` as the coordinates
  of `x` times `M`, and `TauCeti.leftMulMatrix_repRingBasis_of` says that the matrix of
  multiplication by `[V]` is the transpose of `M`.
* `TauCeti.finrank_smul_eq_splitK0Of_mul_iff_mem_zmultiples`: for a faithful complex representation
  `V`, `[V] x = (dim V) x` exactly when `x` is an integer multiple of `[ℂ[G]]`.

## References

* R. Steinberg, *Finite subgroups of `SU₂`, Dynkin diagrams and affine Coxeter elements*,
  Pacific J. Math. 118 (1985), 587–598, §1 (3)–(5).
-/

public section

open CategoryTheory Module Matrix Representation

universe u v

namespace TauCeti

section Basis

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
  [Invertible (Nat.card G : k)]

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
theorem repRingBasis_equivFun_splitK0Of_mul (V : FDRep k G) (x : repRing k G) :
    (repRingBasis k G).equivFun (SplitK0.of V * x) =
      (repRingBasis k G).equivFun x ᵥ* (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ) := by
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, ← mulVec_transpose,
    ← leftMulMatrix_repRingBasis_of, Algebra.leftMulMatrix_mulVec_repr]

end Basis

section Faithful

variable {G : Type} [Group G] [Finite G]

/-- **The eigenvectors of a faithful McKay multiplication**: for a faithful complex representation
`V`, an element `x` of the representation ring satisfies `[V] x = (dim V) x` exactly when it is an
integer multiple of the regular class `[ℂ[G]]`. When `V` is moreover two-dimensional of
determinant one, so that its McKay matrix `M` is symmetric, this says that the integral radical of
the McKay form `2 • 1 - M` on `R(G)` is spanned by the regular class. -/
theorem finrank_smul_eq_splitK0Of_mul_iff_mem_zmultiples (V : FDRep ℂ G)
    (hV : Function.Injective V.ρ) (x : repRing ℂ G) :
    finrank ℂ V • x = SplitK0.of V * x ↔
      x ∈ AddSubgroup.zmultiples (SplitK0.of (FDRep.of (leftRegular ℂ G))) := by
  let := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0)
  constructor
  · intro hx
    set c := (repRingBasis ℂ G).equivFun x
    -- In coordinates, `c` is fixed by the transpose of `M`, the McKay matrix of the dual of `V`.
    have hc : c ᵥ* (mcKayMatrix V.ρ).map (Nat.cast : ℕ → ℤ) = finrank ℂ V • c := by
      rw [← repRingBasis_equivFun_splitK0Of_mul, ← hx, map_nsmul]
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
    rw [mul_smul_comm, mul_comm, of_leftRegular_mul, repRingFinrank_of, natCast_zsmul, smul_comm]

end Faithful

end TauCeti
