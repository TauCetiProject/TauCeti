/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Extension

/-!
# The modulus of inner automorphisms of `GL m R` and of its standard parabolic subgroups

Let `R` be a topological commutative ring with finitely many maximal ideals, such as a
nonarchimedean local field, for which `GL m R` is locally profinite. The modulus of the inner
automorphism `x ↦ g x g⁻¹` is a character of `GL m R` with values in the torsion-free group `ℚ≥0`.
It is trivial on the central scalar matrices, so it is trivial: `GL m R` is unimodular. The same
holds for the Levi subgroup `M` of a standard parabolic subgroup `P = M ⋉ N`, a product of general
linear groups.

The modulus of `P` itself is then the modulus of conjugation on its unipotent radical `N`:
`mod_P(conj p) = mod_N(p)`, since the modulus is multiplicative in the extension
`1 → N → P → M → 1` and `M` is unimodular. This is the statement that the modulus character `δ_P`
of a standard parabolic subgroup, defined through `N`, is the modular character of `P`.

## Main results

* `Matrix.GeneralLinearGroup.modulus_conj`: inner automorphisms of `GL m R` have modulus `1`.
* `TauCeti.modulus_conj_leviSubgroup`: inner automorphisms of a Levi subgroup have modulus `1`.
* `TauCeti.modulus_conj_blockTriangularGroup`: the modulus of the inner automorphism of the
  standard parabolic subgroup `P` given by `p` is the modulus of conjugation by `p` on the unipotent
  radical of `P`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open Matrix Topology

variable {R : Type*} [CommRing R] [Finite (MaximalSpectrum R)] [TopologicalSpace R]

/-- **`GL m R` is unimodular**: every inner automorphism of `GL m R` has modulus `1`, for a
topological commutative ring `R` with finitely many maximal ideals for which `GL m R` is locally
profinite. -/
theorem Matrix.GeneralLinearGroup.modulus_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    [NonarchimedeanGroup (GL ι R)] [WeaklyLocallyCompactSpace (GL ι R)] (g : GL ι R) :
    TauCeti.ContinuousAut.modulus (GL ι R) (TauCeti.ContinuousAut.conj g) = 1 := by
  have h := GeneralLinearGroup.eq_one_of_forall_scalar
    (f := (TauCeti.ContinuousAut.modulus (GL ι R)).comp TauCeti.ContinuousAut.conj) fun u ↦ by
      rw [MonoidHom.comp_apply]
      exact TauCeti.ContinuousAut.modulus_conj_of_mem_center (TauCeti.scalar_mem_center u)
  exact DFunLike.congr_fun h g

namespace TauCeti

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] {b : m → α}

omit [Finite (MaximalSpectrum R)] [TopologicalSpace R] in
/-- Every block diagonal matrix is the Levi projection of the block diagonal matrix of a family of
invertible matrices. -/
private theorem leviProjection_comp_blockDiagonalHom_surjective [Fintype α] :
    Function.Surjective
      ((leviProjection b R).comp (BlockTriangularGroup.blockDiagonalHom R b)) := by
  intro y
  refine ⟨BlockTriangularGroup.diagBlocks R b
    (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup y), ?_⟩
  have hker : (BlockTriangularGroup.diagBlocks R b).ker = (leviProjection b R).ker := by
    rw [BlockTriangularGroup.ker_diagBlocks, ker_leviProjection]
  rw [MonoidHom.comp_apply]
  refine ((MonoidHom.eq_iff (leviProjection b R)).2 ?_).trans (leviProjection_inclusion y)
  rw [← hker, ← MonoidHom.eq_iff, BlockTriangularGroup.diagBlocks_blockDiagonalHom]

/-- The Levi subgroup for a ranking by a finite type is unimodular. The statement is about every
subgroup equal to it, so that it applies to the Levi subgroups of other rankings with the same
blocks. -/
private theorem modulus_conj_leviSubgroup_of_finite [Finite α] [NonarchimedeanGroup (GL m R)]
    (H : Subgroup (GL m R)) [WeaklyLocallyCompactSpace H] (hH : H = leviSubgroup b R) (g : H) :
    ContinuousAut.modulus H (ContinuousAut.conj g) = 1 := by
  subst hH
  have := Fintype.ofFinite α
  set χ := (ContinuousAut.modulus (leviSubgroup b R)).comp ContinuousAut.conj
  set ι := (leviProjection b R).comp (BlockTriangularGroup.blockDiagonalHom R b)
  have hι := leviProjection_comp_blockDiagonalHom_surjective (R := R) (b := b)
  -- `χ ∘ ι` is trivial on the scalar matrices of each factor, as their images are central.
  have hχι : χ.comp ι = 1 := GeneralLinearGroup.eq_one_of_forall_mulSingle_scalar fun a u ↦ by
    refine ContinuousAut.modulus_conj_of_mem_center
      (Subgroup.map_center_le_center hι (Subgroup.mem_map_of_mem ι ?_))
    rw [Subgroup.center_pi]
    intro a' _
    by_cases ha : a' = a
    · subst ha
      rw [Pi.mulSingle_eq_same]
      exact scalar_mem_center u
    · rw [Pi.mulSingle_eq_of_ne ha]
      exact (Subgroup.center _).one_mem
  obtain ⟨x, rfl⟩ := hι g
  exact DFunLike.congr_fun hχι x

omit [LinearOrder α] in
/-- **Levi subgroups are unimodular**: every inner automorphism of the Levi subgroup of a standard
parabolic subgroup of `GL m R` has modulus `1`. -/
theorem modulus_conj_leviSubgroup [NonarchimedeanGroup (GL m R)]
    [WeaklyLocallyCompactSpace (leviSubgroup b R)] (g : leviSubgroup b R) :
    ContinuousAut.modulus (leviSubgroup b R) (ContinuousAut.conj g) = 1 := by
  -- Replace the labels by the finite set of the labels that occur, with any linear order.
  classical
  let : LinearOrder (Set.range b) :=
    LinearOrder.lift' (Fintype.equivFin (Set.range b)) (Fintype.equivFin _).injective
  exact modulus_conj_leviSubgroup_of_finite (b := Set.rangeFactorization b) _
    (Subgroup.ext fun _ ↦ by simp [Subtype.ext_iff, Set.rangeFactorization]) g

/-- **The modulus of a standard parabolic subgroup is the modulus of its unipotent radical.** The
inner automorphism of the standard parabolic subgroup `P = M ⋉ N` of `GL m R` given by `p ∈ P` has
the same modulus as conjugation by `p` on the unipotent radical `N`. This is the statement that the
modulus character `δ_P`, defined through `N`, is the modular character of `P`. -/
theorem modulus_conj_blockTriangularGroup [IsTopologicalRing R] [NonarchimedeanGroup (GL m R)]
    [WeaklyLocallyCompactSpace (blockTriangularGroup R b)]
    [WeaklyLocallyCompactSpace (leviSubgroup b R)]
    [WeaklyLocallyCompactSpace (unitriangularSubgroup b R)] (p : blockTriangularGroup R b) :
    ContinuousAut.modulus (blockTriangularGroup R b) (ContinuousAut.conj p) =
      (unitriangularSubgroup b R).conjModulus
        (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup R b) p) := by
  have hle := unitriangularSubgroup_le_blockTriangularGroup (lev := b) (R := R)
  have hf : IsOpenQuotientMap (leviProjection b R) := by
    simpa using isOpenQuotientMap_continuousLeviProjection (b := b) (R := R)
  have hif : (Subgroup.inclusion hle).range = (leviProjection b R).ker := by
    rw [Subgroup.inclusion_range, ker_leviProjection]
  rw [ContinuousAut.modulus_eq_mul (IsEmbedding.inclusion hle).isInducing hf hif
    (ContinuousAut.conj p) _ (ContinuousAut.conj (leviProjection b R p))
    (fun u ↦ Subtype.ext ?_) fun x ↦ ?_, modulus_conj_leviSubgroup, one_mul,
    Subgroup.conjModulus_apply]
  · simp
  · simp only [ContinuousAut.conj_apply, map_mul, map_inv]

end TauCeti
