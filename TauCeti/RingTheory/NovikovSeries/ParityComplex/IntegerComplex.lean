/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.ParityFold
public import TauCeti.RingTheory.NovikovSeries.IntegerComplex
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Torsion

/-!
# The parity torsion and the torsion of the integer complex when the index vanishes

Let `D` be an index-graded matrix of Novikov series on the deck group `H`, for an index character
`ψ : H →+ ℤ` and a deck transformation `g` whose index divides every index, with `D * D = 0`.
Its finite based parity complex `TauCeti.NovikovSeries.parityComplex` over the Novikov series
`Λ = Nov(R, ker ψ, N)` reads the degrees of the generators modulo two, and its integer complex
`TauCeti.NovikovSeries.integerComplex` is the complex of the lifts of the generators to the
covering, graded by their integer degrees. The two are exact together
(`TauCeti.NovikovSeries.parityComplex_acyclic_iff`).

When `ψ ≠ 0` the integer complex is periodic with infinitely many nonzero terms, and has no
Reidemeister torsion. When `ψ = 0` it is bounded: its term of degree `n` is free on the generators
of degree `n`, and its differential is the parity matrix, which then raises the integer degrees
by one (`TauCeti.NovikovSeries.deg_eq_add_one_of_parityMatrix_ne_zero_of_eq_zero`). This is the
situation of a Floer–Novikov complex whose relative grading is an integer grading, and the parity
complex is the parity fold of the integer complex (`ChainComplex.parityFold`), read in homological
degrees through `K₋ⱼ = K^{-j}` (the restriction along `ComplexShape.embeddingDownIntUpInt`).

This file compares the two torsions in a reduced Artinian `Λ`-algebra `Q`, such as the total ring
of fractions of `Λ`. The parity torsion (`TauCeti.NovikovSeries.parityComplexTorsion`) is `ε`
times the componentwise Reidemeister torsion of the integer complex in the bases of lifts of the
generators, for an element `ε` of `Q` with `ε * ε = 1`
(`TauCeti.NovikovSeries.exists_parityComplexTorsion_eq_mul_componentwiseReidemeisterTorsion`).
In each residue field of `Q`, `ε` is `1` or `-1`: the sign of the comparison between the torsion
of a parity fold and the Reidemeister torsion of the folded complex
(`ChainComplex.exists_componentwiseParityTorsion_parityFold_eq_mul`), which depends on the ranks
of the differentials over that field. In particular the parity torsion vanishes in the same
residue fields as the torsion of the integer complex (in the namespace `TauCeti.NovikovSeries`,
`mk_parityComplexTorsion_eq_zero_iff_mk_componentwiseReidemeisterTorsion_eq_zero`).
No generator of `ψ(H)` is chosen: when `ψ = 0`, every `g` has an index dividing every index.

## Main results

* `TauCeti.NovikovSeries.exists_parityComplexTorsion_eq_mul_componentwiseReidemeisterTorsion`:
  when `ψ = 0`, the parity torsion is the componentwise Reidemeister torsion of the integer
  complex, up to an element `ε` with `ε * ε = 1`.
* `mk_parityComplexTorsion_eq_zero_iff_mk_componentwiseReidemeisterTorsion_eq_zero`, in the
  namespace `TauCeti.NovikovSeries`: when `ψ = 0`, the two torsions vanish in the same residue
  fields.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic
  tori, I*, J. Symplectic Geom. 3 (2005), §2.
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2.
-/

public section

noncomputable section

open CategoryTheory Module

namespace TauCeti.NovikovSeries

universe v

variable {R H : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ} {ψ : H →+ ℤ}
  {ι : Type v} [Fintype ι] {g : H} {deg : ι → ℤ} {D : Matrix ι ι (NovikovSeries R H N)}
  (hg : ∀ h, ψ g ∣ ψ h) (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)

/-- When `ψ = 0`, the lifts of degree `n` of the generators are the generators of degree `n`. -/
private theorem dvd_sub_iff_of_eq_zero (hψ₀ : ψ = 0) {n d : ℤ} : ψ g ∣ n - d ↔ d = n := by
  rw [hψ₀, AddMonoidHom.zero_apply, zero_dvd_iff, sub_eq_zero, eq_comm]

/-- When `ψ = 0`, the coefficient of the lift of `k` in the differential of the lift of `i` in the
integer complex is the entry of the parity matrix, whatever the degrees `n` and `n'`: it vanishes
when `n' ≠ n + 1`, since the parity matrix raises the degrees by one. -/
private theorem repr_integerComplex_d_integerComplexBasis (hψ₀ : ψ = 0) (n n' : ℤ)
    (i : {i // ψ g ∣ n - deg i}) (k : {k // ψ g ∣ n' - deg k}) :
    (integerComplexBasis ψ hg hD hDD n').repr
        (((integerComplex ψ g deg D hg hD hDD).d n n').hom (integerComplexBasis ψ hg hD hDD n i))
        k =
      parityMatrix ψ g deg D i k := by
  by_cases h : n + 1 = n'
  · subst h
    rw [integerComplex_d_basis, Basis.repr_sum_self]
  rw [(integerComplex ψ g deg D hg hD hDD).shape n n' h, ModuleCat.hom_zero,
    LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply, eq_comm]
  by_contra hne
  have hik := deg_eq_add_one_of_parityMatrix_ne_zero_of_eq_zero hψ₀ hD i k hne
  have hi := (dvd_sub_iff_of_eq_zero hψ₀).1 i.property
  have hk := (dvd_sub_iff_of_eq_zero hψ₀).1 k.property
  omega

/-- When `ψ = 0`, the generators of parity `r` are the lifts of the degrees `j` of parity `r` of
the integer complex read homologically, the generators `i` with `deg i = -j`. -/
private def parityFoldGeneratorEquiv (hψ₀ : ψ = 0) (r : ZMod 2) :
    (Σ j : ChainComplex.parityFoldDegrees (Finset.univ.image fun i ↦ -deg i) r,
        {i // ψ g ∣ -(j : ℤ) - deg i}) ≃ {i // ((deg i : ℤ) : ZMod 2) = r} where
  toFun x := ⟨x.2, by
    have hj := (Finset.mem_filter.1 x.1.property).2
    rw [(dvd_sub_iff_of_eq_zero hψ₀).1 x.2.property, Int.cast_neg, hj, ZMod.neg_eq_self_mod_two]⟩
  invFun i := ⟨⟨-deg i, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by
    rw [Int.cast_neg, ZMod.neg_eq_self_mod_two, i.property]⟩⟩, ⟨i, by simp⟩⟩
  left_inv := by
    rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    obtain rfl : j = -deg i := by
      have : deg i = -j := (dvd_sub_iff_of_eq_zero hψ₀).1 hi
      omega
    rfl
  right_inv _ := rfl

variable (Q : Type*) [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
  [Algebra (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)) Q]

/-- **The parity torsion is the torsion of the integer complex when the index vanishes.** Let `D`
be an index-graded matrix of Novikov series with `D * D = 0`, for the index character `ψ = 0`.
Then its parity torsion is `ε` times the componentwise Reidemeister torsion of its integer complex,
read homologically, in the bases of lifts of the generators, for some `ε` with `ε * ε = 1`: in each
residue field of `Q` the two torsions agree up to sign. -/
theorem exists_parityComplexTorsion_eq_mul_componentwiseReidemeisterTorsion (hψ₀ : ψ = 0)
    (hψ : ∀ h, Even (ψ h)) :
    ∃ ε : Q, ε * ε = 1 ∧ parityComplexTorsion ψ g deg D hg hψ hD hDD Q =
      ε * ((integerComplex ψ g deg D hg hD hDD).restriction
          ComplexShape.embeddingDownIntUpInt).componentwiseReidemeisterTorsion
        (fun j ↦ (integerComplexBasis ψ hg hD hDD (-j)).reindex (Fintype.equivFin _))
        (algebraMap _ Q) := by
  let S : Finset ℤ := Finset.univ.image fun i ↦ -deg i
  -- Outside the degrees `-deg i` the integer complex has no lift of a generator.
  have hS (j : ℤ) (hj : j ∉ S) : Fintype.card {i // ψ g ∣ -j - deg i} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun i ↦ hj (Finset.mem_image.2
      ⟨i, Finset.mem_univ _, by have := (dvd_sub_iff_of_eq_zero hψ₀).1 i.property; omega⟩)⟩
  -- Order the bases of the parity fold as the bases of generators of the parity complex.
  let e (r : ZMod 2) : (Σ j : ChainComplex.parityFoldDegrees S r,
      Fin (Fintype.card {i // ψ g ∣ -(j : ℤ) - deg i})) ≃
        Fin (Fintype.card {i // ((deg i : ℤ) : ZMod 2) = r}) :=
    (Equiv.sigmaCongrRight fun _ ↦ (Fintype.equivFin _).symm).trans
      ((parityFoldGeneratorEquiv hψ₀ r).trans (Fintype.equivFin _))
  obtain ⟨ε, hε, h⟩ := ChainComplex.exists_componentwiseParityTorsion_parityFold_eq_mul
    (C := (integerComplex ψ g deg D hg hD hDD).restriction ComplexShape.embeddingDownIntUpInt)
    (fun j ↦ (integerComplexBasis ψ hg hD hDD (-j)).reindex (Fintype.equivFin _)) e
    (algebraMap _ Q) hS
  refine ⟨ε, hε, ?_⟩
  rw [← h, parityComplexTorsion_def]
  -- The based parity fold has the differential matrices of the based parity complex.
  have hmat := HomologicalComplex.componentwiseParityTorsion_eq_of_toMatrix_eq
    (C := parityComplex ψ g deg D hg hψ hD hDD)
    (c := fun a ↦ (gradedMatrixComplexBasis _ _ _ _ a).reindex (Fintype.equivFin _))
    (C' := ChainComplex.parityFold
      ((integerComplex ψ g deg D hg hD hDD).restriction ComplexShape.embeddingDownIntUpInt) S)
    (c' := ChainComplex.parityFoldBasis S
      (fun j ↦ (integerComplexBasis ψ hg hD hDD (-j)).reindex (Fintype.equivFin _)) e)
    (RingHom.id _) (fun r s ↦ ?_) (algebraMap _ Q)
  · rw [RingHom.comp_id] at hmat
    exact hmat.symm
  -- The basis vector of the fold at `t` is the lift of the generator `i` enumerated by `t`, in the
  -- degree `-deg i`. This holds by definition of `e`, `Equiv.sigmaCongrRight` and
  -- `parityFoldGeneratorEquiv`, and is rewritten at once since the bases of the fold depend on it.
  have he (r : ZMod 2) (t : Fin (Fintype.card {i // ((deg i : ℤ) : ZMod 2) = r})) :
      (e r).symm t =
        ⟨((parityFoldGeneratorEquiv hψ₀ r).symm ((Fintype.equivFin _).symm t)).1,
          Fintype.equivFin _
            ((parityFoldGeneratorEquiv hψ₀ r).symm ((Fintype.equivFin _).symm t)).2⟩ :=
    rfl
  refine Matrix.ext fun u t ↦ ?_
  rw [ChainComplex.toMatrix_parityFold_d, Matrix.map_apply, RingHom.id_apply,
    LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply]
  refine (repr_integerComplex_d_integerComplexBasis hg hD hDD hψ₀ _ _ _ _).trans ?_
  refine Eq.trans ?_ (toMatrix_gradedMatrixComplex_d_reindex_apply
    (fun a ↦ Fintype.equivFin {i // ((deg i : ℤ) : ZMod 2) = a}) r s u t).symm
  rw [he r t, he s u]
  simp only [Equiv.symm_apply_apply]
  -- The generator underlying `(parityFoldGeneratorEquiv hψ₀ r).symm i` is `i`, by definition.
  rfl

/-- **The parity torsion and the torsion of the integer complex vanish in the same residue
fields** when the index vanishes: over a residue field of `Q`, the parity complex is acyclic
exactly when the integer complex is. -/
theorem mk_parityComplexTorsion_eq_zero_iff_mk_componentwiseReidemeisterTorsion_eq_zero
    (hψ₀ : ψ = 0) (hψ : ∀ h, Even (ψ h)) (p : MaximalSpectrum Q) :
    Ideal.Quotient.mk p.asIdeal (parityComplexTorsion ψ g deg D hg hψ hD hDD Q) = 0 ↔
      Ideal.Quotient.mk p.asIdeal (((integerComplex ψ g deg D hg hD hDD).restriction
          ComplexShape.embeddingDownIntUpInt).componentwiseReidemeisterTorsion
        (fun j ↦ (integerComplexBasis ψ hg hD hDD (-j)).reindex (Fintype.equivFin _))
        (algebraMap _ Q)) = 0 := by
  obtain ⟨ε, hε, h⟩ :=
    exists_parityComplexTorsion_eq_mul_componentwiseReidemeisterTorsion hg hD hDD Q hψ₀ hψ
  rw [h, _root_.map_mul]
  exact (IsUnit.of_mul_eq_one _ (by rw [← _root_.map_mul, hε, _root_.map_one])).mul_right_eq_zero

end TauCeti.NovikovSeries
