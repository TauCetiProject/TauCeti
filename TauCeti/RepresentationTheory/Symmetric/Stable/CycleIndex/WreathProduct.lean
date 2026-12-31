/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.RepresentationTheory.Symmetric.Stable.CycleIndex.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Map
import TauCeti.GroupTheory.Perm.Subgroup
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.WreathProduct

/-!
# The cycle index of a wreath product

Let a group `G` act on a finite set `κ` and a group `H` on a finite set `ι`. The wreath product
`(ι → G) ⋊ H` acts on `ι × κ` by the imprimitive action: `H` permutes the blocks `{i} × κ`, and the
`i`-th copy of `G` acts inside the `i`-th block. The cycle index of this action is the plethysm

`Z_(G ≀ H, ι × κ) = Z_(H, ι)[Z_(G, κ)]`,

with the cycle index of the top group as outer function. For the full symmetric groups the cycle
indices are complete homogeneous symmetric functions, so the cycle index of `Sₖ ≀ Sₘ` on `m` blocks
of `k` points is `h_m[h_k]`. By Pólya's theorem the formula counts the colourings of a set of blocks
up to the symmetries inside each block and those permuting the blocks.

The plethysm is that of `TauCeti.SymmetricFunction.plethysm`, for any pre-λ structure on the
coefficients in which `1` is a line element. Examples are the binomial structure of a binomial ring,
such as `ℤ` or a `ℚ`-algebra, and `ℤ[q]` with `q` a line element. The choice does not matter for the
formula, because the cycle indices come from symmetric functions over `ℤ`.

The proof takes finite `G` and `H` first and compares Burnside's formulas
`|G| • Z_(G,κ) = ∑_g p_(cyc(g))` for the three actions. For a fixed element `h` of the top group,
the cycle type of `(f, h)` is read off the cycle products of `f` along the cycles of `h`, and the
sum over all `f : ι → G` is `|G| ^ |ι| • p_(cyc(h))[Z_(G,κ)]`. Arbitrary groups reduce to this
case, because a cycle index depends only on the group of permutations that the action induces.

## Main results

* `TauCeti.of_mulActionCycleIndex_permutationWreathProduct`: the cycle index of `(ι → G) ⋊ H` acting
  on `ι × κ` is `Z_(H,ι)[Z_(G,κ)]`.
* `TauCeti.of_mulActionCycleIndex_wreathProduct`: the cycle index of `G ≀ Sym(ι)` acting on `ι × κ`
  is `hₙ[Z_(G,κ)]`, for `n` the number of elements of `ι`.

## References

* G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische Verbindungen*,
  Acta Mathematica 68 (1937), 145–254.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8 and Appendix A, for plethysm and wreath products.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999, §7.24 for
  the cycle index, and Chapter 7, Appendix 2, Theorem A2.8, for the corresponding statement about
  induced characters.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/SymmetricGroupCharacter/WreathInduction.lean`. The sum over the base
  group follows the proof of `EnumerativeCombinatorics.sum_fiber`, the step of Theorem A2.8 there
  for characters of `Sₖ ≀ Sₘ`; here the characters are trivial and the groups are arbitrary.
-/

public section

namespace TauCeti

open Equiv Function _root_.MulAction PreLambdaStructure SymmetricFunction

open WreathProduct (cycleProduct imprimitiveToPerm)

variable {G H ι κ : Type*} [Group G] [Group H] [Fintype ι] [Fintype κ]
  [MulAction G κ] [MulAction H ι]

/-- The sum over the base group, for a fixed top permutation `v`, of the power-sum products of the
cycle types of the permutations of `ι × κ`: it is `|G| ^ |ι| • p_(cyc(v))[Z_(G,κ)]`. -/
private theorem sum_of_stablePsumPart_partition_imprimitiveToPerm [Fintype G] [DecidableEq ι]
    [DecidableEq κ] (v : Perm ι) :
    ∑ f : ι → G, DirectSum.of _ (Fintype.card (ι × κ)) (stablePsumPart ℤ
        (imprimitiveToPerm G ι κ ⟨f, v⟩).partition) =
      Nat.card G ^ Fintype.card ι • plethysm ℤ (symmetricFunction (binomial ℤ))
        (DirectSum.of _ _ (mulActionCycleIndex ℤ G κ))
        (DirectSum.of _ _ (stablePsumPart ℤ v.partition)) := by
  have := Fintype.ofFinite (orbitRel.Quotient (Subgroup.zpowers v) ι)
  -- the plethysm `p_(cyc(v))[Z]`, as a product over the cycles of `v`
  have hP (Z : SymmetricFunction ℤ) : plethysm ℤ (symmetricFunction (binomial ℤ)) Z
      (DirectSum.of _ _ (stablePsumPart ℤ v.partition)) =
        ∏ q : orbitRel.Quotient (Subgroup.zpowers v) ι,
          SymmetricFunction.adams ℤ (minimalPeriod v q.out) Z := by
    simp only [plethysm_of_stablePsumPart, ← Perm.fullCycleType_def,
      Perm.fullCycleType_eq_map_minimalPeriod_out, Multiset.map_map, comp_def,
      symmetricFunction_binomial_adams_apply, Finset.prod_map_val]
  have hc : Fintype.card (orbitRel.Quotient (Subgroup.zpowers v) ι) ≤ Fintype.card ι :=
    Fintype.card_le_of_surjective _ Quotient.mk''_surjective
  -- Burnside's formula for `Z_(G,κ)`, after the substitution `xᵢ ↦ xᵢⁿ`
  have hG (n : ℕ) [NeZero n] : ∑ g : G, SymmetricFunction.adams ℤ n (DirectSum.of _ _
      (stablePsumPart ℤ (toPerm g : Perm κ).partition)) =
        Nat.card G * SymmetricFunction.adams ℤ n (DirectSum.of _ _
          (mulActionCycleIndex ℤ G κ)) := by
    rw [← nsmul_eq_mul]
    simpa only [map_sum, map_nsmul] using (congrArg
      (fun x ↦ SymmetricFunction.adams ℤ n (DirectSum.of _ _ x))
      (natCard_smul_mulActionCycleIndex ℤ G κ)).symm
  simp only [of_stablePsumPart_partition_imprimitiveToPerm]
  rw [WreathProduct.sum_prod_cycleProduct v fun q g ↦ SymmetricFunction.adams ℤ
    (minimalPeriod v q.out) (DirectSum.of _ _ (stablePsumPart ℤ (toPerm g : Perm κ).partition))]
  simp only [hG, hP, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Nat.card_eq_fintype_card, nsmul_eq_mul, Nat.cast_pow]
  rw [← mul_assoc, pow_sub_mul_pow _ hc]

/-- The plethysm formula for finite groups, over `ℤ`. -/
private theorem of_mulActionCycleIndex_permutationWreathProduct_int [Finite G] [Finite H] :
    (DirectSum.of _ _ (mulActionCycleIndex ℤ (PermutationWreathProduct G H ι) (ι × κ)) :
        SymmetricFunction ℤ) =
      plethysm ℤ (symmetricFunction (binomial ℤ)) (DirectSum.of _ _ (mulActionCycleIndex ℤ G κ))
        (DirectSum.of _ _ (mulActionCycleIndex ℤ H ι)) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  have := Fintype.ofFinite (PermutationWreathProduct G H ι)
  have : IsAddTorsionFree (SymmetricFunction ℤ) := inferInstance
  -- Burnside's formula for `Z_(H,ι)`, after the substitution `f ↦ f[Z_(G,κ)]`
  have hH := congrArg (fun x ↦ plethysm ℤ (symmetricFunction (binomial ℤ))
    (DirectSum.of _ _ (mulActionCycleIndex ℤ G κ)) (DirectSum.of _ _ x))
    (natCard_smul_mulActionCycleIndex ℤ H ι)
  simp only [map_sum, map_nsmul] at hH
  refine nsmul_right_injective (Nat.card_pos (α := PermutationWreathProduct G H ι)).ne' ?_
  beta_reduce
  rw [← map_nsmul, natCard_smul_mulActionCycleIndex, map_sum, SemidirectProduct.sum_univ_eq_sum_sum]
  simp only [PermutationWreathProduct.toPerm_eq_imprimitiveToPerm,
    sum_of_stablePsumPart_partition_imprimitiveToPerm]
  rw [← Finset.smul_sum, ← hH, smul_smul, PermutationWreathProduct.card,
    Nat.card_eq_fintype_card (α := ι)]

variable (R : Type*) [CommRing R] {Λ : PreLambdaStructure R} (G H ι κ)

/-- **The cycle index of a wreath product is a plethysm of cycle indices**: for a group `G` acting
on a finite set `κ` and a group `H` acting on a finite set `ι`, the cycle index of the imprimitive
action of `(ι → G) ⋊ H` on `ι × κ` is `Z_(H,ι)[Z_(G,κ)]`. The outer function comes from the top
group. Neither group need be finite, nor act faithfully. The plethysm may use any pre-λ structure
on the coefficients in which `1` is a line element, for instance that of a binomial ring
(`TauCeti.PreLambdaStructure.isLine_binomial_one`). -/
theorem of_mulActionCycleIndex_permutationWreathProduct (h1 : Λ.IsLine 1) :
    (DirectSum.of _ _ (mulActionCycleIndex R (PermutationWreathProduct G H ι) (ι × κ)) :
        SymmetricFunction R) =
      plethysm R (symmetricFunction Λ) (DirectSum.of _ _ (mulActionCycleIndex R G κ))
        (DirectSum.of _ _ (mulActionCycleIndex R H ι)) := by
  -- Only the finite groups of permutations induced by `G` and `H` matter.
  have hG := (toPermHom G κ).range.range_mulActionToPermHom
  have hH := (toPermHom H ι).range.range_mulActionToPermHom
  rw [mulActionCycleIndex_eq_of_range_toPermHom_eq R hG.symm,
    mulActionCycleIndex_eq_of_range_toPermHom_eq R hH.symm,
    mulActionCycleIndex_eq_of_range_toPermHom_eq R
      ((PermutationWreathProduct.range_toPermHom_le hG.ge hH.ge).antisymm
        (PermutationWreathProduct.range_toPermHom_le hG.le hH.le))]
  have h := congrArg (map (Λ.intCastHom h1 : ℤ →+* R))
    (of_mulActionCycleIndex_permutationWreathProduct_int (G := (toPermHom G κ).range)
      (H := (toPermHom H ι).range) (ι := ι) (κ := κ))
  simpa only [map_plethysm, map_of, stableSymmetricMap_mulActionCycleIndex] using h

/-- **The cycle index of `G ≀ Sym(ι)`** acting on `ι × κ` is `hₙ[Z_(G,κ)]`, for `n` the number of
elements of `ι`. -/
theorem of_mulActionCycleIndex_wreathProduct (h1 : Λ.IsLine 1) :
    (DirectSum.of _ _ (mulActionCycleIndex R (WreathProduct G ι) (ι × κ)) : SymmetricFunction R) =
      plethysm R (symmetricFunction Λ) (DirectSum.of _ _ (mulActionCycleIndex R G κ))
        (DirectSum.of _ _ (stableHsymm R (Fintype.card ι))) := by
  rw [of_mulActionCycleIndex_permutationWreathProduct _ _ _ _ _ h1, mulActionCycleIndex_perm]

end TauCeti
