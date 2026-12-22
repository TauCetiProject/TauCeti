/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.TieIdeal
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Ribet

/-!
# Tied rows on the block

This file proves the block step of Ribet's method to first order: some square matrix of tied rows
has, on the block, a determinant whose valuation is at most the length of a module of Ribet
cocycles.

Let `O` be a discrete valuation ring with fraction field `K`, `R_J = O[X_j : j ∈ J]`, `G` a monoid
and `u x : R_J[G] → A` (`x ∈ Y`) a family of representations. Let `𝔞` be the tie ideal
`TauCeti.tieIdeal u p κ τ φ ε ρ₀` of the tied normalizer `ρ₀` of `(γ, a, c₁)`
(`TauCeti.tiedNormalizer`), and let the rows `z h` be coordinates of every `h - 1` in the
`gen i - 1` modulo `𝔞`; the *tied rows* are the rows tied modulo `𝔞`
(`TauCeti.MonoidAlgebra.tiedRows`). Let `f : R_J[G] → M_r(O)` be a surjective `O`-algebra map that
kills the tied variables `X (κ k)`, such as a block of the representations read at `X_j = 0`, under
which `γ` acts as a scalar `y` with `c₁ (y - 1) = 1`. The main theorem
`TauCeti.exists_tiedRows_addVal_det_le_length_ribetCocycles` gives a square matrix `B` of tied rows
with

`v(det f(B)) ≤ length_O Z`,

where `f(B)` is the block matrix with blocks `f (B r q)` and `Z` is the module of Ribet cocycles
`G → (K / O)^r` for `g ↦ f(g)`, relative to the family `(u x g - 1)_x`, that vanish at the `τ k`
and at `γ` (`TauCeti.ribetCocycles`).

Some square matrix of tied rows has `v(det f(B))` equal to the length of the solution module of the
tied rows through `f` with values in `K / O`
(`TauCeti.exists_addVal_det_eq_length_blockSolutions`), and that solution module is no longer than
the Ribet cocycles vanishing at the points `t` for which some tied row has, through `f`, the image
of `z t` (`TauCeti.length_blockSolutions_tiedRows_le_length_ribetCocycles`). The tie row
`z (τ k) - X (κ k) ε (κ k)(φ k) z (φ k)` has the image of `z (τ k)` because `f` kills `X (κ k)`, and
`(γ - 1)` times the row of the tied normalizer has the image of `z γ` because `c₁ (γ - 1)` acts as
`1` through `f`.

## Main results

* `TauCeti.exists_tiedRows_addVal_det_le_length_ribetCocycles`: the tied rows on the block.

## Provenance

The statement and the structure of the proof follow grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC): `New.Selmer.exists_tiedRows_addVal_det_le` in
`src/New/Congruences/FirstOrder/RibetMatrices.lean`, which takes for `f` the representation `ρ`
at `X_j = 0` with spanning image, and bounds the determinant by a natural number `b₀` bounding the
length. Its general step `New.Selmer.exists_block_rows` is credited in the API file
(`TauCeti.length_blockSolutions_tiedRows_le_length_ribetCocycles`). Here the representations enter
only through their extensions to the group algebra, the coordinates are taken modulo the tie ideal,
and the block is any surjective algebra map killing the tied variables.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), for Ribet's method.
-/

public section

open MonoidAlgebra
open scoped Matrix.Module

namespace TauCeti

section BlockRows

variable {O G J I Y A ι r : Type*} [CommRing O] [Monoid G] [Ring A]
  [Algebra (MvPolynomial J O) A] [Module O A] [IsScalarTower O (MvPolynomial J O) A]
  [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r]
  {u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A} {p : O} {κ : I → J} {τ φ : I → G}
  {ε : J → Polynomial O} {gen : ι → G} {z : G → ι → (MvPolynomial J O)[G]} {γ a : G} {c₁ : O}

/-- **Tied rows on the block.** Let `O` be a discrete valuation ring with fraction field `K`,
`R_J = O[X_j]`, and `u x : R_J[G] → A` (`x ∈ Y`) a family of representations. Let the rows `z h`
be coordinates of every `h - 1` in the `gen i - 1` modulo the tie ideal of the tied normalizer of
`(γ, a, c₁)`. Let `f : R_J[G] → M_r(O)` be a surjective `O`-algebra map that kills the tied
variables `X (κ k)`, under which `γ` acts as a scalar `y` with `c₁ (y - 1) = 1`. Then some square
matrix `B` of tied rows has `v(det f(B)) ≤ length_O Z`, where `f(B)` is the block matrix with
blocks `f (B r q)` and `Z` is the module of Ribet cocycles `G → (K / O)^r` for `g ↦ f(g)`,
relative to the family `(u x g - 1)_x`, that vanish at the `τ k` and at `γ`. -/
theorem exists_tiedRows_addVal_det_le_length_ribetCocycles [IsDomain O]
    [IsDiscreteValuationRing O] {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]
    (hz : ∀ h, ∑ i, z h i * (single (gen i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁))
    (f : (MvPolynomial J O)[G] →ₐ[O] Matrix r r O) (hf : Function.Surjective f)
    (hX : ∀ k, f (single 1 (MvPolynomial.X (κ k))) = 0) {y : O}
    (hγ : f (single γ 1) = y • 1) (hc₁ : c₁ * (y - 1) = 1) :
    ∃ B : Matrix ι ι (MvPolynomial J O)[G],
      (∀ i, B i ∈ MonoidAlgebra.tiedRows gen (tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁))) ∧
      IsDiscreteValuationRing.addVal O (Matrix.comp ι ι r r O (B.map f)).det ≤
        Module.length O (ribetCocycles O (r → K ⧸ LinearMap.range (Algebra.linearMap O K))
          (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 : G → Y → A)
          (fun g ↦ f (single g 1)) (insert γ (Set.range τ))) := by
  obtain ⟨B, hB, hdet⟩ := exists_addVal_det_eq_length_blockSolutions (K := K) f
    (MonoidAlgebra.tiedRows gen (tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁))) hf
  refine ⟨B, hB, hdet ▸ length_blockSolutions_tiedRows_le_length_ribetCocycles f hz
    (fun _ hθ ↦ linearCombination_mem_tieIdeal hθ) ?_⟩
  rintro t (rfl | ⟨k, rfl⟩)
  · -- `(γ - 1)` times the normalizer row is tied, with the images of the entries of `z γ`.
    have hn : f (c₁ • (single t 1 - 1)) = 1 :=
      f.map_smul_single_sub_one_of_eq_algebraMap (by rw [hγ, Algebra.algebraMap_eq_smul_one]) hc₁
    exact ⟨_, smul_tiedNormalizerRow_mem_tiedRows_tieIdeal (hz t) (hz a) (r := single t 1 - 1)
      (by simp), fun i ↦ f.map_sub_one_mul_tiedNormalizerRow hn a i⟩
  · -- The tie row of `k` has the images of the entries of `z (τ k)`, as `f` kills `X (κ k)`.
    refine ⟨_, sub_X_smul_mem_tiedRows_tieIdeal (k := k) (hz _) (hz _), fun i ↦ ?_⟩
    simp [Algebra.smul_def, hX]

end BlockRows

end TauCeti
