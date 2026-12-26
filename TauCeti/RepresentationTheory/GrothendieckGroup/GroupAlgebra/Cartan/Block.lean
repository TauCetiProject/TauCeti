/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.IndecomposableModule

/-!
# Block diagonal form of the Cartan matrix of a group algebra

Let `O` be a domain, `k` a field that is an `O`-algebra and `G` a finite group. Take exhaustive
families of pairwise non-isomorphic indecomposable projective modules `P i` and simple modules `S i`
over `k[G]`, with a surjection `P i → S i` for every `i`. The composition factors of `P j` lie in
the block of `P j`, which is that of `S j`, so the entry `C i j = [P j : S i]` of the Cartan matrix
vanishes unless `S i` and `S j` lie in the same block of `O[G]`
(`TauCeti.cartanMatrix_apply_eq_zero_of_block_ne`). So `C` is block diagonal, with diagonal blocks
indexed by the blocks of `O[G]` (`TauCeti.reindex_blockDiagonal'_cartanMatrix`).

The field `k` need not split `G`, and `O` need not be complete. For `O = k` the blocks are those of
`k[G]`; for a complete discrete valuation ring `O` with residue field `k` they are the blocks of a
`p`-modular system, in bijection with those of `k[G]`
(`TauCeti.bijOn_centerMapRingHom_isBlockIdempotent`).

The two-block form for the partition of the simple modules by the action of one central element is
in `TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.ZBlock`.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze (2024),
  Theorem 2.2, p. 10.
-/

public section

open CategoryTheory CategoryTheory.ObjectProperty
open scoped MonoidAlgebra

namespace TauCeti

universe u v

variable (O : Type*) [CommRing O] [IsDomain O] {k G : Type u} [Field k] [Algebra O k] [Monoid G]
  [Finite G] [IsArtinianRing k[G]] {I : Type v} [Fintype I]
  (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
  (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
  (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
  (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
  (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
  (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
  (hSexhaustive : IsExhaustiveSimpleFamily S)
  (hcover : ∀ i, ∃ f : (P i).obj →ₗ[k[G]] (S i : Type u), Function.Surjective f)

include hcover

/-- **The Cartan invariants vanish between different blocks**: `[P j : S i] = 0` unless the simple
modules `S i` and `S j` lie in the same block. -/
theorem cartanMatrix_apply_eq_zero_of_block_ne {i j : I}
    (hij : IsSimpleModule.block O k G (S i) ≠ IsSimpleModule.block O k G (S j)) :
    cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j = 0 := by
  have := IsSimpleModule.nontrivial k[G] (S j)
  obtain ⟨f, hf⟩ := hcover j
  have : Module.Finite k[G] (P j).obj := (finiteProjectiveModules_iff.mp (P j).property).1
  rw [cartanMatrix_apply, Nat.cast_eq_zero]
  by_contra h
  exact hij <| ((hind j).block_eq_of_jordanHolderMultiplicity_ne_zero _ h).symm.trans <|
    (hind j).block_eq_of_ne_zero _ (LinearMap.ne_zero_of_surjective hf)

/-- **The Cartan matrix is block diagonal** for the partition of the simple modules by the blocks of
`O[G]`: it is the block diagonal matrix, indexed by the block idempotents `b`, of its square blocks
at the simple modules in `b`. -/
theorem reindex_blockDiagonal'_cartanMatrix
    [DecidableEq {b : Subalgebra.center O O[G] // IsBlockIdempotent b}] :
    Matrix.reindex (Equiv.sigmaFiberEquiv fun i ↦ IsSimpleModule.block O k G (S i))
        (Equiv.sigmaFiberEquiv fun i ↦ IsSimpleModule.block O k G (S i))
        (Matrix.blockDiagonal' fun b ↦
          (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).toSquareBlock
            (fun i ↦ IsSimpleModule.block O k G (S i)) b) =
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive :=
  Matrix.reindex_blockDiagonal'_toBlock_eq_iff.2 fun _ _ ↦
    cartanMatrix_apply_eq_zero_of_block_ne O P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
      hcover

end TauCeti
