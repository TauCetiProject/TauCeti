/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.IndecomposableModule
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.RepresentationTheory.AsModule.Indecomposable
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Reciprocity
import TauCeti.RingTheory.CompositionSeries.Annihilator

/-!
# Block diagonal form of the decomposition matrix

Let `O` be a local domain with residue field `k` and `G` a finite group. Take representations `ρ c`
of `G` on finitely generated `O`-modules `L c`, indecomposable over `O[G]`, and indecomposable
`k[G]`-modules `S i`, for instance the simple ones. The block of `L c` acts as the identity on
`k ⊗_O L c`, hence on its composition factors, so the decomposition number
`D c i = [k ⊗_O L c : S i]` vanishes unless `L c` and `S i` lie in the same block of `O[G]`
(`TauCeti.decompositionMatrix_apply_eq_zero_of_block_ne`). So the decomposition matrix `D` is block
diagonal, with diagonal blocks `D_B` indexed by the blocks `B` of `O[G]`, whose rows are the `L c`
in `B` and whose columns are the `S i` in `B`
(`TauCeti.reindex_blockDiagonal'_decompositionMatrix`).

If `L c` is a lattice whose extension to the fraction field `K` is irreducible with character `χ`,
then `L c` is indecomposable (`Representation.isIndecomposableModule_asModule_of_baseChange`) and
its block is the block `B` with `χ ∈ Irr(B)`. The vanishing then says that `d_{χφ} ≠ 0` implies that
`χ` and `φ` lie in the same block
(`TauCeti.character_mem_blockCharacters_iff_of_decompositionMatrix_ne_zero`).

It follows that `Dᵀ D` is block diagonal, with diagonal blocks `D_Bᵀ D_B`. When `K` and `k` split
`G`, Brauer reciprocity `C = Dᵀ D` holds, and the block of the Cartan matrix at `B` is `D_Bᵀ D_B`
(`TauCeti.toSquareBlock_cartanMatrix_eq_transpose_mul`). That `C` is block diagonal needs neither
splitting nor completeness: see
`TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Block`.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze (2024),
  Theorem 2.2, p. 10.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra Matrix

namespace TauCeti

universe u v w

section Block

variable {O : Type*} [CommRing O] [IsLocalRing O] {G : Type*} [Monoid G] {κ ι : Type*}
  {L : κ → Type*} [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)] [∀ c, Module.Finite O (L c)]
  (ρ : ∀ c, Representation O G (L c)) (S : ι → Type*) [∀ i, AddCommGroup (S i)]
  [∀ i, Module (IsLocalRing.ResidueField O)[G] (S i)]

variable [IsDomain O] [Finite G]

/-- **Decomposition numbers vanish between different blocks** (Martínez, Theorem 2.2): `D c i = 0`
unless the lattice `L c` and the `k[G]`-module `S i` lie in the same block of `O[G]`. -/
theorem decompositionMatrix_apply_eq_zero_of_block_ne {c : κ} {i : ι}
    (hc : IsIndecomposableModule O[G] (ρ c).asModule)
    (hi : IsIndecomposableModule (IsLocalRing.ResidueField O)[G] (S i))
    (hci : hc.block O ≠ hi.block O) : decompositionMatrix ρ S c i = 0 := by
  by_contra h
  rw [decompositionMatrix_apply, Nat.cast_eq_zero] at h
  exact hci (hi.block_eq_iff.2
    (smul_eq_self_of_jordanHolderMultiplicity_ne_zero h hc.block_smul_baseChange)).symm

variable (hρ : ∀ c, IsIndecomposableModule O[G] (ρ c).asModule)
  (hS : ∀ i, IsIndecomposableModule (IsLocalRing.ResidueField O)[G] (S i))

/-- **The decomposition matrix is block diagonal**: it is the block diagonal matrix, indexed by the
block idempotents `b` of `O[G]`, of its submatrices with rows the lattices in `b` and columns the
modules in `b`. -/
theorem reindex_blockDiagonal'_decompositionMatrix
    [DecidableEq {b : Subalgebra.center O O[G] // IsBlockIdempotent b}] :
    Matrix.reindex (Equiv.sigmaFiberEquiv fun c ↦ (hρ c).block O)
        (Equiv.sigmaFiberEquiv fun i ↦ (hS i).block O)
        (Matrix.blockDiagonal' fun b ↦ (decompositionMatrix ρ S).toBlock
          (fun c ↦ (hρ c).block O = b) fun i ↦ (hS i).block O = b) =
      decompositionMatrix ρ S :=
  Matrix.reindex_blockDiagonal'_toBlock_eq_iff.2 fun c i ↦
    decompositionMatrix_apply_eq_zero_of_block_ne ρ S (hρ c) (hS i)

variable [Fintype κ]

include hρ in
/-- **`Dᵀ D` vanishes between different blocks.** -/
theorem transpose_mul_decompositionMatrix_apply_eq_zero_of_block_ne {i j : ι}
    (hij : (hS i).block O ≠ (hS j).block O) :
    ((decompositionMatrix ρ S)ᵀ * decompositionMatrix ρ S) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : (hρ c).block O = (hS i).block O
  · rw [decompositionMatrix_apply_eq_zero_of_block_ne ρ S (hρ c) (hS j) fun h ↦
      hij (hc.symm.trans h), mul_zero]
  · rw [Matrix.transpose_apply, decompositionMatrix_apply_eq_zero_of_block_ne ρ S (hρ c) (hS i) hc,
      zero_mul]

/-- **The diagonal block of `Dᵀ D` at a block `b` is `D_bᵀ D_b`**, for `D_b` the diagonal block of
the decomposition matrix at `b`. -/
theorem toSquareBlock_transpose_mul_decompositionMatrix
    (b : {b : Subalgebra.center O O[G] // IsBlockIdempotent b})
    [Fintype {c // (hρ c).block O = b}] :
    ((decompositionMatrix ρ S)ᵀ * decompositionMatrix ρ S).toSquareBlock
        (fun i ↦ (hS i).block O) b =
      ((decompositionMatrix ρ S).toBlock (fun c ↦ (hρ c).block O = b)
          fun i ↦ (hS i).block O = b)ᵀ *
        (decompositionMatrix ρ S).toBlock (fun c ↦ (hρ c).block O = b)
          fun i ↦ (hS i).block O = b :=
  Matrix.toBlock_mul_of_mul_eq_zero _ _ _ (fun c ↦ (hρ c).block O = b) _ fun i c _ hi hc _ ↦ by
    rw [Matrix.transpose_apply,
      decompositionMatrix_apply_eq_zero_of_block_ne ρ S (hρ c) (hS i) fun h ↦
        hc (h.trans hi), zero_mul]

end Block

section Characters

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsDomain O] {K : Type*} [Field K] [CharZero K]
  [Algebra O K] [FaithfulSMul O K] {G : Type*} [Group G] [Finite G] {κ ι : Type*} {L : κ → Type*}
  [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)] [∀ c, Module.Finite O (L c)]
  [∀ c, Module.Free O (L c)] {ρ : ∀ c, Representation O G (L c)}

/-- A nonzero decomposition number identifies membership of the ordinary character in a block
with membership of the indecomposable residue-field module in that block. -/
theorem character_mem_blockCharacters_iff_block_eq_of_decompositionMatrix_ne_zero
    {S : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module (IsLocalRing.ResidueField O)[G] (S i)]
    {c : κ} {i : ι} [((ρ c).baseChange K).IsIrreducible]
    (h : decompositionMatrix ρ S c i ≠ 0)
    (hS : IsIndecomposableModule (IsLocalRing.ResidueField O)[G] (S i))
    {b : Subalgebra.center O O[G]} (hb : IsBlockIdempotent b) :
    ((ρ c).baseChange K).character ∈ blockCharacters K (b : O[G]) ↔ hS.block O = ⟨b, hb⟩ := by
  have hK := Representation.IsIrreducible.isIndecomposableModule_asModule
    (ρ := (ρ c).baseChange K) inferInstance
  have hL := Representation.isIndecomposableModule_asModule_of_baseChange hK
  have hLS : hL.block O = hS.block O :=
    not_imp_comm.1 (decompositionMatrix_apply_eq_zero_of_block_ne ρ S hL hS) h
  rw [hK.character_mem_blockCharacters_iff (b := ⟨b, hb⟩), hL.block_baseChange hK, hLS]

/-- **Linked characters lie in the same block** (Martínez, Theorem 2.2). Let `χ` be the character of
an irreducible representation over `K` with a lattice `L c`, and `φ` the class of a simple
`k[G]`-module `X i`. If the decomposition number `d_{χφ}` is not `0`, then `χ ∈ Irr(B)` exactly when
`φ ∈ IBr(B)`, for every block `B` of `O[G]`. -/
theorem character_mem_blockCharacters_iff_of_decompositionMatrix_ne_zero
    {X : ι → FDRep (IsLocalRing.ResidueField O) G} {c : κ} {i : ι} [Simple (X i)]
    [((ρ c).baseChange K).IsIrreducible]
    (h : decompositionMatrix ρ (fun i ↦ Representation.asModule (X i).ρ) c i ≠ 0)
    {b : Subalgebra.center O O[G]} (hb : IsBlockIdempotent b) :
    ((ρ c).baseChange K).character ∈ blockCharacters K (b : O[G]) ↔
      SimpleFDRepClasses.mk (X i) ∈ blockSimpleClasses (IsLocalRing.ResidueField O) (b : O[G]) := by
  have hX : IsIndecomposableModule (IsLocalRing.ResidueField O)[G]
      (Representation.asModule (X i).ρ) :=
    IsSimpleModule.isIndecomposableModule
  rw [hX.mk_mem_blockSimpleClasses_iff (b := ⟨b, hb⟩)]
  exact character_mem_blockCharacters_iff_block_eq_of_decompositionMatrix_ne_zero h hX hb

end Characters

section Cartan

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (K : Type u) [Field K] [Algebra O K]
  {G : Type u} [Group G] [Finite G] [NeZero (Nat.card G : K)]
  [IsArtinianRing (IsLocalRing.ResidueField O)[G]] {κ : Type v} [Finite κ] {L : κ → Type u}
  [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)] [∀ c, Module.Finite O (L c)]
  [∀ c, Module.Free O (L c)] (ρ : ∀ c, Representation O G (L c))
  [∀ c, (Representation.baseChange K (ρ c)).IsIrreducible]

open scoped ModuleCat.Algebra in
/-- **The Cartan matrix of a block is `D_Bᵀ D_B`.** Under the hypotheses of Brauer reciprocity
(`TauCeti.cartanMatrix_eq_transpose_mul_decompositionMatrix`), the square block of the Cartan matrix
at a block `b` of `O[G]` is `D_bᵀ D_b`, for `D_b` the submatrix of the decomposition matrix with
rows the ordinary irreducible representations in `b` and columns the simple modules in `b`. -/
theorem toSquareBlock_cartanMatrix_eq_transpose_mul
    (hρ : Pairwise fun c d ↦ IsEmpty
      ((Representation.baseChange K (ρ c)).Equiv (Representation.baseChange K (ρ d))))
    (hcomp : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (σ : Representation K G V), σ.IsIrreducible →
        ∃ c, Nonempty (σ.Equiv (Representation.baseChange K (ρ c))))
    (hendK : ∀ c, Module.finrank K
      (Module.End K[G] (Representation.baseChange K (ρ c)).asModule) = 1)
    {ι : Type w} [Fintype ι]
    (P : ι → (finiteProjectiveModules (IsLocalRing.ResidueField O)[G]).FullSubcategory)
    (S : ι → FGModuleCat.{u} (IsLocalRing.ResidueField O)[G])
    [∀ i, IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule (IsLocalRing.ResidueField O)[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦
      IsEmpty (↥(P i).obj ≃ₗ[(IsLocalRing.ResidueField O)[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦
      IsEmpty ((S i : Type u) ≃ₗ[(IsLocalRing.ResidueField O)[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (hcover : ∀ i, ∃ f : (P i).obj →ₗ[(IsLocalRing.ResidueField O)[G]] (S i : Type u),
      IsProjectiveCover f)
    (hendk : ∀ i, Module.finrank (IsLocalRing.ResidueField O)
      (Module.End (IsLocalRing.ResidueField O)[G] (S i)) = 1)
    (hL : ∀ c, IsIndecomposableModule O[G] (ρ c).asModule)
    (b : {b : Subalgebra.center O O[G] // IsBlockIdempotent b})
    [Fintype {c // (hL c).block O = b}] :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).toSquareBlock
        (fun i ↦ IsSimpleModule.block O (IsLocalRing.ResidueField O) G (S i)) b =
      ((decompositionMatrix ρ fun i ↦ S i).toBlock (fun c ↦ (hL c).block O = b)
          fun i ↦ IsSimpleModule.block O (IsLocalRing.ResidueField O) G (S i) = b)ᵀ *
        (decompositionMatrix ρ fun i ↦ S i).toBlock (fun c ↦ (hL c).block O = b)
          fun i ↦ IsSimpleModule.block O (IsLocalRing.ResidueField O) G (S i) = b := by
  have := Fintype.ofFinite κ
  rw [cartanMatrix_eq_transpose_mul_decompositionMatrix K ρ hρ hcomp hendK P S hind hPnoniso
    hPexhaustive hSnoniso hSexhaustive hcover hendk]
  exact toSquareBlock_transpose_mul_decompositionMatrix ρ (fun i ↦ S i) hL
    (fun _ ↦ IsSimpleModule.isIndecomposableModule) b

end Cartan

end TauCeti
