/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Hom
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Cartan.Nonsingular
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Module.Equiv.Finrank
import TauCeti.RepresentationTheory.AsModule.Projective.BaseChange
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.CharacterTable.BlockRepresentation
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.ProjectiveCover
import TauCeti.RepresentationTheory.GroupAlgebra.ProjectiveLift
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Semisimple
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.PadicInt
import TauCeti.RingTheory.WittVector.ResidueField
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The Cartan matrix of a finite group algebra is positive definite

Let `k` be a field and `G` a finite group. For finitely generated projective `k[G]`-modules `P i`,
the matrix of the dimensions `dim_k Hom(P i, P j)` is `Mᵀ M` for a matrix `M` of natural numbers
whose rows are indexed by the conjugacy classes of `G`. In particular it is symmetric:
`dim_k Hom(P, Q) = dim_k Hom(Q, P)` for projective `P` and `Q`, although this fails for arbitrary
modules over `k[G]`.

When the `P i` are the indecomposable projective modules, each once up to isomorphism, this matrix
is the Cartan matrix `C` with row `i` multiplied by `dim_k End(S i)`. As `C` is nonsingular
(`TauCeti.det_cartanMatrix_ne_zero`), the matrix is positive definite. If every simple module has
endomorphism ring `k`, for instance if `k` is algebraically closed, then `C` itself is symmetric and
positive definite.

These statements need no `p`-modular system, and no hypothesis that `k` splits `G` except for the
last one. The symmetry of `C` itself does need it: in general only `diagonal (dim_k End(S i)) * C`
is symmetric. For instance `𝔽₂[A₄]` has two simple modules, the trivial one and a module of
dimension `2` with endomorphism ring `𝔽₄`, and its Cartan matrix is `[[2,2],[1,3]]`.

## Proof

If `k` has characteristic zero, extend scalars to an algebraic closure and decompose the semisimple
modules `P i` into irreducibles. If `k` has characteristic `p`, extend scalars to the residue field
`F` of the ring of Witt vectors `O` of an algebraic closure of `k`. The modules `F ⊗ P i` lift to
projective `O[G]`-modules, and the dimension of `Hom` between two of these is the same over `F` as
over an algebraic closure `K` of the fraction field of `O`. So it is computed over the semisimple
algebra `K[G]`, and the entries of `M` are the multiplicities of the irreducible characters in the
characters of the projective lifts.

If `k` is the residue field of a complete discrete valuation ring `O`, and both `k` and a field `K`
over `O` in which `|G|` is invertible split `G`, then
`TauCeti.cartanMatrix_eq_transpose_mul_decompositionMatrix` gives `C = Dᵀ D` for the decomposition
matrix `D`.

## Main results

* `Representation.exists_finrank_intertwiningMap_eq_sum_mul_of_projective`,
  `TauCeti.exists_finrank_linearMap_eq_sum_mul_of_projective`: `dim_k Hom(P i, P j)` is the
  `(i, j)` entry of `Mᵀ M`.
* `Representation.finrank_intertwiningMap_comm_of_projective`,
  `TauCeti.finrank_linearMap_comm_of_projective`: `dim_k Hom(P, Q) = dim_k Hom(Q, P)`.
* `TauCeti.posDef_finrank_linearMap_projective`: the matrix of the `dim_k Hom(P i, P j)` is
  positive definite.
* `TauCeti.posDef_diagonal_finrank_end_mul_cartanMatrix`: so is `diagonal (dim_k End(S i)) * C`.
* `TauCeti.isSymm_cartanMatrix`, `TauCeti.posDef_cartanMatrix`: the Cartan matrix is symmetric and
  positive definite if `End(S i) = k` for every `i`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Theorem 9.5.4 and Corollary 9.5.6.
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), Part III.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra TensorProduct Matrix ModuleCat.Algebra

universe u v

/-! ### Dimensions of Hom spaces between projective representations -/

namespace Representation

open IsLocalRing (ResidueField)

section AlgClosed

variable {K G : Type u} [Field K] [IsAlgClosed K] [Group G] [NeZero (Nat.card G : K)]
  [Fintype (ConjClasses G)]

/-- Over an algebraically closed field in which `|G|` is invertible, the dimensions of the spaces of
intertwining maps are sums of products of multiplicities of the irreducible representations. -/
private theorem exists_finrank_intertwiningMap_eq_sum_mul_of_isAlgClosed {ι : Type*}
    {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] (ρ : ∀ i, Representation K G (V i)) :
    ∃ M : Matrix (ConjClasses G) ι ℕ, ∀ i j,
      Module.finrank K (IntertwiningMap (ρ i) (ρ j)) = ∑ c, M c i * M c j := by
  have : Finite G := TauCeti.finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : K))
  obtain ⟨d, σ, hirr, hσ, -⟩ := TauCeti.exists_irreducible_family_conjClasses K G
  let _ : Invertible (Nat.card G : K) := invertibleOfNonzero (NeZero.ne _)
  refine ⟨fun c i ↦ Module.finrank K (IntertwiningMap (ρ i) (σ c)), fun i j ↦
    finrank_intertwiningMap_eq_sum_mul σ hσ (fun V' _ _ _ σ' _ ↦
      TauCeti.ClassFunction.exists_nonempty_equiv σ hσ rfl σ') (fun c ↦ ?_) (ρ i) (ρ j)⟩
  exact (IntertwiningMap.equivLinearMapAsModule (σ c) (σ c)).finrank_eq.symm.trans
    (IsIrreducible.finrank_intertwiningMap_self (σ c))

end AlgClosed

variable {k G : Type u} [Field k] [Group G] [Finite G] [Fintype (ConjClasses G)]

/-- `Representation.exists_finrank_intertwiningMap_eq_sum_mul_of_projective` for representations in
the universe of `k` and `G`. -/
private theorem exists_finrank_intertwiningMap_eq_sum_mul_of_projective_aux {ι : Type*}
    {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, Module.Projective k[G] (ρ i).asModule] :
    ∃ M : Matrix (ConjClasses G) ι ℕ, ∀ i j,
      Module.finrank k (IntertwiningMap (ρ i) (ρ j)) = ∑ c, M c i * M c j := by
  have hfin (i : ι) : Module.Finite k[G] (ρ i).asModule := .of_restrictScalars_finite k _ _
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · -- In characteristic `p`, lift to the Witt vectors `O` of an algebraic closure of `k`.
    have : Fact p.Prime := ⟨hprime⟩
    have : CharP (AlgebraicClosure k) p :=
      charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
    let O := WittVector p (AlgebraicClosure k)
    let F := ResidueField O
    let _ : Algebra k F :=
      ((WittVector.residueFieldEquiv p (AlgebraicClosure k)).symm.toRingHom.comp
        (algebraMap k (AlgebraicClosure k))).toAlgebra
    let K := AlgebraicClosure (FractionRing O)
    have hOK : Function.Injective (algebraMap O K) := by
      rw [IsScalarTower.algebraMap_eq O (FractionRing O) K]
      exact (algebraMap (FractionRing O) K).injective.comp (IsFractionRing.injective O _)
    have : CharZero K := charZero_of_injective_algebraMap hOK
    have : FaithfulSMul O K := (faithfulSMul_iff_algebraMap_injective O K).mpr hOK
    have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    choose n X ξ hfree hfinite hproj e using fun i ↦
      TauCeti.exists_representation_projective_nonempty_equiv_baseChange_ofModule' (O := O) (G := G)
        (baseChange F (ρ i)).asModule
    let e' (i : ι) : (baseChange F (ξ i)).Equiv (baseChange F (ρ i)) :=
      TauCeti.Representation.equivOfAsModuleLinearEquiv
        ((TauCeti.Representation.asModuleLinearEquivOfEquiv (e i).some).trans
          (TauCeti.Representation.ofModule'AsModuleEquiv (k := F) (G := G) _))
    obtain ⟨M, hM⟩ := exists_finrank_intertwiningMap_eq_sum_mul_of_isAlgClosed
      fun i ↦ baseChange K (ξ i)
    refine ⟨M, fun i j ↦ ?_⟩
    rw [← hM, ← finrank_intertwiningMap_baseChange_eq_of_projective F K (ξ i) (ξ j),
      ((e' i).intertwiningMapCongr (e' j)).finrank_eq,
      finrank_intertwiningMap_baseChange (L := F) (ρ i) (ρ j)]
  · -- In characteristic zero, extend scalars to an algebraic closure.
    have : CharZero k := CharP.charP_to_charZero k
    let K := AlgebraicClosure k
    have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨M, hM⟩ := exists_finrank_intertwiningMap_eq_sum_mul_of_isAlgClosed
      fun i ↦ baseChange K (ρ i)
    exact ⟨M, fun i j ↦ by rw [← hM, finrank_intertwiningMap_baseChange]⟩

end Representation

namespace TauCeti

/-! ### Dimensions of Hom spaces between projective modules -/

section Hom

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- `TauCeti.exists_finrank_linearMap_eq_sum_mul_of_projective` for modules in the universe of `k`
and `G`. -/
private theorem exists_finrank_linearMap_eq_sum_mul_of_projective_aux [Fintype (ConjClasses G)]
    {ι : Type*} (P : ι → Type u) [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)]
    [∀ i, Module k[G] (P i)]
    [∀ i, IsScalarTower k k[G] (P i)] [∀ i, Module.Finite k[G] (P i)]
    [∀ i, Module.Projective k[G] (P i)] :
    ∃ M : Matrix (ConjClasses G) ι ℕ, ∀ i j,
      Module.finrank k (P i →ₗ[k[G]] P j) = ∑ c, M c i * M c j := by
  have (i : ι) : FiniteDimensional k (P i) := Module.Finite.trans k[G] (P i)
  let ρ (i : ι) := _root_.Representation.ofModule' (k := k) (G := G) (P i)
  let e (i : ι) : (ρ i).asModule ≃ₗ[k[G]] P i := Representation.ofModule'AsModuleEquiv (P i)
  have (i : ι) : Module.Projective k[G] (ρ i).asModule := .of_equiv (e i).symm
  obtain ⟨M, hM⟩ :=
    _root_.Representation.exists_finrank_intertwiningMap_eq_sum_mul_of_projective_aux ρ
  refine ⟨M, fun i j ↦ ?_⟩
  rw [← hM, (_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq,
    LinearEquiv.finrank_linearMap_congr k (e i) (e j)]

/-- `TauCeti.finrank_linearMap_comm_of_projective` for modules in the universe of `k` and `G`. -/
private theorem finrank_linearMap_comm_of_projective_aux (P Q : Type u) [AddCommGroup P]
    [Module k P] [Module k[G] P] [IsScalarTower k k[G] P] [Module.Finite k[G] P]
    [Module.Projective k[G] P]
    [AddCommGroup Q] [Module k Q] [Module k[G] Q] [IsScalarTower k k[G] Q] [Module.Finite k[G] Q]
    [Module.Projective k[G] Q] :
    Module.finrank k (P →ₗ[k[G]] Q) = Module.finrank k (Q →ₗ[k[G]] P) := by
  let _ := Fintype.ofFinite (ConjClasses G)
  -- Apply the previous theorem to the family of all finitely generated projective modules.
  let I := {X : ModuleCat.{u} k[G] // Module.Finite k[G] X ∧ Module.Projective k[G] X}
  have (X : I) : Module.Finite k[G] X.val := X.property.1
  have (X : I) : Module.Projective k[G] X.val := X.property.2
  obtain ⟨M, hM⟩ := exists_finrank_linearMap_eq_sum_mul_of_projective_aux (k := k) (G := G)
    fun X : I ↦ X.val
  have hPQ := hM ⟨ModuleCat.of k[G] P, ‹_›, ‹_›⟩ ⟨ModuleCat.of k[G] Q, ‹_›, ‹_›⟩
  have hQP := hM ⟨ModuleCat.of k[G] Q, ‹_›, ‹_›⟩ ⟨ModuleCat.of k[G] P, ‹_›, ‹_›⟩
  -- `hM` uses the `k`-module structures that `ModuleCat` derives from the `k[G]`-actions, while the
  -- statement uses the given ones.
  obtain rfl : ‹Module k P› = ModuleCat.moduleOfAlgebraModule (ModuleCat.of k[G] P) :=
    (ModuleCat.moduleOfAlgebraModule_of P).symm
  obtain rfl : ‹Module k Q› = ModuleCat.moduleOfAlgebraModule (ModuleCat.of k[G] Q) :=
    (ModuleCat.moduleOfAlgebraModule_of Q).symm
  exact hPQ.trans ((Finset.sum_congr rfl fun c _ ↦ mul_comm _ _).trans hQP.symm)

/-- **Dimensions of Hom spaces between projective modules.** Let `(P i)` be finitely generated
projective modules over `k[G]`, for a field `k` and a finite group `G`. There is a matrix `M` of
natural numbers, with rows indexed by the conjugacy classes of `G`, such that `dim_k Hom(P i, P j)`
is the `(i, j)` entry of `Mᵀ M`. -/
theorem exists_finrank_linearMap_eq_sum_mul_of_projective [Fintype (ConjClasses G)] {ι : Type*}
    (P : ι → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)] [∀ i, Module k[G] (P i)]
    [∀ i, IsScalarTower k k[G] (P i)] [∀ i, Module.Finite k[G] (P i)]
    [∀ i, Module.Projective k[G] (P i)] :
    ∃ M : Matrix (ConjClasses G) ι ℕ, ∀ i j,
      Module.finrank k (P i →ₗ[k[G]] P j) = ∑ c, M c i * M c j := by
  have (i : ι) := Module.Finite.small.{u} k[G] (P i)
  let e (i : ι) := Shrink.linearEquiv.{u} k[G] (P i)
  have (i : ι) := Module.Finite.equiv (e i).symm
  have (i : ι) : IsScalarTower k k[G] (Shrink.{u} (P i)) :=
    (equivShrink (P i)).symm.isScalarTower k k[G]
  obtain ⟨M, hM⟩ := exists_finrank_linearMap_eq_sum_mul_of_projective_aux (k := k) (G := G)
    fun i ↦ Shrink.{u} (P i)
  exact ⟨M, fun i j ↦ by rw [← hM, LinearEquiv.finrank_linearMap_congr k (e i) (e j)]⟩

/-- **The dimension of `Hom` between projective modules is symmetric**:
`dim_k Hom(P, Q) = dim_k Hom(Q, P)` for finitely generated projective modules over the group algebra
of a finite group over any field. This fails for arbitrary modules: over a
field of characteristic `3`, let `N` be the nonsplit extension of the trivial module of `S₃` by the
sign module, with the trivial module as quotient. Then `Hom(N, k)` has dimension `1` but
`Hom(k, N) = 0`. -/
theorem finrank_linearMap_comm_of_projective (P Q : Type*) [AddCommGroup P] [Module k P]
    [Module k[G] P] [IsScalarTower k k[G] P] [Module.Finite k[G] P] [Module.Projective k[G] P]
    [AddCommGroup Q] [Module k Q] [Module k[G] Q] [IsScalarTower k k[G] Q] [Module.Finite k[G] Q]
    [Module.Projective k[G] Q] :
    Module.finrank k (P →ₗ[k[G]] Q) = Module.finrank k (Q →ₗ[k[G]] P) := by
  have := Module.Finite.small.{u} k[G] P
  have := Module.Finite.small.{u} k[G] Q
  let e := Shrink.linearEquiv.{u} k[G] P
  let f := Shrink.linearEquiv.{u} k[G] Q
  have := Module.Finite.equiv e.symm
  have := Module.Finite.equiv f.symm
  have : IsScalarTower k k[G] (Shrink.{u} P) :=
    (equivShrink P).symm.isScalarTower k k[G]
  have : IsScalarTower k k[G] (Shrink.{u} Q) :=
    (equivShrink Q).symm.isScalarTower k k[G]
  rw [← LinearEquiv.finrank_linearMap_congr k e f,
    ← LinearEquiv.finrank_linearMap_congr k f e,
    finrank_linearMap_comm_of_projective_aux]

/-- **Dimensions of Hom spaces between projective representations.** Let `k` be a field, `G` a
finite group and `(ρ i)` finite-dimensional representations of `G` over `k`, projective over `k[G]`.
There is a matrix `M` of natural numbers, with rows indexed by the conjugacy classes of `G`, such
that `dim_k Hom_G(ρ i, ρ j)` is the `(i, j)` entry of `Mᵀ M`. -/
theorem _root_.Representation.exists_finrank_intertwiningMap_eq_sum_mul_of_projective
    [Fintype (ConjClasses G)] {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, _root_.Representation k G (V i)) [∀ i, Module.Projective k[G] (ρ i).asModule] :
    ∃ M : Matrix (ConjClasses G) ι ℕ, ∀ i j,
      Module.finrank k (_root_.Representation.IntertwiningMap (ρ i) (ρ j)) =
        ∑ c, M c i * M c j := by
  have (i : ι) : Module.Finite k[G] (ρ i).asModule := .of_restrictScalars_finite k _ _
  obtain ⟨M, hM⟩ := exists_finrank_linearMap_eq_sum_mul_of_projective (k := k) (G := G)
    fun i ↦ (ρ i).asModule
  exact ⟨M, fun i j ↦ by
    rw [← hM, (_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq]⟩

/-- **The dimension of the space of intertwining maps between projective representations is
symmetric**: `dim_k Hom_G(ρ, σ) = dim_k Hom_G(σ, ρ)` for finite-dimensional representations of a
finite group over any field that are projective over `k[G]`. This is
`TauCeti.finrank_linearMap_comm_of_projective` for representations. -/
theorem _root_.Representation.finrank_intertwiningMap_comm_of_projective {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (ρ : _root_.Representation k G V) (σ : _root_.Representation k G W)
    [Module.Projective k[G] ρ.asModule] [Module.Projective k[G] σ.asModule] :
    Module.finrank k (_root_.Representation.IntertwiningMap ρ σ) =
      Module.finrank k (_root_.Representation.IntertwiningMap σ ρ) := by
  have : Module.Finite k[G] ρ.asModule := .of_restrictScalars_finite k _ _
  have : Module.Finite k[G] σ.asModule := .of_restrictScalars_finite k _ _
  rw [(_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq,
    (_root_.Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq,
    finrank_linearMap_comm_of_projective]

end Hom

/-! ### Positive definiteness -/

section Cartan

variable {k G : Type u} [Field k] [Group G] [Finite G] {I : Type v}
variable (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
variable (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
variable (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
variable (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
variable (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
variable (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
variable (hSexhaustive : IsExhaustiveSimpleFamily S)
variable {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))

section Hom

variable [Finite I]

include hSnoniso hSexhaustive hf in
/-- **The matrix of the dimensions of `Hom` between the indecomposable projective modules is
positive definite.** Let `(P i)` be the indecomposable projective modules over `k[G]`, for any field
`k` and finite group `G`, given as the projective covers of the simple modules `(S i)`, each once up
to isomorphism. Then the matrix
with entries `dim_k Hom(P i, P j)` is positive definite. -/
theorem posDef_finrank_linearMap_projective :
    (Matrix.of fun i j ↦ (Module.finrank k ((P i).obj →ₗ[k[G]] (P j).obj) : ℤ)).PosDef := by
  classical
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite (ConjClasses G)
  have : IsArtinianRing k[G] := .of_finite k _
  have hind (i : I) : IsIndecomposableModule k[G] (P i).obj := (hf i).isIndecomposableModule
  have hPnoniso := pairwise_isEmpty_linearEquiv_of_isProjectiveCover hSnoniso hf
  have hPexhaustive :=
    isExhaustiveIndecomposableProjectiveFamily_of_isProjectiveCover hSexhaustive hf
  have hP (i : I) := finiteProjectiveModules_iff.mp (P i).property
  have (i : I) : Module.Finite k[G] (P i).obj := (hP i).1
  have (i : I) : Module.Projective k[G] (P i).obj := (hP i).2
  obtain ⟨M, hM⟩ := exists_finrank_linearMap_eq_sum_mul_of_projective (k := k) (G := G)
    fun i ↦ ((P i).obj : Type u)
  let N : Matrix (ConjClasses G) I ℤ := M.map (↑)
  have hN : Matrix.of (fun i j ↦ (Module.finrank k ((P i).obj →ₗ[k[G]] (P j).obj) : ℤ)) =
      Nᵀ * N := by
    ext i j
    simp [N, hM, Matrix.mul_apply]
  -- The determinant is the Cartan determinant times the product of the `dim_k End(S i)`.
  have hdet : (Nᵀ * N).det ≠ 0 := by
    rw [← hN, ← diagonal_finrank_end_mul_cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso
      hSexhaustive k hf, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      (det_cartanMatrix_ne_zero P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive)
    have : Module.Finite k (S i) := .trans k[G] (S i)
    exact Nat.cast_ne_zero.mpr (finrank_end_pos (k := k) (A := k[G]) (S := S i)).ne'
  rw [hN, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  refine .conjTranspose_mul_self N fun x y hxy ↦ sub_eq_zero.mp ?_
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero.mpr hxy, Matrix.mulVec_zero]

end Hom

variable [Fintype I]

include hf in
/-- **The Cartan matrix becomes positive definite after scaling its rows.** For any field `k` and
finite group `G`, multiplying row `i` of the Cartan matrix of `k[G]` by `dim_k End(S i)` gives a
symmetric positive definite matrix. Here `P i` is a projective cover of `S i`. -/
theorem posDef_diagonal_finrank_end_mul_cartanMatrix [DecidableEq I] :
    (Matrix.diagonal (fun i ↦ (Module.finrank k (Module.End k[G] (S i)) : ℤ)) *
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).PosDef := by
  rw [diagonal_finrank_end_mul_cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
    k hf]
  exact posDef_finrank_linearMap_projective P S hSnoniso hSexhaustive hf

variable (hend : ∀ i, Module.finrank k (Module.End k[G] (S i)) = 1)

include hf hend in
/-- **The Cartan matrix of a finite group algebra is positive definite** (Webb, Corollary 9.5.6).
Let `k` be a field and `G` a finite group, and suppose that every simple `k[G]`-module has
endomorphism ring `k`, for instance that `k` is algebraically closed. Then the Cartan matrix of
`k[G]` is positive definite. Here `P i` is a projective cover of `S i`. -/
theorem posDef_cartanMatrix :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).PosDef := by
  rw [cartanMatrix_eq_finrank_linearMap P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive k hf
    hend]
  exact posDef_finrank_linearMap_projective P S hSnoniso hSexhaustive hf

include hf hend in
/-- **The Cartan matrix of a finite group algebra is symmetric** (Webb, Corollary 9.5.6), if every
simple `k[G]`-module has endomorphism ring `k`: the multiplicity of `S i` in `P j` equals that of
`S j` in `P i`. -/
theorem isSymm_cartanMatrix :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf
    hend).isHermitian

end Cartan

end TauCeti
