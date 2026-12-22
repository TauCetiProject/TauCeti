/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.TensorProduct.Basic
-- `Algebra.TensorProduct.piRight` and `TauCeti.Algebra.matrixBaseChangeAlgEquiv` appear in the
-- exposed body of `TauCeti.SplitWedderburnAlgebraPresentation.baseChange`.
public import Mathlib.RingTheory.TensorProduct.Pi
public import TauCeti.Algebra.Matrix.BaseChange
public import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.SimpleModule.Basic
import TauCeti.RingTheory.SimpleRing.Pi
import TauCeti.RingTheory.Semisimple.IsotypicEnd
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing

/-!
# Split Wedderburn presentations and scalar endomorphisms

A semisimple algebra is a product of matrix algebras over the opposites of the
endomorphism algebras of its simple left ideals. If each such endomorphism algebra
is one-dimensional over the base field, each coefficient algebra is the base field.
This gives a split presentation without assuming that the base is algebraically closed.

Only simple left ideals need to be tested: over a semisimple ring every simple
module is isomorphic to a simple left ideal. No separate finite-dimensionality
assumption is needed for this criterion.

Conversely, a split presentation makes the endomorphism algebra of every simple
left ideal isomorphic to the base field. Thus scalar endomorphisms characterize
split semisimple algebras over arbitrary fields, including nonclosed fields and
positive characteristic. A central element of a split algebra is a scalar matrix in every
factor (`TauCeti.SplitWedderburnAlgebraPresentation.exists_equiv_apply_eq_scalar`).

Splitting passes to field extensions of the base
(`TauCeti.SplitWedderburnAlgebraPresentation.baseChange`). A split presentation of the quotient of
an algebra by its Jacobson radical makes the endomorphism algebra of every simple module of the
algebra one-dimensional (`TauCeti.SplitWedderburnAlgebraPresentation.finrank_end_eq_one`), since
the radical acts as zero on simple modules.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, §3.
* Mathlib's `IsSemisimpleRing.exists_algEquiv_pi_matrix_end_mulOpposite` supplies
  the endomorphism-algebra presentation used here.
-/

public section

namespace IsSemisimpleRing

variable (k A : Type*) [Field k] [Ring A] [Algebra k A] [IsSemisimpleRing A]

/-- A semisimple algebra admits a split Wedderburn presentation if the endomorphism
algebra of each simple left ideal has dimension one over the base field. -/
theorem nonempty_splitWedderburnAlgebraPresentation_of_finrank_end_eq_one
    (h : ∀ S : Ideal A, IsSimpleModule A S → Module.finrank k (Module.End A S) = 1) :
    Nonempty (TauCeti.SplitWedderburnAlgebraPresentation k A) := by
  classical
  obtain ⟨n, S, d, hS, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_end_mulOpposite k A
  let (i : Fin n) : IsSimpleModule A (S i) := hS i
  let (i : Fin n) : NeZero (d i) := hd i
  have hcoeff (i : Fin n) : Nonempty (k ≃ₐ[k] Module.End A (S i)) :=
    Module.nonempty_algEquiv_iff_finrank_eq_one.mpr (h (S i) (hS i))
  let f (i : Fin n) : (Module.End A (S i))ᵐᵒᵖ ≃ₐ[k] k :=
    (AlgEquiv.op (hcoeff i).some.symm).trans (AlgEquiv.toOpposite k k).symm
  exact ⟨{
    blockCount := n
    degree := d
    equiv := e.trans (AlgEquiv.piCongrRight fun i ↦ AlgEquiv.mapMatrix (f i)) }⟩

end IsSemisimpleRing

namespace TauCeti.SplitWedderburnAlgebraPresentation

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- In a split semisimple algebra, every simple left ideal has endomorphism algebra
isomorphic to the base field. -/
theorem nonempty_end_algEquiv_self (P : SplitWedderburnAlgebraPresentation k A)
    (S : Ideal A) [IsSimpleModule A S] : Nonempty (Module.End A S ≃ₐ[k] k) := by
  classical
  have : IsSemisimpleRing A := P.equiv.symm.toRingEquiv.isSemisimpleRing
  have hm : ∀ i, IsSimpleRing (Matrix (Fin (P.degree i)) (Fin (P.degree i)) k) :=
    fun i ↦ inferInstance
  have hs : ∀ c : isotypicComponents A A, IsSimpleRing (Module.End A c.val) :=
    fun c ↦ (IsIsotypic.isotypicComponents c.property).isSimpleRing_moduleEnd
  -- Compare the factors of End_A(A), retaining the base field through the opposite algebra.
  let E : (∀ c : isotypicComponents A A, Module.End A c.val) ≃ₐ[k]
      ∀ i, Matrix (Fin (P.degree i)) (Fin (P.degree i)) k :=
    (IsSemisimpleModule.endAlgEquiv k A A).symm.trans <|
      (AlgEquiv.moduleEndSelf k).symm.trans <|
        (AlgEquiv.op P.equiv).trans <|
          (AlgEquiv.piMulOpposite _ _).trans <|
            AlgEquiv.piCongrRight fun _ ↦ AlgEquiv.mopMatrix.symm.trans <|
              AlgEquiv.mapMatrix (AlgEquiv.toOpposite k k).symm
  obtain ⟨σ, hσ⟩ := E.exists_equiv_factors
  -- The S-isotypic component is a nonzero finite power of S. Matrix-algebra uniqueness
  -- therefore recovers End_A(S) from its matched split block.
  let c : isotypicComponents A A := ⟨isotypicComponent A A S, S, inferInstance, rfl⟩
  have : Nontrivial (isotypicComponent A A S) :=
    Submodule.nontrivial_iff_ne_bot.mpr (bot_lt_isotypicComponent S).ne'
  obtain ⟨n, ⟨e⟩⟩ := (IsIsotypicOfType.isotypicComponent A A S).linearEquiv_fun
  have : NeZero n := ⟨fun hn ↦ by
    subst n
    exact not_subsingleton (isotypicComponent A A S) e.subsingleton⟩
  obtain ⟨f, -⟩ := hσ c
  exact nonempty_algEquiv_of_algEquiv_matrix
    ((e.conjAlgEquiv k).trans (endVecAlgEquivMatrixEnd (Fin n) k A S)) f

/-- **Central elements act by scalars.** In an algebra with a split Wedderburn presentation
`A ≃ ∏ᵢ Mₙᵢ(k)`, an element commuting with every element of `A` is a scalar matrix in every
factor. -/
theorem exists_equiv_apply_eq_scalar (P : SplitWedderburnAlgebraPresentation k A) {x : A}
    (hx : ∀ y : A, Commute x y) :
    ∃ c : Fin P.blockCount → k, ∀ i, P.equiv x i = Matrix.scalar (Fin (P.degree i)) (c i) := by
  classical
  have h (i : Fin P.blockCount) : P.equiv x i ∈ Set.range (Matrix.scalar (Fin (P.degree i))) := by
    refine Matrix.mem_range_scalar_of_commute_single fun a b _ ↦ ?_
    have hc := congrFun ((hx (P.equiv.symm (Pi.single i (Matrix.single a b 1)))).map P.equiv).eq i
    simp only [Pi.mul_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same] at hc
    exact hc.symm
  choose c hc using h
  exact ⟨c, fun i ↦ (hc i).symm⟩

end TauCeti.SplitWedderburnAlgebraPresentation

namespace IsSemisimpleRing

variable (k A : Type*) [Field k] [Ring A] [Algebra k A] [IsSemisimpleRing A]

/-- A semisimple algebra is split exactly when every simple left ideal has a
one-dimensional endomorphism algebra over the base field. -/
theorem nonempty_splitWedderburnAlgebraPresentation_iff_finrank_end_eq_one :
    Nonempty (TauCeti.SplitWedderburnAlgebraPresentation k A) ↔
      ∀ S : Ideal A, IsSimpleModule A S → Module.finrank k (Module.End A S) = 1 := by
  refine ⟨?_, nonempty_splitWedderburnAlgebraPresentation_of_finrank_end_eq_one k A⟩
  rintro ⟨P⟩ S hS
  have : IsSimpleModule A S := hS
  obtain ⟨e⟩ := P.nonempty_end_algEquiv_self S
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]

end IsSemisimpleRing

namespace TauCeti.SplitWedderburnAlgebraPresentation

open scoped TensorProduct

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- **Splitting passes to field extensions.** A split presentation `A ≃ ∏ᵢ Mₙᵢ(k)` of a
`k`-algebra gives the split presentation `L ⊗[k] A ≃ ∏ᵢ Mₙᵢ(L)` of its scalar extension to a
field `L` over `k`, with the same number of blocks and the same degrees
(`TauCeti.SplitWedderburnAlgebraPresentation.baseChange_blockCount`,
`TauCeti.SplitWedderburnAlgebraPresentation.baseChange_degree`); each block is extended entrywise
(`TauCeti.SplitWedderburnAlgebraPresentation.baseChange_equiv_tmul`).

The body is exposed so that the block count and degrees of the base change are definitionally
those of `P` in every module: the dependent fields `degree` and `equiv` are indexed by
`Fin blockCount`, so stating `baseChange_degree`, or reusing `P.degree` for a presentation built
from `P.baseChange L`, needs this definitional equality. -/
@[expose] noncomputable def baseChange (L : Type*) [Field L] [Algebra k L]
    (P : SplitWedderburnAlgebraPresentation k A) :
    SplitWedderburnAlgebraPresentation L (L ⊗[k] A) where
  blockCount := P.blockCount
  degree := P.degree
  equiv := (Algebra.TensorProduct.congr AlgEquiv.refl P.equiv).trans <|
    (Algebra.TensorProduct.piRight k L L _).trans <| AlgEquiv.piCongrRight fun i ↦
      TauCeti.Algebra.matrixBaseChangeAlgEquiv k L (Fin (P.degree i))

section BaseChange

variable (L : Type*) [Field L] [Algebra k L] (P : SplitWedderburnAlgebraPresentation k A)

/-- The base change has the same number of blocks. -/
@[simp]
theorem baseChange_blockCount : (P.baseChange L).blockCount = P.blockCount :=
  (rfl)

/-- The base change has the same block degrees. -/
@[simp]
theorem baseChange_degree : (P.baseChange L).degree = P.degree :=
  (rfl)

/-- The base change extends each block entrywise: `l ⊗ a` goes to `l` times the image of the
`i`-th block of `a` under `k → L`. -/
@[simp]
theorem baseChange_equiv_tmul (l : L) (a : A) (i : Fin P.blockCount) :
    (P.baseChange L).equiv (l ⊗ₜ a) i = l • (P.equiv a i).map (algebraMap k L) := by
  -- The first two steps of `baseChange` send `l ⊗ₜ a` to `fun i ↦ l ⊗ₜ P.equiv a i` by
  -- definition; `rw` cannot see through them, since the coercion of `(P.baseChange L).equiv` is
  -- typed by the block count of `P.baseChange L` rather than that of `P`.
  exact TauCeti.Algebra.matrixBaseChangeAlgEquiv_tmul k L _ l (P.equiv a i)

end BaseChange

/-- **Simple modules of an algebra whose radical quotient is split.** If the quotient of `A` by
its Jacobson radical is a product of matrix algebras over `k`, then every simple `A`-module has a
one-dimensional space of `A`-linear endomorphisms. -/
theorem finrank_end_eq_one (P : SplitWedderburnAlgebraPresentation k (A ⧸ Ring.jacobson A))
    (M : Type*) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [IsSimpleModule A M] : Module.finrank k (Module.End A M) = 1 := by
  -- The radical acts as zero on `M`, so `M` is a simple module over the quotient.
  have hM : Module.IsTorsionBySet A M (Ring.jacobson A : Set A) :=
    (Module.isTorsionBySet_iff_subset_annihilator A M).2
      (IsSemisimpleModule.jacobson_le_annihilator A M)
  let _ : Module (A ⧸ Ring.jacobson A) M := hM.module
  have : IsScalarTower k (A ⧸ Ring.jacobson A) M := hM.isScalarTower
  have : IsSimpleModule (A ⧸ Ring.jacobson A) M :=
    isSimpleModule_iff_of_isScalarTower_quotient (I := Ring.jacobson A) |>.1 inferInstance
  have : IsSemisimpleRing (A ⧸ Ring.jacobson A) := P.equiv.symm.toRingEquiv.isSemisimpleRing
  obtain ⟨S, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule
    (A ⧸ Ring.jacobson A) M
  have : IsSimpleModule (A ⧸ Ring.jacobson A) S := .congr e.symm
  -- `A`-linear endomorphisms and endomorphisms over the quotient agree.
  let E : Module.End A M ≃ₗ[k] Module.End (A ⧸ Ring.jacobson A) M :=
    { (Ring.jacobson A).linearMapEquivLinearMapQuotient M M with
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  rw [E.finrank_eq, (e.conjAlgEquiv k).toLinearEquiv.finrank_eq]
  exact (IsSemisimpleRing.nonempty_splitWedderburnAlgebraPresentation_iff_finrank_end_eq_one
    k (A ⧸ Ring.jacobson A)).mp ⟨P⟩ S inferInstance

end TauCeti.SplitWedderburnAlgebraPresentation
