/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Semisimple.Wedderburn.Blocks
public import TauCeti.RingTheory.Semisimple.Wedderburn.Split
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.RingTheory.Jacobson.Semilocal
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.SimpleModule.Basic

/-!
# Simple modules of a ring with semisimple radical quotient

Every simple `R`-module is annihilated by the Jacobson radical `J` of `R`
(`IsSemisimpleModule.jacobson_le_annihilator`), so it is a simple `R ⧸ J`-module, and `R`-linear
and `R ⧸ J`-linear maps between `R ⧸ J`-modules agree. Hence, when `R ⧸ J` is semisimple and
presented as a product `∏_{i ∈ ι} B_i` of simple rings, the simple `R`-modules are, up to
isomorphism, exactly one simple left ideal of `R ⧸ J` for each factor
(`RingEquiv.exists_simpleSubmodule_of_pi` applied to `R ⧸ J`). If `R` is an algebra over a
field `k` and the `B_i` are matrix algebras over `k`, the endomorphisms of a simple `R`-module are
the scalars.

The comparison of simplicity and isomorphism over `R` and over `R ⧸ J` is
`TauCeti.isSimpleModule_iff_of_isScalarTower_quotient` and
`TauCeti.nonempty_linearEquiv_iff_of_isScalarTower_quotient`.

## Main results

* `RingEquiv.exists_simpleSubmodule_quotient_jacobson_of_pi`: a presentation
  `R ⧸ J ≃+* ∏_{i ∈ ι} B_i` by simple rings gives simple `R`-modules `S i`, one for each `i`,
  pairwise non-isomorphic, such that every simple `R`-module is isomorphic to one of them.
* `TauCeti.SplitWedderburnAlgebraPresentation.finrank_end_eq_one`: if the radical quotient of a
  `k`-algebra is a product of matrix algebras over `k`, every simple module of the algebra has a
  one-dimensional space of endomorphisms.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R]

/-- **The simple modules of a ring with semisimple radical quotient.** A presentation
`R ⧸ J ≃+* ∏_{i ∈ ι} B_i` by simple rings, `J` the Jacobson radical, gives simple left ideals
`S i` of `R ⧸ J`, simple as `R`-modules and pairwise non-isomorphic over `R`, such that every simple
`R`-module, in any universe, is isomorphic over `R` to one of them. -/
theorem _root_.RingEquiv.exists_simpleSubmodule_quotient_jacobson_of_pi
    [IsSemilocalRing R] {ι : Type*} {B : ι → Type*} [∀ i, Ring (B i)]
    [∀ i, IsSimpleRing (B i)] (e : (R ⧸ Ring.jacobson R) ≃+* ∀ i, B i) :
    ∃ S : ι → Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R),
      (∀ i, IsSimpleModule R (S i)) ∧
      (∀ i j, Nonempty (S i ≃ₗ[R] S j) → i = j) ∧
      ∀ (M : Type*) [AddCommGroup M] [Module R M] [IsSimpleModule R M],
        ∃ i, Nonempty (M ≃ₗ[R] S i) := by
  obtain ⟨S, hS, hinj, hcomp⟩ := e.exists_simpleSubmodule_of_pi
  refine ⟨S, fun i ↦ ?_, fun i j h ↦ ?_, fun M _ _ _ ↦ ?_⟩
  · have := hS i
    exact isSimpleModule_iff_of_isScalarTower_quotient (I := Ring.jacobson R).2 inferInstance
  · exact hinj i j (nonempty_linearEquiv_iff_of_isScalarTower_quotient (I := Ring.jacobson R).1 h)
  · -- `J` annihilates `M`, which is therefore a simple `R ⧸ J`-module.
    have hM : Module.IsTorsionBySet R M (Ring.jacobson R : Set R) :=
      (Module.isTorsionBySet_iff_subset_annihilator R M).2
        (IsSemisimpleModule.jacobson_le_annihilator R M)
    let := hM.module
    have : IsSimpleModule (R ⧸ Ring.jacobson R) M :=
      isSimpleModule_iff_of_isScalarTower_quotient (I := Ring.jacobson R).1 inferInstance
    obtain ⟨i, hi⟩ := exists_nonempty_linearEquiv_of_forall_submodule hcomp M
    exact ⟨i, (nonempty_linearEquiv_iff_of_isScalarTower_quotient (I := Ring.jacobson R)).2 hi⟩

/-- **Simple modules of an algebra whose radical quotient is split.** If the quotient of `A` by
its Jacobson radical is a product of matrix algebras over `k`, then every simple `A`-module has a
one-dimensional space of `A`-linear endomorphisms. -/
theorem SplitWedderburnAlgebraPresentation.finrank_end_eq_one {k A : Type*} [Field k] [Ring A]
    [Algebra k A] (P : SplitWedderburnAlgebraPresentation k (A ⧸ Ring.jacobson A))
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

end TauCeti
