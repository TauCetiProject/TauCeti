/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Semisimple.Wedderburn.Blocks
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Jacobson.Semiprimary

/-!
# Simple modules of a ring with semisimple radical quotient

Every simple `R`-module is annihilated by the Jacobson radical `J` of `R`
(`IsSemisimpleModule.jacobson_le_annihilator`), so it is a simple `R ⧸ J`-module, and `R`-linear
and `R ⧸ J`-linear maps between `R ⧸ J`-modules agree. Hence, when `R ⧸ J` is semisimple and
presented as a product `∏_{i ∈ ι} B_i` of simple rings, the simple `R`-modules are, up to
isomorphism, exactly one simple left ideal of `R ⧸ J` for each factor
(`RingEquiv.exists_simpleSubmodule_of_pi` applied to `R ⧸ J`).

## Main results

* `TauCeti.isSimpleModule_iff_of_isScalarTower_quotient`,
  `TauCeti.nonempty_linearEquiv_iff_of_isScalarTower_quotient`: for `R ⧸ I`-modules, simplicity
  and isomorphism over `R` and over `R ⧸ I` agree.
* `RingEquiv.exists_simpleSubmodule_quotient_jacobson_of_pi`: a presentation
  `R ⧸ J ≃+* ∏_{i ∈ ι} B_i` by simple rings gives simple `R`-modules `S i`, one for each `i`,
  pairwise non-isomorphic, such that every simple `R`-module is isomorphic to one of them.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]

section ScalarTower

variable {M N : Type*} [AddCommGroup M] [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]
  [AddCommGroup N] [Module R N] [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N]

/-- On an `R ⧸ I`-module, `Ideal.Quotient.mk I a` acts as `a`. -/
theorem quotient_mk_smul_of_isScalarTower (a : R) (x : M) :
    Ideal.Quotient.mk I a • x = a • x := by
  rw [← smul_one_smul (R ⧸ I) a x, ← map_one (Ideal.Quotient.mk I), ← Ideal.Quotient.mk_eq_mk,
    ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- The identity of an `R ⧸ I`-module, as an `R`-semilinear map along `R → R ⧸ I`. -/
private def idSemilinear : M →ₛₗ[Ideal.Quotient.mk I] M where
  toFun := id
  map_add' _ _ := rfl
  map_smul' a x := (quotient_mk_smul_of_isScalarTower a x).symm

/-- An `R`-linear map between `R ⧸ I`-modules is `R ⧸ I`-linear. -/
private def quotientLinearMap (f : M →ₗ[R] N) : M →ₗ[R ⧸ I] N where
  toFun := f
  map_add' := f.map_add
  map_smul' q x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [RingHom.id_apply, quotient_mk_smul_of_isScalarTower, quotient_mk_smul_of_isScalarTower,
      f.map_smul]

/-- **Simplicity over `R` and over `R ⧸ I` agree** for an `R ⧸ I`-module. -/
theorem isSimpleModule_iff_of_isScalarTower_quotient :
    IsSimpleModule R M ↔ IsSimpleModule (R ⧸ I) M :=
  (idSemilinear (I := I)).isSimpleModule_iff_of_bijective Function.bijective_id

/-- **Isomorphism over `R` and over `R ⧸ I` agree** for `R ⧸ I`-modules. -/
theorem nonempty_linearEquiv_iff_of_isScalarTower_quotient :
    Nonempty (M ≃ₗ[R] N) ↔ Nonempty (M ≃ₗ[R ⧸ I] N) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨?_⟩, fun ⟨e⟩ ↦ ⟨e.restrictScalars R⟩⟩
  exact { quotientLinearMap (I := I) e.toLinearMap with
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv }

end ScalarTower

/-- **The simple modules of a ring with semisimple radical quotient.** A presentation
`R ⧸ J ≃+* ∏_{i ∈ ι} B_i` by simple rings, `J` the Jacobson radical, gives simple left ideals
`S i` of `R ⧸ J`, simple as `R`-modules and pairwise non-isomorphic over `R`, such that every simple
`R`-module, in any universe, is isomorphic over `R` to one of them. -/
theorem _root_.RingEquiv.exists_simpleSubmodule_quotient_jacobson_of_pi
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {ι : Type*} {B : ι → Type*} [∀ i, Ring (B i)]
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

end TauCeti
