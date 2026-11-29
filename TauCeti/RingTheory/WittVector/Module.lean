/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.WittVector.Complete

/-!
# `k`-module structure on `p`-torsion modules over `W(k)`

For a perfect ring `k` of characteristic `p`, the quotient isomorphism
`WittVector.quotientPEquiv : W(k) ⧸ (p) ≃+* k` induces a `k`-module structure
`TauCeti.WittVector.residueModule` on any `W(k)`-module `M` killed by `p`. Under this structure,
the action of `WittVector.constantCoeff w` agrees with the `W(k)`-action of `w`
(`TauCeti.WittVector.isScalarTower_residueModule`), and any finite `W(k)`-module killed by `p` is
finite over `k`.

## Main definitions

* `TauCeti.WittVector.residueModule`: the `k`-module structure on a `p`-torsion `W(k)`-module `M`.
* `TauCeti.WittVector.constantCoeffAlgebra`: the `W(k)`-algebra structure on `k` induced by
  `WittVector.constantCoeff`.

## Main results

* `TauCeti.WittVector.smul_residueModule`: `WittVector.constantCoeff w • x = w • x` under
  `residueModule`.
* `TauCeti.WittVector.isScalarTower_residueModule`: `IsScalarTower (WittVector p k) k M` under
  `constantCoeffAlgebra` and `residueModule`.
* `TauCeti.WittVector.smul_eq_smul_of_constantCoeff_eq`: two Witt vectors with the same constant
  coefficient act identically on a `p`-torsion `W(k)`-module.
* `TauCeti.WittVector.residueModule_smul`: `c • x = WittVector.teichmuller p c • x` under
  `residueModule`.
* `TauCeti.WittVector.linearMap_residue_smul`: `W(k)`-linear maps between `p`-torsion
  `W(k)`-modules are `k`-linear under `residueModule`.
* `TauCeti.WittVector.finite_residueModule`: a finite `p`-torsion `W(k)`-module is finite over `k`.
-/

public section

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- View `k` as a `W(k)`-algebra via `WittVector.constantCoeff`. -/
@[expose, instance_reducible]
noncomputable def constantCoeffAlgebra (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] :
    Algebra (WittVector p k) k :=
  (_root_.WittVector.constantCoeff (p := p) (R := k)).toAlgebra

/-- Given a `W(k)`-module `M` killed by `p`, equip it with the induced `k`-module structure
through `WittVector.quotientPEquiv : W(k) ⧸ (p) ≃+* k`. -/
@[expose, instance_reducible]
noncomputable def residueModule (k : Type*) {M : Type*} [CommRing k] [CharP k p]
    [PerfectRing k p] [AddCommGroup M] [Module (WittVector p k) M]
    (hpM : ∀ x : M, p • x = 0) : Module k M :=
  let htor : Module.IsTorsionBy (WittVector p k) M p := fun x => by
    simpa [Nat.cast_smul_eq_nsmul] using hpM x
  letI : Module (WittVector p k ⧸ Ideal.span {(p : WittVector p k)}) M :=
    Module.IsTorsionBy.module htor
  Module.compHom M _root_.WittVector.quotientPEquiv.symm.toRingHom

/-- Under `residueModule`, the `k`-scalar action of `WittVector.constantCoeff w` equals the
`W(k)`-scalar action of `w`. -/
theorem smul_residueModule (k : Type*) {M : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
    [AddCommGroup M] [Module (WittVector p k) M] (hpM : ∀ x : M, p • x = 0)
    (w : WittVector p k) (x : M) :
    let _ := residueModule k hpM
    _root_.WittVector.constantCoeff w • x = w • x := by
  intro _
  let htor : Module.IsTorsionBy (WittVector p k) M p := fun y => by
    simpa [Nat.cast_smul_eq_nsmul] using hpM y
  let _ : Module (WittVector p k ⧸ Ideal.span {(p : WittVector p k)}) M :=
    Module.IsTorsionBy.module htor
  have hcomp : _root_.WittVector.constantCoeff w • x =
      _root_.WittVector.quotientPEquiv.symm (_root_.WittVector.constantCoeff w) • x := (rfl)
  have hmk : _root_.WittVector.quotientPEquiv
      (Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)}) w) =
      _root_.WittVector.constantCoeff w :=
    _root_.WittVector.quotientPEquiv_mk w
  rw [hcomp, ← hmk, RingEquiv.symm_apply_apply]
  exact Module.IsTorsionBy.mk_smul htor w x

/-- Under `constantCoeffAlgebra` and `residueModule`, `W(k) → k → M` forms a scalar tower. -/
theorem isScalarTower_residueModule (k : Type*) {M : Type*} [CommRing k] [CharP k p]
    [PerfectRing k p] [AddCommGroup M] [Module (WittVector p k) M] (hpM : ∀ x : M, p • x = 0) :
    let _ : Algebra (WittVector p k) k := constantCoeffAlgebra p k
    let _ : Module k M := residueModule k hpM
    IsScalarTower (WittVector p k) k M := by
  let _ : Algebra (WittVector p k) k := constantCoeffAlgebra p k
  let _ : Module k M := residueModule k hpM
  exact IsScalarTower.of_algebraMap_smul (smul_residueModule k hpM)

/-- If `M` is a `W(k)`-module killed by `p`, two Witt vectors with the same constant coefficient
act identically on `M`. -/
theorem smul_eq_smul_of_constantCoeff_eq {M : Type*} [AddCommGroup M]
    [Module (WittVector p k) M] (hpM : ∀ x : M, p • x = 0) {w₁ w₂ : WittVector p k}
    (h : _root_.WittVector.constantCoeff w₁ = _root_.WittVector.constantCoeff w₂) (x : M) :
    w₁ • x = w₂ • x := by
  let _ := residueModule k hpM
  rw [← smul_residueModule k hpM w₁ x, ← smul_residueModule k hpM w₂ x, h]

/-- Under `residueModule`, scalar multiplication by `c : k` equals the `W(k)`-action of the
Teichmüller lift `WittVector.teichmuller p c`. -/
theorem residueModule_smul (k : Type*) {M : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
    [AddCommGroup M] [Module (WittVector p k) M] (hpM : ∀ x : M, p • x = 0)
    (c : k) (x : M) :
    let _ := residueModule k hpM
    c • x = _root_.WittVector.teichmuller p c • x := by
  intro _
  conv_lhs =>
    rw [← _root_.WittVector.teichmuller_coeff_zero (p := p) c,
      ← _root_.WittVector.constantCoeff_apply]
  exact smul_residueModule k hpM (_root_.WittVector.teichmuller p c) x

/-- Every `W(k)`-linear map between `p`-torsion `W(k)`-modules is `k`-linear for the respective
`residueModule` structures. -/
theorem linearMap_residue_smul (k : Type*) {M N : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
    [AddCommGroup M] [Module (WittVector p k) M] (hpM : ∀ x : M, p • x = 0)
    [AddCommGroup N] [Module (WittVector p k) N] (hpN : ∀ y : N, p • y = 0)
    (g : M →ₗ[WittVector p k] N) (c : k) (x : M) :
    let _ := residueModule k hpM
    let _ := residueModule k hpN
    g (c • x) = c • g x := by
  let _ := residueModule k hpM
  let _ := residueModule k hpN
  let _ : Algebra (WittVector p k) k := constantCoeffAlgebra p k
  let _ : IsScalarTower (WittVector p k) k M := isScalarTower_residueModule k hpM
  let _ : IsScalarTower (WittVector p k) k N := isScalarTower_residueModule k hpN
  exact (g.extendScalarsOfSurjective (_root_.WittVector.constantCoeff_surjective p)).map_smul c x

/-- A finite `W(k)`-module killed by `p` is finite over `k` under `residueModule`. -/
theorem finite_residueModule (k : Type*) {M : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
    [AddCommGroup M] [Module (WittVector p k) M] (hpM : ∀ x : M, p • x = 0)
    [Module.Finite (WittVector p k) M] :
    let _ := residueModule k hpM
    Module.Finite k M := by
  let _ := residueModule k hpM
  let _ : Algebra (WittVector p k) k := constantCoeffAlgebra p k
  let _ : IsScalarTower (WittVector p k) k M := isScalarTower_residueModule k hpM
  exact Module.Finite.of_restrictScalars_finite (WittVector p k) k M

end TauCeti.WittVector
