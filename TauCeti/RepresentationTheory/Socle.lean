/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RingTheory.SimpleModule.Loewy
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# The socle and ascending socle filtration of a representation

This file defines the socle `Representation.socle` and the ascending socle filtration (Loewy series)
`Representation.socleFiltration` of a representation `ρ` of a monoid `G` over a field `k`, via the
corresponding module constructions `TauCeti.socle` and `TauCeti.socleFiltration` on `ρ.asModule`.

## Main definitions

* `Representation.socle`: the socle of a representation as a subrepresentation.
* `Representation.socleFiltration`: the ascending socle filtration of a representation.

## Main results

* `Representation.le_socle`, `Representation.le_socle_iff_isSemisimpleRepresentation`: the socle
  contains every irreducible subrepresentation, and a subrepresentation lies in the socle iff it
  is semisimple.
* `Representation.socle_eq_top_iff`: `ρ.socle = ⊤` if and only if `ρ` is semisimple.
* `Representation.socleFiltration_zero`, `Representation.socleFiltration_one`,
  `Representation.monotone_socleFiltration`, `Representation.socleFiltration_one_eq_top_iff`,
  `Representation.socleFiltration_finrank_eq_top`: basic properties of the socle filtration.
* `Representation.Equiv.mem_socleFiltration_iff`, `Representation.Equiv.map_socleFiltration`,
  `Representation.Equiv.socleFiltration_eq_top_iff`, `Representation.Equiv.mem_socle_iff`,
  `Representation.Equiv.map_socle`, `Representation.Equiv.socle_eq_top_iff`: functoriality under
  equivalences of representations.
* `MonoidHom.socleFiltration_comp_of_surjective`, `MonoidHom.socle_comp_of_surjective`: invariance
  under restriction along a surjective monoid homomorphism.
* `Representation.socleFiltration_succ_toSubmodule`, `Representation.map_socleFiltration_mkQ`:
  identification of consecutive quotients with the socle of the quotient representation.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- **The socle of a representation**: the sum of its irreducible subrepresentations, realized via
the socle of the attached `k[G]`-module. -/
noncomputable def socle : Subrepresentation ρ :=
  Subrepresentation.ofSubmodule' (TauCeti.socle k[G] ρ.asModule)

variable {ρ}

/-- The `k[G]`-submodule underlying `ρ.socle` is `TauCeti.socle k[G] ρ.asModule`. -/
@[simp]
theorem asSubmodule_socle :
    ρ.socle.asSubmodule = TauCeti.socle k[G] ρ.asModule :=
  Subrepresentation.subrepresentationSubmoduleOrderIso.right_inv _

/-- A vector lies in `ρ.socle` if and only if it lies in `TauCeti.socle k[G] ρ.asModule`. -/
theorem mem_socle_iff {v : V} :
    v ∈ ρ.socle ↔ ρ.asModuleEquiv.symm v ∈ TauCeti.socle k[G] ρ.asModule :=
  Subrepresentation.mem_ofSubmodule'_iff

/-- Every irreducible subrepresentation is contained in the socle. -/
theorem le_socle {S : Subrepresentation ρ} (hS : S.toRepresentation.IsIrreducible) :
    S ≤ ρ.socle := by
  rw [← Subrepresentation.asSubmodule_le_asSubmodule, asSubmodule_socle]
  exact TauCeti.le_socle <| S.asModuleEquivAsSubmodule.isSimpleModule_iff.mp
    ((irreducible_iff_isSimpleModule_asModule S.toRepresentation).mp hS)

/-- A subrepresentation is contained in the socle if and only if it is semisimple. -/
theorem le_socle_iff_isSemisimpleRepresentation {S : Subrepresentation ρ} :
    S ≤ ρ.socle ↔ S.toRepresentation.IsSemisimpleRepresentation := by
  rw [← Subrepresentation.asSubmodule_le_asSubmodule, asSubmodule_socle,
    TauCeti.le_socle_iff_isSemisimpleModule,
    isSemisimpleRepresentation_iff_isSemisimpleModule_asModule,
    isSemisimpleModule_iff, isSemisimpleModule_iff]
  exact (OrderIso.complementedLattice_iff
    (Submodule.orderIsoMapComap S.asModuleEquivAsSubmodule)).symm

/-- **The socle of a representation is semisimple.** -/
instance isSemisimpleRepresentation_socle :
    ρ.socle.toRepresentation.IsSemisimpleRepresentation :=
  le_socle_iff_isSemisimpleRepresentation.mp le_rfl

/-- The socle is `⊤` if and only if `ρ` is semisimple. -/
theorem socle_eq_top_iff : ρ.socle = ⊤ ↔ ρ.IsSemisimpleRepresentation := by
  rw [← Subrepresentation.asSubmodule_eq_top_iff, asSubmodule_socle, TauCeti.socle_eq_top_iff,
    isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]

/-- The socle of a semisimple representation is `⊤`. -/
@[simp]
theorem socle_eq_top [ρ.IsSemisimpleRepresentation] : ρ.socle = ⊤ :=
  socle_eq_top_iff.mpr inferInstance

/-! ### The ascending socle filtration -/

variable (ρ) in
/-- **The ascending socle filtration** of a representation: `ρ.socleFiltration 0 = ⊥` and
`ρ.socleFiltration (n + 1)` is the pullback of the socle of the quotient by `ρ.socleFiltration n`,
realized via `TauCeti.socleFiltration k[G] ρ.asModule`. -/
noncomputable def socleFiltration (n : ℕ) : Subrepresentation ρ :=
  Subrepresentation.ofSubmodule' (TauCeti.socleFiltration k[G] ρ.asModule n)

/-- The `k[G]`-submodule underlying `ρ.socleFiltration n` is
`TauCeti.socleFiltration k[G] ρ.asModule n`. -/
@[simp]
theorem asSubmodule_socleFiltration (n : ℕ) :
    (ρ.socleFiltration n).asSubmodule = TauCeti.socleFiltration k[G] ρ.asModule n :=
  Subrepresentation.subrepresentationSubmoduleOrderIso.right_inv _

/-- A vector lies in `ρ.socleFiltration n` if and only if it lies in
`TauCeti.socleFiltration k[G] ρ.asModule n`. -/
theorem mem_socleFiltration_iff (n : ℕ) {v : V} :
    v ∈ ρ.socleFiltration n ↔
      ρ.asModuleEquiv.symm v ∈ TauCeti.socleFiltration k[G] ρ.asModule n :=
  Subrepresentation.mem_ofSubmodule'_iff

@[simp]
theorem socleFiltration_zero : ρ.socleFiltration 0 = ⊥ := by
  rw [← Subrepresentation.asSubmodule_eq_bot_iff, asSubmodule_socleFiltration,
    TauCeti.socleFiltration_zero]

@[simp]
theorem socleFiltration_one : ρ.socleFiltration 1 = ρ.socle := by
  rw [← Subrepresentation.asSubmodule_injective.eq_iff, asSubmodule_socleFiltration,
    TauCeti.socleFiltration_one, asSubmodule_socle]

/-- **The socle filtration of a representation is monotone.** -/
theorem monotone_socleFiltration : Monotone ρ.socleFiltration := fun _ _ h ↦ by
  rw [← Subrepresentation.asSubmodule_le_asSubmodule, asSubmodule_socleFiltration,
    asSubmodule_socleFiltration]
  exact TauCeti.monotone_socleFiltration k[G] ρ.asModule h

/-- For a semisimple representation, every positive step of the socle filtration is `⊤`. -/
theorem socleFiltration_eq_top_of_isSemisimpleRepresentation [ρ.IsSemisimpleRepresentation]
    {n : ℕ} (hn : 1 ≤ n) : ρ.socleFiltration n = ⊤ :=
  top_unique <| (socleFiltration_one (ρ := ρ) ▸ socle_eq_top (ρ := ρ)).ge.trans
    (monotone_socleFiltration hn)

/-- The first step of the socle filtration is `⊤` if and only if `ρ` is semisimple. -/
theorem socleFiltration_one_eq_top_iff :
    ρ.socleFiltration 1 = ⊤ ↔ ρ.IsSemisimpleRepresentation := by
  rw [socleFiltration_one, socle_eq_top_iff]

/-- A finite-dimensional representation reaches `⊤` in at most `Module.finrank k V` steps of the
socle filtration. -/
theorem socleFiltration_finrank_eq_top [FiniteDimensional k V] :
    ρ.socleFiltration (Module.finrank k V) = ⊤ := by
  rw [← Subrepresentation.asSubmodule_eq_top_iff, asSubmodule_socleFiltration,
    ← ρ.asModuleEquiv.finrank_eq]
  exact TauCeti.socleFiltration_finrank_eq_top k

/-- Equivalences of representations preserve membership in every step of the socle filtration. -/
theorem Equiv.mem_socleFiltration_iff {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k G W} (e : ρ.Equiv σ) (n : ℕ) (v : V) :
    v ∈ ρ.socleFiltration n ↔ e v ∈ σ.socleFiltration n := by
  let f := TauCeti.Representation.asModuleLinearEquivOfEquiv e
  rw [Representation.mem_socleFiltration_iff (ρ := ρ),
    Representation.mem_socleFiltration_iff (ρ := σ)]
  have hf := SetLike.ext_iff.mp (LinearEquiv.comap_socleFiltration f n) (ρ.asModuleEquiv.symm v)
  rw [Submodule.mem_comap, LinearEquiv.coe_coe] at hf
  have hfe : f (ρ.asModuleEquiv.symm v) = σ.asModuleEquiv.symm (e v) :=
    (TauCeti.Representation.asModuleLinearEquivOfEquiv_apply e (ρ.asModuleEquiv.symm v)).trans
      (congrArg (fun x ↦ σ.asModuleEquiv.symm (e x)) (ρ.asModuleEquiv.apply_symm_apply v))
  rw [hfe] at hf
  exact hf.symm

/-- Equivalences of representations preserve membership in the socle. -/
theorem Equiv.mem_socle_iff {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W}
    (e : ρ.Equiv σ) (v : V) : v ∈ ρ.socle ↔ e v ∈ σ.socle := by
  simpa only [← socleFiltration_one] using e.mem_socleFiltration_iff 1 v

/-- Equivalences of representations carry every step of the socle filtration onto the
corresponding step of the target. -/
@[simp]
theorem Equiv.map_socleFiltration {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k G W} (e : ρ.Equiv σ) (n : ℕ) :
    (ρ.socleFiltration n).toSubmodule.map (e : V →ₗ[k] W) =
      (σ.socleFiltration n).toSubmodule := by
  ext w
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (e.mem_socleFiltration_iff n v).mp hv
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    exact (e.mem_socleFiltration_iff n (e.symm w)).mpr (by simpa using hw)

/-- Equivalences of representations map the underlying subspace of the socle onto the socle of the
target. -/
@[simp]
theorem Equiv.map_socle {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W}
    (e : ρ.Equiv σ) :
    ρ.socle.toSubmodule.map (e : V →ₗ[k] W) = σ.socle.toSubmodule := by
  simpa only [← socleFiltration_one] using e.map_socleFiltration 1

/-- Equivalent representations reach `⊤` at the same step of the socle filtration. -/
theorem Equiv.socleFiltration_eq_top_iff {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k G W} (e : ρ.Equiv σ) (n : ℕ) :
    ρ.socleFiltration n = ⊤ ↔ σ.socleFiltration n = ⊤ := by
  rw [← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_top,
    ← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_top,
    ← e.map_socleFiltration n]
  exact Submodule.map_eq_top_iff.symm

/-- One of two equivalent representations has socle `⊤` if and only if the other does. -/
theorem Equiv.socle_eq_top_iff {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W}
    (e : ρ.Equiv σ) :
    ρ.socle = ⊤ ↔ σ.socle = ⊤ := by
  simpa only [← socleFiltration_one] using e.socleFiltration_eq_top_iff 1

/-- Restricting along a surjective monoid homomorphism preserves every step of the socle
filtration. -/
@[simp]
theorem _root_.MonoidHom.socleFiltration_comp_of_surjective {G' : Type*} [Monoid G']
    (f : G' →* G) (hf : Function.Surjective f) (ρ : Representation k G V) (n : ℕ) :
    (Representation.socleFiltration (ρ.comp f : Representation k G' V) n).toSubmodule =
      (ρ.socleFiltration n).toSubmodule := by
  have : RingHomSurjective (MonoidAlgebra.mapDomainRingHom k f) :=
    ⟨fun y ↦ by simpa using MonoidAlgebra.mapDomain_surjective hf y⟩
  let F := Representation.compAsModuleSemilinear f ρ
  have hcomap := LinearMap.comap_socleFiltration_of_bijective F
    (Representation.compAsModuleSemilinear_bijective f ρ) n
  ext v
  rw [Subrepresentation.mem_toSubmodule, Subrepresentation.mem_toSubmodule,
    Representation.mem_socleFiltration_iff (ρ := (ρ.comp f : Representation k G' V)),
    Representation.mem_socleFiltration_iff (ρ := ρ), ← hcomap, Submodule.mem_comap]
  have hFv : F ((Representation.asModuleEquiv (ρ.comp f : Representation k G' V)).symm v) =
      ρ.asModuleEquiv.symm v := by
    simp only [F, Representation.compAsModuleSemilinear_apply, LinearEquiv.apply_symm_apply]
  rw [hFv]

/-- Restricting along a surjective monoid homomorphism preserves the socle. -/
@[simp]
theorem _root_.MonoidHom.socle_comp_of_surjective {G' : Type*} [Monoid G'] (f : G' →* G)
    (hf : Function.Surjective f) (ρ : Representation k G V) :
    (Representation.socle (ρ.comp f : Representation k G' V)).toSubmodule =
      ρ.socle.toSubmodule := by
  simpa only [← socleFiltration_one] using f.socleFiltration_comp_of_surjective hf ρ 1

private noncomputable def quotientAsModuleEquiv (S : Subrepresentation ρ) :
    (ρ.asModule ⧸ S.asSubmodule) ≃ₗ[k[G]] S.quotient.asModule :=
  let mk : IntertwiningMap ρ S.quotient := ⟨S.toSubmodule.mkQ, fun _ ↦ by ext; rfl⟩
  let f : ρ.asModule →ₗ[k[G]] S.quotient.asModule :=
    IntertwiningMap.equivLinearMapAsModule ρ S.quotient mk
  have hker : S.asSubmodule = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker]
    have hx : x ∈ S.asSubmodule ↔ ρ.asModuleEquiv x ∈ S :=
      ⟨fun h ↦ (S.mem_asSubmodule_iff (v := ρ.asModuleEquiv x)).mp
          ((ρ.asModuleEquiv.symm_apply_apply x).symm ▸ h),
        fun h ↦ (ρ.asModuleEquiv.symm_apply_apply x) ▸
          (S.mem_asSubmodule_iff (v := ρ.asModuleEquiv x)).mpr h⟩
    rw [hx, ← Subrepresentation.mem_toSubmodule, ← Submodule.Quotient.mk_eq_zero]
    rfl
  (Submodule.quotEquivOfEq _ _ hker).trans
    (f.quotKerEquivOfSurjective fun y ↦ by
      obtain ⟨v, hv⟩ := S.toSubmodule.mkQ_surjective (S.quotient.asModuleEquiv y)
      refine ⟨ρ.asModuleEquiv.symm v, S.quotient.asModuleEquiv.injective ?_⟩
      exact hv)

@[simp]
private theorem quotientAsModuleEquiv_mkQ (S : Subrepresentation ρ) (x : ρ.asModule) :
    quotientAsModuleEquiv S (Submodule.Quotient.mk x) =
      S.quotient.asModuleEquiv.symm (Submodule.Quotient.mk (ρ.asModuleEquiv x)) :=
  (rfl)

/-- Step `n + 1` of the socle filtration is the preimage of the socle of the quotient by step
`n`. -/
theorem socleFiltration_succ_toSubmodule (n : ℕ) :
    (ρ.socleFiltration (n + 1)).toSubmodule =
      (ρ.socleFiltration n).quotient.socle.toSubmodule.comap
        (ρ.socleFiltration n).toSubmodule.mkQ := by
  let S := ρ.socleFiltration n
  let e := quotientAsModuleEquiv S
  have he_comap := LinearEquiv.comap_socle e
  ext v
  rw [Subrepresentation.mem_toSubmodule, Submodule.mem_comap, Subrepresentation.mem_toSubmodule,
    Representation.mem_socleFiltration_iff (ρ := ρ),
    Representation.mem_socle_iff (ρ := S.quotient),
    TauCeti.socleFiltration_succ, Submodule.mem_comap, ← asSubmodule_socleFiltration n]
  have hmk : S.quotient.asModuleEquiv.symm (S.toSubmodule.mkQ v) =
      e (S.asSubmodule.mkQ (ρ.asModuleEquiv.symm v)) := by
    have hq := (quotientAsModuleEquiv_mkQ S (ρ.asModuleEquiv.symm v)).symm
    rw [LinearEquiv.apply_symm_apply] at hq
    exact hq
  rw [hmk]
  exact (SetLike.ext_iff.mp he_comap (S.asSubmodule.mkQ (ρ.asModuleEquiv.symm v))).symm

/-- The image of step `n + 1` of the socle filtration in the quotient by step `n` is the socle of
that quotient, hence semisimple. -/
@[simp]
theorem map_socleFiltration_mkQ (n : ℕ) :
    (ρ.socleFiltration (n + 1)).toSubmodule.map (ρ.socleFiltration n).toSubmodule.mkQ =
      (ρ.socleFiltration n).quotient.socle.toSubmodule := by
  rw [socleFiltration_succ_toSubmodule,
    Submodule.map_comap_eq_of_surjective (ρ.socleFiltration n).toSubmodule.mkQ_surjective]

end Representation
