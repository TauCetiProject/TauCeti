/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Product
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Torsion.Basic
public import TauCeti.NumberTheory.Padics.SmithNormalForm
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ClosedSubmodule
import TauCeti.Topology.Algebra.Module.AutomaticContinuity
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags
import TauCeti.LinearAlgebra.Dimension.Pi
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.Algebra.Module.Compact
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Closed subgroups of finite products of p-adic integers

The simultaneous coordinates of a closed subgroup and its ambient finite power of
`ℤ_[p]` are obtained from Smith normal form over the discrete valuation ring `ℤ_[p]`.
Continuous homomorphisms of these products preserve their scalar action by
`AddMonoidHom.toPadicIntLinearMap`, so their rank
bounds are the corresponding linear-algebraic bounds. A closed subgroup is again a
finite product of p-adic integers, and an open subgroup has the full ambient rank.

The subgroup corresponds to a submodule by `ClosedAddSubgroup.toPadicIntSubmodule`.
The normalized Smith form is supplied by `Submodule.exists_smith_normal_form_pow`.
Its quotient equivalence comes from `Module.Basis.SmithNormalForm.quotientEquiv`,
and the finite torsion order comes from `Module.Basis.SmithNormalForm.natCard_torsion_quotient`.
Continuity of the linear equivalences follows from the module topology of finite
Hausdorff topological modules over `ℤ_[p]` by
`TauCeti.isModuleTopology_of_finite_of_compactSpace`.
The classification of closed subgroups uses
`TauCeti.IsProP.isTopologicallyFinitelyGenerated_of_isClosed` and
`TauCeti.IsProP.exists_continuousMulEquiv_pi_padicInt`. The open subgroup rank bound
uses the uniform levels `TauCeti.padicIntPiPowSubgroup` and `TauCeti.padicIntPiPowEquiv`.

## Main results

* `ClosedAddSubgroup.exists_padicInt_smith_coordinates`: simultaneous continuous linear
  coordinates for a closed subgroup and the ambient product.
* `Module.Basis.SmithNormalForm.nonempty_continuousLinearEquiv_quotient_padicInt`: the
  quotient with its cyclic factors and free rank, using the same Smith form.
* `Module.Basis.SmithNormalForm.natCard_torsion_quotient_padicInt` and
  `Module.Basis.SmithNormalForm.isTorsionFree_quotient_iff_forall_exponent_eq_zero`: the torsion
  order and the criterion for saturation.
* `Subgroup.exists_continuousMulEquiv_pi_padicInt_of_isClosed` and
  `Subgroup.nonempty_continuousMulEquiv_pi_padicInt_of_isOpen`: classification and rank bounds
  for closed and open subgroups of finite powers.
-/

public section

open Multiplicative Module TauCeti

universe u v

variable {p : ℕ} [Fact p.Prime] {ι : Type u} {κ : Type v}

namespace ContinuousMonoidHom

variable (f : Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative (κ → ℤ_[p]))

private noncomputable def productLinearMap : (ι → ℤ_[p]) →ₗ[ℤ_[p]] (κ → ℤ_[p]) :=
  let g := ContinuousAddMonoidHom.toMultiplicative.symm f
  (g.toAddMonoidHom.toPadicIntLinearMap p g.continuous).toLinearMap

private theorem productLinearMap_apply (x : ι → ℤ_[p]) :
    productLinearMap f x = (f (ofAdd x)).toAdd := by
  simp only [productLinearMap, ContinuousLinearMap.coe_coe,
    AddMonoidHom.coe_toPadicIntLinearMap, ContinuousAddMonoidHom.coe_toAddMonoidHom]
  exact ContinuousAddMonoidHom.toMultiplicative_symm_apply_apply f x

private theorem productLinearMap_injective_iff :
    Function.Injective (productLinearMap f) ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    apply Multiplicative.toAdd.injective
    apply h
    simp only [productLinearMap_apply, ofAdd_toAdd, hxy]
  · intro h x y hxy
    apply Multiplicative.ofAdd.injective
    apply h
    exact Multiplicative.toAdd.injective (by simpa only [productLinearMap_apply] using hxy)

private theorem productLinearMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (productLinearMap f) := by
  intro y
  obtain ⟨x, hx⟩ := hf (ofAdd y)
  exact ⟨x.toAdd, by simp only [productLinearMap_apply, ofAdd_toAdd, hx, toAdd_ofAdd]⟩

/-- A continuous injection into a finite power of the additive group of p-adic integers
can only increase the coordinate rank. In particular its source also has finite rank. -/
theorem lift_cardinalMk_le_of_injective_padicIntPi [Finite κ] (hf : Function.Injective f) :
    Cardinal.lift.{v} (Cardinal.mk ι) ≤ Cardinal.lift.{u} (Cardinal.mk κ) := by
  classical
  have hl := (productLinearMap_injective_iff f).mpr hf
  have : Finite ι := ((Pi.linearIndependent_single_one ι ℤ_[p]).map' _
    (LinearMap.ker_eq_bot.mpr hl)).finite_of_isNoetherian
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simpa [rank_fun', Cardinal.mk_fintype] using LinearMap.lift_rank_le_of_injective _ hl

/-- A continuous surjection from a finite power of the additive group of p-adic integers
can only decrease the coordinate rank. In particular its target also has finite rank. -/
theorem lift_cardinalMk_le_of_surjective_padicIntPi [Finite ι] (hf : Function.Surjective f) :
    Cardinal.lift.{u} (Cardinal.mk κ) ≤ Cardinal.lift.{v} (Cardinal.mk ι) := by
  classical
  have hl := productLinearMap_surjective f hf
  have : Module.Finite ℤ_[p] (κ → ℤ_[p]) := Module.Finite.of_surjective _ hl
  have : Finite κ := (Pi.linearIndependent_single_one κ ℤ_[p]).finite_of_isNoetherian
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simpa [rank_fun', Cardinal.mk_fintype] using LinearMap.lift_rank_le_of_surjective _ hl

/-- A continuous surjection of finite powers of the additive group of p-adic integers
of equal rank is injective. -/
theorem injective_of_surjective_padicIntPi [Finite ι] (hf : Function.Surjective f)
    (h : Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{u} (Cardinal.mk κ)) :
    Function.Injective f := by
  obtain ⟨σ⟩ := Cardinal.lift_mk_eq'.mp h
  have : Finite κ := Finite.of_equiv ι σ
  let e := LinearEquiv.funCongrLeft ℤ_[p] ℤ_[p] σ.symm
  exact (productLinearMap_injective_iff f).mp
    (OrzechProperty.injective_of_surjective_of_injective e.toLinearMap _ e.injective
      (productLinearMap_surjective f hf))

end ContinuousMonoidHom

namespace ContinuousMulEquiv

/-- Coordinate rank is an invariant of the topological group in finite rank, even for index
types in different universes. -/
theorem lift_cardinalMk_eq_of_continuousMulEquiv_padicIntPi [Finite ι]
    (e : Multiplicative (ι → ℤ_[p]) ≃ₜ* Multiplicative (κ → ℤ_[p])) :
    Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{u} (Cardinal.mk κ) := by
  have hle := e.toContinuousMonoidHom.lift_cardinalMk_le_of_surjective_padicIntPi e.surjective
  have : Finite κ := Cardinal.mk_lt_aleph0_iff.mp
    (Cardinal.lift_lt_aleph0.mp (hle.trans_lt (by simp)))
  have hf : Continuous (AddEquiv.toMultiplicative.symm e.toMulEquiv) :=
    continuous_toAdd.comp (e.continuous.comp continuous_ofAdd)
  have hc : Nat.card ι = Nat.card κ := by
    simpa only [Module.finrank_fun_eq_nat_card] using
      (AddEquiv.toMultiplicative.symm e.toMulEquiv).finrank_padicInt_eq (p := p) hf
  exact Cardinal.lift_mk_eq'.mpr (Finite.card_eq.mp hc)

end ContinuousMulEquiv

namespace Subgroup

/-- A closed subgroup of a finite product of p-adic integers can be identified with a finite
power of the additive group of p-adic integers, of at most the ambient rank. -/
theorem exists_continuousMulEquiv_pi_padicInt_of_isClosed [Finite ι]
    (H : Subgroup (Multiplicative (ι → ℤ_[p])))
    (hH : IsClosed (H : Set (Multiplicative (ι → ℤ_[p])))) :
    ∃ κ : Type u, Cardinal.mk κ ≤ Cardinal.mk ι ∧
      Nonempty (H ≃ₜ* Multiplicative (κ → ℤ_[p])) := by
  have : IsClosed (H : Set (Multiplicative (ι → ℤ_[p]))) := hH
  have hG := isProP_multiplicative_pi_padicInt p ι
  have hfg := isTopologicallyFinitelyGenerated_multiplicative_pi_padicInt p ι
  obtain ⟨r, ⟨e⟩⟩ := (hG.subgroup H).exists_continuousMulEquiv_pi_padicInt
    (hG.isTopologicallyFinitelyGenerated_of_isClosed hfg hH)
  let σ : Fin r ≃ ULift.{u} (Fin r) := Equiv.ulift.symm
  let eσ := ContinuousLinearEquiv.piCongrLeft ℤ_[p] (fun _ ↦ ℤ_[p]) σ
  let e' := e.trans eσ.toContinuousAddEquiv.toMultiplicative
  let f := (TauCeti.ContinuousMonoidHom.subgroupSubtype H).comp e'.symm.toContinuousMonoidHom
  have hf : Function.Injective f := H.subtype_injective.comp e'.symm.injective
  exact ⟨ULift.{u} (Fin r), by simpa using f.lift_cardinalMk_le_of_injective_padicIntPi hf, ⟨e'⟩⟩

/-- An open subgroup of a finite product of p-adic integers is a product of the same rank. -/
theorem nonempty_continuousMulEquiv_pi_padicInt_of_isOpen [Finite ι]
    (H : Subgroup (Multiplicative (ι → ℤ_[p])))
    (hH : IsOpen (H : Set (Multiplicative (ι → ℤ_[p])))) :
    Nonempty (H ≃ₜ* Multiplicative (ι → ℤ_[p])) := by
  obtain ⟨κ, hk, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_padicInt_of_isClosed H
    (H.isClosed_of_isOpen hH)
  obtain ⟨s, n, hsn⟩ := exists_padicIntPiCongruenceSubgroup_le p ι ⟨H, hH⟩
  have hle := (padicIntPiPowSubgroup_le_padicIntPiCongruenceSubgroup p ι n s).trans hsn
  let inc : padicIntPiPowSubgroup p ι n →ₜ* H :=
    TauCeti.ContinuousMonoidHom.subgroupInclusion hle
  let f := e.toContinuousMonoidHom.comp (inc.comp
    (padicIntPiPowEquiv p ι n).toContinuousMonoidHom)
  have hf : Function.Injective f := e.injective.comp
    ((Subgroup.inclusion_injective hle).comp (padicIntPiPowEquiv p ι n).injective)
  have : Finite κ := Cardinal.mk_lt_aleph0_iff.mp (hk.trans_lt (Cardinal.mk_lt_aleph0 ι))
  have hrev : Cardinal.mk ι ≤ Cardinal.mk κ := by
    simpa using f.lift_cardinalMk_le_of_injective_padicIntPi hf
  obtain ⟨σ⟩ := Cardinal.eq.mp (le_antisymm hk hrev)
  let eσ := ContinuousLinearEquiv.piCongrLeft ℤ_[p] (fun _ ↦ ℤ_[p]) σ
  exact ⟨e.trans eσ.toContinuousAddEquiv.toMultiplicative⟩

end Subgroup

namespace ClosedAddSubgroup

open Module

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]

/-- **Simultaneous Smith coordinates of a closed subgroup of a finite p-adic product.**
There are continuous linear coordinates on the ambient product and on the submodule
defined by the subgroup, in which inclusion sends the `i`-th coordinate to its multiple
by `p ^ a i` in the coordinate `snf.f i`; all unused ambient coordinates are zero. -/
theorem exists_padicInt_smith_coordinates (H : ClosedAddSubgroup (ι → ℤ_[p])) :
    ∃ (r : ℕ) (snf : Basis.SmithNormalForm (H.toPadicIntSubmodule p).toSubmodule ι r)
      (a : Fin r → ℕ) (eM : (ι → ℤ_[p]) ≃L[ℤ_[p]] (ι → ℤ_[p]))
      (eS : (H.toPadicIntSubmodule p).toSubmodule ≃L[ℤ_[p]] (Fin r → ℤ_[p])),
      (∀ i, snf.a i = (p : ℤ_[p]) ^ a i) ∧
      ⇑eM = snf.bM.equivFun ∧ ⇑eS = snf.bN.equivFun ∧
      (∀ (x : (H.toPadicIntSubmodule p).toSubmodule) i,
        eM x.val (snf.f i) = (p : ℤ_[p]) ^ a i * eS x i) ∧
      (∀ (x : (H.toPadicIntSubmodule p).toSubmodule) j, j ∉ Set.range snf.f → eM x.val j = 0) := by
  classical
  let := Fintype.ofFinite ι
  let S := (H.toPadicIntSubmodule p).toSubmodule
  obtain ⟨r, snf, a, ha⟩ := S.exists_smith_normal_form_pow (Pi.basisFun ℤ_[p] ι)
    PadicInt.irreducible_p
  have : IsModuleTopology ℤ_[p] (ι → ℤ_[p]) :=
    TauCeti.isModuleTopology_of_finite_of_compactSpace
  have : IsModuleTopology ℤ_[p] S := TauCeti.isModuleTopology_of_finite_of_compactSpace
  let eM := snf.bM.equivFun.toContinuousLinearEquivOfIsModuleTopology
  let eS := snf.bN.equivFun.toContinuousLinearEquivOfIsModuleTopology
  refine ⟨r, snf, a, eM, eS, ha, ?_, ?_, ?_, ?_⟩
  · funext x
    simp [eM]
  · funext x
    simp [eS]
  · intro x i
    simp [eM, eS, ha, smul_eq_mul]
  · intro x j hj
    simpa [eM] using snf.repr_eq_zero_of_notMem_range x hj

end ClosedAddSubgroup

namespace Module.Basis.SmithNormalForm

open Module

variable {p : ℕ} [Fact p.Prime] {M ι : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  {N : Submodule ℤ_[p] M} {r : ℕ}

/-- The quotient by a submodule in normalized Smith form is topologically a product of the
cyclic modules `ℤ_[p] / (p ^ a i)` and a free module of rank `Nat.card ι - r`.
The cyclic factors are finite by `PadicInt.quotientSpanPowEquivZMod`. -/
theorem nonempty_continuousLinearEquiv_quotient_padicInt [Finite ι]
    [TopologicalSpace M] [T2Space M] [ContinuousAdd M] [ContinuousSMul ℤ_[p] M]
    (snf : Basis.SmithNormalForm N ι r) (a : Fin r → ℕ)
    (ha : ∀ i, snf.a i = (p : ℤ_[p]) ^ a i) :
    Nonempty ((M ⧸ N) ≃L[ℤ_[p]] ((i : Fin r) → ℤ_[p] ⧸
      Ideal.span ({(p : ℤ_[p]) ^ a i} : Set ℤ_[p])) × (Fin (Nat.card ι - r) → ℤ_[p])) := by
  classical
  have : Module.Finite ℤ_[p] M := Module.Finite.of_basis snf.bM
  have : IsModuleTopology ℤ_[p] M := TauCeti.isModuleTopology_of_finite_of_compactSpace
  have : IsTopologicalAddGroup M := IsModuleTopology.isTopologicalAddGroup ℤ_[p] M
  have : Module.IsTorsionFree ℤ_[p] M := snf.bM.isTorsionFree
  have : IsNoetherian ℤ_[p] M := inferInstance
  have : IsClosed (N : Set M) := (Submodule.isCompact_of_fg (IsNoetherian.noetherian N)).isClosed
  let T := (i : Fin r) → ℤ_[p] ⧸ Ideal.span ({snf.a i} : Set ℤ_[p])
  let W := Submodule.span ℤ_[p] (snf.bM '' (Set.range snf.f)ᶜ)
  have hW : Module.finrank ℤ_[p] W = Nat.card ι - r := snf.finrank_span_compl
  let eW : W ≃ₗ[ℤ_[p]] (Fin (Nat.card ι - r) → ℤ_[p]) :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using hW)
  let eT : T ≃ₗ[ℤ_[p]] ((i : Fin r) → ℤ_[p] ⧸ Ideal.span ({(p : ℤ_[p]) ^ a i} : Set ℤ_[p])) :=
    LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (by rw [ha i])
  let e := snf.quotientEquiv.trans (eT.prodCongr eW)
  have : IsModuleTopology ℤ_[p] (M ⧸ N) :=
    TauCeti.isModuleTopology_of_finite_of_compactSpace
  have : IsModuleTopology ℤ_[p] (((i : Fin r) → ℤ_[p] ⧸
      Ideal.span ({(p : ℤ_[p]) ^ a i} : Set ℤ_[p])) × (Fin (Nat.card ι - r) → ℤ_[p])) :=
    TauCeti.isModuleTopology_of_finite_of_compactSpace
  exact ⟨e.toContinuousLinearEquivOfIsModuleTopology⟩

end Module.Basis.SmithNormalForm
