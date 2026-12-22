/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Perfectoid.ACris.Constants
public import TauCeti.RingTheory.Perfectoid.ACris.Galois
public import TauCeti.RingTheory.Localization.Action

/-!
# Galois action after inverting crystalline Tate periods

In any principal presentation of the crystalline plus ring, the action on the untilt
preserves the nonzero rational Tate periods. Thus it acts on the localization at these
periods without a choice of Tate basis. The action fixes the unramified coefficients
when the original action fixes the Cohen inclusion. This lets the invariant tensors
in the crystalline comparison map carry scalars from the unramified field.

Open the scope `TauCeti.Perfectoid.BCrisPlus` for the localized action.
The construction uses `TauCeti.IsLocalization.localizationRingEnd`.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

namespace TauCeti.Perfectoid.BCrisPlus

open scoped ACris Isocrystal

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  {ξ : _root_.WittVector p (PreTilt O p)}
  (hξ : RingHom.ker (_root_.WittVector.fontaineTheta O p) = Ideal.span {ξ})
  {G : Type*} [Group G] [MulSemiringAction G O]

local notation "Dₜ" => Submonoid.closure
  (Set.ofPred fun x ↦ x ∈ LinearMap.range (rationalTateLogarithm p hξ) ∧ x ≠ 0)
local notation "B" => Localization Dₜ

/-- The action on the plus ring preserves products of nonzero rational Tate periods. -/
theorem galoisAction_mem_closure (g : G) {x : BCrisPlus p ξ} (hx : x ∈ Dₜ) :
    galoisAction hξ g x ∈ Dₜ := by
  suffices Dₜ ≤ (Dₜ).comap (galoisAction hξ g) from this hx
  apply Submonoid.closure_le.mpr
  intro y hy
  rw [SetLike.mem_coe, Submonoid.mem_comap, galoisAction_apply]
  exact Submonoid.subset_closure (mapsTo_nonzero_rationalTateLogarithm p hξ hξ
    (_root_.MulSemiringAction.toRingEquiv G O g) hy)

/-- The plus action as a ring action for use with localization. -/
@[instance_reducible]
def plusAction (G : Type*) [Monoid G] [MulSemiringAction G O] :
    MulSemiringAction G (BCrisPlus p ξ) :=
  MulSemiringAction.compHom _ (M := BCrisPlus p ξ →+* BCrisPlus p ξ)
    { toFun := fun g ↦ (galoisAction hξ g).toRingHom
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h ↦ by rw [map_mul]; rfl }

/-- Evaluation of the ring action on the plus ring. -/
theorem plusAction_smul {M : Type*} [Monoid M] [MulSemiringAction M O]
    (g : M) (x : BCrisPlus p ξ) :
    let _ := plusAction hξ M
    g • x = galoisAction hξ g x :=
  (rfl)

/-- The action on the Tate-period localization induced by the action on the untilt. -/
scoped instance instMulSemiringActionLocalization : MulSemiringAction G B :=
  let _ := plusAction hξ G
  MulSemiringAction.compHom B (TauCeti.IsLocalization.localizationRingEnd (S := Dₜ) B
    fun g s ↦ by
      rw [plusAction_smul]
      exact IsLocalization.map_units B (⟨_, galoisAction_mem_closure hξ g s.property⟩ : Dₜ))

/-- The structure map from the plus ring is equivariant. -/
@[simp]
theorem smul_algebraMap (g : G) (x : BCrisPlus p ξ) :
    g • algebraMap (BCrisPlus p ξ) B x =
      algebraMap (BCrisPlus p ξ) B (galoisAction hξ g x) := by
  let _ := plusAction hξ G
  exact TauCeti.IsLocalization.localizationRingEnd_algebraMap B
    (S := Dₜ) _ g x

scoped instance instSMulCommClassLocalization : SMulCommClass G ℚ_[p] B where
  smul_comm g a x := by
    rw [Algebra.smul_def a x, Algebra.smul_def a (g • x),
      IsScalarTower.algebraMap_apply ℚ_[p] (BCrisPlus p ξ) B, smul_mul', smul_algebraMap,
      AlgHom.commutes]

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (ι : _root_.WittVector p k →+* O)

/-- An element fixing the Cohen inclusion fixes the localized unramified coefficients. -/
theorem smul_algebraMap_unramifiedConstants (g : G) (hg : ∀ w, g • ι w = ι w) (x : K(p, k)) :
    g • algebraMap (BCrisPlus p ξ) B (unramifiedConstants p ξ ι x) =
      algebraMap (BCrisPlus p ξ) B (unramifiedConstants p ξ ι x) := by
  have h : (_root_.MulSemiringAction.toRingHom G O g).comp ι = ι := RingHom.ext hg
  rw [smul_algebraMap, galoisAction_apply, map_unramifiedConstants, h]

/-- For a fixed Cohen inclusion the action commutes with the unramified scalar action
used to form crystalline period invariants. -/
theorem smulCommClass_unramifiedConstants (hι : ∀ (g : G) w, g • ι w = ι w) :
    let _ := ((algebraMap (BCrisPlus p ξ) B).comp (unramifiedConstants p ξ ι)).toAlgebra
    SMulCommClass G K(p, k) B := by
  let _ := ((algebraMap (BCrisPlus p ξ) B).comp (unramifiedConstants p ξ ι)).toAlgebra
  constructor
  intro g a x
  rw [Algebra.smul_def a x, Algebra.smul_def a (g • x), RingHom.algebraMap_toAlgebra,
    RingHom.comp_apply, smul_mul', smul_algebraMap_unramifiedConstants hξ ι g (hι g)]

end TauCeti.Perfectoid.BCrisPlus
