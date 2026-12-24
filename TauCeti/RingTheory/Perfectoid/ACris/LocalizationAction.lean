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
theorem closure_tatePeriods_le_comap_galoisAction (g : G) :
    Dₜ ≤ (Dₜ).comap (galoisAction hξ g) := by
  apply Submonoid.closure_le.mpr
  intro y hy
  rw [SetLike.mem_coe, Submonoid.mem_comap, galoisAction_apply]
  -- The ring hom underlying toRingEquiv is definitionally the toRingHom in galoisAction_apply.
  exact Submonoid.subset_closure (mapsTo_nonzero_rationalTateLogarithm p hξ hξ
    (_root_.MulSemiringAction.toRingEquiv G O g) hy)

/-- The plus action as a ring action for use with localization. -/
@[instance_reducible]
def plusAction (G : Type*) [Monoid G] [MulSemiringAction G O] :
    MulSemiringAction G (BCrisPlus p ξ) :=
  MulSemiringAction.compHom _ (M := BCrisPlus p ξ →+* BCrisPlus p ξ)
    { toFun := fun g ↦ (galoisAction hξ g).toRingHom
      map_one' := RingHom.ext fun x ↦ by simp
      map_mul' := fun g h ↦ RingHom.ext fun x ↦ by simp }

/-- Evaluation of the ring action on the plus ring. -/
theorem plusAction_smul {M : Type*} [Monoid M] [MulSemiringAction M O]
    (g : M) (x : BCrisPlus p ξ) :
    let _ := plusAction hξ M
    g • x = galoisAction hξ g x :=
  (rfl)

/-- Translates of Tate denominators become units in the localization. -/
theorem isUnit_algebraMap_smul (g : G) (s : Dₜ) :
    let _ := plusAction hξ G
    IsUnit (algebraMap (BCrisPlus p ξ) B (g • (s : BCrisPlus p ξ))) := by
  dsimp only
  rw [plusAction_smul]
  exact IsLocalization.map_units B
    (⟨galoisAction hξ g s, by exact closure_tatePeriods_le_comap_galoisAction hξ g s.property⟩ : Dₜ)

/-- The action on the Tate-period localization induced by the action on the untilt. -/
scoped instance instMulSemiringActionLocalization : MulSemiringAction G B :=
  let _ := plusAction hξ G
  MulSemiringAction.compHom B
    (TauCeti.IsLocalization.localizationRingEnd B (isUnit_algebraMap_smul hξ))

private theorem smul_eq_localizationRingEnd (g : G) (x : B) :
    let _ := plusAction hξ G
    g • x = TauCeti.IsLocalization.localizationRingEnd B (isUnit_algebraMap_smul hξ) g x :=
  let _ := plusAction hξ G
  (MulAction.compHom_smul_def
    (TauCeti.IsLocalization.localizationRingEnd B (isUnit_algebraMap_smul hξ)) g x).trans
    (RingHom.smul_def _ _ _)

/-- The structure map from the plus ring is equivariant. -/
@[simp]
theorem smul_algebraMap (g : G) (x : BCrisPlus p ξ) :
    g • algebraMap (BCrisPlus p ξ) B x =
      algebraMap (BCrisPlus p ξ) B (galoisAction hξ g x) := by
  let _ := plusAction hξ G
  rw [smul_eq_localizationRingEnd, TauCeti.IsLocalization.localizationRingEnd_algebraMap,
    plusAction_smul]

/-- The localized action sends a fraction to the fraction of the two Galois translates. -/
@[simp]
theorem smul_mk' (g : G) (a : BCrisPlus p ξ) (s : Dₜ) :
    g • IsLocalization.mk' B a s = IsLocalization.mk' (M := Dₜ) B (galoisAction hξ g a)
      ⟨galoisAction hξ g s, by
        exact closure_tatePeriods_le_comap_galoisAction hξ g s.property⟩ := by
  let _ := plusAction hξ G
  rw [smul_eq_localizationRingEnd, TauCeti.IsLocalization.localizationRingEnd_mk' _ _ g a s
    (by rw [plusAction_smul]; exact closure_tatePeriods_le_comap_galoisAction hξ g s.property)]
  simp only [plusAction_smul]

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

/-- The unramified scalar structure on the localization determined by the Cohen inclusion. -/
@[instance_reducible]
def localizedUnramifiedAlgebra : Algebra K(p, k) B :=
  ((algebraMap (BCrisPlus p ξ) B).comp (unramifiedConstants p ξ ι)).toAlgebra

/-- The unramified structure map factors through the crystalline plus ring. -/
@[simp]
theorem localizedUnramifiedAlgebra_algebraMap_apply (x : K(p, k)) :
    let _ := localizedUnramifiedAlgebra hξ ι
    algebraMap K(p, k) B x = algebraMap (BCrisPlus p ξ) B (unramifiedConstants p ξ ι x) := by
  dsimp only
  rw [localizedUnramifiedAlgebra, RingHom.algebraMap_toAlgebra, RingHom.comp_apply]

/-- For a fixed Cohen inclusion the action commutes with the unramified scalar action
used to form crystalline period invariants. -/
theorem smulCommClass_unramifiedConstants (hι : ∀ (g : G) w, g • ι w = ι w) :
    let _ := localizedUnramifiedAlgebra hξ ι
    SMulCommClass G K(p, k) B := by
  let _ := localizedUnramifiedAlgebra hξ ι
  constructor
  intro g a x
  rw [Algebra.smul_def a x, Algebra.smul_def a (g • x),
    localizedUnramifiedAlgebra_algebraMap_apply, smul_mul',
    smul_algebraMap_unramifiedConstants hξ ι g (hι g)]

end TauCeti.Perfectoid.BCrisPlus
