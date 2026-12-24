/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.Localization.Action
public import TauCeti.RingTheory.Perfectoid.ACris.Constants
public import TauCeti.RingTheory.Perfectoid.ACris.Galois
public import TauCeti.RingTheory.Perfectoid.AMax.CyclotomicLogarithm
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular

/-!
# Unramified constants and Galois action after inverting crystalline Tate periods

Let `O` be a `p`-adically complete domain where `p` is a nonunit, with a primitive root
system `ε` and a generator `ξ` of the Fontaine kernel. Then `xi p ε` also generates the
kernel. For any such `ξ`, the unramified coefficient field embeds in crystalline plus
periods localized at all nonzero rational Tate periods.

To rule out zero denominators, change the presentation of the Fontaine kernel to
the one attached to a primitive root system and compare with maximal plus periods.
There the logarithm of the system is a nonzerodivisor, hence so is the image of
every nonzero element of the rational Tate line. This argument does not require
injectivity of the comparison on the entire crystalline plus ring.

In any principal presentation of the crystalline plus ring, the action on the untilt
preserves the nonzero rational Tate periods. Thus it acts on the localization at these
periods without a choice of Tate basis. The action fixes the unramified coefficients
when the original action fixes the Cohen inclusion. This lets the invariant tensors
in the crystalline comparison map carry scalars from the unramified field.

Open the scope `TauCeti.Perfectoid.BCrisPlus` for the localized action.
The construction uses `TauCeti.IsLocalization.localizationRingEnd`.

## References

* Brinon and Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, §III.2.
-/

public section

namespace TauCeti.Perfectoid.BCrisPlus

open scoped ACris
open TauCeti.PreTilt _root_.WittVector

variable (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O]
  {ξ : _root_.WittVector p (PreTilt O p)}
  (hξ : RingHom.ker (fontaineTheta O p) = Ideal.span {ξ})
  {ε : PreTilt O p} (hε : PreTilt.IsPrimitiveRootSystem ε)

local notation "comparison" => RingHom.comp (toBMaxPlus p ε)
  (map p hξ (hε.ker_fontaineTheta_eq_span_xi_of_ker_eq_span hξ) (RingHom.id O))
local notation "periods" =>
  Set.ofPred (fun x ↦ x ∈ LinearMap.range (rationalTateLogarithm p hξ) ∧ x ≠ 0)

/-- Over a `p`-adically complete domain with primitive root system `ε`, for any generator `ξ`
of the Fontaine kernel, every product of nonzero rational Tate periods maps to a
nonzerodivisor in maximal plus periods under comparison via `xi p ε`. -/
theorem closure_nonzero_rationalTateLogarithm_le_comap_nonZeroDivisors :
    Submonoid.closure periods ≤ (nonZeroDivisors (BMaxPlus p ε)).comap comparison := by
  apply Submonoid.closure_le.mpr
  rintro x ⟨hx, hne⟩
  rw [range_rationalTateLogarithm p hξ hε, Submodule.mem_span_singleton] at hx
  obtain ⟨a, rfl⟩ := hx
  have ha : a ≠ 0 := fun h ↦ hne (by rw [h, zero_smul])
  rw [SetLike.mem_coe, Submonoid.mem_comap, Algebra.smul_def, map_mul]
  have hu := (isUnit_iff_ne_zero.mpr ha).map (algebraMap ℚ_[p] (BCrisPlus p ξ))
  refine mul_mem (hu.map comparison).mem_nonZeroDivisors ?_
  have hker := hε.ker_fontaineTheta_eq_span_xi_of_ker_eq_span hξ
  rw [RingHom.comp_apply, map_algebraMap, ACris.map_id_tateLogarithm, hε.toTateSubgroup_def,
    tateLogarithm_eq_cyclotomicLogarithm p hε.untilt_eq_one hker]
  have h := hε.untilt_frobeniusEquiv_symm_ne_one
  exact toBMaxPlus_cyclotomicLogarithm_mem_nonZeroDivisors p ε
    (ε.isSMulRegular_xi_of_untilt_ne_one h) hker h

include hε in
/-- Over a `p`-adically complete domain with a primitive root system, the nonzero rational
Tate periods generate a multiplicative system avoiding zero for any generator `ξ` of
the Fontaine kernel. -/
theorem zero_notMem_closure_nonzero_rationalTateLogarithm :
    (0 : BCrisPlus p ξ) ∉ Submonoid.closure periods := by
  have h := hε.untilt_frobeniusEquiv_symm_ne_one
  have : Nontrivial (BMaxPlus p ε) := nontrivial_of_ne _ _ <|
    toBMaxPlus_cyclotomicLogarithm_ne_zero p ε (ε.isSMulRegular_xi_of_untilt_ne_one h)
      (ε.fontaineTheta_xi_eq_zero hε.isPrimitiveRoot_untilt_frobeniusEquiv_symm) h
  intro hz
  have hm := closure_nonzero_rationalTateLogarithm_le_comap_nonZeroDivisors p hξ hε hz
  rw [Submonoid.mem_comap, map_zero] at hm
  exact zero_notMem_nonZeroDivisors hm

include hε in
/-- Over a `p`-adically complete domain with a primitive root system, for any generator `ξ`
of the Fontaine kernel, the unramified coefficient field embeds in any localization of
crystalline plus periods at the multiplicative system of nonzero rational Tate periods. -/
theorem algebraMap_comp_unramifiedConstants_injective
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (ι : _root_.WittVector p k →+* O)
    (B : Type*) [CommRing B] [Algebra (BCrisPlus p ξ) B]
    [IsLocalization (Submonoid.closure periods) B] :
    Function.Injective ((algebraMap (BCrisPlus p ξ) B).comp (unramifiedConstants p ξ ι)) := by
  have : Nontrivial B := (IsLocalization.toLocalizationMap (Submonoid.closure periods) B).nontrivial
    (zero_notMem_closure_nonzero_rationalTateLogarithm p hξ hε)
  exact RingHom.injective _

end TauCeti.Perfectoid.BCrisPlus

/-! ## Galois action on the localization -/

noncomputable section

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
theorem closure_nonzero_rationalTateLogarithm_le_comap_galoisAction (g : G) :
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
    (⟨galoisAction hξ g s, by
      exact closure_nonzero_rationalTateLogarithm_le_comap_galoisAction hξ g s.property⟩ : Dₜ)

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
        exact closure_nonzero_rationalTateLogarithm_le_comap_galoisAction hξ g s.property⟩ := by
  let _ := plusAction hξ G
  rw [smul_eq_localizationRingEnd, TauCeti.IsLocalization.localizationRingEnd_mk' _ _ g a s
    (by
      rw [plusAction_smul]
      exact closure_nonzero_rationalTateLogarithm_le_comap_galoisAction hξ g s.property)]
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
