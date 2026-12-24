/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.IntegerQuotient
public import TauCeti.NumberTheory.Padics.PruferQuotient
public import TauCeti.Topology.Algebra.PontryaginDual.ZMod
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.NumberTheory.Padics.InverseLimit
import TauCeti.Topology.Algebra.PontryaginDual.Limits
import TauCeti.Topology.Algebra.PontryaginDual.Profinite
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.GroupTheory.Torsion.Basic

/-!
# Pontryagin duality for p-adic integers

The dual of the discrete quotient of the p-adic field by its integers identifies with
the additive group of p-adic integers. The cyclic levels of the quotient give finite
dual coordinates, and restriction between these levels corresponds to reduction. The comparison
uses `PontryaginDual.restrictPi_injective`, `PontryaginDual.range_restrictPi_of_directed` and
`PadicInt.inverseLimitContinuousMulEquiv`. The reverse duality uses
`IsMulTorsion.pontryaginDualEvalEquivOfDiscrete`.
-/

public section

open Function Multiplicative Topology

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

local notation "D" => ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

private noncomputable def level (n : ℕ) : Subgroup (Multiplicative D) :=
  (AddSubgroup.torsionBy D ((p : ℤ) ^ n)).toSubgroup

private noncomputable def levelEquiv (n : ℕ) :
    Multiplicative (ZMod (p ^ n)) ≃ₜ* level p n where
  toMulEquiv := (padicQuotientLevelEquiv p n).toMultiplicative
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

private theorem levelEquiv_coe (n : ℕ) (a : Multiplicative (ZMod (p ^ n))) :
    ((levelEquiv p n a : level p n) : Multiplicative D) =
      ofAdd (padicQuotientLevelMap p n a.toAdd) := by
  exact congrArg ofAdd (padicQuotientLevelEquiv_apply_coe p n a.toAdd)

private theorem monotone_level : Monotone (level p) := by
  exact AddSubgroup.toSubgroup.monotone.comp (AddSubgroup.monotone_torsionBy_pow (p : ℤ))

private theorem iSup_level : ⨆ n, level p n = ⊤ := by
  simp only [level, ← map_iSup,
    (isAddPGroup_padicQuotient p).iSup_torsionBy_pow_eq_top, OrderIso.map_top]

private noncomputable def levelDual (n : ℕ) :
    Multiplicative (ZMod (p ^ n)) ≃ₜ* PontryaginDual (level p n) :=
  (ZMod.pontryaginDualEquiv (p ^ n)).trans (levelEquiv p n).symm.pontryaginDual

private theorem levelDual_apply (n : ℕ) (a b : Multiplicative (ZMod (p ^ n))) :
    levelDual p n a (levelEquiv p n b) = zmodPairing _ a b := by
  simp [levelDual]

private theorem levelDual_restrict {m n : ℕ} (h : m ≤ n)
    (a : Multiplicative (ZMod (p ^ n))) :
    PontryaginDual.map (ContinuousMonoidHom.subgroupInclusion (monotone_level p h))
      (levelDual p n a) =
      levelDual p m (ofAdd (ZMod.cast a.toAdd)) := by
  apply PontryaginDual.ext
  intro b
  obtain ⟨b, rfl⟩ := (levelEquiv p m).surjective b
  let k := p ^ n / p ^ m
  let c : Multiplicative (ZMod (p ^ n)) := ofAdd ((k * b.toAdd.val : ℕ) : ZMod (p ^ n))
  have hc : ContinuousMonoidHom.subgroupInclusion (monotone_level p h) (levelEquiv p m b) =
      levelEquiv p n c := by
    apply Subtype.ext
    rw [ContinuousMonoidHom.subgroupInclusion_apply, Subgroup.coe_inclusion,
      levelEquiv_coe, levelEquiv_coe]
    simp only [c, k, toAdd_ofAdd, padicQuotientLevelMap_natCast_div_mul p h, ZMod.natCast_zmod_val]
  rw [PontryaginDual.map_apply, hc, levelDual_apply, levelDual_apply]
  exact zmodPairing_natCast_div_mul (pow_dvd_pow p h) a.toAdd b.toAdd

private noncomputable def levelResidue (n : ℕ) :
    PontryaginDual (Multiplicative D) →* Multiplicative (ZMod (p ^ n)) :=
  (levelDual p n).symm.toMonoidHom.comp
    (PontryaginDual.map (ContinuousMonoidHom.subgroupSubtype (level p n))).toMonoidHom

private theorem levelResidue_apply (χ : PontryaginDual (Multiplicative D)) (n : ℕ) :
    levelResidue p n χ = (levelDual p n).symm (PontryaginDual.restrictPi (level p) χ n) := by
  simp [levelResidue]

private theorem levelResidue_compatible (χ : PontryaginDual (Multiplicative D))
    {m n : ℕ} (h : m ≤ n) :
    ZMod.cast (levelResidue p n χ).toAdd = (levelResidue p m χ).toAdd := by
  apply ofAdd.injective
  apply (levelDual p m).injective
  rw [← levelDual_restrict p h]
  simp only [levelResidue_apply, ofAdd_toAdd, ContinuousMulEquiv.apply_symm_apply,
    PontryaginDual.restrictPi_apply]
  -- There is no `ContinuousMonoidHom.comp_apply` lemma, so we use definitional
  -- equality to express the nested applications as a bundled composition.
  change ((PontryaginDual.map (ContinuousMonoidHom.subgroupInclusion (monotone_level p h))).comp
    (PontryaginDual.map (ContinuousMonoidHom.subgroupSubtype (level p n)))) χ = _
  rw [← PontryaginDual.map_comp, ContinuousMonoidHom.subgroupSubtype_comp_subgroupInclusion]

private noncomputable def dualToLimit :
    PontryaginDual (Multiplicative D) →* Multiplicative (PadicInt.inverseLimit p) :=
  ((MulEquiv.piMultiplicative (fun n ↦ ZMod (p ^ n))).symm.toMonoidHom.comp
    (MonoidHom.pi (levelResidue p))).codRestrict
    (PadicInt.inverseLimit p).toAddSubgroup.toSubgroup fun χ ↦
      PadicInt.mem_inverseLimit_iff.mpr fun _ _ h ↦ levelResidue_compatible p χ h

private theorem dualToLimit_apply (χ : PontryaginDual (Multiplicative D)) (n : ℕ) :
    (dualToLimit p χ).toAdd.val n = (levelResidue p n χ).toAdd := rfl

private theorem dualToLimit_continuous : Continuous (dualToLimit p) := by
  -- Unpack the bundled homomorphism: `MonoidHom.pi` collects the residue
  -- coordinates, `MulEquiv.piMultiplicative` moves the multiplicative tag
  -- outside the product, and `codRestrict` packages the compatible tuple
  -- as an element of the inverse limit.
  change Continuous (fun χ ↦ ofAdd (⟨fun n ↦ (levelResidue p n χ).toAdd, _⟩ :
    PadicInt.inverseLimit p))
  apply continuous_ofAdd.comp
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  simp only [levelResidue_apply]
  exact continuous_toAdd.comp ((levelDual p n).symm.continuous.comp
    ((continuous_apply n).comp (PontryaginDual.restrictPi (level p)).continuous))

private theorem dualToLimit_bijective : Bijective (dualToLimit p) := by
  constructor
  · intro χ ψ h
    apply PontryaginDual.restrictPi_injective (level p) (by rw [iSup_level]; exact dense_univ)
    funext n
    apply (levelDual p n).symm.injective
    have hn := congrArg (fun x : Multiplicative (PadicInt.inverseLimit p) ↦ x.toAdd.val n) h
    rw [dualToLimit_apply, dualToLimit_apply] at hn
    simpa only [levelResidue_apply] using toAdd.injective hn
  · intro a
    let ψ := fun n ↦ levelDual p n (ofAdd (a.toAdd.val n))
    have hr : ψ ∈ Set.range (PontryaginDual.restrictPi (level p)) := by
      rw [PontryaginDual.range_restrictPi_of_directed (level p) (monotone_level p).directed_le
        (fun _ ↦ isOpen_discrete _) (iSup_level p)]
      intro m n h
      -- Use a common finer level even if the inclusion is presented in the other order.
      have hmn : m ≤ max m n := le_max_left _ _
      have hnn : n ≤ max m n := le_max_right _ _
      have compat (j : ℕ) (hj : j ≤ max m n) :
          PontryaginDual.map (ContinuousMonoidHom.subgroupInclusion (monotone_level p hj))
            (ψ (max m n)) = ψ j := by
        dsimp only [ψ]
        rw [levelDual_restrict p hj, toAdd_ofAdd,
          PadicInt.mem_inverseLimit_iff.mp a.toAdd.property hj]
      rw [← compat n hnn, ← compat m hmn]
      -- There is no `ContinuousMonoidHom.comp_apply` lemma, so we use definitional
      -- equality to express the nested applications as a bundled composition.
      change ((PontryaginDual.map (ContinuousMonoidHom.subgroupInclusion h)).comp
        (PontryaginDual.map (ContinuousMonoidHom.subgroupInclusion (monotone_level p hnn))))
        (ψ (max m n)) = _
      rw [← PontryaginDual.map_comp, ContinuousMonoidHom.subgroupInclusion_comp_subgroupInclusion]
    obtain ⟨χ, hχ⟩ := hr
    refine ⟨χ, ?_⟩
    apply toAdd.injective
    apply Subtype.ext
    funext n
    have hn := congrFun hχ n
    rw [dualToLimit_apply, levelResidue_apply, hn]
    exact congrArg toAdd ((levelDual p n).symm_apply_apply _)

/-- The Pontryagin dual of the discrete Prüfer p-group is the additive group of p-adic integers,
with the finite dual coordinates given by the standard cyclic pairings. -/
noncomputable def padicQuotientDualEquiv :
    PontryaginDual (Multiplicative D) ≃ₜ* Multiplicative ℤ_[p] := by
  letI : T2Space (Multiplicative (PadicInt.inverseLimit p)) :=
    (PadicInt.inverseLimitContinuousMulEquiv p).toHomeomorph.t2Space
  exact (ContinuousMulEquiv.ofBijectiveOfCompact (dualToLimit p) (dualToLimit_continuous p)
    (dualToLimit_bijective p)).trans (PadicInt.inverseLimitContinuousMulEquiv p).symm

/-- The residue of a dual character is its coordinate in the dual of the corresponding
cyclic subgroup. -/
private theorem padicQuotientDualEquiv_toZModPow (χ : PontryaginDual (Multiplicative D)) (n : ℕ) :
    PadicInt.toZModPow n (padicQuotientDualEquiv p χ).toAdd =
      (levelResidue p n χ).toAdd := by
  simp only [padicQuotientDualEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.coe_ofBijectiveOfCompact]
  rw [← ofAdd_toAdd (dualToLimit p χ), PadicInt.inverseLimitContinuousMulEquiv_symm_apply,
    toAdd_ofAdd]
  simpa only [RingHom.comp_apply, PadicInt.inverseLimit.proj_apply, dualToLimit_apply] using
    DFunLike.congr_fun (PadicInt.toZModPow_fromInverseLimit p n) (dualToLimit p χ).toAdd

/-- On the cyclic element represented by `b / p ^ n`, the character is the standard
pairing with the residue of its p-adic coordinate. -/
theorem apply_padicQuotientLevelMap_eq_zmodPairing (χ : PontryaginDual (Multiplicative D))
    (n : ℕ) (b : ZMod (p ^ n)) :
    χ (ofAdd (padicQuotientLevelMap p n b)) =
      zmodPairing _ (ofAdd (PadicInt.toZModPow n (padicQuotientDualEquiv p χ).toAdd))
        (ofAdd b) := by
  rw [padicQuotientDualEquiv_toZModPow, ofAdd_toAdd, ← levelDual_apply]
  simp only [levelResidue_apply, ContinuousMulEquiv.apply_symm_apply,
    PontryaginDual.restrictPi_apply, PontryaginDual.map_apply,
    ContinuousMonoidHom.subgroupSubtype_apply, levelEquiv_coe, toAdd_ofAdd]

/-- The character associated with a p-adic integer evaluates on each finite cyclic level
by reduction of that integer. -/
@[simp]
theorem padicQuotientDualEquiv_symm_apply_apply_padicQuotientLevelMap
    (x : ℤ_[p]) (n : ℕ) (b : ZMod (p ^ n)) :
    (padicQuotientDualEquiv p).symm (ofAdd x) (ofAdd (padicQuotientLevelMap p n b)) =
      zmodPairing _ (ofAdd (PadicInt.toZModPow n x)) (ofAdd b) := by
  rw [apply_padicQuotientLevelMap_eq_zmodPairing, ContinuousMulEquiv.apply_symm_apply, toAdd_ofAdd]

/-- By biduality, the Pontryagin dual of the additive group of p-adic integers is the
discrete Prüfer p-group. -/
noncomputable def padicIntDualEquiv :
    PontryaginDual (Multiplicative ℤ_[p]) ≃ₜ* Multiplicative D :=
  (padicQuotientDualEquiv p).pontryaginDual.trans
    (IsMulTorsion.pontryaginDualEvalEquivOfDiscrete
      (IsAddTorsion.toMultiplicative
        ((isAddPGroup_padicQuotient p).isAddTorsion (Fact.out : p.Prime).ne_zero))).symm

/-- The two duality isomorphisms respect the evaluation pairing. -/
@[simp]
theorem apply_padicIntDualEquiv (χ : PontryaginDual (Multiplicative ℤ_[p]))
    (ψ : PontryaginDual (Multiplicative D)) :
    ψ (padicIntDualEquiv p χ) = χ (padicQuotientDualEquiv p ψ) := by
  rw [padicIntDualEquiv, ContinuousMulEquiv.trans_apply,
    IsMulTorsion.apply_pontryaginDualEvalEquivOfDiscrete_symm,
    ContinuousMulEquiv.pontryaginDual_apply]

/-- A character of the p-adic integers corresponding to a quotient element is evaluation
of the dual character associated to the input integer. -/
@[simp]
theorem padicIntDualEquiv_symm_apply_apply (x : Multiplicative D) (a : Multiplicative ℤ_[p]) :
    (padicIntDualEquiv p).symm x a = (padicQuotientDualEquiv p).symm a x := by
  simpa using (apply_padicIntDualEquiv p ((padicIntDualEquiv p).symm x)
    ((padicQuotientDualEquiv p).symm a)).symm

end TauCeti
