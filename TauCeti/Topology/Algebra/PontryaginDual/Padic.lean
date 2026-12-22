/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.IntegerQuotient
public import TauCeti.NumberTheory.Padics.PruferQuotient
public import TauCeti.Topology.Algebra.PontryaginDual.ZMod
import TauCeti.NumberTheory.Padics.InverseLimit
import TauCeti.Topology.Algebra.PontryaginDual.Limits
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.GroupTheory.Torsion.Basic

/-!
# Pontryagin duality for p-adic integers

The dual of the discrete quotient of the p-adic field by its integers identifies with
the additive group of p-adic integers. The cyclic levels of the quotient give finite
dual coordinates, and restriction between these levels corresponds to reduction.
-/

public section

open Function Multiplicative Topology

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

local notation "D" => ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

private noncomputable def level (n : ℕ) : Subgroup (Multiplicative D) :=
  (padicQuotientLevel p n).toMultiplicative.range

private noncomputable def levelEquiv (n : ℕ) :
    Multiplicative (ZMod (p ^ n)) ≃ₜ* level p n where
  toMulEquiv := MonoidHom.ofInjective (padicQuotientLevel_injective p n)
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

private theorem levelEquiv_coe (n : ℕ) (a : Multiplicative (ZMod (p ^ n))) :
    ((levelEquiv p n a : level p n) : Multiplicative D) =
      ofAdd (padicQuotientLevel p n a.toAdd) := rfl

private theorem monotone_level : Monotone (level p) := by
  intro m n h x hx
  obtain ⟨a, rfl⟩ := hx
  refine ⟨ofAdd (((p ^ n / p ^ m * a.toAdd.val : ℕ) : ZMod (p ^ n))), ?_⟩
  exact congrArg ofAdd
    (by rw [toAdd_ofAdd, padicQuotientLevel_natCast_div_mul p h, ZMod.natCast_zmod_val])

private theorem iSup_level : ⨆ n, level p n = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨n, a, ha⟩ := exists_padicQuotientLevel_eq p x.toAdd
  exact le_iSup (level p) n ⟨ofAdd a, congrArg ofAdd ha⟩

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
    simp only [c, k, toAdd_ofAdd, padicQuotientLevel_natCast_div_mul p h, ZMod.natCast_zmod_val]
  rw [PontryaginDual.map_apply, hc, levelDual_apply, levelDual_apply]
  exact zmodPairing_natCast_div_mul (pow_dvd_pow p h) a.toAdd b.toAdd

private noncomputable def levelResidue (χ : PontryaginDual (Multiplicative D)) (n : ℕ) :
    Multiplicative (ZMod (p ^ n)) :=
  (levelDual p n).symm (PontryaginDual.restrictPi (level p) χ n)

private theorem levelResidue_compatible (χ : PontryaginDual (Multiplicative D))
    {m n : ℕ} (h : m ≤ n) :
    ZMod.cast (levelResidue p χ n).toAdd = (levelResidue p χ m).toAdd := by
  apply ofAdd.injective
  apply (levelDual p m).injective
  rw [← levelDual_restrict p h]
  simp only [levelResidue, ContinuousMulEquiv.apply_symm_apply]
  apply PontryaginDual.ext
  intro x
  simp [PontryaginDual.restrictPi_apply, PontryaginDual.map_apply,
    ContinuousMonoidHom.subgroupInclusion_apply, ContinuousMonoidHom.subgroupSubtype_apply]

private noncomputable def dualToLimit :
    PontryaginDual (Multiplicative D) →* Multiplicative (PadicInt.inverseLimit p) where
  toFun χ := ofAdd ⟨fun n ↦ (levelResidue p χ n).toAdd,
    PadicInt.mem_inverseLimit_iff.mpr fun _ _ h ↦ levelResidue_compatible p χ h⟩
  map_one' := by
    apply toAdd.injective
    apply Subtype.ext
    funext n
    simp [levelResidue]
  map_mul' χ ψ := by
    apply toAdd.injective
    apply Subtype.ext
    funext n
    simp [levelResidue]

private theorem dualToLimit_apply (χ : PontryaginDual (Multiplicative D)) (n : ℕ) :
    (dualToLimit p χ).toAdd.val n = (levelResidue p χ n).toAdd := rfl

private theorem dualToLimit_continuous : Continuous (dualToLimit p) := by
  exact (continuous_pi fun n ↦ (levelDual p n).symm.continuous.comp
    ((continuous_apply n).comp (PontryaginDual.restrictPi (level p)).continuous)).subtype_mk _

private theorem dualToLimit_bijective : Bijective (dualToLimit p) := by
  constructor
  · intro χ ψ h
    apply PontryaginDual.restrictPi_injective (level p) (by rw [iSup_level]; exact dense_univ)
    funext n
    apply (levelDual p n).symm.injective
    have hn := congrArg (fun x : Multiplicative (PadicInt.inverseLimit p) ↦ x.toAdd.val n) h
    rw [dualToLimit_apply, dualToLimit_apply] at hn
    exact toAdd.injective hn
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
      apply PontryaginDual.ext
      intro x
      simp only [PontryaginDual.map_apply, ContinuousMonoidHom.subgroupInclusion_apply]
      exact congrArg (ψ (max m n)) (Subtype.ext (by simp only [Subgroup.coe_inclusion]))
    obtain ⟨χ, hχ⟩ := hr
    refine ⟨χ, ?_⟩
    apply toAdd.injective
    apply Subtype.ext
    funext n
    have hn := congrFun hχ n
    rw [dualToLimit_apply, levelResidue, hn]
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
      (levelResidue p χ n).toAdd := by
  simp only [padicQuotientDualEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.coe_ofBijectiveOfCompact]
  rw [← ofAdd_toAdd (dualToLimit p χ), PadicInt.inverseLimitContinuousMulEquiv_symm_apply,
    toAdd_ofAdd, ← RingHom.comp_apply, PadicInt.toZModPow_fromInverseLimit,
    PadicInt.inverseLimit.proj_apply, dualToLimit_apply]

/-- On the cyclic element represented by `b / p ^ n`, the character is the standard
pairing with the residue of its p-adic coordinate. -/
theorem padicQuotientDualEquiv_apply_level (χ : PontryaginDual (Multiplicative D)) (n : ℕ)
    (b : ZMod (p ^ n)) :
    χ (ofAdd (padicQuotientLevel p n b)) =
      zmodPairing _ (ofAdd (PadicInt.toZModPow n (padicQuotientDualEquiv p χ).toAdd))
        (ofAdd b) := by
  rw [padicQuotientDualEquiv_toZModPow, ofAdd_toAdd, ← levelDual_apply]
  simp only [levelResidue, ContinuousMulEquiv.apply_symm_apply, PontryaginDual.restrictPi_apply,
    PontryaginDual.map_apply, ContinuousMonoidHom.subgroupSubtype_apply, levelEquiv_coe,
    toAdd_ofAdd]

/-- The character associated with a p-adic integer evaluates on each finite cyclic level
by reduction of that integer. -/
@[simp]
theorem padicQuotientDualEquiv_symm_apply_level (x : ℤ_[p]) (n : ℕ) (b : ZMod (p ^ n)) :
    (padicQuotientDualEquiv p).symm (ofAdd x) (ofAdd (padicQuotientLevel p n b)) =
      zmodPairing _ (ofAdd (PadicInt.toZModPow n x)) (ofAdd b) := by
  rw [padicQuotientDualEquiv_apply_level, ContinuousMulEquiv.apply_symm_apply, toAdd_ofAdd]

-- State torsion with the multiplicative type tag explicitly so that the biduality
-- equations can be rewritten without unfolding the additive definition of torsion.
private theorem isMulTorsion_padicQuotient : IsMulTorsion (Multiplicative D) := by
  intro x
  cases x with | ofAdd y =>
  rw [isOfFinOrder_ofAdd_iff]
  exact (isAddPGroup_padicQuotient p).isAddTorsion (Fact.out : p.Prime).ne_zero y

/-- By biduality, the Pontryagin dual of the additive group of p-adic integers is the
discrete Prüfer p-group. -/
noncomputable def padicIntDualEquiv :
    PontryaginDual (Multiplicative ℤ_[p]) ≃ₜ* Multiplicative D :=
  (padicQuotientDualEquiv p).pontryaginDual.trans
    (isMulTorsion_padicQuotient p).pontryaginDualEvalEquivOfDiscrete.symm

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
theorem padicIntDualEquiv_symm_apply (x : Multiplicative D) (a : Multiplicative ℤ_[p]) :
    (padicIntDualEquiv p).symm x a = (padicQuotientDualEquiv p).symm a x := by
  simpa using (apply_padicIntDualEquiv p ((padicIntDualEquiv p).symm x)
    ((padicQuotientDualEquiv p).symm a)).symm

end TauCeti
