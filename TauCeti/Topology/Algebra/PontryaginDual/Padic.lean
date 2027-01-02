/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.IntegerQuotient
public import TauCeti.NumberTheory.Padics.PruferQuotient
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.PontryaginDual.Products
public import TauCeti.Topology.Algebra.PontryaginDual.ZMod
import Mathlib.SetTheory.Cardinal.Finsupp
import TauCeti.Algebra.Group.Equiv.TypeTags
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.GroupTheory.PGroup.TorsionBy
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.NumberTheory.Padics.InverseLimit
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.PontryaginDual.Limits
import TauCeti.Topology.Algebra.PontryaginDual.Profinite

/-!
# Pontryagin duality for p-adic integers

The characters of the finite cyclic subgroups of the Prüfer group are parametrized by residues.
`map_subgroupInclusion_padicQuotientLevelDualEquiv` identifies restriction along inclusions of
torsion subgroups with reduction of these residues.

`padicQuotientDualEquiv` identifies the dual of the discrete Prüfer group with the p-adic
integers. The formula `apply_padicQuotientLevelMap_eq_zmodPairing` evaluates a character
at level `n` using its residue modulo `p ^ n`. In the reverse direction, `padicIntDualEquiv`
identifies the dual of the p-adic integers with the Prüfer group. The identity
`apply_padicIntDualEquiv` relates the two maps by evaluation. For arbitrary powers,
`padicIntPiDualEquiv` identifies the characters with finitely supported families of elements
of the Prüfer group.
-/

public section

open Function Multiplicative Topology

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

local notation "D" => ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

/-- The subgroup of the Prüfer group killed by `p ^ n`, written multiplicatively for duality. -/
noncomputable def padicQuotientLevel (n : ℕ) : Subgroup (Multiplicative D) :=
  (AddSubgroup.torsionBy D ((p : ℤ) ^ n)).toSubgroup

/-- Membership at level `n` means that multiplication by `p ^ n` kills the element. -/
@[simp]
theorem mem_padicQuotientLevel_iff {n : ℕ} {x : Multiplicative D} :
    x ∈ padicQuotientLevel p n ↔ p ^ n • x.toAdd = 0 := by
  rw [padicQuotientLevel, ← Int.natCast_pow]
  exact AddSubgroup.torsionBy.nsmul_iff (x := x.toAdd)

/-- The continuous cyclic parametrization of the subgroup killed by `p ^ n`. -/
noncomputable def padicQuotientLevelContinuousMulEquiv (n : ℕ) :
    Multiplicative (ZMod (p ^ n)) ≃ₜ* padicQuotientLevel p n where
  toMulEquiv := (padicQuotientLevelEquiv p n).toMultiplicative
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- The continuous parametrization has underlying map `padicQuotientLevelMap`. -/
@[simp]
theorem padicQuotientLevelContinuousMulEquiv_coe (n : ℕ) (a : Multiplicative (ZMod (p ^ n))) :
    ((padicQuotientLevelContinuousMulEquiv p n a : padicQuotientLevel p n) : Multiplicative D) =
      ofAdd (padicQuotientLevelMap p n a.toAdd) := by
  exact congrArg ofAdd (padicQuotientLevelEquiv_apply_coe p n a.toAdd)

/-- The cyclic levels form an increasing family of subgroups. -/
theorem monotone_padicQuotientLevel : Monotone (padicQuotientLevel p) := by
  exact AddSubgroup.toSubgroup.monotone.comp (AddSubgroup.monotone_torsionBy_pow (p : ℤ))

/-- Every element of the Prüfer group belongs to some cyclic level. -/
theorem iSup_padicQuotientLevel : ⨆ n, padicQuotientLevel p n = ⊤ := by
  simp only [padicQuotientLevel, ← map_iSup,
    (isAddPGroup_padicQuotient p).iSup_torsionBy_pow_eq_top, OrderIso.map_top]

/-- Residues modulo `p ^ n` parametrize the continuous characters of the cyclic level
killed by `p ^ n`. -/
noncomputable def padicQuotientLevelDualEquiv (n : ℕ) :
    Multiplicative (ZMod (p ^ n)) ≃ₜ* PontryaginDual (padicQuotientLevel p n) :=
  (ZMod.pontryaginDualEquiv (p ^ n)).trans
    (padicQuotientLevelContinuousMulEquiv p n).symm.pontryaginDual

/-- A character at a cyclic level evaluates by the standard residue pairing. -/
@[simp]
theorem padicQuotientLevelDualEquiv_apply_apply (n : ℕ)
    (a b : Multiplicative (ZMod (p ^ n))) :
    padicQuotientLevelDualEquiv p n a (padicQuotientLevelContinuousMulEquiv p n b) =
      zmodPairing _ a b := by
  simp [padicQuotientLevelDualEquiv]

/-- Restricting a character from level `n` to level `m ≤ n` reduces its parameter modulo
`p ^ m`. This is the cyclic restriction law `ZMod.map_mulCastHom_pontryaginDualEquiv`
transported to the torsion subgroups of the Prüfer group. -/
theorem map_subgroupInclusion_padicQuotientLevelDualEquiv {m n : ℕ} (h : m ≤ n)
    (a : Multiplicative (ZMod (p ^ n))) :
    PontryaginDual.map (ContinuousMonoidHom.subgroupInclusion (monotone_padicQuotientLevel p h))
      (padicQuotientLevelDualEquiv p n a) =
      padicQuotientLevelDualEquiv p m (ofAdd (ZMod.cast a.toAdd)) := by
  have hd := pow_dvd_pow p h
  apply PontryaginDual.ext
  intro b
  obtain ⟨b, rfl⟩ := (padicQuotientLevelContinuousMulEquiv p m).surjective b
  let f : Multiplicative (ZMod (p ^ m)) →ₜ* Multiplicative (ZMod (p ^ n)) :=
    ⟨AddMonoidHom.toMultiplicative (ZMod.mulCastHom _ (Nat.mul_div_cancel' hd)),
      continuous_of_discreteTopology⟩
  have hc :
      ContinuousMonoidHom.subgroupInclusion (monotone_padicQuotientLevel p h)
        (padicQuotientLevelContinuousMulEquiv p m b) =
      padicQuotientLevelContinuousMulEquiv p n (f b) := by
    apply Subtype.ext
    rw [ContinuousMonoidHom.subgroupInclusion_apply, Subgroup.coe_inclusion,
      padicQuotientLevelContinuousMulEquiv_coe, padicQuotientLevelContinuousMulEquiv_coe]
    apply congrArg ofAdd
    have hf : (f b).toAdd = ZMod.mulCastHom _ (Nat.mul_div_cancel' hd) b.toAdd := rfl
    conv_rhs => rw [hf, ← ZMod.natCast_zmod_val (ZMod.mulCastHom _ _ _), ZMod.val_mulCastHom]
    rw [padicQuotientLevelMap_natCast_div_mul p h, ZMod.natCast_zmod_val]
  rw [PontryaginDual.map_apply, hc]
  simpa only [padicQuotientLevelDualEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.pontryaginDual_apply, ContinuousMulEquiv.symm_apply_apply,
    PontryaginDual.map_apply] using
    DFunLike.congr_fun (ZMod.map_mulCastHom_pontryaginDualEquiv hd a) b

private noncomputable def levelResidue (n : ℕ) :
    PontryaginDual (Multiplicative D) →* Multiplicative (ZMod (p ^ n)) :=
  (padicQuotientLevelDualEquiv p n).symm.toMonoidHom.comp
    (PontryaginDual.map (ContinuousMonoidHom.subgroupSubtype (padicQuotientLevel p n))).toMonoidHom

private theorem levelResidue_apply (χ : PontryaginDual (Multiplicative D)) (n : ℕ) :
    levelResidue p n χ =
      (padicQuotientLevelDualEquiv p n).symm
        (PontryaginDual.restrictPi (padicQuotientLevel p) χ n) := by
  simp [levelResidue]

private theorem levelResidue_compatible (χ : PontryaginDual (Multiplicative D))
    {m n : ℕ} (h : m ≤ n) :
    ZMod.cast (levelResidue p n χ).toAdd = (levelResidue p m χ).toAdd := by
  apply ofAdd.injective
  apply (padicQuotientLevelDualEquiv p m).injective
  rw [← map_subgroupInclusion_padicQuotientLevelDualEquiv p h]
  simp only [levelResidue_apply, ofAdd_toAdd, ContinuousMulEquiv.apply_symm_apply,
    PontryaginDual.restrictPi_apply, ← ContinuousMonoidHom.comp_toFun]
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
  have h : Continuous (fun χ n ↦ levelResidue p n χ) := by
    apply continuous_pi
    intro n
    simp only [levelResidue_apply]
    exact (padicQuotientLevelDualEquiv p n).symm.continuous.comp
      ((continuous_apply n).comp (PontryaginDual.restrictPi (padicQuotientLevel p)).continuous)
  apply Continuous.subtype_mk
  let e := ContinuousMulEquiv.piMultiplicative (fun n ↦ ZMod (p ^ n))
  have he : Continuous e.symm := e.symm.continuous
  have hc := he.comp h
  simp only [Function.comp_def, e, ContinuousMulEquiv.piMultiplicative_symm_apply] at hc
  exact hc

private theorem dualToLimit_bijective : Bijective (dualToLimit p) := by
  constructor
  · intro χ ψ h
    apply PontryaginDual.restrictPi_injective (padicQuotientLevel p)
      (by rw [iSup_padicQuotientLevel]; exact dense_univ)
    funext n
    apply (padicQuotientLevelDualEquiv p n).symm.injective
    have hn := congrArg (fun x : Multiplicative (PadicInt.inverseLimit p) ↦ x.toAdd.val n) h
    rw [dualToLimit_apply, dualToLimit_apply] at hn
    simpa only [levelResidue_apply] using toAdd.injective hn
  · intro a
    let ψ := fun n ↦ padicQuotientLevelDualEquiv p n (ofAdd (a.toAdd.val n))
    have hr : ψ ∈ Set.range (PontryaginDual.restrictPi (padicQuotientLevel p)) := by
      rw [PontryaginDual.range_restrictPi_of_directed (padicQuotientLevel p)
        (monotone_padicQuotientLevel p).directed_le
        (fun _ ↦ isOpen_discrete _) (iSup_padicQuotientLevel p)]
      intro m n h
      -- Use a common finer level even if the inclusion is presented in the other order.
      have hmn : m ≤ max m n := le_max_left _ _
      have hnn : n ≤ max m n := le_max_right _ _
      have compat (j : ℕ) (hj : j ≤ max m n) :
          PontryaginDual.map (ContinuousMonoidHom.subgroupInclusion
            (monotone_padicQuotientLevel p hj))
            (ψ (max m n)) = ψ j := by
        dsimp only [ψ]
        rw [map_subgroupInclusion_padicQuotientLevelDualEquiv p hj, toAdd_ofAdd,
          PadicInt.mem_inverseLimit_iff.mp a.toAdd.property hj]
      rw [← compat n hnn, ← compat m hmn, ← ContinuousMonoidHom.comp_toFun,
        ← PontryaginDual.map_comp, ContinuousMonoidHom.subgroupInclusion_comp_subgroupInclusion]
    obtain ⟨χ, hχ⟩ := hr
    refine ⟨χ, ?_⟩
    apply toAdd.injective
    apply Subtype.ext
    funext n
    have hn := congrFun hχ n
    rw [dualToLimit_apply, levelResidue_apply, hn]
    exact congrArg toAdd ((padicQuotientLevelDualEquiv p n).symm_apply_apply _)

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
  rw [padicQuotientDualEquiv_toZModPow, ofAdd_toAdd, ← padicQuotientLevelDualEquiv_apply_apply]
  simp only [levelResidue_apply, ContinuousMulEquiv.apply_symm_apply,
    PontryaginDual.restrictPi_apply, PontryaginDual.map_apply,
    ContinuousMonoidHom.subgroupSubtype_apply, padicQuotientLevelContinuousMulEquiv_coe,
    toAdd_ofAdd]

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
      (isMulTorsion_multiplicative_iff.mpr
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

/-- The discrete character group of a product of copies of the p-adic integers is the
direct sum of the corresponding Prüfer groups. -/
noncomputable def padicIntPiDualEquiv (ι : Type*) :
    Additive (PontryaginDual (Multiplicative (ι → ℤ_[p]))) ≃+ (ι →₀ D) :=
  let e := ContinuousMulEquiv.piMultiplicative fun _ : ι ↦ ℤ_[p]
  (e.symm.pontryaginDual.toMulEquiv.toAdditive.trans
    (PontryaginDual.piAddEquivFinsupp ι (Multiplicative ℤ_[p]))).trans
      (Finsupp.mapRange.addEquiv (padicIntDualEquiv p).toMulEquiv.toAdditiveLeft)

/-- The component at `i` corresponds to restriction along the `i`-th coordinate inclusion. -/
@[simp]
theorem padicQuotientDualEquiv_symm_apply_padicIntPiDualEquiv_apply (ι : Type*) [DecidableEq ι]
    (χ : Additive (PontryaginDual (Multiplicative (ι → ℤ_[p])))) (i : ι)
    (x : ℤ_[p]) :
    (padicQuotientDualEquiv p).symm (ofAdd x) (ofAdd (padicIntPiDualEquiv p ι χ i)) =
      χ.toMul (ofAdd (Pi.single i x)) := by
  rw [← padicIntDualEquiv_symm_apply_apply]
  simp [padicIntPiDualEquiv, ← MulEquiv.funMultiplicative_ofAdd_single,
    MulEquiv.funMultiplicative, ContinuousMulEquiv.piMultiplicative_symm_apply]

/-- The character reconstructed from a finitely supported family evaluates by multiplying
the pairings of the corresponding coordinates. -/
@[simp]
theorem padicIntPiDualEquiv_symm_apply_apply (ι : Type*) (ψ : ι →₀ D)
    (x : Multiplicative (ι → ℤ_[p])) :
    ((padicIntPiDualEquiv p ι).symm ψ).toMul x =
      ∏ᶠ i, (padicQuotientDualEquiv p).symm (ofAdd (x.toAdd i)) (ofAdd (ψ i)) := by
  simp [padicIntPiDualEquiv, ContinuousMulEquiv.pontryaginDual_symm_apply,
    ContinuousMulEquiv.piMultiplicative_apply]

open Cardinal in
/-- For an infinite product, the discrete dual has as many elements as the product has
coordinates. The infinite rank assumption is necessary since the dual is infinite in rank one. -/
@[simp]
theorem mk_pontryaginDual_multiplicative_pi_padicInt (ι : Type*) [Infinite ι] :
    #(PontryaginDual (Multiplicative (ι → ℤ_[p]))) = #ι := by
  have : Countable D := (ratCirclePrimaryEquivPadicQuotient p).surjective.countable
  have : Nontrivial (ZMod (p ^ 1)) := by simpa using (inferInstance : Nontrivial (ZMod p))
  have : Nontrivial D := (padicQuotientLevelMap_injective p 1).nontrivial
  rw [mk_congr (Additive.ofMul.trans (padicIntPiDualEquiv p ι).toEquiv),
    mk_finsupp_lift_of_infinite, lift_uzero]
  exact max_eq_left ((by simp : lift (Cardinal.mk D) ≤ ℵ₀).trans (aleph0_le_mk ι))

end TauCeti
