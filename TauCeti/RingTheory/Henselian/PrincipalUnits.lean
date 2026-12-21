/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.LinearTopology
import TauCeti.RingTheory.LocalRing.UnitFiltration

/-!
# Roots of principal-unit characters

For a Henselian pair $(R,I)$ and an exponent $n$ invertible in $R$, raising to the
$n$-th power is an automorphism of $1 + I$. It preserves and reflects congruences
modulo every ideal. By `IsLinearTopology.continuous_of_continuous_pow_of_sub_one_mem`,
taking roots therefore preserves continuity for any linear topology.

In particular, two continuous determinants with the same reduction have a unique
principal-unit twisting character relating them in rank $n$. In rank two this
requires two to be a unit for the general existence and uniqueness statement.

## References

* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Lemma 7.10
  and its proof, for the change of determinant by twisting.
-/

public section

variable {R : Type*} [CommRing R] {I : Ideal R} {n : ℕ}

namespace Ideal

variable (I) [HenselianRing R I]

/-- The power automorphism of the principal units of a Henselian pair. -/
noncomputable def principalUnitGroupPowEquiv (hn : IsUnit (n : R)) :
    I.principalUnitGroup ≃* I.principalUnitGroup := by
  refine MulEquiv.ofBijective (powMonoidHom n)
    ⟨pow_injective_principalUnitGroup HenselianRing.jac hn, ?_⟩
  intro u
  obtain ⟨a, ha, haI⟩ := TauCeti.HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem
    (J := I) le_rfl hn (mem_principalUnitGroup.mp u.property)
  have hau := isUnit_of_sub_one_mem_jacobson a (HenselianRing.jac haI)
  refine ⟨⟨hau.unit, mem_principalUnitGroup.mpr haI⟩, ?_⟩
  apply Subtype.ext
  apply Units.ext
  simpa only [powMonoidHom_apply, Subgroup.coe_pow, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec] using ha

@[simp]
theorem principalUnitGroupPowEquiv_apply (hn : IsUnit (n : R)) (u : I.principalUnitGroup) :
    I.principalUnitGroupPowEquiv hn u = u ^ n := (rfl)

@[simp]
theorem principalUnitGroupPowEquiv_symm_apply_pow (hn : IsUnit (n : R))
    (u : I.principalUnitGroup) :
    (I.principalUnitGroupPowEquiv hn).symm u ^ n = u :=
  (I.principalUnitGroupPowEquiv hn).apply_symm_apply u

end Ideal

/-- On functions congruent to one, continuity of a power with unit exponent
implies continuity of the function itself in a linear topology. -/
theorem IsLinearTopology.continuous_of_continuous_pow_of_sub_one_mem
    {X : Type*} [TopologicalSpace X]
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalAddGroup R]
    [IsLinearTopology R R] {I : Ideal R} {n : ℕ}
    (hI : I ≤ Ring.jacobson R) (hn : IsUnit (n : R))
    {f : X → R} (hf : ∀ x, f x - 1 ∈ I) (hp : Continuous fun x ↦ f x ^ n) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hp' := tendsto_sub_nhds_zero_iff.mpr (hp.tendsto x)
  apply tendsto_sub_nhds_zero_iff.mp
  rw [IsLinearTopology.hasBasis_ideal.tendsto_right_iff] at hp' ⊢
  intro J hJ
  filter_upwards [hp' J hJ] with y hy
  have hyx : f y - f x ∈ Ring.jacobson R := by simpa using hI (I.sub_mem (hf y) (hf x))
  exact (J.pow_sub_pow_mem_iff_of_sub_mem_jacobson hn hyx
    (Ideal.isUnit_of_sub_one_mem_jacobson _ (hI (hf x)))).mp hy

variable [TopologicalSpace R] [IsTopologicalRing R] [IsLinearTopology R R]

namespace ContinuousMonoidHom

variable {G : Type*} [Monoid G] [TopologicalSpace G] [HenselianRing R I]

/-- A continuous principal-unit character has a unique continuous principal-unit
`n`-th root when `n` is a unit. The source monoid need not be profinite. -/
theorem existsUnique_pow_eq_of_mem_principalUnitGroup (χ : G →ₜ* Rˣ)
    (hn : IsUnit (n : R)) (hχ : ∀ g, χ g ∈ I.principalUnitGroup) :
    ∃! μ : G →ₜ* Rˣ, (∀ g, μ g ∈ I.principalUnitGroup) ∧ ∀ g, μ g ^ n = χ g := by
  let ψ := (I.principalUnitGroupPowEquiv hn).symm.toMonoidHom.comp
    (χ.toMonoidHom.codRestrict I.principalUnitGroup hχ)
  let μ := I.principalUnitGroup.subtype.comp ψ
  have hm (g : G) : μ g ∈ I.principalUnitGroup := (ψ g).property
  have hp (g : G) : μ g ^ n = χ g :=
    congrArg Subtype.val (I.principalUnitGroupPowEquiv_symm_apply_pow hn ⟨χ g, hχ g⟩)
  have hcont {f : G → Rˣ} (hf : ∀ g, f g ∈ I.principalUnitGroup)
      (hpow : Continuous fun g ↦ f g ^ n) : Continuous fun g ↦ (f g : R) := by
    apply IsLinearTopology.continuous_of_continuous_pow_of_sub_one_mem HenselianRing.jac hn
      (fun g ↦ Ideal.mem_principalUnitGroup.mp (hf g))
    simp only [← Units.val_pow_eq_pow_val]
    exact Units.continuous_val.comp hpow
  have hc : Continuous μ := Units.continuous_iff.mpr
    ⟨hcont hm (by simp only [hp]; exact χ.continuous),
      hcont (f := fun g ↦ (μ g)⁻¹) (fun g ↦ I.principalUnitGroup.inv_mem (hm g))
        (by simp only [inv_pow, hp]; exact χ.continuous.inv)⟩
  refine ⟨⟨μ, hc⟩, ⟨hm, hp⟩, ?_⟩
  rintro ν ⟨hv, hvp⟩
  ext g : 1
  apply congrArg Subtype.val (Ideal.pow_injective_principalUnitGroup
    HenselianRing.jac hn (a₁ := ⟨ν g, hv g⟩) (a₂ := ψ g) ?_)
  exact Subtype.ext ((hvp g).trans (hp g).symm)

open IsLocalRing

/-- Change of determinant by a residually trivial twist. For two continuous characters
with equal reduction, there is a unique continuous character reducing to one whose
`n`-th power times the first character is the second. -/
theorem existsUnique_pow_mul_eq_of_residue_eq [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (χ χ' : G →ₜ* Rˣ)
    (hn : IsUnit (n : R)) (he : ∀ g, residue R (χ' g) = residue R (χ g)) :
    ∃! μ : G →ₜ* Rˣ, (∀ g, residue R (μ g) = 1) ∧
      μ.toMonoidHom ^ n * χ.toMonoidHom = χ'.toMonoidHom := by
  have hdiv (g : G) : (χ' / χ) g ∈ (maximalIdeal R).principalUnitGroup := by
    rw [← ker_residue, Ideal.principalUnitGroup_ker, div_apply, MonoidHom.div_mem_ker_iff]
    exact Units.ext (he g)
  have heq (μ : G →ₜ* Rˣ) :
      ((∀ g, residue R (μ g) = 1) ∧ μ.toMonoidHom ^ n * χ.toMonoidHom = χ'.toMonoidHom) ↔
      ((∀ g, μ g ∈ (maximalIdeal R).principalUnitGroup) ∧ ∀ g, μ g ^ n = (χ' / χ) g) := by
    simp only [← TauCeti.IsLocalRing.unitFiltration_one R,
      TauCeti.IsLocalRing.mem_unitFiltration_one_iff_residue_eq_one,
      MonoidHom.ext_iff, mul_apply, pow_apply,
      div_apply, eq_div_iff_mul_eq']
    rfl
  simp_rw [heq]
  exact (χ' / χ).existsUnique_pow_eq_of_mem_principalUnitGroup hn hdiv

end ContinuousMonoidHom
