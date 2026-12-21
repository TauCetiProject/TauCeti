/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.LocallyConstant
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.Group.Units

/-!
# Roots of principal-unit characters

For a Henselian pair $(R,I)$ and an exponent $n$ invertible in $R$, raising to the
$n$-th power is an automorphism of $1 + I$. It preserves and reflects congruences
at every depth, so taking the unique root in this group preserves adic continuity.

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

/-- On elements congruent to one modulo an ideal in the Jacobson radical,
a unit exponent preserves and reflects congruence modulo any ideal. -/
theorem pow_sub_pow_mem_iff_of_sub_one_mem (J : Ideal R) {I : Ideal R} (hI : I ≤ Ring.jacobson R)
    (hn : IsUnit (n : R)) {x y : R} (hx : x - 1 ∈ I) (hy : y - 1 ∈ I) :
    x ^ n - y ^ n ∈ J ↔ x - y ∈ J := by
  have hx' : Quotient.mk I x = 1 := (Quotient.eq.mpr hx).trans (map_one _)
  have hy' : Quotient.mk I y = 1 := (Quotient.eq.mpr hy).trans (map_one _)
  have := isLocalHom_of_le_jacobson hI
  have hu : IsUnit (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) :=
    isUnit_of_map_unit (Quotient.mk I) _ (by simpa [hx', hy'] using hn.map (Quotient.mk I))
  rw [← geom_sum₂_mul, J.unit_mul_mem_iff_mem hu]

/-- Raising principal units to a unit exponent is injective even without Henselianity. -/
theorem pow_injective_principalUnitGroup (hI : I ≤ Ring.jacobson R) (hn : IsUnit (n : R)) :
    Function.Injective (fun u : I.principalUnitGroup ↦ u ^ n) := by
  intro u v huv
  apply Subtype.ext
  apply Units.ext
  have h := pow_sub_pow_mem_iff_of_sub_one_mem ⊥ hI hn
    (mem_principalUnitGroup.mp u.property) (mem_principalUnitGroup.mp v.property)
  simpa only [mem_bot, sub_eq_zero] using h.mp (by
    rw [mem_bot, sub_eq_zero, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
    exact congrArg (fun w : I.principalUnitGroup ↦ (w.val : R)) huv)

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

variable [TopologicalSpace R]

/-- On functions congruent to one, continuity of a power with unit exponent
implies continuity of the function itself in the adic topology. -/
theorem IsAdic.continuous_of_continuous_pow_of_sub_one_mem {X : Type*} [TopologicalSpace X]
    (h : IsAdic I) (hI : I ≤ Ring.jacobson R) (hn : IsUnit (n : R))
    {f : X → R} (hf : ∀ x, f x - 1 ∈ I) (hp : Continuous fun x ↦ f x ^ n) :
    Continuous f := by
  simp only [h.continuous_iff_forall_isLocallyConstant, IsLocallyConstant.iff_eventually_eq,
    Ideal.Quotient.eq, Ideal.pow_sub_pow_mem_iff_of_sub_one_mem _ hI hn (hf _) (hf _)] at hp ⊢
  exact hp

namespace ContinuousMonoidHom

variable {G : Type*} [Monoid G] [TopologicalSpace G] [HenselianRing R I]

/-- A continuous principal-unit character has a unique continuous principal-unit
`n`-th root when `n` is a unit. The source monoid need not be profinite. -/
theorem existsUnique_pow_eq_of_mem_principalUnitGroup (χ : G →ₜ* Rˣ)
    (h : IsAdic I) (hn : IsUnit (n : R)) (hχ : ∀ g, χ g ∈ I.principalUnitGroup) :
    ∃! μ : G →ₜ* Rˣ, (∀ g, μ g ∈ I.principalUnitGroup) ∧ ∀ g, μ g ^ n = χ g := by
  let ψ := (I.principalUnitGroupPowEquiv hn).symm.toMonoidHom.comp
    (χ.toMonoidHom.codRestrict I.principalUnitGroup hχ)
  let μ := I.principalUnitGroup.subtype.comp ψ
  have hm (g : G) : μ g ∈ I.principalUnitGroup := (ψ g).property
  have hp (g : G) : μ g ^ n = χ g :=
    congrArg Subtype.val (I.principalUnitGroupPowEquiv_symm_apply_pow hn ⟨χ g, hχ g⟩)
  have hc : Continuous μ := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · apply h.continuous_of_continuous_pow_of_sub_one_mem HenselianRing.jac hn
        (fun g ↦ Ideal.mem_principalUnitGroup.mp (hm g))
      simp only [← Units.val_pow_eq_pow_val, hp]
      exact Units.continuous_val.comp χ.continuous
    · apply h.continuous_of_continuous_pow_of_sub_one_mem HenselianRing.jac hn
        (fun g ↦ Ideal.mem_principalUnitGroup.mp (I.principalUnitGroup.inv_mem (hm g)))
      simp only [← Units.val_pow_eq_pow_val, inv_pow, hp]
      exact Units.continuous_coe_inv.comp χ.continuous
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
    [HenselianRing R (maximalIdeal R)] (χ χ' : G →ₜ* Rˣ) (h : IsAdic (maximalIdeal R))
    (hn : IsUnit (n : R)) (he : ∀ g, residue R (χ' g) = residue R (χ g)) :
    ∃! μ : G →ₜ* Rˣ, (∀ g, residue R (μ g) = 1) ∧
      μ.toMonoidHom ^ n * χ.toMonoidHom = χ'.toMonoidHom := by
  have : NonarchimedeanRing R := h ▸ (maximalIdeal R).nonarchimedean
  have hdiv (g : G) : (χ' / χ) g ∈ (maximalIdeal R).principalUnitGroup := by
    rw [← ker_residue, Ideal.principalUnitGroup_ker, MonoidHom.mem_ker,
      div_apply, map_div, div_eq_one]
    exact Units.ext (he g)
  have heq (μ : G →ₜ* Rˣ) :
      ((∀ g, residue R (μ g) = 1) ∧ μ.toMonoidHom ^ n * χ.toMonoidHom = χ'.toMonoidHom) ↔
      ((∀ g, μ g ∈ (maximalIdeal R).principalUnitGroup) ∧ ∀ g, μ g ^ n = (χ' / χ) g) := by
    simp only [Ideal.mem_principalUnitGroup, ← residue_eq_zero_iff, map_sub, map_one,
      sub_eq_zero, MonoidHom.ext_iff, mul_apply, pow_apply,
      div_apply, eq_div_iff_mul_eq']
    rfl
  simp_rw [heq]
  exact (χ' / χ).existsUnique_pow_eq_of_mem_principalUnitGroup h hn hdiv

end ContinuousMonoidHom
