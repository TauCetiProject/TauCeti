/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Cocycle.Comparison

/-!
# Torsion containment and torsion-free quotient for `H¹_f`

Let `ρ : Representation F G V` be a representation of a monoid `G` on an `F`-module `V`, `B` a
commutative `F`-algebra with a `G`-action by `F`-algebra automorphisms, and
`Z : Submodule F (G → V)` any submodule of cocycles (such as `groupCohomology.cocycles₁ (Rep.of ρ)`
or continuous cocycles).

Inside the cohomology quotient `H¹ := Z ⧸ (LinearMap.range ρ.coboundary).comap Z.subtype`, the
image `Representation.periodH1Submodule B ρ Z` of `B`-trivialized cocycles models the finite
subspace `H¹_f ≤ H¹`. Its membership on classes is characterized by
`Submodule.Quotient.mk c ∈ periodH1Submodule B ρ Z ↔ c.val ∈ ρ.periodCocycles B`
(`Representation.mem_periodH1Submodule_mk_iff`), because coboundaries are already `B`-trivialized.

Consequently, saturation of `ρ.periodCocycles B` along scalars becoming units in `B`
(`Representation.smul_mem_periodCocycles_iff_of_isUnit`) descends to `periodH1Submodule B ρ Z`
(`Representation.smul_mem_periodH1Submodule_iff_of_isUnit`,
`Representation.smul_mem_periodH1Submodule_iff_of_ne_zero`). Whenever every non-zero-divisor of `F`
becomes a unit in `B` (for instance when `B` is an algebra over a field `K` containing `F`, such as
`F = ℤ_p`, `K = ℚ_p`, `B = B_cris` or `B_max`), `H¹_f` contains the full `F`-torsion submodule of
`H¹` (`Representation.torsion_le_periodH1Submodule`,
`Representation.torsion_le_periodH1Submodule_of_field`) and the quotient `H¹ ⧸ H¹_f` is
`F`-torsion-free (`Representation.isTorsionFree_quotient_periodH1Submodule`,
`Representation.isTorsionFree_quotient_periodH1Submodule_of_field`).

## Main definitions

* `Representation.periodH1Submodule`: the `F`-submodule `H¹_f ≤ Z ⧸ B¹` of `B`-trivialized classes.

## Main results

* `Representation.mem_periodH1Submodule_mk_iff`: `Submodule.Quotient.mk c ∈ periodH1Submodule B ρ Z`
  if and only if `c.val ∈ ρ.periodCocycles B`.
* `Representation.smul_mem_periodH1Submodule_iff_of_isUnit`,
  `Representation.smul_mem_periodH1Submodule_iff_of_ne_zero`: saturation of `periodH1Submodule`.
* `Representation.mem_periodH1Submodule_of_smul_eq_zero_of_isUnit`,
  `Representation.torsion_le_periodH1Submodule`,
  `Representation.torsion_le_periodH1Submodule_of_field`: `H¹_f` contains the `F`-torsion of `H¹`.
* `Representation.isTorsionFree_quotient_periodH1Submodule`,
  `Representation.isTorsionFree_quotient_periodH1Submodule_of_field`: `H¹ ⧸ H¹_f` is
  `F`-torsion-free.
* `Representation.smul_mk_mem_periodH1Submodule`: stability of `H¹_f` under any commuting scalar
  action preserving `Z`.

## Provenance

Original formalization written directly in Tau Ceti's `Representation.periodCocycles` framework.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. **86** (1990), 333–400.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
-/

public section

namespace Representation

variable {F G : Type*} (B : Type*) {V : Type*} [CommRing F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V] [Module F V]

/-- The `F`-submodule of `B`-trivialized cohomology classes inside
`Z ⧸ (LinearMap.range ρ.coboundary).comap Z.subtype` for a cocycle submodule `Z`. -/
def periodH1Submodule (ρ : Representation F G V) (Z : Submodule F (G → V)) :
    Submodule F (Z ⧸ (LinearMap.range ρ.coboundary).comap Z.subtype) :=
  ((ρ.periodCocycles B).comap Z.subtype).map
    (Submodule.mkQ ((LinearMap.range ρ.coboundary).comap Z.subtype))

/-- A cocycle class `Submodule.Quotient.mk c` lies in `periodH1Submodule B ρ Z` if and only if
`c.val ∈ ρ.periodCocycles B`. -/
theorem mem_periodH1Submodule_mk_iff (ρ : Representation F G V) (Z : Submodule F (G → V))
    (c : Z) :
    Submodule.Quotient.mk c ∈ periodH1Submodule B ρ Z ↔ c.val ∈ ρ.periodCocycles B := by
  refine ⟨?_, fun hc ↦ Submodule.mem_map_of_mem hc⟩
  rintro ⟨c', hc', hcc'⟩
  have hsub : c'.val - c.val ∈ LinearMap.range ρ.coboundary :=
    Submodule.mem_comap.mp ((Submodule.Quotient.eq _).mp hcc')
  have hmem : c'.val - (c'.val - c.val) ∈ ρ.periodCocycles B :=
    sub_mem hc' (range_coboundary_le_periodCocycles B ρ hsub)
  simpa only [sub_sub_cancel] using hmem

/-- `periodH1Submodule B ρ Z` is saturated along scalars `a : F` becoming units in `B`. -/
theorem smul_mem_periodH1Submodule_iff_of_isUnit (ρ : Representation F G V)
    (Z : Submodule F (G → V)) {a : F} (ha : IsUnit (algebraMap F B a))
    {x : Z ⧸ (LinearMap.range ρ.coboundary).comap Z.subtype} :
    a • x ∈ periodH1Submodule B ρ Z ↔ x ∈ periodH1Submodule B ρ Z := by
  induction x using Submodule.Quotient.induction_on with
  | H c =>
    rw [← Submodule.Quotient.mk_smul, mem_periodH1Submodule_mk_iff,
      mem_periodH1Submodule_mk_iff]
    exact smul_mem_periodCocycles_iff_of_isUnit ρ ha

/-- `periodH1Submodule B ρ Z` is saturated along scalars nonzero in a field `K` with `K →+* B`. -/
theorem smul_mem_periodH1Submodule_iff_of_ne_zero {K : Type*} [Field K] [Algebra F K]
    [Algebra K B] [IsScalarTower F K B] (ρ : Representation F G V) (Z : Submodule F (G → V))
    {a : F} (ha : algebraMap F K a ≠ 0)
    {x : Z ⧸ (LinearMap.range ρ.coboundary).comap Z.subtype} :
    a • x ∈ periodH1Submodule B ρ Z ↔ x ∈ periodH1Submodule B ρ Z :=
  smul_mem_periodH1Submodule_iff_of_isUnit B ρ Z <| by
    rw [IsScalarTower.algebraMap_apply F K B]
    exact ha.isUnit.map (algebraMap K B)

/-- Every cohomology class killed by a scalar `a : F` becoming a unit in `B` lies in
`periodH1Submodule B ρ Z`. -/
theorem mem_periodH1Submodule_of_smul_eq_zero_of_isUnit (ρ : Representation F G V)
    (Z : Submodule F (G → V)) {a : F} (ha : IsUnit (algebraMap F B a))
    {x : Z ⧸ (LinearMap.range ρ.coboundary).comap Z.subtype} (hx : a • x = 0) :
    x ∈ periodH1Submodule B ρ Z :=
  (smul_mem_periodH1Submodule_iff_of_isUnit B ρ Z ha).mp (hx ▸ Submodule.zero_mem _)

/-- Stability of `periodH1Submodule B ρ Z` under any commuting scalar action on `V` preserving
`Z`. -/
theorem smul_mk_mem_periodH1Submodule {R : Type*} [DistribSMul R V] [SMulCommClass F R V]
    (ρ : Representation F G V) (Z : Submodule F (G → V)) {c : Z}
    (hc : Submodule.Quotient.mk c ∈ periodH1Submodule B ρ Z) (r : R)
    (hr : ∀ (g : G) (v : V), ρ g (r • v) = r • ρ g v) (hrZ : r • c.val ∈ Z) :
    Submodule.Quotient.mk (⟨r • c.val, hrZ⟩ : Z) ∈ periodH1Submodule B ρ Z :=
  (mem_periodH1Submodule_mk_iff B ρ Z _).mpr <|
    smul_mem_periodCocycles ρ ((mem_periodH1Submodule_mk_iff B ρ Z c).mp hc) r hr

/-- Whenever every non-zero-divisor of `F` becomes a unit in `B`, `periodH1Submodule B ρ Z`
contains the full `F`-torsion submodule of `Z ⧸ B¹`. -/
theorem torsion_le_periodH1Submodule (ρ : Representation F G V) (Z : Submodule F (G → V))
    (hB : ∀ a : F, a ∈ nonZeroDivisors F → IsUnit (algebraMap F B a)) :
    Submodule.torsion F (Z ⧸ (LinearMap.range ρ.coboundary).comap Z.subtype) ≤
      periodH1Submodule B ρ Z :=
  fun _ ⟨a, ha⟩ ↦ mem_periodH1Submodule_of_smul_eq_zero_of_isUnit B ρ Z (hB a.val a.prop) ha

/-- Whenever `B` is an algebra over a field `K` on which `F` acts faithfully (for instance
`F = ℤ_p`, `K = ℚ_p`), `periodH1Submodule B ρ Z` contains the `F`-torsion of `Z ⧸ B¹`. -/
theorem torsion_le_periodH1Submodule_of_field (K : Type*) [Field K] [Algebra F K]
    [FaithfulSMul F K] [Algebra K B] [IsScalarTower F K B] (ρ : Representation F G V)
    (Z : Submodule F (G → V)) :
    Submodule.torsion F (Z ⧸ (LinearMap.range ρ.coboundary).comap Z.subtype) ≤
      periodH1Submodule B ρ Z := by
  rcases subsingleton_or_nontrivial F with _ | _
  · intro x _
    have hx : x = 0 := by rw [← one_smul F x, Subsingleton.elim (1 : F) 0, zero_smul]
    exact hx ▸ Submodule.zero_mem _
  · exact torsion_le_periodH1Submodule B ρ Z fun a ha ↦ by
      rw [IsScalarTower.algebraMap_apply F K B]
      have hne : algebraMap F K a ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero ha
          (FaithfulSMul.algebraMap_injective F K (h0.trans (map_zero _).symm))
      exact hne.isUnit.map (algebraMap K B)

/-- Whenever every non-zero-divisor of `F` becomes a unit in `B`, the quotient
`(Z ⧸ B¹) ⧸ periodH1Submodule B ρ Z` is `F`-torsion-free (`Module.IsTorsionFree F`). -/
theorem isTorsionFree_quotient_periodH1Submodule (ρ : Representation F G V)
    (Z : Submodule F (G → V))
    (hB : ∀ a : F, a ∈ nonZeroDivisors F → IsUnit (algebraMap F B a)) :
    Module.IsTorsionFree F
      ((Z ⧸ (LinearMap.range ρ.coboundary).comap Z.subtype) ⧸ periodH1Submodule B ρ Z) := by
  refine ⟨fun a ha y₁ y₂ hy ↦ sub_eq_zero.mp ?_⟩
  have hsub : a • (y₁ - y₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact hy
  generalize y₁ - y₂ = y at hsub ⊢
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hsub
    rw [Submodule.Quotient.mk_eq_zero]
    exact (smul_mem_periodH1Submodule_iff_of_isUnit B ρ Z
      (hB a (isRegular_iff_mem_nonZeroDivisors.mp ha))).mp hsub

/-- Whenever `B` is an algebra over a field `K` on which `F` acts faithfully (for instance
`F = ℤ_p`, `K = ℚ_p`), the quotient `(Z ⧸ B¹) ⧸ periodH1Submodule B ρ Z` is `F`-torsion-free. -/
theorem isTorsionFree_quotient_periodH1Submodule_of_field (K : Type*) [Field K] [Algebra F K]
    [FaithfulSMul F K] [Algebra K B] [IsScalarTower F K B] (ρ : Representation F G V)
    (Z : Submodule F (G → V)) :
    Module.IsTorsionFree F
      ((Z ⧸ (LinearMap.range ρ.coboundary).comap Z.subtype) ⧸ periodH1Submodule B ρ Z) := by
  rcases subsingleton_or_nontrivial F with _ | _
  · have : Subsingleton
        ((Z ⧸ (LinearMap.range ρ.coboundary).comap Z.subtype) ⧸ periodH1Submodule B ρ Z) :=
      Module.subsingleton F _
    exact Subsingleton.to_moduleIsTorsionFree
  · exact isTorsionFree_quotient_periodH1Submodule B ρ Z fun a ha ↦ by
      rw [IsScalarTower.algebraMap_apply F K B]
      have hne : algebraMap F K a ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero ha
          (FaithfulSMul.algebraMap_injective F K (h0.trans (map_zero _).symm))
      exact hne.isUnit.map (algebraMap K B)

end Representation
