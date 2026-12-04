/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.Cyclic

/-!
# Restriction across cyclic quotients

When the first cohomology of the quotient `G ⧸ N` with `N`-fixed coefficients is cyclic, for
instance when the quotient and the additive group of the fixed coefficients are both cyclic,
inflation–restriction bounds the kernel of restriction by the index of `N`. The same bound
applies on any subgroup of `H¹(G, M)`, including one cut out by local Selmer conditions.

The index-two application is the restriction bound in Levent Alpöge's
[`UpperTheory.V.Two.kerTwo`][kerTwo].

[kerTwo]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/KerTwo.lean
-/

public section

namespace TauCeti.ContCohomology

variable {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (N : Subgroup G) [N.Normal] [ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M)]

/-- The order of the kernel of restriction in degree one divides the index of a normal
subgroup whose quotient has cyclic first cohomology with fixed coefficients; by
`isAddCyclic_H1` this holds for a cyclic quotient and cyclic fixed coefficients. For finite
index, the kernel is finite. -/
theorem natCard_ker_explicitRes1_dvd_index_of_isAddCyclic
    [IsAddCyclic (H1 (G ⧸ N) (FixedPoints.addSubgroup N M))] :
    Nat.card (explicitRes1 G M N).ker ∣ N.index := by
  rw [← explicitInfRes_exact G M N]
  let f := explicitInfl1 G M N
  let e := Equiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ explicitInfl1_injective G M N (congrArg Subtype.val h),
      f.rangeRestrict_surjective⟩
  exact (Nat.card_congr e) ▸ natCard_H1_dvd_of_isAddCyclic

/-- Restricting only classes in a prescribed subgroup preserves the divisibility bound
on the order of the kernel. In particular, a local condition cannot enlarge the loss from
restriction across a finite cyclic quotient. -/
theorem natCard_ker_explicitRes1_comp_subtype_dvd_index_of_isAddCyclic
    [IsAddCyclic (H1 (G ⧸ N) (FixedPoints.addSubgroup N M))]
    (S : AddSubgroup (H1 G M)) :
    Nat.card ((explicitRes1 G M N).comp S.subtype).ker ∣ N.index := by
  by_cases hN : N.index = 0
  · simp [hN]
  have h := natCard_ker_explicitRes1_dvd_index_of_isAddCyclic (M := M) N
  let : Finite (explicitRes1 G M N).ker :=
    Nat.finite_of_card_ne_zero fun hz ↦ hN (Nat.zero_dvd.mp (hz ▸ h))
  let f : ((explicitRes1 G M N).comp S.subtype).ker →+ (explicitRes1 G M N).ker :=
    (S.subtype.comp (AddMonoidHom.ker _).subtype).codRestrict _ fun x ↦ x.property
  have hf : Function.Injective f := fun _ _ he ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : (explicitRes1 G M N).ker ↦ (x : H1 G M)) he))
  exact (AddSubgroup.card_dvd_of_injective f hf).trans h

end TauCeti.ContCohomology
