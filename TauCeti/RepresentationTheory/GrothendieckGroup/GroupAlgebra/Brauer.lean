/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.GreenRing
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.InducedClasses
public import TauCeti.RepresentationTheory.Induction.Brauer.FieldOfDefinition

/-!
# Brauer's induction theorem in the exact Grothendieck ring

For a finite group `G` and a field `K` of characteristic zero containing a primitive
`n`-th root of unity, where the exponent of `G` divides `n`, Brauer's induction theorem
holds at the level of `G₀(K[G])`: the unit of `G₀(K[G])` is an integral combination of
classes induced from elementary subgroups. The representation-ring form of Brauer's
theorem (`TauCeti.one_mem_iSup_repRingInd_range_isElementary_of_isPrimitiveRoot`) is transported
along `TauCeti.repRingToGroupAlgebraK0`, which commutes with induction.

## Main results

* `TauCeti.one_mem_indClassesK0_isElementary_of_isPrimitiveRoot`: Brauer's induction
  theorem at the level of `G₀(K[G])`: the unit is induced from elementary subgroups.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §16.1.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {K : Type u} [Field K] [CharZero K] {G : Type u} [Group G] [Finite G]

/-- **Brauer's induction theorem at the level of `G₀(K[G])`.** Let `K` be a field of
characteristic zero containing a primitive `n`-th root of unity, where the exponent of the
finite group `G` divides `n`. Then the unit of `G₀(K[G])` is an integral combination of
classes induced from elementary subgroups: `(1 : G₀(K[G]))` lies in
`TauCeti.indClassesK0 K G (fun E ↦ IsElementary E)`. The representation-ring form of
Brauer's theorem (`TauCeti.one_mem_iSup_repRingInd_range_isElementary_of_isPrimitiveRoot`) is
transported along `TauCeti.repRingToGroupAlgebraK0`, which commutes with induction. -/
theorem one_mem_indClassesK0_isElementary_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    (1 : ExactK0 (finiteModulesExactStructure K[G])) ∈
      indClassesK0 K G (fun E ↦ IsElementary E) := by
  have hle : (⨆ (E : Subgroup G) (_ : IsElementary E), (repRingInd K E).range) ≤
      (indClassesK0 K G (fun E ↦ IsElementary E)).comap
        (repRingToGroupAlgebraK0 K G).toAddMonoidHom := by
    refine iSup₂_le fun E hE ↦ ?_
    rintro y ⟨x, rfl⟩
    rw [AddSubgroup.mem_comap, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      repRingToGroupAlgebraK0_repRingInd]
    exact indK0_mem_indClassesK0 K hE _
  have h := hle
    (one_mem_iSup_repRingInd_range_isElementary_of_isPrimitiveRoot (K := K) (G := G) hζ hG)
  rwa [AddSubgroup.mem_comap, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    map_one] at h

end TauCeti
