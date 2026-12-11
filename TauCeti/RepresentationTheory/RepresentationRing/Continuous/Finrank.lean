/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.RepresentationRing.Continuous.Restriction
public import TauCeti.RepresentationTheory.RepresentationRing.Finrank

/-!
# The representation ring of continuous representations of the trivial group

For a topological monoid `G` over a topological field `k`, the virtual dimension of a virtual
continuous representation is that of its underlying virtual representation,
`TauCeti.repRingFinrank k G (TauCeti.contRepRingToRepRing k G x)`. This file computes the two
facts about it that concern the trivial group.

* **`R(1) = ℤ`.** A subsingleton monoid is discrete, so all its finite-dimensional representations
  are continuous, forgetting continuity is an isomorphism, and the virtual dimension identifies the
  representation ring with `ℤ` (`TauCeti.contRepRingFinrankEquiv`).
* **Restriction to the trivial group is the virtual dimension**
  (`TauCeti.contRepRingFinrankEquiv_contRepRingRes`). It is not injective as soon as `G` has a
  nontrivial continuous linear character (`TauCeti.not_injective_contRepRingRes`), for instance the
  sign character of the group `ℤˣ` of order two over a field of characteristic other than `2`
  (`TauCeti.not_injective_contRepRingRes_units_int`), where the sign representation and the trivial
  line have the same dimension but different classes.

## Main definitions

* `TauCeti.contRepRingFinrankEquiv`: for a subsingleton monoid, the ring isomorphism
  `R(G) ≃+* ℤ` given by the virtual dimension.
* `TauCeti.ContFDRep.ofLinearCharacter`: the line of a continuous linear character, as a continuous
  representation.

## Main statements

* `TauCeti.contRepRingFinrankEquiv_apply`: the isomorphism `R(G) ≃+* ℤ` is the virtual dimension
  of the underlying virtual representation.
* `TauCeti.contRepRingFinrankEquiv_contRepRingRes`: restriction to a subsingleton monoid is the
  virtual dimension.
* `TauCeti.not_injective_contRepRingRes` and `TauCeti.not_injective_contRepRingRes_units_int`:
  restriction to the trivial group is not injective in the presence of a nontrivial continuous
  linear character, in particular for `ℤˣ`.

## References

* G. Segal, *The representation ring of a compact Lie group*, Publ. Math. IHÉS 34 (1968),
  113–128, §1, for the augmentation `R(G) → ℤ` and restriction to subgroups.
-/

public section

open CategoryTheory

universe u v v'

namespace TauCeti

variable {k : Type u} [Field k] [TopologicalSpace k] [ContinuousAdd k] [ContinuousMul k]
  {G : Type v} {H : Type v'} [Monoid G] [TopologicalSpace G] [Monoid H] [TopologicalSpace H]

section Subsingleton

variable [Subsingleton G]

variable (k G) in
/-- **The representation ring of the trivial group is `ℤ`**: for a subsingleton monoid, forgetting
continuity followed by the virtual dimension is a ring isomorphism `R(G) ≃+* ℤ`. A subsingleton
monoid is discrete, so every finite-dimensional representation is continuous. -/
noncomputable def contRepRingFinrankEquiv : contRepRing k G ≃+* ℤ :=
  (contRepRingEquivRepRing k G).trans (repRingFinrankEquiv k G)

/-- The isomorphism `R(G) ≃+* ℤ` of a subsingleton monoid is the virtual dimension of the
underlying virtual representation. -/
@[simp]
theorem contRepRingFinrankEquiv_apply (x : contRepRing k G) :
    contRepRingFinrankEquiv k G x = repRingFinrank k G (contRepRingToRepRing k G x) := by
  simp [contRepRingFinrankEquiv]

end Subsingleton

/-- **Restriction to the trivial group is the virtual dimension**: read through `R(H) ≃+* ℤ` for a
subsingleton monoid `H`, restriction along a continuous homomorphism `φ : H →ₜ* G` sends a virtual
continuous representation of `G` to its virtual dimension. -/
theorem contRepRingFinrankEquiv_contRepRingRes [Subsingleton H] (φ : H →ₜ* G)
    (x : contRepRing k G) :
    contRepRingFinrankEquiv k H (contRepRingRes k φ x) =
      repRingFinrank k G (contRepRingToRepRing k G x) := by
  simp [contRepRingToRepRing_contRepRingRes]

omit [ContinuousAdd k] in
/-- The one-dimensional representation `FDRep.ofLinearCharacter χ` of a continuous linear character
`χ`, as a continuous representation: its only matrix coefficients are multiples of `g ↦ χ g`. -/
noncomputable def ContFDRep.ofLinearCharacter (χ : G →* kˣ) (hχc : Continuous fun g => (χ g : k)) :
    ContFDRep k G :=
  ⟨FDRep.ofLinearCharacter χ, by
    rw [FDRep.ofLinearCharacter_def]
    refine FDRep.isContinuous_iff.mpr fun f v => ?_
    simp only [FDRep.of_ρ', Representation.ofLinearCharacter_apply, ← smul_eq_mul, map_smul]
    exact hχc.smul continuous_const⟩

omit [ContinuousAdd k] in
/-- The underlying representation of `TauCeti.ContFDRep.ofLinearCharacter χ hχc` is
`FDRep.ofLinearCharacter χ`. -/
@[simp]
theorem ContFDRep.ofLinearCharacter_obj (χ : G →* kˣ) (hχc : Continuous fun g => (χ g : k)) :
    (ContFDRep.ofLinearCharacter χ hχc).obj = FDRep.ofLinearCharacter χ :=
  (rfl)

/-- Forgetting continuity sends the class of the continuous linear character `χ` to the class of
`FDRep.ofLinearCharacter χ`. -/
theorem contRepRingToRepRing_of_ofLinearCharacter (χ : G →* kˣ)
    (hχc : Continuous fun g => (χ g : k)) :
    contRepRingToRepRing k G (SplitK0.of (ContFDRep.ofLinearCharacter χ hχc)) =
      SplitK0.of (FDRep.ofLinearCharacter χ) := by
  rw [contRepRingToRepRing_of, ContFDRep.ofLinearCharacter_obj]

/-- **Restriction to the trivial group is not injective** in the presence of a nontrivial
continuous linear character `χ` of `G`: the virtual representation `[χ] - 1` has virtual dimension
zero, so it restricts to zero, but it is not zero. -/
theorem not_injective_contRepRingRes [Subsingleton H] (φ : H →ₜ* G) {χ : G →* kˣ}
    (hχc : Continuous fun g => (χ g : k)) (hχ : χ ≠ 1) :
    ¬ Function.Injective (contRepRingRes k φ) := by
  intro h
  have hV := contRepRingToRepRing_of_ofLinearCharacter χ hχc
  have h1 : (SplitK0.of (ContFDRep.ofLinearCharacter χ hχc) : contRepRing k G) = 1 :=
    h <| (contRepRingFinrankEquiv k H).injective <| by
      rw [contRepRingFinrankEquiv_contRepRingRes, contRepRingFinrankEquiv_contRepRingRes, hV]
      simp [FDRep.finrank_ofLinearCharacter]
  exact of_ofLinearCharacter_ne_one hχ (by rw [← hV, h1, map_one])

/-- **For the group `ℤˣ` of order two, restriction to the trivial group is not injective** over a
field of characteristic other than `2`: the sign representation and the trivial line have the same
dimension but different classes. -/
theorem not_injective_contRepRingRes_units_int [Subsingleton H] (φ : H →ₜ* ℤˣ)
    (hk : ringChar k ≠ 2) : ¬ Function.Injective (contRepRingRes k φ) := by
  refine not_injective_contRepRingRes φ (χ := Units.map (Int.castRingHom k).toMonoidHom)
    (continuous_of_discreteTopology) fun h => ?_
  have := congr(($h (-1 : ℤˣ) : k))
  simp only [RingHom.toMonoidHom_eq_coe, Units.map_neg, map_one, Units.val_neg, Units.val_one,
    MonoidHom.one_apply] at this
  exact hk (neg_one_eq_one_iff.mp this)

end TauCeti
