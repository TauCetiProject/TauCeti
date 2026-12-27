/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.AdicCompletion.MulSemiringAction
public import TauCeti.RingTheory.AdicCompletion.TensorProduct
public import TauCeti.RingTheory.Invariant.Basic
public import TauCeti.RingTheory.LocalRing.MaximalIdeal.Basic

import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Invariant.AdicCompletion
import TauCeti.RingTheory.Invariant.Finite
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite

/-!
# Invariants of a finite group and completion of local rings

Let a finite group `G` act on a local ring `A`, and let `R` be a local ring over which `A` is an
algebra and whose image in `A` is the ring of invariants. Let `R̂` and `Â` be the completions of `R`
and `A` along their maximal ideals. Then `G` acts on `Â`, and `R̂ → Â` has values in the invariants
of `Â`. If `R` is Noetherian and `A` is finite over `R`, then completion commutes with taking
invariants, that is, `R̂` is the ring of invariants of `Â`; and `Â` is `A ⊗[R] R̂`, equivariantly
for the action of `G` on `A`.

If `A` is Noetherian and the order of `G` is not zero in the residue field of `A`, then the
hypotheses on `R` hold automatically. So for such a *tame* action, the ring of invariants is a
Noetherian local ring, `A` is finite over it, and both comparisons are isomorphisms. The action of
`G` on the residue field need not be trivial, and `A` need not be regular. This reduces questions
about the quotient of a scheme by a finite group at a closed point to the action on the completed
local ring, for example whether the quotient is regular, or an explicit equation for it.

The ring of invariants of a local ring is local, by the instances in
`TauCeti.RingTheory.LocalRing.FixedPoints.Basic`. So the results apply to
`R = FixedPoints.subring A G`.

## Main definitions and results

* `TauCeti.Algebra.IsInvariant.completionToFixedPoints`: the map from `R̂` to the invariants of `Â`.
* `TauCeti.Algebra.IsInvariant.completionEquivFixedPoints`: it is an isomorphism if `R` is
  Noetherian and `A` is finite over `R`.
* `AdicCompletion.ofTensorProductₐ_smul`: the map `A ⊗[R] R̂ → Â` is equivariant.
* `TauCeti.Algebra.IsInvariant.completion_of_card_ne_zero`: for a tame action, `R` is Noetherian,
  `A` is finite over `R`, and `R̂ → Âᴳ` and `A ⊗[R] R̂ → Â` are bijective.
* `TauCeti.Algebra.IsInvariant.isRegularLocalRing_fixedPoints_completion_iff`: the invariants of `Â`
  form a regular local ring if and only if `R` is a regular local ring.

## References

* B. Edixhoven, *Minimal resolution and stable reduction of `X₀(N)`*, Ann. Inst. Fourier 40 (1990),
  §1.1, for the tame quotients of regular local rings which occur on modular curves.
* J.-P. Serre, *Groupes finis d'automorphismes d'anneaux locaux réguliers*, Colloque d'Algèbre
  (Paris, 1967), Exposé 8.
-/

public section

open IsLocalRing TensorProduct
open TauCeti.IsLocalRing (maximalIdeal_le_comap_ofId)

namespace AdicCompletion

/-- The canonical map from `A ⊗[R] R̂` to the completion of `A` is equivariant, where `g` acts on
`A ⊗[R] R̂` as `g ⊗ id`. -/
theorem ofTensorProductₐ_smul {R A G : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    [Algebra R A] [Group G] [MulSemiringAction G A] [SMulCommClass G R A] (I : Ideal R)
    (h : I ≤ (maximalIdeal A).comap (Algebra.ofId R A)) (g : G) (z : A ⊗[R] AdicCompletion I R) :
    ofTensorProductₐ I (maximalIdeal A) h
        (Algebra.TensorProduct.map (MulSemiringAction.toAlgHom R A g) (AlgHom.id R _) z) =
      g • ofTensorProductₐ I (maximalIdeal A) h z := by
  induction z with
  | add z w hz hw => rw [map_add, map_add, map_add, smul_add, hz, hw]
  | tmul s x =>
    rw [Algebra.TensorProduct.map_tmul, ofTensorProductₐ_tmul, ofTensorProductₐ_tmul,
      smul_distrib_smul, smul_eq_mapₐ R, mapₐ_mapₐ]
    exact congrArg _ (mapₐ_congr (fun r ↦ ((MulSemiringAction.toAlgHom R A g).commutes r).symm) x)

end AdicCompletion

namespace TauCeti.Algebra.IsInvariant

variable (R A : Type*) [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A] [Algebra R A]
  [IsLocalHom (algebraMap R A)] (G : Type*) [Group G] [MulSemiringAction G A]
  [SMulCommClass G R A]

/-- Let `G` act on a local algebra `A` over a local ring `R`. This is the map from the completion of
`R` to the invariants of the completion of `A`. -/
noncomputable def completionToFixedPoints :
    AdicCompletion (maximalIdeal R) R →ₐ[R]
      FixedPoints.subalgebra R (AdicCompletion (maximalIdeal A) A) G :=
  (AdicCompletion.mapₐ (Algebra.ofId R A) (maximalIdeal_le_comap_ofId R A)).codRestrict _ fun x ↦ by
    refine FixedPoints.mem_subalgebra.mpr fun g ↦ ?_
    rw [AdicCompletion.smul_eq_mapₐ R, AdicCompletion.mapₐ_mapₐ]
    exact AdicCompletion.mapₐ_congr (MulSemiringAction.toAlgHom R A g).commutes x

/-- In the completion of `A`, the map `completionToFixedPoints` is the completion of `R → A`. -/
@[simp]
theorem coe_completionToFixedPoints (x : AdicCompletion (maximalIdeal R) R) :
    (completionToFixedPoints R A G x : AdicCompletion (maximalIdeal A) A) =
      AdicCompletion.mapₐ (Algebra.ofId R A) (maximalIdeal_le_comap_ofId R A) x :=
  (rfl)

section Finite

variable [IsNoetherianRing R] [Module.Finite R A] [Finite G] [Algebra.IsInvariant R A G]

/-- **Completion commutes with invariants.** Let a finite group `G` act on a local ring `A` which is
finite over a Noetherian local ring `R` whose image in `A` is the ring of invariants. Then
`completionToFixedPoints` is surjective. It is not assumed that `R → A` is injective. -/
theorem completionToFixedPoints_surjective :
    Function.Surjective (completionToFixedPoints R A G) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := (mem_range_mapₐ_ofId_iff_of_isMaximal (G := G) (maximalIdeal R)
    (maximalIdeal A) (maximalIdeal_le_comap_ofId R A) y).mpr fun g _ ↦
      (AdicCompletion.smul_eq_mapₐ R g y).symm.trans (FixedPoints.mem_subalgebra.mp hy g)
  exact ⟨x, Subtype.ext hx⟩

variable [FaithfulSMul R A]

/-- **Completion commutes with invariants.** Let a finite group `G` act on a local ring `A` with
ring of invariants `R`. If `R` is Noetherian and `A` is finite over `R`, then
`completionToFixedPoints` is bijective. -/
theorem completionToFixedPoints_bijective : Function.Bijective (completionToFixedPoints R A G) :=
  ⟨fun _ _ h ↦ mapₐ_ofId_injective_of_isMaximal G (maximalIdeal R) (maximalIdeal A)
    (maximalIdeal_le_comap_ofId R A) (congrArg Subtype.val h),
    completionToFixedPoints_surjective R A G⟩

/-- **Completion commutes with invariants.** Let a finite group `G` act on a local ring `A` with
ring of invariants `R`. If `R` is Noetherian and `A` is finite over `R`, then the completion of `R`
is isomorphic to the ring of invariants of the completion of `A`. -/
noncomputable def completionEquivFixedPoints :
    AdicCompletion (maximalIdeal R) R ≃ₐ[R]
      FixedPoints.subalgebra R (AdicCompletion (maximalIdeal A) A) G :=
  .ofBijective _ (completionToFixedPoints_bijective R A G)

/-- `completionEquivFixedPoints` is the canonical map `completionToFixedPoints`. -/
@[simp]
theorem completionEquivFixedPoints_apply (x : AdicCompletion (maximalIdeal R) R) :
    completionEquivFixedPoints R A G x = completionToFixedPoints R A G x :=
  (rfl)

/-- The completion of `R → A`, applied to the element of the completion of `R` corresponding to an
invariant `y` of the completion of `A`, is `y`. -/
@[simp]
theorem mapₐ_completionEquivFixedPoints_symm
    (y : FixedPoints.subalgebra R (AdicCompletion (maximalIdeal A) A) G) :
    AdicCompletion.mapₐ (Algebra.ofId R A) (maximalIdeal_le_comap_ofId R A)
      ((completionEquivFixedPoints R A G).symm y) = y := by
  rw [← coe_completionToFixedPoints R A G, ← completionEquivFixedPoints_apply,
    AlgEquiv.apply_symm_apply]

/-- Let a finite group `G` act on a local ring `A` with ring of invariants `R`, such that `R` is
Noetherian and `A` is finite over `R`. Then the ring of invariants of the completion of `A` is a
regular local ring if and only if `R` is. -/
theorem isRegularLocalRing_fixedPoints_completion_iff :
    IsRegularLocalRing (FixedPoints.subalgebra R (AdicCompletion (maximalIdeal A) A) G) ↔
      IsRegularLocalRing R := by
  let e := (completionEquivFixedPoints R A G).toRingEquiv
  rw [← AdicCompletion.isRegularLocalRing_iff (le_refl (maximalIdeal R))]
  exact ⟨fun _ ↦ .of_ringEquiv e.symm, fun _ ↦ .of_ringEquiv e⟩

end Finite

/-- **Completion of tame quotients of local rings.** Let a finite group `G` act on a Noetherian
local ring `A` with ring of invariants `R`, and let the order of `G` be nonzero in the residue field
of `A`. Then `R` is Noetherian, `A` is finite over `R`, the completion of `R` is the ring of
invariants of the completion of `A`, and the completion of `A` is `A ⊗[R] R̂`. Finiteness of `G` is
not a separate hypothesis, because `Nat.card G = 0` if `G` is infinite. -/
theorem completion_of_card_ne_zero [IsNoetherianRing A] [Algebra.IsInvariant R A G]
    [FaithfulSMul R A] (hG : (Nat.card G : ResidueField A) ≠ 0) :
    IsNoetherianRing R ∧ Module.Finite R A ∧
      Function.Bijective (completionToFixedPoints R A G) ∧
      Function.Bijective (AdicCompletion.ofTensorProductₐ (maximalIdeal R) (maximalIdeal A)
        (maximalIdeal_le_comap_ofId R A)) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ hG (by simp [h])
  have hG' : IsUnit (Nat.card G : A) := (residue_ne_zero_iff_isUnit _).mp (by simpa using hG)
  have := isNoetherian_of_isUnit_card R A G hG'
  have := isNoetherianRing_of_isUnit_card R A G hG'
  obtain ⟨N, -, hN⟩ := TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_map (R := R) (S := A)
  exact ⟨inferInstance, inferInstance, completionToFixedPoints_bijective R A G,
    AdicCompletion.ofTensorProductₐ_bijective _ _ _ ⟨N, hN⟩⟩

end TauCeti.Algebra.IsInvariant
