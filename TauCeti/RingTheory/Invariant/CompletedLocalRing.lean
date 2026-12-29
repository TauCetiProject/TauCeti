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
import TauCeti.RingTheory.RegularLocalRing.RingEquiv
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Invariants of a finite group and completion of local rings

Let a finite group `G` act on a local ring `A`, and let `R` be a local ring over which `A` is an
algebra, such that `R → A` is injective and its image is the ring of invariants. Let `R̂` and `Â` be
the completions of `R` and `A` along their maximal ideals. Then `G` acts on `Â`, and `R̂ → Â` has
values in the invariants of `Â`. If `R` is Noetherian and `A` is finite over `R`, then completion
commutes with taking invariants, that is, `R̂` is the ring of invariants of `Â`; and `Â` is
`A ⊗[R] R̂` (`AdicCompletion.ofTensorProductₐEquivOfFiniteNoetherian`), equivariantly for the action
of `G` on `A` (`AdicCompletion.smul_ofTensorProductₐ`).
Injectivity of `R → A` is not needed for `R̂` to map onto the invariants of `Â`.

If `A` is Noetherian and the order of `G` is invertible in `A`, or equivalently in the residue field
of `A`, then the hypotheses on `R` hold automatically
(`TauCeti.Algebra.IsInvariant.isNoetherianRing_of_isUnit_card` and
`TauCeti.Algebra.IsInvariant.isNoetherian_of_isUnit_card`). So for such a *tame* action, the ring of
invariants is a Noetherian local ring, `A` is finite over it, and both comparisons are isomorphisms.
The action of `G` on the residue field need not be trivial, and `A` need not be regular. This
reduces questions about the quotient of a scheme by a finite group at a closed point to the action
on the completed local ring, for example whether the quotient is regular, or an explicit equation
for it.

The ring of invariants of a local ring is local, by the instances in
`TauCeti.RingTheory.LocalRing.FixedPoints.Basic`. So the results apply to
`R = FixedPoints.subring A G`.

## Main definitions and results

All of them are in the namespace `TauCeti.Algebra.IsInvariant`.

* `completionToFixedPoints`: the map from `R̂` to the invariants of `Â`.
* `completionToFixedPoints_surjective`: it is surjective if `R` is Noetherian and `A` is finite over
  `R`, even if `R → A` is not injective.
* `completionEquivFixedPoints`: it is an isomorphism if `R` is Noetherian, `A` is finite over `R`
  and `R → A` is injective.
* `isRegularLocalRing_fixedPoints_completion_iff`: under the same hypotheses, the invariants of `Â`
  form a regular local ring if and only if `R` is a regular local ring.
* `completionToFixedPoints_bijective_of_isUnit_card`: for a tame action on a Noetherian ring `A`
  with `R → A` injective, `R̂ → Âᴳ` is bijective.
* `ofTensorProductₐ_bijective_of_isUnit_card`: in the same case, `A ⊗[R] R̂ → Â` is bijective.

## References

* B. Edixhoven, *Minimal resolution and stable reduction of `X₀(N)`*, Ann. Inst. Fourier 40 (1990),
  §1.1, for the tame quotients of regular local rings which occur on modular curves.
* J.-P. Serre, *Groupes finis d'automorphismes d'anneaux locaux réguliers*, Colloque d'Algèbre
  (Paris, 1967), Exposé 8.
-/

public section

open IsLocalRing
open TauCeti.IsLocalRing (maximalIdeal_le_comap_ofId)

namespace TauCeti.Algebra.IsInvariant

variable (R A : Type*) [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A] [Algebra R A]
  (G : Type*) [Group G] [MulSemiringAction G A] [SMulCommClass G R A]

section Map

variable [IsLocalHom (algebraMap R A)]

/-- Let `G` act on a local algebra `A` over a local ring `R`. This is the map from the completion of
`R` to the invariants of the completion of `A`. -/
noncomputable def completionToFixedPoints :
    AdicCompletion (maximalIdeal R) R →ₐ[R]
      FixedPoints.subalgebra R (AdicCompletion (maximalIdeal A) A) G :=
  (AdicCompletion.mapₐ (Algebra.ofId R A) (maximalIdeal_le_comap_ofId R A)).codRestrict _ fun x ↦ by
    refine FixedPoints.mem_subalgebra.mpr fun g ↦ ?_
    rw [AdicCompletion.smul_eq_mapₐ R, AdicCompletion.mapₐ_mapₐ]
    exact AdicCompletion.mapₐ_congr (fun r ↦ by simp) x

/-- In the completion of `A`, the map `completionToFixedPoints` is the completion of `R → A`. -/
@[simp]
theorem coe_completionToFixedPoints (x : AdicCompletion (maximalIdeal R) R) :
    (completionToFixedPoints R A G x : AdicCompletion (maximalIdeal A) A) =
      AdicCompletion.mapₐ (Algebra.ofId R A) (maximalIdeal_le_comap_ofId R A) x :=
  (rfl)

end Map

section Finite

variable [IsNoetherianRing R] [Module.Finite R A] [Finite G] [Algebra.IsInvariant R A G]

/-- **Completion commutes with invariants.** Let a finite group `G` act on a local ring `A` which is
finite over a Noetherian local ring `R` whose image in `A` is the ring of invariants. Then
`completionToFixedPoints` is surjective. It is not assumed that `R → A` is injective. -/
theorem completionToFixedPoints_surjective [IsLocalHom (algebraMap R A)] :
    Function.Surjective (completionToFixedPoints R A G) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx⟩ := (mem_range_mapₐ_ofId_iff_of_isMaximal (G := G) (maximalIdeal R)
    (maximalIdeal A) (maximalIdeal_le_comap_ofId R A) y).mpr fun g _ ↦
      (AdicCompletion.smul_eq_mapₐ R g y).symm.trans (FixedPoints.mem_subalgebra.mp hy g)
  exact ⟨x, Subtype.ext ((coe_completionToFixedPoints R A G x).trans hx)⟩

variable [FaithfulSMul R A]

/-- **Completion commutes with invariants.** Let a finite group `G` act on a local ring `A` with
ring of invariants `R`. If `R` is Noetherian and `A` is finite over `R`, then
`completionToFixedPoints` is bijective. -/
theorem completionToFixedPoints_bijective : Function.Bijective (completionToFixedPoints R A G) :=
  ⟨fun _ _ h ↦ mapₐ_ofId_injective_of_isMaximal G (maximalIdeal R) (maximalIdeal A)
    (maximalIdeal_le_comap_ofId R A) (by simpa using congrArg Subtype.val h),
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

/-- `completionEquivFixedPoints` is inverse to the canonical map `completionToFixedPoints`. -/
@[simp]
theorem completionEquivFixedPoints_symm_completionToFixedPoints
    (x : AdicCompletion (maximalIdeal R) R) :
    (completionEquivFixedPoints R A G).symm (completionToFixedPoints R A G x) = x := by
  rw [← completionEquivFixedPoints_apply, AlgEquiv.symm_apply_apply]

/-- The canonical map `completionToFixedPoints` is inverse to the inverse of
`completionEquivFixedPoints`. -/
@[simp]
theorem completionToFixedPoints_completionEquivFixedPoints_symm
    (y : FixedPoints.subalgebra R (AdicCompletion (maximalIdeal A) A) G) :
    completionToFixedPoints R A G ((completionEquivFixedPoints R A G).symm y) = y := by
  rw [← completionEquivFixedPoints_apply, AlgEquiv.apply_symm_apply]

/-- The completion of `R → A`, applied to the element of the completion of `R` corresponding to an
invariant `y` of the completion of `A`, is `y`. -/
@[simp]
theorem mapₐ_completionEquivFixedPoints_symm
    (y : FixedPoints.subalgebra R (AdicCompletion (maximalIdeal A) A) G) :
    AdicCompletion.mapₐ (Algebra.ofId R A) (maximalIdeal_le_comap_ofId R A)
      ((completionEquivFixedPoints R A G).symm y) = y := by
  rw [← coe_completionToFixedPoints R A G, completionToFixedPoints_completionEquivFixedPoints_symm]

/-- Let a finite group `G` act on a local ring `A` with ring of invariants `R`, such that `R` is
Noetherian and `A` is finite over `R`. Then the ring of invariants of the completion of `A` is a
regular local ring if and only if `R` is. -/
theorem isRegularLocalRing_fixedPoints_completion_iff :
    IsRegularLocalRing (FixedPoints.subalgebra R (AdicCompletion (maximalIdeal A) A) G) ↔
      IsRegularLocalRing R :=
  (completionEquivFixedPoints R A G).toRingEquiv.isRegularLocalRing_iff.symm.trans
    (AdicCompletion.isRegularLocalRing_iff le_rfl)

end Finite

section Tame

variable [IsLocalHom (algebraMap R A)] [IsNoetherianRing A] [Algebra.IsInvariant R A G]
  [FaithfulSMul R A]

/-- **Completion commutes with invariants of a tame action.** Let a finite group `G` act on a
Noetherian local ring `A` with ring of invariants `R`, and let the order of `G` be invertible in
`A`, or equivalently in the residue field of `A`. Then the completion of `R` is the ring of
invariants of the completion of `A`. Finiteness of `G` is not a separate hypothesis, because
`Nat.card G = 0` if `G` is infinite. -/
theorem completionToFixedPoints_bijective_of_isUnit_card (hG : IsUnit (Nat.card G : A)) :
    Function.Bijective (completionToFixedPoints R A G) := by
  have : Finite G := TauCeti.finite_of_natCast_card_ne_zero hG.ne_zero
  have := isNoetherian_of_isUnit_card R A G hG
  have := isNoetherianRing_of_isUnit_card R A G hG
  exact completionToFixedPoints_bijective R A G

omit [SMulCommClass G R A] in
/-- **Completion of a local ring with a tame action.** Let a finite group `G` act on a Noetherian
local ring `A` with ring of invariants `R`, and let the order of `G` be invertible in `A`, or
equivalently in the residue field of `A`. Then the completion of `A` is `A ⊗[R] R̂`, where `R̂` is
the completion of `R`. -/
theorem ofTensorProductₐ_bijective_of_isUnit_card (hG : IsUnit (Nat.card G : A)) :
    Function.Bijective (AdicCompletion.ofTensorProductₐ (maximalIdeal R) (maximalIdeal A)
      (maximalIdeal_le_comap_ofId R A)) := by
  have := isNoetherian_of_isUnit_card R A G hG
  have := isNoetherianRing_of_isUnit_card R A G hG
  obtain ⟨N, -, hN⟩ := TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_map (R := R) (S := A)
  exact AdicCompletion.ofTensorProductₐ_bijective _ _ _ ⟨N, hN⟩

end Tame

end TauCeti.Algebra.IsInvariant
