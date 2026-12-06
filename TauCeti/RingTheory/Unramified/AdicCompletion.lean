/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Maps out of the adic completion of a formally unramified algebra

Let `I` be a finitely generated ideal of `R`, let `A` be a formally unramified `R`-algebra and `Â`
its completion at `I A`. Two `R`-algebra maps from `Â` to an `R`-algebra `S` separated for `I S`
coincide as soon as they agree on `A` modulo `I S`
(`Algebra.FormallyUnramified.adicCompletion_algHom_ext`). Their restrictions to `A` agree by
`Algebra.FormallyUnramified.ext_of_iInf`, and the image of `A` is dense in `Â`.

## Main results

* `Algebra.FormallyUnramified.adicCompletion_algHom_ext`: maps from the completion of a formally
  unramified algebra into a separated algebra are determined by their reductions on the algebra.
-/

public section

namespace Algebra.FormallyUnramified

variable {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S] [Algebra R S]
  [FormallyUnramified R A] (I : Ideal R)

/-- For a finitely generated ideal `I` of `R` and a formally unramified `R`-algebra `A`, two
`R`-algebra maps from the `I`-adic completion of `A` to an `R`-algebra separated for `I S`
coincide if they agree on `A` modulo `I S`. -/
theorem adicCompletion_algHom_ext (hI : I.FG) [IsHausdorff (I.map (algebraMap R S)) S]
    {h₁ h₂ : AdicCompletion (I.map (algebraMap R A)) A →ₐ[R] S}
    (H : ∀ x : A, Ideal.Quotient.mk (I.map (algebraMap R S)) (h₁ (algebraMap A _ x)) =
      Ideal.Quotient.mk (I.map (algebraMap R S)) (h₂ (algebraMap A _ x))) :
    h₁ = h₂ := by
  -- `R`-algebra maps out of the completion carry its ideal `I Â` into `I S`.
  have hle (h : AdicCompletion (I.map (algebraMap R A)) A →ₐ[R] S) :
      (I.map (algebraMap R A)).map (algebraMap A _) ≤ (I.map (algebraMap R S)).comap h := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, Ideal.map_le_iff_le_comap]
    intro r hr
    simpa only [Ideal.mem_comap, RingHom.coe_coe, AlgHom.commutes] using Ideal.mem_map_of_mem _ hr
  have hS : ⨅ n, I.map (algebraMap R S) ^ n = ⊥ :=
    eq_bot_iff.2 fun x hx ↦ (Submodule.mem_bot _).2 <| IsHausdorff.haus ‹_› x fun n ↦
      SModEq.zero.2 <| by simpa using (Submodule.mem_iInf _).1 hx n
  have hA : h₁.comp (IsScalarTower.toAlgHom R A _) = h₂.comp (IsScalarTower.toAlgHom R A _) :=
    ext_of_iInf _ hS H
  exact AlgHom.toRingHom_injective
    (AdicCompletion.ringHom_ext (hI.map _) (hle h₁) (hle h₂) congr(($hA : A →+* S)))

end Algebra.FormallyUnramified
