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

Let `A` be a formally unramified `R`-algebra and `S` a ring separated for an ideal `K`. Two ring
homomorphisms `A → S` coincide as soon as they agree on `R` and modulo `K`
(`Algebra.FormallyUnramified.ringHom_ext`). The same holds for ring homomorphisms out of the
completion of `A` at a finitely generated ideal `J`, if one of them carries `J` into `K`
(`Algebra.FormallyUnramified.adicCompletion_ringHom_ext`), as the image of `A` is dense in the
completion. The ring `S` is not assumed to be an `R`-algebra, so this applies to homomorphisms
which are semilinear for an endomorphism of `R`, such as Frobenius lifts.

For a finitely generated ideal `I` of `R`, let `Â` be the completion of `A` at `I A`. Two
`R`-algebra maps from `Â` to an `R`-algebra `S` separated for `I S` coincide as soon as they agree
on `A` modulo `I S` (`Algebra.FormallyUnramified.adicCompletion_algHom_ext`).

## Main results

* `Algebra.FormallyUnramified.ringHom_ext`: ring homomorphisms from a formally unramified algebra
  into a separated ring are determined by their restrictions to the base and their reductions.
* `Algebra.FormallyUnramified.adicCompletion_ringHom_ext`: the same for ring homomorphisms from the
  completion of a formally unramified algebra.
* `Algebra.FormallyUnramified.adicCompletion_algHom_ext`: maps from the completion of a formally
  unramified algebra into a separated algebra are determined by their reductions on the algebra.
-/

public section

namespace Algebra.FormallyUnramified

variable {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S]
  [FormallyUnramified R A]

/-- Two ring homomorphisms from a formally unramified `R`-algebra `A` to a ring separated for an
ideal `K` are equal if they agree on `R` and agree modulo `K`. -/
theorem ringHom_ext {K : Ideal S} [IsHausdorff K S] {g h : A →+* S}
    (hR : g.comp (algebraMap R A) = h.comp (algebraMap R A))
    (hK : ∀ x, Ideal.Quotient.mk K (g x) = Ideal.Quotient.mk K (h x)) : g = h := by
  -- With this algebra structure `algebraMap R A` composed with `g` is `algebraMap R S`, by
  -- definitional unfolding, so `g` is `R`-linear (`commutes'` holds by `rfl`) and `h` is
  -- `R`-linear by `hR`. The coercion of each structure literal to `A →+* S` is `g`, respectively
  -- `h`, again by definitional unfolding.
  let := (g.comp (algebraMap R A)).toAlgebra
  have key : ({ g with commutes' := fun _ ↦ rfl } : A →ₐ[R] S) =
      { h with commutes' := fun r ↦ congr($hR r).symm } :=
    ext_of_iInf K (by simpa using IsHausdorff.iInf_pow_smul ‹IsHausdorff K S›) hK
  exact congr(($key : A →+* S))

/-- Let `A` be a formally unramified `R`-algebra and `J` a finitely generated ideal of `A`. Two ring
homomorphisms from the `J`-adic completion of `A` to a ring separated for an ideal `K`, of which one
carries `J` into `K`, are equal if they agree on `R` and agree on `A` modulo `K`. -/
theorem adicCompletion_ringHom_ext {J : Ideal A} (hJ : J.FG) {K : Ideal S} [IsHausdorff K S]
    {g h : AdicCompletion J A →+* S} (hg : J.map (algebraMap A _) ≤ K.comap g)
    (hR : g.comp (algebraMap R _) = h.comp (algebraMap R _))
    (hK : ∀ x : A, Ideal.Quotient.mk K (g (algebraMap A _ x)) =
      Ideal.Quotient.mk K (h (algebraMap A _ x))) : g = h := by
  have hh : J.map (algebraMap A _) ≤ K.comap h := by
    rw [Ideal.map_le_iff_le_comap] at hg ⊢
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← hK,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hg hx
  refine AdicCompletion.ringHom_ext hJ hg hh (ringHom_ext (R := R) ?_ hK)
  rwa [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]

/-- For a finitely generated ideal `I` of `R` and a formally unramified `R`-algebra `A`, two
`R`-algebra maps from the `I`-adic completion of `A` to an `R`-algebra separated for `I S`
coincide if they agree on `A` modulo `I S`. -/
theorem adicCompletion_algHom_ext [Algebra R S] (I : Ideal R) (hI : I.FG)
    [IsHausdorff (I.map (algebraMap R S)) S]
    {h₁ h₂ : AdicCompletion (I.map (algebraMap R A)) A →ₐ[R] S}
    (H : ∀ x : A, Ideal.Quotient.mk (I.map (algebraMap R S)) (h₁ (algebraMap A _ x)) =
      Ideal.Quotient.mk (I.map (algebraMap R S)) (h₂ (algebraMap A _ x))) :
    h₁ = h₂ := by
  refine AlgHom.toRingHom_injective (adicCompletion_ringHom_ext (R := R) (hI.map _) ?_
    (h₁.comp_algebraMap.trans h₂.comp_algebraMap.symm) H)
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, ← Ideal.map_le_iff_le_comap, Ideal.map_map]
  exact congr(I.map $(h₁.comp_algebraMap)).le

end Algebra.FormallyUnramified
