/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.AdicCompletion.Algebra

import TauCeti.RingTheory.AdicCompletion.Localization.Basic
import TauCeti.RingTheory.Unramified.Section.Idempotent

/-!
# Adic completions of formally unramified algebras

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

If `A` is also essentially of finite type and `R ⧸ I → A ⧸ J` is an isomorphism, then `I` and `J`
generate the same ideal of the completion of `A` at `J`
(`TauCeti.Algebra.FormallyUnramified.map_algebraMap_adicCompletion_eq`).

## Main results

* `Algebra.FormallyUnramified.ringHom_ext`: ring homomorphisms from a formally unramified algebra
  into a separated ring are determined by their restrictions to the base and their reductions.
* `Algebra.FormallyUnramified.adicCompletion_ringHom_ext`: the same for ring homomorphisms from the
  completion of a formally unramified algebra.
* `Algebra.FormallyUnramified.adicCompletion_algHom_ext`: maps from the completion of a formally
  unramified algebra into a separated algebra are determined by their reductions on the algebra.
* `TauCeti.Algebra.FormallyUnramified.map_algebraMap_adicCompletion_eq`: ideals with isomorphic
  quotients generate the same ideal of the completion.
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

/-- **Corresponding ideals agree in the completion.** Let `A` be an essentially finite type,
formally unramified `R`-algebra and let the ideal `I` of `R` go into the ideal `J` of `A`. If
`R ⧸ I → A ⧸ J` is an isomorphism, then `I` and `J` generate the same ideal of the `J`-adic
completion of `A`. Indeed some `g ≡ 1` modulo `J` satisfies `g J ⊆ I A`, and `g` is a unit in the
completion. The ideals need not be finitely generated. -/
theorem TauCeti.Algebra.FormallyUnramified.map_algebraMap_adicCompletion_eq {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [Algebra.EssFiniteType R A]
    [Algebra.FormallyUnramified R A] {I : Ideal R} {J : Ideal A}
    (hI : I ≤ J.comap (algebraMap R A))
    (h : Function.Bijective (Ideal.quotientMap J (algebraMap R A) hI)) :
    I.map (algebraMap R (AdicCompletion J A)) = J.map (algebraMap A (AdicCompletion J A)) := by
  rw [IsScalarTower.algebraMap_eq R A, ← Ideal.map_map]
  refine le_antisymm (Ideal.map_mono (Ideal.map_le_iff_le_comap.2 hI))
    (Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_)
  let e : (R ⧸ I) ≃ₐ[R] A ⧸ J := .ofBijective (Ideal.quotientMapₐ J (Algebra.ofId R A) hI) h
  obtain ⟨g, hg, hgJ⟩ := exists_mul_mem_map_of_eq_zero I
    ((e.symm : (A ⧸ J) →ₐ[R] R ⧸ I).comp (Ideal.Quotient.mkₐ R J))
  have hg : Ideal.Quotient.mk J g = 1 := by simpa using hg
  let E := AdicCompletion.equivOfIsLocalization (M := .powers g) (S := Localization.Away g)
    (I := J) (fun m hm ↦ by obtain ⟨n, rfl⟩ := hm; simp [hg]) rfl
  have hu : IsUnit (algebraMap A (AdicCompletion J A) g) := by
    rw [← isUnit_map_iff E, E.commutes, IsScalarTower.algebraMap_apply A (Localization.Away g)]
    exact (IsLocalization.Away.algebraMap_isUnit g).map _
  rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul]
  exact Ideal.mem_map_of_mem _ (hgJ x (by simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]))
