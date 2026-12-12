/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Module.Projective.Lift
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.RingTheory.AdicCompletion.Nilpotent
public import TauCeti.RingTheory.PicardGroup.RankOne
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.Ideal.Radical
import TauCeti.RingTheory.PicardGroup.BaseChange
import TauCeti.RingTheory.PicardGroup.Quotient

/-!
# Lifting invertible modules across nilpotent ideals

An invertible module over a quotient by a nilpotent ideal lifts to a finite projective module
over the original ring. Every prime of the ring comes from a prime of the quotient, so the lift
has rank one at every prime and is invertible. Reduction modulo a nilpotent ideal therefore
induces a bijection on Picard groups.

## References

* [Stacks Project, Lemma 15.13.1](https://stacks.math.columbia.edu/tag/0D4A).
-/

public section

universe u

open scoped TensorProduct

namespace Module.Invertible

variable {R : Type u} [CommRing R]

/-- An invertible module over a quotient by a nilpotent ideal has an invertible lift. -/
theorem exists_lift_of_isNilpotent (I : Ideal R) (hI : IsNilpotent I)
    (M : Type*) [AddCommGroup M] [Module (R ⧸ I) M] [Module.Invertible (R ⧸ I) M] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L) (_ : Module.Invertible R L),
      Nonempty ((R ⧸ I) ⊗[R] L ≃ₗ[R ⧸ I] M) := by
  let : Module R M := Module.compHom M (Ideal.Quotient.mk I)
  let : IsScalarTower R (R ⧸ I) M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hnil := Ideal.le_nilradical_of_isNilpotent hI
  obtain ⟨n, hn⟩ := hI
  let : IsAdicComplete I R :=
    TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := n) (by simp [hn])
  obtain ⟨L, _, _, _, _, f, hsurj, hker⟩ := TauCeti.exists_finite_projective_lift I M
  let e := ((IsBaseChange.quotient_iff I f).mpr ⟨hsurj, hker⟩).equiv
  let : Module.Invertible R L := .of_rankAtStalk_eq_one fun p ↦ by
    obtain ⟨q, rfl⟩ := (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical hnil).2 p
    rw [← Ideal.Quotient.algebraMap_eq, ← Module.rankAtStalk_baseChange (M := L) q,
      Module.rankAtStalk_eq_of_equiv e]
    exact rankAtStalk_eq_one q
  exact ⟨L, inferInstance, inferInstance, inferInstance, ⟨e⟩⟩

end Module.Invertible

namespace CommRing.Pic

variable {R : Type u} [CommRing R]

/-- Extension of scalars along a quotient by a nilpotent ideal is surjective on Picard groups. -/
theorem mapRingHom_quotientMk_surjective_of_isNilpotent (I : Ideal R) (hI : IsNilpotent I) :
    Function.Surjective (mapRingHom (Ideal.Quotient.mk I)) := by
  intro M
  obtain ⟨L, _, _, _, ⟨e⟩⟩ := Module.Invertible.exists_lift_of_isNilpotent I hI M
  refine ⟨CommRing.Pic.mk R L, ?_⟩
  rw [mapRingHom_quotientMk_apply]
  exact mk_eq_iff.mpr
    ⟨(TensorProduct.AlgebraTensorModule.congr (.refl _ _) (mk.linearEquiv R L)).trans e⟩

/-- A surjective ring map with nilpotent kernel induces a bijection on Picard groups. -/
theorem mapRingHom_bijective_of_isNilpotent_ker {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hker : IsNilpotent (RingHom.ker f)) :
    Function.Bijective (mapRingHom f) := by
  let e := f.quotientKerEquivOfSurjective hf
  have hcomp : e.toRingHom.comp (Ideal.Quotient.mk (RingHom.ker f)) = f :=
    RingHom.ext (RingHom.quotientKerEquivOfSurjective_apply_mk hf)
  have hnil := Ideal.le_nilradical_of_isNilpotent hker
  rw [← hcomp, ← mapRingHom_comp_mapRingHom]
  have he : ⇑(mapRingEquiv e) = ⇑(mapRingHom e.toRingHom) := funext (mapRingEquiv_apply e)
  exact (he ▸ (mapRingEquiv e).bijective).comp
    ⟨mapRingHom_quotientMk_injective_of_le_jacobson _ (hnil.trans (nilradical_le_jacobson R)),
      mapRingHom_quotientMk_surjective_of_isNilpotent _ hker⟩

end CommRing.Pic
