/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Lifting maps from formally smooth algebras and their adic completions

Let `A` be a formally smooth `R`-algebra and `π : S → B` a surjection of rings such that `S` is
complete and separated for the kernel of `π`. A map `A → B` lifts along `π` to a map `A → S` with
any prescribed compatible restriction `R → S`
(`Algebra.FormallySmooth.exists_ringHom_lift_of_isAdicComplete`, and
`Algebra.FormallySmooth.exists_algHom_lift_of_isAdicComplete` for algebras over a further base).

Let `A` be a formally smooth `R`-algebra, `J` an ideal of `A` and `S` a ring complete and separated
for an ideal `K`. A ring homomorphism `A → S ⧸ K` which kills `J` and whose restriction to `R` is
the reduction of a given `s : R → S` lifts to a ring homomorphism from the `J`-adic completion of
`A` to `S` with restriction `s` to `R`
(`Algebra.FormallySmooth.exists_adicCompletion_ringHom_lift`). The ring `S` is not assumed to be an
`R`-algebra, so `s` can be twisted by an endomorphism of `R`, as for Frobenius lifts.

Let `I` be an ideal of `R` and `Â` the completion of `A` at `I A`. For an `R`-algebra `S` complete
and separated for `I S`, every `R`-algebra map `A → S ⧸ I S` lifts to an `R`-algebra map `Â → S`
(`Algebra.FormallySmooth.exists_adicCompletion_lift`).

If `R → A` is formally smooth and faithfully flat, a power series point `R → S⟦X⟧` of `Spec R` lifts
to `Spec A` after a faithfully flat extension of `S`
(`Algebra.FormallySmooth.exists_faithfullyFlat_powerSeries_lift`).

## Main results

* `Algebra.FormallySmooth.exists_ringHom_lift_of_isAdicComplete`,
  `Algebra.FormallySmooth.exists_algHom_lift_of_isAdicComplete`: maps from a formally smooth
  algebra lift along a surjection with adically complete kernel, with a prescribed restriction to
  the base.
* `Algebra.FormallySmooth.exists_adicCompletion_ringHom_lift`: ring homomorphisms from a formally
  smooth algebra into the reduction of a complete ring lift to its completion, with a prescribed
  restriction to the base.
* `Algebra.FormallySmooth.exists_adicCompletion_lift`: maps from a formally smooth algebra into the
  reduction of a complete algebra lift to its completion.
* `Algebra.FormallySmooth.exists_faithfullyFlat_powerSeries_lift`: points with values in power
  series lift along a faithfully flat, formally smooth map after a faithfully flat extension of the
  coefficients.
-/

public section

open scoped PowerSeries TensorProduct

universe u v

namespace Algebra.FormallySmooth

variable {R A S : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing S]
  [FormallySmooth R A]

/-- Let `A` be a formally smooth `R`-algebra and `π : S →+* B` a surjective ring homomorphism such
that `S` is complete and separated for the kernel of `π`. Every ring homomorphism `g : A →+* B`
whose restriction to `R` is `π.comp φ`, for a given `φ : R →+* S`, lifts along `π` to a ring
homomorphism `A →+* S` whose restriction to `R` is `φ`. -/
theorem exists_ringHom_lift_of_isAdicComplete {B : Type*} [CommRing B] {π : S →+* B}
    (hπ : Function.Surjective π) [IsAdicComplete (RingHom.ker π) S] {φ : R →+* S} {g : A →+* B}
    (hg : g.comp (algebraMap R A) = π.comp φ) :
    ∃ ψ : A →+* S, ψ.comp (algebraMap R A) = φ ∧ π.comp ψ = g := by
  -- With the algebra structure `φ.toAlgebra`, `algebraMap R S` is `φ` and
  -- `algebraMap R (S ⧸ ker π)` is `(Ideal.Quotient.mk (ker π)).comp φ`, by definitional unfolding.
  let := φ.toAlgebra
  let e := RingHom.quotientKerEquivOfSurjective hπ
  have he (s : S) : e (Ideal.Quotient.mk _ s) = π s :=
    RingHom.quotientKerEquivOfSurjective_apply_mk hπ s
  obtain ⟨ψ, hψ⟩ := exists_mkₐ_comp_eq_of_isAdicComplete (R := R) (I := RingHom.ker π)
    { e.symm.toRingHom.comp g with
      commutes' := fun r ↦ e.symm_apply_eq.2 <| congr($hg r).trans (he (φ r)).symm }
  refine ⟨ψ, RingHom.ext ψ.commutes, RingHom.ext fun a ↦ ?_⟩
  exact (he (ψ a)).symm.trans (e.eq_symm_apply.1 congr($hψ a))

/-- Let `R → A` be a map of `k`-algebras which is formally smooth, and `π : S →ₐ[k] B` a surjective
`k`-algebra map such that `S` is complete and separated for the kernel of `π`. Every `k`-algebra map
`g : A →ₐ[k] B` whose restriction to `R` is `π.comp φ`, for a given `φ : R →ₐ[k] S`, lifts along `π`
to a `k`-algebra map `A →ₐ[k] S` whose restriction to `R` is `φ`. -/
theorem exists_algHom_lift_of_isAdicComplete {k B : Type*} [CommSemiring k] [CommRing B]
    [Algebra k R] [Algebra k A] [IsScalarTower k R A] [Algebra k S] [Algebra k B] {π : S →ₐ[k] B}
    (hπ : Function.Surjective π) [IsAdicComplete (RingHom.ker (π : S →+* B)) S] {φ : R →ₐ[k] S}
    {g : A →ₐ[k] B} (hg : g.comp (IsScalarTower.toAlgHom k R A) = π.comp φ) :
    ∃ ψ : A →ₐ[k] S, ψ.comp (IsScalarTower.toAlgHom k R A) = φ ∧ π.comp ψ = g := by
  obtain ⟨ψ, hψ, hπψ⟩ := exists_ringHom_lift_of_isAdicComplete (R := R) (π := (π : S →+* B))
    (φ := (φ : R →+* S)) (g := (g : A →+* B)) hπ (RingHom.ext fun r ↦ congr($hg r))
  have hψ (r : R) : ψ (algebraMap R A r) = φ r := congr($hψ r)
  exact ⟨{ ψ with commutes' := fun c ↦ by simp [IsScalarTower.algebraMap_apply k R A, hψ] },
    AlgHom.ext hψ, AlgHom.ext fun a ↦ congr($hπψ a)⟩

/-- Let `A` be a formally smooth `R`-algebra, `J` an ideal of `A` and `S` a ring complete and
separated for an ideal `K`. Every ring homomorphism `g : A →+* S ⧸ K` which kills `J` and whose
restriction to `R` is the reduction of `s : R →+* S` lifts to a ring homomorphism from the `J`-adic
completion of `A` to `S` whose restriction to `R` is `s`. -/
theorem exists_adicCompletion_ringHom_lift {J : Ideal A} {K : Ideal S} [IsAdicComplete K S]
    {s : R →+* S} {g : A →+* S ⧸ K}
    (hg : g.comp (algebraMap R A) = (Ideal.Quotient.mk K).comp s) (hJ : J ≤ RingHom.ker g) :
    ∃ h : AdicCompletion J A →+* S, h.comp (algebraMap R _) = s ∧
      ∀ x, Ideal.Quotient.mk K (h (algebraMap A _ x)) = g x := by
  have : IsAdicComplete (RingHom.ker (Ideal.Quotient.mk K)) S := by rwa [Ideal.mk_ker]
  obtain ⟨φ, hφs, hφ⟩ := exists_ringHom_lift_of_isAdicComplete Ideal.Quotient.mk_surjective hg
  have hφ (x : A) : Ideal.Quotient.mk K (φ x) = g x := congr($hφ x)
  have hJK : J.map φ ≤ K := Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    exact (hφ x).trans (hJ hx)
  refine ⟨AdicCompletion.liftOfComplete φ hJK, ?_, fun x ↦ by simpa using hφ x⟩
  rw [IsScalarTower.algebraMap_eq R A, ← RingHom.comp_assoc, ← hφs]
  congr 1
  exact RingHom.ext (AdicCompletion.liftOfComplete_algebraMap _ hJK)

/-- For an ideal `I` of `R`, a formally smooth `R`-algebra `A` and an `R`-algebra `S` complete and
separated for `I S`, every `R`-algebra map `A → S ⧸ I S` lifts to an `R`-algebra map from the
`I`-adic completion of `A` to `S`. -/
theorem exists_adicCompletion_lift [Algebra R S] (I : Ideal R)
    [IsAdicComplete (I.map (algebraMap R S)) S] (g : A →ₐ[R] S ⧸ I.map (algebraMap R S)) :
    ∃ h : AdicCompletion (I.map (algebraMap R A)) A →ₐ[R] S,
      (Ideal.Quotient.mkₐ R _).comp (h.comp (IsScalarTower.toAlgHom R A _)) = g := by
  obtain ⟨h, hR, hg⟩ := exists_adicCompletion_ringHom_lift (J := I.map (algebraMap R A))
    (s := algebraMap R S) g.comp_algebraMap <| by
      rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, g.comp_algebraMap]
      exact fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)
  exact ⟨{ h with commutes' := fun r ↦ congr($hR r) }, AlgHom.ext hg⟩

/-- **Power series points lift along faithfully flat, formally smooth maps.** Let `R → A` be a
faithfully flat and formally smooth map of `k`-algebras. For every `k`-algebra map `y : R → S⟦X⟧`
there is a faithfully flat map of `k`-algebras `f : S → S'` such that `y`, with the coefficients
extended along `f`, is the restriction to `R` of a `k`-algebra map `A → S'⟦X⟧`. -/
theorem exists_faithfullyFlat_powerSeries_lift {k R : Type*} {S : Type u} {A : Type v}
    [CommSemiring k] [CommRing R] [CommRing A] [CommRing S] [Algebra k R] [Algebra k A]
    [Algebra k S] [Algebra R A] [IsScalarTower k R A] [FormallySmooth R A]
    [Module.FaithfullyFlat R A]
    (y : R →ₐ[k] S⟦X⟧) :
    ∃ (S' : Type (max u v)) (_ : CommRing S') (_ : Algebra k S') (f : S →ₐ[k] S'),
      f.toRingHom.FaithfullyFlat ∧ ∃ ψ : A →ₐ[k] S'⟦X⟧,
        ψ.comp (IsScalarTower.toAlgHom k R A) = (PowerSeries.mapAlgHom f).comp y := by
  -- Through the constant coefficient of `y`, the ring `S` is an algebra over `R`, and the map
  -- `A → S ⊗[R] A` lifts the constant coefficient of `y` to `A`.
  let y₀ : R →ₐ[k] S := (PowerSeries.constantCoeffAlgHom k).comp y
  let := y₀.toAlgebra
  have : IsScalarTower k R S := .of_algHom y₀
  let i : S →ₐ[k] S ⊗[R] A := Algebra.TensorProduct.includeLeft
  let π := PowerSeries.constantCoeffAlgHom k (S := S ⊗[R] A)
  have : IsAdicComplete (RingHom.ker (π : (S ⊗[R] A)⟦X⟧ →+* S ⊗[R] A)) (S ⊗[R] A)⟦X⟧ := by
    rw [PowerSeries.ker_constantCoeffAlgHom]
    infer_instance
  obtain ⟨ψ, hψ, -⟩ := exists_algHom_lift_of_isAdicComplete (π := π)
    (fun b ↦ ⟨PowerSeries.C b, by simp [π]⟩) (φ := (PowerSeries.mapAlgHom i).comp y)
    (g := (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).restrictScalars k) <| by
      ext r
      -- The algebra structure of `S` over `R` is by definition `y₀`.
      have hr : algebraMap R S r = y₀ r := rfl
      simp [π, i, hr, y₀, PowerSeries.mapAlgHom_apply]
  exact ⟨S ⊗[R] A, _, _, i, RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance, ψ, hψ⟩

end Algebra.FormallySmooth
