/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Extension.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Unique lifting for formally étale algebras

Combines `Algebra.FormallySmooth.liftOfSurjective` and `Algebra.FormallyUnramified.ext'` into a
single unique-lifting statement for formally étale algebras along surjective algebra homomorphisms
with nilpotent kernel, together with specializations to separable field extensions over a
localization and to squared-kernel thickenings `R ⧸ (ker θ)² →ₐ[A] B` (`AlgHom.kerSquareLift`).

## Main results

* `Algebra.FormallyEtale.existsUnique_lift_of_surjective`: every `A`-algebra map from a formally
  étale `A`-algebra `K` lifts uniquely along any surjective `A`-algebra map `π : B →ₐ[A] C` with
  nilpotent kernel.
* `Algebra.FormallyEtale.existsUnique_lift_of_isSeparable`: specialization to a separable field
  extension `K / F` over a localization `F` of `A` (such as `ℤ_p → ℚ_p → ℚ_p^alg`).
* `Algebra.FormallyEtale.map_mem_of_forall_exists_isNilpotent_sub`: a ring homomorphism from a
  formally étale algebra of finite type that takes values in a subring up to nilpotents, and carries
  the base ring into it, takes values in the subring.
* `AlgHom.existsUnique_lift_kerSquareLift`: unique lifting along `θ.kerSquareLift` for any
  surjective `θ : R →ₐ[A] B`.
-/

public section

namespace Algebra.FormallyEtale

/-- Every `A`-algebra homomorphism from a formally étale `A`-algebra `K` lifts uniquely along any
surjective `A`-algebra homomorphism `π : B →ₐ[A] C` with nilpotent kernel. -/
theorem existsUnique_lift_of_surjective
    {A K B C : Type*} [CommRing A] [CommRing K] [Algebra A K] [Algebra.FormallyEtale A K]
    [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (π : B →ₐ[A] C) (hπ : Function.Surjective π)
    (hI : IsNilpotent (RingHom.ker (π : B →+* C))) (s : K →ₐ[A] C) :
    ∃! ρ : K →ₐ[A] B, π.comp ρ = s := by
  let ρ := Algebra.FormallySmooth.liftOfSurjective s π hπ hI
  have hρ : π.comp ρ = s :=
    AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply s π hπ hI)
  refine ⟨ρ, hρ, fun ρ' hρ' ↦
    Algebra.FormallyUnramified.ext' (π : B →+* C) hI ρ' ρ fun z ↦
      (AlgHom.congr_fun hρ' z).trans (AlgHom.congr_fun hρ z).symm⟩

/-- Specialization of `existsUnique_lift_of_surjective` to a separable field extension `K / F`
where `F` is a localization of `A` (for example `ℤ_p → ℚ_p → ℚ_p^alg`). -/
theorem existsUnique_lift_of_isSeparable
    {A F K B C : Type*} [CommRing A] [Field F] [Field K]
    [Algebra A F] [Algebra A K] [Algebra F K] [IsScalarTower A F K]
    {S : Submonoid A} [IsLocalization S F] [Algebra.IsSeparable F K]
    [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
    (π : B →ₐ[A] C) (hπ : Function.Surjective π)
    (hI : IsNilpotent (RingHom.ker (π : B →+* C))) (s : K →ₐ[A] C) :
    ∃! ρ : K →ₐ[A] B, π.comp ρ = s := by
  have : Algebra.FormallyEtale A F := .of_isLocalization S
  have : Algebra.FormallyEtale F K := .of_isSeparable F K
  have : Algebra.FormallyEtale A K := .comp A F K
  exact existsUnique_lift_of_surjective π hπ hI s

/-- **Étale algebras do not see nilpotent corrections.** Let `T` be a formally étale `S`-algebra of
finite type and `f : T →+* A` a ring homomorphism that carries `S` into a subring `B`. If every
value of `f` differs from an element of `B` by a nilpotent, then every value of `f` lies in `B`. -/
theorem map_mem_of_forall_exists_isNilpotent_sub
    {S T A : Type*} [CommRing S] [CommRing T] [Algebra S T] [Algebra.FormallyEtale S T]
    [Algebra.FiniteType S T] [CommRing A] (f : T →+* A) (B : Subring A)
    (hS : ∀ s, f (algebraMap S T s) ∈ B) (hT : ∀ t, ∃ b ∈ B, IsNilpotent (f t - b)) (t : T) :
    f t ∈ B := by
  let _ : Algebra S A := (f.comp (algebraMap S T)).toAlgebra
  let B' : Subalgebra S A := { B with algebraMap_mem' := hS }
  let f' : T →ₐ[S] A := { f with commutes' := fun _ ↦ rfl }
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := S) (A := T)
  choose b hb hn using hT
  -- The corrections at finitely many generators span a nilpotent ideal `N`.
  let N : Ideal A := Ideal.span ((fun t ↦ f t - b t) '' G)
  have hN : IsNilpotent N :=
    (Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (G.finite_toSet.image _))).2
      (Ideal.span_le.2 <| Set.forall_mem_image.2 fun t _ ↦ hn t)
  -- Modulo `N` the map `f` takes values in the image of `B`, so it lifts to `B`.
  let q : A →ₐ[S] A ⧸ N := Ideal.Quotient.mkₐ S N
  let π : B' →ₐ[S] A ⧸ N := q.comp B'.val
  have hmem : ∀ t, q (f' t) ∈ π.range := by
    suffices (⊤ : Subalgebra S T) ≤ π.range.comap (q.comp f') from fun t ↦ this trivial
    rw [← hG]
    refine Algebra.adjoin_le fun t ht ↦ ⟨⟨b t, hb t⟩, Eq.symm ?_⟩
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨t, ht, rfl⟩)
  have hker : IsNilpotent (RingHom.ker (π.rangeRestrict : B' →+* π.range)) := by
    obtain ⟨n, hn⟩ := hN
    refine ⟨n, le_bot_iff.1 fun x hx ↦ Subtype.ext ?_⟩
    have hle : RingHom.ker (π.rangeRestrict : B' →+* π.range) ≤
        N.comap (B'.val : B' →+* A) := fun _ hx ↦
      (Ideal.Quotient.eq_zero_iff_mem (I := N)).1 (congrArg Subtype.val hx)
    simpa [hn] using (Ideal.le_comap_pow _ n) (Ideal.pow_right_mono hle n hx)
  obtain ⟨ρ, hρ, -⟩ := existsUnique_lift_of_surjective π.rangeRestrict
    π.rangeRestrict_surjective hker ((q.comp f').codRestrict π.range hmem)
  -- The lift agrees with `f` modulo `N`, hence is `f`.
  have h : f' = B'.val.comp ρ :=
    Algebra.FormallyUnramified.ext' (Ideal.Quotient.mk N) (by rwa [Ideal.mk_ker]) _ _ fun t ↦
      (congrArg Subtype.val (AlgHom.congr_fun hρ t)).symm
  exact (AlgHom.congr_fun h t).symm ▸ (ρ t).property

end Algebra.FormallyEtale

namespace AlgHom

/-- Every `A`-algebra map from a formally étale `A`-algebra `K` into `B` lifts uniquely along
`θ.kerSquareLift : R ⧸ (ker θ)² →ₐ[A] B` for any surjective `θ : R →ₐ[A] B`. -/
theorem existsUnique_lift_kerSquareLift
    {A R B K : Type*} [CommRing A] [CommRing R] [CommRing B] [CommRing K]
    [Algebra A R] [Algebra A B] [Algebra A K] [Algebra.FormallyEtale A K]
    (θ : R →ₐ[A] B) (hθ : Function.Surjective θ) (s : K →ₐ[A] B) :
    ∃! ρ : K →ₐ[A] R ⧸ RingHom.ker (θ : R →+* B) ^ 2, θ.kerSquareLift.comp ρ = s :=
  Algebra.FormallyEtale.existsUnique_lift_of_surjective θ.kerSquareLift
    (fun b ↦ let ⟨r, hr⟩ := hθ b; ⟨Ideal.Quotient.mk _ r, (θ.kerSquareLift_mk r).trans hr⟩)
    ⟨2, by rw [← AlgHom.toRingHom_eq_coe, θ.ker_kerSquareLift, Ideal.cotangentIdeal_square,
      Ideal.zero_eq_bot]⟩ s

end AlgHom
