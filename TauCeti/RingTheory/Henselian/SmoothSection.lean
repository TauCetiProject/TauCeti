/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.Henselian.Section
import TauCeti.RingTheory.Kaehler.Conormal
import TauCeti.RingTheory.Extension.Cotangent.Etale
import TauCeti.RingTheory.Kaehler.Localization
import TauCeti.RingTheory.Smooth.FreeDifferentials
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# Sections of smooth algebras over a Henselian pair

Let `(R, I)` be a Henselian pair and `A` a smooth `R`-algebra. An `R`-algebra map
`σ : A → R ⧸ I` is a section of `Spec A → Spec R` over the closed subscheme `V(I)`. Elkik's
theorem says that every such section extends to a section `A → R` over all of `Spec R`. This file
proves it (`TauCeti.HenselianRing.comp_surjective`). More generally, for a smooth algebra `A` over
an arbitrary base `R` and a Henselian pair `(S, J)` under `R`, every `R`-algebra map `A → S ⧸ J`
lifts to an `R`-algebra map `A → S` (`TauCeti.HenselianRing.comp_surjective_of_algebra`).

The proof follows the Stacks Project. Assume first that the differentials of `A` restricted to the
section, the `A ⧸ ker σ`-module `Ω[A⁄R] ⧸ (ker σ) • Ω[A⁄R]`, are free. Lift a basis of
`Ω[A⁄R] ⧸ J Ω[A⁄R]`, with `J = ker σ`, to differentials `D xᵢ` of elements `xᵢ ∈ J`. By
Nakayama's lemma, after inverting some `g ≡ 1 (mod J)` the `D xᵢ` form a basis of `Ω[A[1/g]⁄R]`, so
`A[1/g] ⧸ (xᵢ)` is étale over `R`. The section `σ` factors through it, and sections of étale
algebras lift over a Henselian pair (`TauCeti.HenselianRing.comp_bijective`). In general, `A` is a
retract of a smooth `R`-algebra with free differentials
(`Algebra.Smooth.exists_retract_free_kaehlerDifferential`), and lifts pass to retracts.

## Main results

* `TauCeti.HenselianRing.exists_comp_eq_of_free`: over a Henselian pair `(R, I)`, a section
  `σ : A →ₐ[R] R ⧸ I` of a smooth `R`-algebra lifts to `A →ₐ[R] R` when the differentials of `A`
  restricted to the section are free.
* `TauCeti.HenselianRing.comp_surjective`: over a Henselian pair `(R, I)`, every section
  `A →ₐ[R] R ⧸ I` of every smooth `R`-algebra `A` lifts to `A →ₐ[R] R`.
* `TauCeti.HenselianRing.comp_surjective_of_algebra`: the same for a smooth algebra over an
  arbitrary base `R` and a Henselian pair `(S, J)` under `R`.
* `Ideal.exists_lift_of_map_eq_top`: over a Henselian pair `(R, I)`, let `B` be an `R`-algebra
  that need not be smooth. Suppose `B[1/g]` is smooth over `R` for every `g ∈ L` in an ideal
  `L` of `B`. A section `B →ₐ[R] R ⧸ I` sending `L` to the unit ideal lifts to a section
  `B →ₐ[R] R` with the same property.
* `TauCeti.HenselianLocalRing.comp_surjective_of_smooth`: over a Henselian local ring, every
  residue-field point of a smooth algebra lifts to an `R`-point.
* `TauCeti.HenselianLocalRing.comp_surjective_of_smooth_of_algebra`: the relative form, for a smooth
  algebra over an arbitrary base `R` and a Henselian local `R`-algebra `S`.

## References

* [Stacks Project, Lemma 15.13.3](https://stacks.math.columbia.edu/tag/0H74), via Lemma 15.9.14
  ([Tag 07M7](https://stacks.math.columbia.edu/tag/07M7)), whose proof is followed here.
* R. Elkik, *Solutions d'équations à coefficients dans un anneau hensélien*, Ann. Sci. École
  Norm. Sup. (4) 6 (1973), 553–603.
* The general case (`TauCeti.HenselianRing.comp_surjective`) follows the reduction in Moritz
  Firsching's closed Tau Ceti PR
  [#43140](https://github.com/TauCetiProject/TauCeti/pull/43140).
-/

public section

open KaehlerDifferential

universe u v

namespace TauCeti.HenselianRing

variable {R : Type u} [CommRing R] (I : Ideal R) [HenselianRing R I]
  {A : Type v} [CommRing A] [Algebra R A]

/-- If `A ⧸ ker σ` is trivial, then so is `R ⧸ I`, so `I = ⊤`; as `I` lies in the Jacobson radical,
`R` and `A` are trivial and any map is a lift. -/
private theorem exists_comp_eq_of_subsingleton (σ : A →ₐ[R] R ⧸ I)
    (hσ : Subsingleton (A ⧸ RingHom.ker (σ : A →+* R ⧸ I))) :
    ∃ φ : A →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp φ = σ := by
  have hI : I = ⊤ := by
    -- `1 ∈ ker σ`, so `1 = σ 1 = 0` in `R ⧸ I`.
    have h1 : (1 : A) ∈ RingHom.ker (σ : A →+* R ⧸ I) :=
      Ideal.Quotient.subsingleton_iff.mp hσ ▸ trivial
    have h10 : (1 : R ⧸ I) = 0 := by simpa using RingHom.mem_ker.mp h1
    rw [← Ideal.Quotient.subsingleton_iff]
    exact subsingleton_of_zero_eq_one h10.symm
  have : Subsingleton R := by
    have := Ring.mem_jacobson_iff.mp
      (HenselianRing.jac (I := I) (hI ▸ Submodule.mem_top (x := (1 : R)))) (-1)
    exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (by simpa using this))
  have : Subsingleton A := subsingleton_of_zero_eq_one (by
    rw [← map_zero (algebraMap R A), ← map_one (algebraMap R A), Subsingleton.elim (0 : R) 1])
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId R A) ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
    fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩).symm.toAlgHom, AlgHom.ext fun _ ↦ Subsingleton.elim _ _⟩

/-- **Elkik's lifting, for free differentials along the section.** Let `(R, I)` be a Henselian
pair, `A` a smooth `R`-algebra and `σ : A →ₐ[R] R ⧸ I`. If the differentials of `A` restricted to
the section, the `A ⧸ ker σ`-module `Ω[A⁄R] ⧸ (ker σ) • Ω[A⁄R]`, are free, then `σ` lifts to an
`R`-algebra map `A →ₐ[R] R`. -/
@[stacks 0H74 "when the differentials restricted to the section are free"]
theorem exists_comp_eq_of_free [Algebra.Smooth R A] (σ : A →ₐ[R] R ⧸ I)
    [Module.Free (A ⧸ RingHom.ker (σ : A →+* R ⧸ I))
      (Ω[A⁄R] ⧸ RingHom.ker (σ : A →+* R ⧸ I) • (⊤ : Submodule A Ω[A⁄R]))] :
    ∃ φ : A →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp φ = σ := by
  set J := RingHom.ker (σ : A →+* R ⧸ I)
  by_cases hJ : Subsingleton (A ⧸ J)
  · exact exists_comp_eq_of_subsingleton I σ hJ
  have : Nontrivial (A ⧸ J) := not_subsingleton_iff_nontrivial.mp hJ
  -- `R → A ⧸ J` is surjective, as `A ⧸ J ≅ R ⧸ I`.
  have hR : Function.Surjective (algebraMap R (A ⧸ J)) := fun y ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (σ a)
    exact ⟨r, (Ideal.Quotient.eq.mpr (by simp [J, RingHom.mem_ker, ← hr])).symm⟩
  -- Lift a basis of `Ω ⧸ J Ω` to differentials `D xᵢ` with `xᵢ ∈ J`; they form a basis of
  -- `Ω[W⁄R]` for `W = A[1/g]` with `g ≡ 1 (mod J)`.
  let b := Module.Free.chooseBasis (A ⧸ J) (Ω[A⁄R] ⧸ J • (⊤ : Submodule A Ω[A⁄R]))
  have : Finite (Module.Free.ChooseBasisIndex (A ⧸ J) _) := Module.Finite.finite_basis b
  have : Algebra.FormallyUnramified R (A ⧸ J) := .of_surjective (Algebra.ofId R (A ⧸ J)) hR
  choose x hxJ hxb using fun i ↦ KaehlerDifferential.exists_mem_and_mk_D_eq J (b i)
  obtain ⟨g, hgJ, bW, hbW⟩ :=
    KaehlerDifferential.exists_sub_one_mem_and_basis_localizationAway J b fun i ↦ (hxb i).symm
  let W := Localization.Away g
  have : Algebra.Smooth A W := .of_isLocalization_Away g
  have : Algebra.Smooth R W := .comp R A W
  -- So `W ⧸ (xᵢ)` is étale over `R`, and `σ` factors through it.
  let K : Ideal W := Ideal.span (Set.range fun i ↦ algebraMap A W (x i))
  have : Algebra.Etale R (W ⧸ K) := bW.etale_quotient_span_range hbW
  let σW : W →ₐ[R] R ⧸ I := IsLocalization.Away.liftAlgHom g (f := σ)
    (by simp [show σ g = 1 by simpa [J, sub_eq_zero] using hgJ])
  have hσW (a : A) : σW (algebraMap A W a) = σ a := by
    simp [σW, IsLocalization.Away.liftAlgHom_apply]
  have hK : ∀ w ∈ K, σW w = 0 := fun w hw ↦ by
    refine (Ideal.span_le (I := RingHom.ker (σW : W →+* R ⧸ I))).mpr ?_ hw
    rintro _ ⟨i, rfl⟩
    simpa [hσW] using RingHom.mem_ker.mp (hxJ i)
  have hτ (a : A) : Ideal.Quotient.liftₐ K σW hK (Ideal.Quotient.mk _ (algebraMap A W a)) = σ a :=
    (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp K σW hK) (algebraMap A W a)).trans (hσW a)
  -- Sections of étale algebras lift over the Henselian pair `(R, I)`.
  obtain ⟨ρ, hρ⟩ := (HenselianRing.comp_bijective I).2 (Ideal.Quotient.liftₐ K σW hK)
  refine ⟨ρ.comp ((Ideal.Quotient.mkₐ R K).comp (IsScalarTower.toAlgHom R A W)),
    AlgHom.ext fun a ↦ ?_⟩
  rw [← hτ]
  exact AlgHom.congr_fun hρ (Ideal.Quotient.mk _ (algebraMap A W a))

/-- **Elkik's lifting theorem.** Over a Henselian pair `(R, I)`, every `R`-algebra map from a smooth
`R`-algebra `A` to `R ⧸ I` lifts to an `R`-algebra map `A →ₐ[R] R`. -/
@[stacks 0H74]
theorem comp_surjective [Algebra.Smooth R A] :
    Function.Surjective ((Ideal.Quotient.mkₐ R I).comp : (A →ₐ[R] R) → A →ₐ[R] R ⧸ I) := by
  intro σ
  -- Lift the section of a smooth algebra `B` with free differentials that retracts onto `A`.
  obtain ⟨B, _, _, _, α, β, hβα, _⟩ := Algebra.Smooth.exists_retract_free_kaehlerDifferential R A
  have : Module.Free (B ⧸ RingHom.ker (σ.comp β : B →+* R ⧸ I))
      (Ω[B⁄R] ⧸ RingHom.ker (σ.comp β : B →+* R ⧸ I) • (⊤ : Submodule B Ω[B⁄R])) :=
    .of_equiv ((TensorProduct.quotTensorEquivQuotSMul _ _).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective)
  obtain ⟨φ, hφ⟩ := exists_comp_eq_of_free I (σ.comp β)
  exact ⟨φ.comp α, by rw [← AlgHom.comp_assoc, hφ, AlgHom.comp_assoc, hβα, AlgHom.comp_id]⟩

end TauCeti.HenselianRing

namespace Ideal

/-- For a henselian pair `(A, I)`, a section over `A ⧸ I` landing in the smooth open
complementary to `V(L)` lifts to a section over `A` landing in the same open. -/
theorem exists_lift_of_map_eq_top {A : Type u} [CommRing A] (I : Ideal A)
    [HenselianRing A I] {B : Type v} [CommRing B] [Algebra A B] (L : Ideal B)
    (hsmooth : ∀ g ∈ L, Algebra.Smooth A (Localization.Away g))
    (t : B →ₐ[A] A ⧸ I) (htop : L.map t.toRingHom = ⊤) :
    ∃ e : B →ₐ[A] A, L.map e.toRingHom = ⊤ ∧ (Ideal.Quotient.mkₐ A I).comp e = t := by
  have ht : Function.Surjective t := by
    intro y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective A I y
    exact ⟨algebraMap A B a, (t.commutes a).trans ha⟩
  have hone : (1 : A ⧸ I) ∈ L.map t.toRingHom := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨g, hg, htg⟩ := (Ideal.mem_map_iff_of_surjective t.toRingHom ht).mp hone
  have htg' : t g = 1 := htg
  let := hsmooth g hg
  have hunit : IsUnit (t g) := by
    rw [htg']
    exact isUnit_one
  let f : Localization.Away g →ₐ[A] A ⧸ I :=
    IsLocalization.Away.liftAlgHom g hunit
  obtain ⟨p, hp⟩ := TauCeti.HenselianRing.comp_surjective I f
  let i := IsScalarTower.toAlgHom A B (Localization.Away g)
  refine ⟨p.comp i, Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem (p.comp i).toRingHom hg) ?_, ?_⟩
  · exact (IsLocalization.Away.algebraMap_isUnit g).map p
  · apply AlgHom.ext
    intro b
    have hb := AlgHom.congr_fun hp (algebraMap B (Localization.Away g) b)
    unfold f at hb
    rw [AlgHom.comp_apply, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] at hb
    exact hb

end Ideal

namespace TauCeti.HenselianRing

/-- The relative form of `comp_surjective`: for a Henselian pair `(S, J)` with `S` an `R`-algebra
and a smooth `R`-algebra `A`, every `R`-algebra map `A → S ⧸ J` lifts to an `R`-algebra map
`A → S`. The base is arbitrary; `comp_surjective` is the case `R = S`. -/
@[stacks 0H74 "relative form over an arbitrary base"]
theorem comp_surjective_of_algebra {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (J : Ideal S) [HenselianRing S J] [CommRing A] [Algebra R A] [Algebra.Smooth R A] :
    Function.Surjective ((Ideal.Quotient.mkₐ R J).comp : (A →ₐ[R] S) → A →ₐ[R] S ⧸ J) :=
  -- Base change `A` to the smooth `S`-algebra `S ⊗[R] A` and apply `comp_surjective` over `S`.
  (AlgHom.restrictScalars_comp_surjective_iff R A (Ideal.Quotient.mkₐ S J)).mpr
    (comp_surjective J)

end TauCeti.HenselianRing

namespace TauCeti.HenselianLocalRing

open IsLocalRing TensorProduct

section Henselian

variable {R : Type u} [CommRing R] [HenselianLocalRing R]
  {A : Type v} [CommRing A] [Algebra R A] [Algebra.Smooth R A]

/-- Over a Henselian local ring `R`, every `R`-algebra map from a smooth `R`-algebra to the residue
field lifts to an `R`-algebra map to `R`. -/
theorem comp_surjective_of_smooth :
    Function.Surjective
      ((Algebra.ofId R (ResidueField R)).comp : (A →ₐ[R] R) → A →ₐ[R] ResidueField R) := by
  intro ψ
  -- Identify the residue field with `R ⧸ 𝔪`, where the Henselian pair `(R, 𝔪)` applies.
  let e : ResidueField R ≃ₐ[R] R ⧸ maximalIdeal R :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R (ResidueField R))
      residue_surjective).symm.trans (Ideal.quotientEquivAlgOfEq R ker_residue)
  obtain ⟨φ, hφ⟩ := HenselianRing.comp_surjective (maximalIdeal R) (e.toAlgHom.comp ψ)
  refine ⟨φ, AlgHom.ext fun a ↦ e.injective ?_⟩
  rw [AlgHom.comp_apply, Algebra.ofId_apply, AlgEquiv.commutes, Ideal.Quotient.algebraMap_eq]
  simpa using AlgHom.congr_fun hφ a

end Henselian

/-- The relative form of `comp_surjective_of_smooth`: for a Henselian local `R`-algebra `S` and a
smooth `R`-algebra `A`, every `R`-algebra map from `A` to the residue field of `S` lifts to an
`R`-algebra map to `S`. The base is arbitrary; `comp_surjective_of_smooth` is the case `S = R`. -/
theorem comp_surjective_of_smooth_of_algebra {R : Type*} {S : Type u} {A : Type v} [CommRing R]
    [CommRing S] [HenselianLocalRing S] [Algebra R S] [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] :
    Function.Surjective
      ((IsScalarTower.toAlgHom R S (ResidueField S)).comp :
        (A →ₐ[R] S) → A →ₐ[R] ResidueField S) := by
  intro ψ
  -- Lift the `S`-algebra map `S ⊗[R] A → κ(S)` induced by `ψ`, and restrict the lift to `A`.
  obtain ⟨φ, hφ⟩ := comp_surjective_of_smooth (R := S) (A := S ⊗[R] A)
    (Algebra.TensorProduct.lift (Algebra.ofId S (ResidueField S)) ψ fun _ _ ↦ .all _ _)
  refine ⟨(φ.restrictScalars R).comp Algebra.TensorProduct.includeRight, AlgHom.ext fun a ↦ ?_⟩
  simpa using AlgHom.congr_fun hφ (1 ⊗ₜ[R] a)

end TauCeti.HenselianLocalRing


