/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.TwoBoundary
public import TauCeti.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Massey.Dwyer
import TauCeti.Data.ZMod.TrivialAction
import TauCeti.FieldTheory.GaloisCohomology.ArtinSchreier
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.AdjacentQuotient
import TauCeti.LinearAlgebra.Matrix.UnitriangularP
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.Duality
import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.CohomFp
import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.FiniteModule
import TauCeti.RepresentationTheory.Homological.ContCohomology.Massey.TwistedBoundary
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Explicit

/-!
# Refined local lifting and local Massey vanishing

Let `K` be a local field (nonarchimedean, or isomorphic to `ℝ` or `ℂ`), `p` a prime, `r, s : ℕ`
with `r + s + 1 = n`, `U = Uₙ₊₁(𝔽_p)` the group of upper unitriangular matrices over `𝔽_p`, `Z` its
centre (the corner subgroup), and `P_(r,s)` the two-boundary subgroup. This file proves:

* **Direct lifting in the easy nonarchimedean cases**
  (`TauCeti.ContCohomology.exists_lift_nonarchimedean_of_charP_or_not_mu`): when `K` has
  characteristic `p` or contains no primitive `p`th root of unity, `H²(G_K, 𝔽_p) = 0`, so every
  continuous homomorphism `ρ : G_K → U/Z` lifts directly to a continuous homomorphism `ρ' : G_K → U`.
* **Refined local lifting** (`TauCeti.ContCohomology.refinedLocalLifting`): every continuous
  homomorphism `ρ : G_K → U/Z` agrees modulo `P_(r,s)` with a continuous homomorphism
  `ρ' : G_K → U`. In the nonarchimedean case
  (`TauCeti.ContCohomology.refinedLocalLifting_nonarchimedean`), when `K` contains a primitive
  `p`th root of unity, `μ_p ≃ 𝔽_p` as `G_K`-modules and local Tate duality in degree one supplies
  the obstruction cancellation through `P_(r,s)`. Over `ℝ`
  (`TauCeti.ContCohomology.refinedLocalLifting_real`), odd primes force `ρ = 1` by coprimality of
  `2` and `p`, while for `p = 2` real local Tate duality applies with `ζ = -1`. Over `ℂ`, `G_K` is
  trivial.
* **Local Massey vanishing** (`TauCeti.ContCohomology.localMasseyVanishing`): for every local
  field `K`, every prime `p`, and every `n ≥ 3`, every defined `n`-fold Massey product of classes
  in `H¹(G_K, 𝔽_p)` contains zero.

## Main statements

* `TauCeti.ContCohomology.exists_lift_nonarchimedean_of_charP_or_not_mu`
* `TauCeti.ContCohomology.refinedLocalLifting_nonarchimedean`
* `TauCeti.ContCohomology.refinedLocalLifting_real`
* `TauCeti.ContCohomology.refinedLocalLifting`
* `TauCeti.ContCohomology.localMasseyVanishing`

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), §5, Proposition 5.3 and Remark 5.4 (extended here to `ℝ` and `ℂ`).
* J. Mináč and N. D. Tân, *Triple Massey products and Galois theory*, J. Eur. Math. Soc. 19
  (2017), 255–284.
-/

public section

namespace TauCeti.ContCohomology

open UpperUnitriangularGroup ClassFieldTheory

attribute [local instance] trivialZModAction

private theorem subsingleton_H2_of_subsingleton_cohomFp {K : Type} [Field K] {p : ℕ}
    [Fact p.Prime] [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p)]
    (h : Subsingleton (cohomFp p (Field.absoluteGaloisGroup K) 2)) :
    Subsingleton (H2 (AbsoluteGaloisGroup K) (ZMod p)) := by
  have : Subsingleton (cohomFp p (AbsoluteGaloisGroup K) 2) :=
    (cohomFpLinearEquiv p (absoluteGaloisGroupRestrictEquiv K) 2).symm.toEquiv.subsingleton
  exact (cohomFpAddEquivH2 p (AbsoluteGaloisGroup K) fun _ _ ↦ rfl).symm.toEquiv.subsingleton

private theorem surjective_dualityMap1_zmod_of_addEquiv {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {p : ℕ}
    {C : Type*} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C] [Finite C]
    [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)]
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
    (e : ZMod p ≃+ N) (he : ∀ (g : G) (a : ZMod p), e (g • a) = g • e a)
    (hsurj : Function.Surjective (dualityMap1 G C N)) :
    Function.Surjective (dualityMap1 G C (ZMod p)) := by
  let f : ZMod p →+[G] N :=
    { toFun := e, map_zero' := e.map_zero, map_add' := e.map_add, map_smul' := he }
  let f1 := AddEquiv.ofBijective
    (explicitCoeff1 G (InternalHom G C (ZMod p)) (InternalHom.postcomp G f)
      continuous_of_discreteTopology)
    (explicitCoeff1_bijective G (InternalHom G C (ZMod p))
      (InternalHom.postcomp_bijective e.bijective))
  let f2 := AddEquiv.ofBijective
    (explicitCoeff2 G (ZMod p) f continuous_of_discreteTopology)
    (explicitCoeff2_bijective G (ZMod p) e.bijective)
  intro φ
  obtain ⟨x, hx⟩ := hsurj ((f2.toAddMonoidHom.comp φ).comp f1.symm.toAddMonoidHom)
  refine ⟨x, AddMonoidHom.ext fun z ↦ f2.injective ?_⟩
  have h := DFunLike.congr_fun hx (f1 z)
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply] at h
  exact (explicitCoeff2_dualityMap1 f x z).trans h

private theorem exists_twoBoundary_lift_of_kummer_duality {K : Type} [Field K] {p n r s : ℕ}
    [Fact p.Prime] (hrs : r + s + 1 = n) (hpU : IsUnit (p : K))
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (ρ : AbsoluteGaloisGroup K →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p)))
    (hρ : IsOpen (ρ.ker : Set (AbsoluteGaloisGroup K)))
    (hdual :
      let _ : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p) := ⟨continuous_snd⟩
      let hrs' : r + s < n := by omega
      let _ := continuousSMul_twoBoundaryQuotientModule hrs' ρ hρ
      Function.Surjective (dualityMap1 (AbsoluteGaloisGroup K)
        (TwoBoundaryQuotientModule hrs' ρ) (KummerCoeff K p))) :
    ∃ ρ' : AbsoluteGaloisGroup K →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
      IsOpen (ρ'.ker : Set (AbsoluteGaloisGroup K)) ∧
        ∀ g : AbsoluteGaloisGroup K, ∃ x : upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) (ZMod p)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) ∧
            (QuotientGroup.mk (ρ' g * x) : upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p))) = ρ g := by
  let _ : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p) := ⟨continuous_snd⟩
  let _ := continuousSMul_twoBoundaryQuotientModule (by omega : r + s < n) ρ hρ
  let e : ZMod p ≃+ KummerCoeff K p := (kummerCoeffAddEquivZMod hpU).symm
  have he (g : AbsoluteGaloisGroup K) (t : ZMod p) : e (g • t) = g • e t :=
    (smul_kummerCoeff_eq_self hζ g (e t)).symm
  exact exists_twoBoundary_lift_of_surjective_dualityMap1 hrs (fun _ _ ↦ rfl) ρ hρ
    (surjective_dualityMap1_zmod_of_addEquiv e he hdual)

private theorem exists_twoBoundary_lift_of_trivial_hom
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {p n r s : ℕ}
    (ρ : Γ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p)))
    (h1 : ∀ g : Γ, ρ g = 1) :
    ∃ ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
      IsOpen (ρ'.ker : Set Γ) ∧
        ∀ g : Γ, ∃ x : upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) (ZMod p)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) ∧
            (QuotientGroup.mk (ρ' g * x) : upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p))) = ρ g :=
  ⟨1, by simp, fun g ↦
    ⟨1, mem_twoBoundarySubgroup_iff.1 (one_mem _), by simp [h1 g]⟩⟩

/-- **Direct local lifting in characteristic `p` or without primitive `p`th roots of unity.**
For a nonarchimedean local field `K`, if `p = 0` in `K` or `K` contains no primitive `p`th root of
unity, then `H²(G_K, 𝔽_p) = 0`, so every continuous homomorphism `ρ : G_K → Uₙ₊₁(𝔽_p)/Z` lifts
directly to a continuous homomorphism `ρ' : G_K → Uₙ₊₁(𝔽_p)`. -/
theorem exists_lift_nonarchimedean_of_charP_or_not_mu (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime]
    {n : ℕ} [NeZero n]
    (h : (p : K) = 0 ∨ ¬ ∃ ζ : K, IsPrimitiveRoot ζ p)
    (ρ : AbsoluteGaloisGroup K →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p)))
    (hρ : IsOpen (ρ.ker : Set (AbsoluteGaloisGroup K))) :
    ∃ ρ' : AbsoluteGaloisGroup K →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
      IsOpen (ρ'.ker : Set (AbsoluteGaloisGroup K)) ∧ (QuotientGroup.mk' _).comp ρ' = ρ := by
  let _ : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p) := ⟨continuous_snd⟩
  have hsub2 : Subsingleton (H2 (AbsoluteGaloisGroup K) (ZMod p)) := by
    rcases h with hp0 | hmu
    · have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp0
      exact subsingleton_H2_of_subsingleton_cohomFp
        (subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP p K)
    · by_cases hp0 : (p : K) = 0
      · have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp0
        exact subsingleton_H2_of_subsingleton_cohomFp
          (subsingleton_cohomFp_two_absoluteGaloisGroup_of_charP p K)
      · have : NeZero (p : K) := ⟨hp0⟩
        exact subsingleton_H2_of_subsingleton_cohomFp
          (subsingleton_cohomFp_two_absoluteGaloisGroup_of_not_mu p K hmu)
  exact exists_lift_of_pullbackCornerExtensionClass_eq_zero (fun _ _ ↦ rfl) ρ hρ (hsub2.elim _ 0)

/-- **Refined local lifting for nonarchimedean local fields.** Every continuous homomorphism
`ρ : G_K → Uₙ₊₁(𝔽_p)/Z` agrees modulo `P_(r,s)` with a continuous homomorphism
`ρ' : G_K → Uₙ₊₁(𝔽_p)` whenever `r + s + 1 = n`. -/
theorem refinedLocalLifting_nonarchimedean (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime]
    {n r s : ℕ} (hrs : r + s + 1 = n)
    (ρ : AbsoluteGaloisGroup K →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p)))
    (hρ : IsOpen (ρ.ker : Set (AbsoluteGaloisGroup K))) :
    ∃ ρ' : AbsoluteGaloisGroup K →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
      IsOpen (ρ'.ker : Set (AbsoluteGaloisGroup K)) ∧
        ∀ g : AbsoluteGaloisGroup K, ∃ x : upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) (ZMod p)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) ∧
            (QuotientGroup.mk (ρ' g * x) : upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p))) = ρ g := by
  have : NeZero n := ⟨by omega⟩
  by_cases hp0 : (p : K) = 0
  · obtain ⟨ρ', hρ', hcomp⟩ :=
      exists_lift_nonarchimedean_of_charP_or_not_mu K p (Or.inl hp0) ρ hρ
    exact ⟨ρ', hρ', fun g ↦ ⟨1, mem_twoBoundarySubgroup_iff.1 (one_mem _),
      by simpa using congrFun (congrArg DFunLike.coe hcomp) g⟩⟩
  · by_cases hmu : ∃ ζ : K, IsPrimitiveRoot ζ p
    · obtain ⟨ζ, hζ⟩ := hmu
      have hpU : IsUnit (p : K) := isUnit_iff_ne_zero.2 hp0
      have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      have : NeZero (p : K) := ⟨hp0⟩
      exact exists_twoBoundary_lift_of_kummer_duality hrs hpU hζ ρ hρ <| by
        let _ : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p) := ⟨continuous_snd⟩
        let hrs' : r + s < n := by omega
        let _ := continuousSMul_twoBoundaryQuotientModule hrs' ρ hρ
        exact (dualityMap1_kummerCoeff_bijective hpU _
          (nsmul_twoBoundaryQuotientModule_eq_zero hrs' ρ
            fun a ↦ by simp [nsmul_eq_mul])).2
    · obtain ⟨ρ', hρ', hcomp⟩ :=
        exists_lift_nonarchimedean_of_charP_or_not_mu K p (Or.inr hmu) ρ hρ
      exact ⟨ρ', hρ', fun g ↦ ⟨1, mem_twoBoundarySubgroup_iff.1 (one_mem _),
        by simpa using congrFun (congrArg DFunLike.coe hcomp) g⟩⟩

/-- **Refined local lifting over `ℝ`.** Every homomorphism `ρ : G_ℝ → Uₙ₊₁(𝔽_p)/Z` agrees modulo
`P_(r,s)` with a continuous homomorphism `ρ' : G_ℝ → Uₙ₊₁(𝔽_p)` whenever `r + s + 1 = n`. -/
theorem refinedLocalLifting_real (p : ℕ) [Fact p.Prime] {n r s : ℕ} (hrs : r + s + 1 = n)
    (ρ : AbsoluteGaloisGroup ℝ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p))) :
    ∃ ρ' : AbsoluteGaloisGroup ℝ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
      IsOpen (ρ'.ker : Set (AbsoluteGaloisGroup ℝ)) ∧
        ∀ g : AbsoluteGaloisGroup ℝ, ∃ x : upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) (ZMod p)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) ∧
            (QuotientGroup.mk (ρ' g * x) : upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p))) = ρ g := by
  have : T2Space (AbsoluteGaloisGroup ℝ) := krullTopology_t2
  have hρ : IsOpen (ρ.ker : Set (AbsoluteGaloisGroup ℝ)) := isOpen_discrete _
  by_cases hp2 : p = 2
  · subst hp2
    have hpU : IsUnit ((2 : ℕ) : ℝ) := by norm_num
    have hζ : IsPrimitiveRoot (-1 : ℝ) 2 := IsPrimitiveRoot.neg_one (p := 0) (by norm_num)
    exact exists_twoBoundary_lift_of_kummer_duality hrs hpU hζ ρ hρ <| by
      let _ : ContinuousSMul (AbsoluteGaloisGroup ℝ) (ZMod 2) := ⟨continuous_snd⟩
      let hrs' : r + s < n := by omega
      let _ := continuousSMul_twoBoundaryQuotientModule hrs' ρ hρ
      exact (dualityMap1_kummerCoeff_real_bijective
        (nsmul_twoBoundaryQuotientModule_eq_zero hrs' ρ
          fun a ↦ by simp [nsmul_eq_mul, CharTwo.two_eq_zero])).2
  · obtain ⟨k, hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp
      ((isPGroup_upperUnitriangularGroup (m := Fin (n + 1)) (R := ZMod p) (p := p)).to_quotient
        (Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p))))
    have hcop : Nat.Coprime (p ^ k) 2 :=
      ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp2).pow_left k
    have hρ1 : ρ = 1 :=
      (Nat.Coprime.subsingleton_monoidHom (n := p ^ k)
        (by rw [natCard_absoluteGaloisGroup_real]; exact hcop) hk).elim ρ 1
    exact exists_twoBoundary_lift_of_trivial_hom ρ fun g ↦ by simp [hρ1]

/-- **Refined local lifting** (Harpaz–Wittenberg, Proposition 5.3, extended to `ℝ` and `ℂ`). For
every local field `K`, every prime `p`, and `r, s : ℕ` with `r + s + 1 = n`, every continuous
homomorphism `ρ : G_K → Uₙ₊₁(𝔽_p)/Z` agrees modulo `P_(r,s)` with a continuous homomorphism
`ρ' : G_K → Uₙ₊₁(𝔽_p)`. -/
theorem refinedLocalLifting (K : Type) [Field K] (hK : IsLocalField K) (p : ℕ) [Fact p.Prime]
    {n r s : ℕ} (hrs : r + s + 1 = n)
    (ρ : AbsoluteGaloisGroup K →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p)))
    (hρ : IsOpen (ρ.ker : Set (AbsoluteGaloisGroup K))) :
    ∃ ρ' : AbsoluteGaloisGroup K →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
      IsOpen (ρ'.ker : Set (AbsoluteGaloisGroup K)) ∧
        ∀ g : AbsoluteGaloisGroup K, ∃ x : upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) (ZMod p)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) ∧
            (QuotientGroup.mk (ρ' g * x) : upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p))) = ρ g := by
  rcases (isLocalField_iff K).1 hK with ⟨hval, htop, hloc⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · let := hval
    let := htop
    have := hloc
    exact refinedLocalLifting_nonarchimedean K p hrs ρ hρ
  · let φ := e.absoluteGaloisGroupCongr
    obtain ⟨σ, hσ, hx⟩ := refinedLocalLifting_real p hrs (ρ.comp φ.toMonoidHom)
    have hσ' : IsOpen ((σ.comp φ.symm.toMonoidHom).ker : Set (AbsoluteGaloisGroup K)) := by
      rw [← MonoidHom.comap_ker, Subgroup.coe_comap]
      exact hσ.preimage φ.symm.toHomeomorph.continuous
    refine ⟨σ.comp φ.symm.toMonoidHom, hσ', fun g ↦ ?_⟩
    obtain ⟨x, hxb, hxeq⟩ := hx (φ.symm g)
    exact ⟨x, hxb, by simpa [MonoidHom.comp_apply, φ.apply_symm_apply] using hxeq⟩
  · have := e.subsingleton_absoluteGaloisGroup_of_ringEquiv_complex
    exact exists_twoBoundary_lift_of_trivial_hom ρ fun g ↦ by
      rw [Subsingleton.elim g 1, map_one]

/-- **Local Massey vanishing** (Mináč–Tân; Harpaz–Wittenberg, Remark 5.4). For every local field
`K`, archimedean or not, every prime `p`, and every `n ≥ 3`, an `n`-fold Massey product of classes
of `H¹(G_K, 𝔽_p)` that is defined contains zero. -/
theorem localMasseyVanishing (K : Type) [Field K] (hK : IsLocalField K) (p : ℕ) [Fact p.Prime]
    {n : ℕ} (hn : 3 ≤ n) (χ : Fin n → AbsoluteGaloisGroup K → ZMod p)
    (hχ : MasseyDefined χ) : MasseyContainsZero χ := by
  obtain ⟨β, hβ, hβχ⟩ := (masseyDefined_iff_exists_lift (by omega) χ).1 hχ
  obtain ⟨ρ', hρ', hx⟩ := refinedLocalLifting K hK p (r := 1) (s := n - 2) (by omega) β hβ
  refine (masseyContainsZero_iff_exists_lift (by omega) χ).2 ⟨ρ', hρ', fun g i ↦ ?_⟩
  obtain ⟨x, hxb, hxeq⟩ := hx g
  obtain ⟨u, huβ, huχ⟩ := hβχ g
  have hxker : adjacentHom (R := ZMod p) (n := n) x = 1 := by
    rw [← MonoidHom.mem_ker, ker_adjacentHom]
    exact twoBoundarySubgroup_le_superdiagonalSubgroup (m := 2) (by omega) (by omega)
      (mem_twoBoundarySubgroup_iff.2 hxb)
  have hdiff :
      (ρ' g * x)⁻¹ * u ∈ Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p)) :=
    (QuotientGroup.eq.1 (hxeq.trans huβ.symm))
  have h1 : adjacentHom (R := ZMod p) (n := n) u =
      adjacentHom (R := ZMod p) (n := n) (ρ' g * x) := by
    rw [(adjacentHom (R := ZMod p) (n := n)).eq_iff, ker_adjacentHom]
    rw [center_eq_superdiagonalSubgroup] at hdiff
    exact superdiagonalSubgroup_antitone (by omega : 2 ≤ n) hdiff
  have hadj : adjacentHom (R := ZMod p) (n := n) (ρ' g) = adjacentHom (R := ZMod p) (n := n) u := by
    simpa only [map_mul, hxker, mul_one] using h1.symm
  have hentry := congrArg (fun f : Multiplicative (Fin n → ZMod p) ↦ f.toAdd i) hadj
  simpa only [toAdd_adjacentHom_apply] using hentry.trans (by
    rw [toAdd_adjacentHom_apply]; exact huχ i)

end TauCeti.ContCohomology
