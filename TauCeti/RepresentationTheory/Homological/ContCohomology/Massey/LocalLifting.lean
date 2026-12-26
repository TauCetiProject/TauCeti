/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ZMod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.TwoBoundary
public import TauCeti.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Massey.Dwyer
import TauCeti.Data.ZMod.TrivialAction
import TauCeti.FieldTheory.GaloisCohomology.ArtinSchreier
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.AdjacentQuotient
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Exponent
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

* **Refined local lifting** (`TauCeti.ContCohomology.refinedLocalLifting`): every continuous
  homomorphism `ρ : G_K → U/Z` agrees modulo `P_(r,s)` with a continuous homomorphism
  `ρ' : G_K → U`.
  In the nonarchimedean case (`TauCeti.ContCohomology.refinedLocalLifting_nonarchimedean`), when
  `K` has characteristic `p` or contains no primitive `p`th root of unity, `H²(G_K, 𝔽_p) = 0` so
  `ρ` lifts directly; when `K` contains a primitive `p`th root of unity, `μ_p ≃ 𝔽_p` as
  `G_K`-modules and local Tate duality in degree one supplies the obstruction cancellation through
  `P_(r,s)`. Over `ℝ` (`TauCeti.ContCohomology.refinedLocalLifting_real`), odd primes force
  `ρ = 1` by coprimality of `2` and `p`, while for `p = 2` real local Tate duality applies with
  `ζ = -1`. Over `ℂ`, `G_K` is trivial.
* **Local Massey vanishing** (`TauCeti.ContCohomology.localMasseyVanishing`): for every local
  field `K`, every prime `p`, and every `n ≥ 3`, every defined `n`-fold Massey product of classes
  in `H¹(G_K, 𝔽_p)` contains zero.

## Main statements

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

private theorem exists_twoBoundary_lift_of_subsingleton_H2
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {p n r s : ℕ} [NeZero n] [ContinuousSMul Γ (ZMod p)]
    (hsub : Subsingleton (H2 Γ (ZMod p)))
    (ρ : Γ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p)))
    (hρ : IsOpen (ρ.ker : Set Γ)) :
    ∃ ρ' : Γ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
      IsOpen (ρ'.ker : Set Γ) ∧
        ∀ g : Γ, ∃ x : upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) (ZMod p)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) ∧
            (QuotientGroup.mk (ρ' g * x) : upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p))) = ρ g := by
  obtain ⟨ρ', hρ', hcomp⟩ := exists_lift_of_pullbackCornerExtensionClass_eq_zero
    (fun _ _ ↦ rfl) ρ hρ (hsub.elim _ 0)
  exact ⟨ρ', hρ', fun g ↦ ⟨1, mem_twoBoundarySubgroup_iff.1 (one_mem _),
    by simpa using congrFun (congrArg DFunLike.coe hcomp) g⟩⟩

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
  let : ContinuousSMul (AbsoluteGaloisGroup K) (ZMod p) := ⟨continuous_snd⟩
  by_cases hp0 : (p : K) = 0
  · have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp0
    exact exists_twoBoundary_lift_of_subsingleton_H2
      (subsingleton_H2_zmod_of_charP K p fun _ _ ↦ rfl) ρ hρ
  · have : NeZero (p : K) := ⟨hp0⟩
    by_cases hmu : ∃ ζ : K, IsPrimitiveRoot ζ p
    · obtain ⟨ζ, hζ⟩ := hmu
      have hpU : IsUnit (p : K) := isUnit_iff_ne_zero.2 hp0
      have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      let e : ZMod p ≃+ KummerCoeff K p := (kummerCoeffAddEquivZMod hpU).symm
      have he (g : AbsoluteGaloisGroup K) (t : ZMod p) : e (g • t) = g • e t :=
        (smul_kummerCoeff_eq_self hζ g (e t)).symm
      have hlt : r + s < n := by omega
      have hsurj :
          let _ := continuousSMul_twoBoundaryQuotientModule hlt ρ hρ
          Function.Surjective (dualityMap1 (AbsoluteGaloisGroup K)
            (TwoBoundaryQuotientModule hlt ρ) (KummerCoeff K p)) := by
        let := continuousSMul_twoBoundaryQuotientModule hlt ρ hρ
        exact (dualityMap1_kummerCoeff_bijective hpU _
          (nsmul_twoBoundaryQuotientModule_eq_zero hlt ρ
            fun a ↦ by simp [nsmul_eq_mul])).2
      exact exists_twoBoundary_lift_of_surjective_dualityMap1 hrs (fun _ _ ↦ rfl) ρ hρ e he hsurj
    · have : Subsingleton (cohomFp p (Field.absoluteGaloisGroup K) 2) :=
        subsingleton_cohomFp_two_absoluteGaloisGroup_of_not_mu p K hmu
      have : Subsingleton (cohomFp p (AbsoluteGaloisGroup K) 2) :=
        (cohomFpLinearEquiv p (absoluteGaloisGroupRestrictEquiv K) 2).symm.toEquiv.subsingleton
      have hsub2 : Subsingleton (H2 (AbsoluteGaloisGroup K) (ZMod p)) :=
        (cohomFpAddEquivH2 p (AbsoluteGaloisGroup K) fun _ _ ↦ rfl).symm.toEquiv.subsingleton
      exact exists_twoBoundary_lift_of_subsingleton_H2 hsub2 ρ hρ

/-- **Refined local lifting over `ℝ`.** Every continuous homomorphism `ρ : G_ℝ → Uₙ₊₁(𝔽_p)/Z`
agrees modulo `P_(r,s)` with a continuous homomorphism `ρ' : G_ℝ → Uₙ₊₁(𝔽_p)` whenever
`r + s + 1 = n`. -/
theorem refinedLocalLifting_real (p : ℕ) [Fact p.Prime] {n r s : ℕ} (hrs : r + s + 1 = n)
    (ρ : AbsoluteGaloisGroup ℝ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
      Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p)))
    (hρ : IsOpen (ρ.ker : Set (AbsoluteGaloisGroup ℝ))) :
    ∃ ρ' : AbsoluteGaloisGroup ℝ →* upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
      IsOpen (ρ'.ker : Set (AbsoluteGaloisGroup ℝ)) ∧
        ∀ g : AbsoluteGaloisGroup ℝ, ∃ x : upperUnitriangularGroup (Fin (n + 1)) (ZMod p),
          IsTwoBoundary n r s
              ((x : GL (Fin (n + 1)) (ZMod p)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) ∧
            (QuotientGroup.mk (ρ' g * x) : upperUnitriangularGroup (Fin (n + 1)) (ZMod p) ⧸
              Subgroup.center (upperUnitriangularGroup (Fin (n + 1)) (ZMod p))) = ρ g := by
  have : NeZero n := ⟨by omega⟩
  by_cases hp2 : p = 2
  · subst hp2
    let : ContinuousSMul (AbsoluteGaloisGroup ℝ) (ZMod 2) := ⟨continuous_snd⟩
    have hpU : IsUnit ((2 : ℕ) : ℝ) := by norm_num
    have hζ : IsPrimitiveRoot (-1 : ℝ) 2 := IsPrimitiveRoot.neg_one (p := 0) (by norm_num)
    let e : ZMod 2 ≃+ KummerCoeff ℝ 2 := (kummerCoeffAddEquivZMod hpU).symm
    have he (g : AbsoluteGaloisGroup ℝ) (t : ZMod 2) : e (g • t) = g • e t :=
      (smul_kummerCoeff_eq_self hζ g (e t)).symm
    have hlt : r + s < n := by omega
    have hsurj :
        let _ := continuousSMul_twoBoundaryQuotientModule hlt ρ hρ
        Function.Surjective (dualityMap1 (AbsoluteGaloisGroup ℝ)
          (TwoBoundaryQuotientModule hlt ρ) (KummerCoeff ℝ 2)) := by
      let := continuousSMul_twoBoundaryQuotientModule hlt ρ hρ
      exact (dualityMap1_kummerCoeff_real_bijective
        (nsmul_twoBoundaryQuotientModule_eq_zero hlt ρ
          fun a ↦ by simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 from rfl])).2
    exact exists_twoBoundary_lift_of_surjective_dualityMap1 hrs (fun _ _ ↦ rfl) ρ hρ e he hsurj
  · refine exists_twoBoundary_lift_of_trivial_hom ρ fun g ↦ ?_
    have hg2 : g ^ 2 = 1 := by
      have : Finite (AbsoluteGaloisGroup ℝ) :=
        Nat.finite_of_card_ne_zero (by rw [natCard_absoluteGaloisGroup_real]; decide)
      let := Fintype.ofFinite (AbsoluteGaloisGroup ℝ)
      rw [← natCard_absoluteGaloisGroup_real, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hgp : ρ g ^ p ^ (n + 1) = 1 := by
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (ρ g)
      have hmem : u ∈ superdiagonalSubgroup (R := ZMod p) (n := n + 1) 1 := by
        rw [superdiagonalSubgroup_one]; trivial
      have hpow := pow_eq_one_of_mem_superdiagonalSubgroup p (r := 1) (m := n + 1)
        (by have := Nat.lt_pow_self (Fact.out : p.Prime).one_lt (n := n + 1); omega) hmem
      rw [← hu, ← QuotientGroup.mk_pow, hpow, QuotientGroup.mk_one]
    have hcop : Nat.Coprime 2 (p ^ (n + 1)) :=
      ((Nat.prime_two.coprime_iff_not_dvd).2 fun hdvd ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 hdvd).symm).pow_right _
    have hρ2 : ρ g ^ 2 = 1 := by rw [← map_pow, hg2, map_one]
    have hd1 : orderOf (ρ g) ∣ 2 := orderOf_dvd_of_pow_eq_one hρ2
    have hd2 : orderOf (ρ g) ∣ p ^ (n + 1) := orderOf_dvd_of_pow_eq_one hgp
    have hg1 : orderOf (ρ g) ∣ 1 := Nat.dvd_trans (Nat.dvd_gcd hd1 hd2) hcop.gcd_eq_one.dvd
    exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 hg1)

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
  rcases hK with ⟨hval, htop, hloc⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · let := hval
    let := htop
    have := hloc
    exact refinedLocalLifting_nonarchimedean K p hrs ρ hρ
  · let φ := e.absoluteGaloisGroupCongr
    have hρ' : IsOpen ((ρ.comp φ.toMonoidHom).ker : Set (AbsoluteGaloisGroup ℝ)) := by
      change IsOpen (φ.toHomeomorph ⁻¹' (ρ.ker : Set _))
      exact hρ.preimage φ.toHomeomorph.continuous
    obtain ⟨σ, hσ, hx⟩ := refinedLocalLifting_real p hrs (ρ.comp φ.toMonoidHom) hρ'
    have hσ' : IsOpen ((σ.comp φ.symm.toMonoidHom).ker : Set (AbsoluteGaloisGroup K)) := by
      change IsOpen (φ.symm.toHomeomorph ⁻¹' (σ.ker : Set _))
      exact hσ.preimage φ.symm.toHomeomorph.continuous
    refine ⟨σ.comp φ.symm.toMonoidHom, hσ', fun g ↦ ?_⟩
    obtain ⟨x, hxb, hxeq⟩ := hx (φ.symm g)
    exact ⟨x, hxb, by simpa [MonoidHom.comp_apply, φ.apply_symm_apply] using hxeq⟩
  · have := subsingleton_absoluteGaloisGroup_of_ringEquiv_complex e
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
  have hdiff_ker : adjacentHom (R := ZMod p) (n := n) ((ρ' g * x)⁻¹ * u) = 1 := by
    rw [← MonoidHom.mem_ker, ker_adjacentHom]
    rw [center_eq_superdiagonalSubgroup] at hdiff
    exact superdiagonalSubgroup_antitone (by omega : 2 ≤ n) hdiff
  have hadj : adjacentHom (R := ZMod p) (n := n) (ρ' g) = adjacentHom (R := ZMod p) (n := n) u := by
    have h1 : adjacentHom (R := ZMod p) (n := n) (ρ' g * x) =
        adjacentHom (R := ZMod p) (n := n) u := by
      have := congrArg (fun z ↦ adjacentHom (R := ZMod p) (n := n) (ρ' g * x) * z) hdiff_ker
      simpa only [← map_mul, mul_inv_cancel_left, mul_one] using this.symm
    simpa only [map_mul, hxker, mul_one] using h1
  have hentry := congrArg (fun f : Multiplicative (Fin n → ZMod p) ↦ f.toAdd i) hadj
  simpa only [toAdd_adjacentHom_apply] using hentry.trans (by
    rw [toAdd_adjacentHom_apply]; exact huχ i)

end TauCeti.ContCohomology
