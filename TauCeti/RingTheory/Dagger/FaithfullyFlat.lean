/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.MaximalSpectrum
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import TauCeti.RingTheory.Affinoid.Polyradius
import TauCeti.RingTheory.Affinoid.PowerBounded
import TauCeti.RingTheory.Affinoid.Restricted
import TauCeti.RingTheory.Flat.Quotient.Pow
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Groebner

/-!
# The Tate algebra is faithfully flat over the Monsky–Washnitzer algebra

Let `K` be a complete nontrivially normed ultrametric field, `T = K⟨X₁, …, Xₙ⟩` the Tate algebra
and `W = K⟨X₁, …, Xₙ⟩†` the Monsky–Washnitzer algebra. This file shows that the inclusion
`W → T` is faithfully flat.

The heart of the matter is that `W` and `T` have the same finite quotients: for every ideal `J`
of `W` of finite codimension, `J T ∩ W = J` and `W ⧸ J → T ⧸ J T` is bijective. Surjectivity was
already known from the density of `W` in `T`. For injectivity we construct a retraction
`T → W ⧸ J` of `W → W ⧸ J`.

* For every radius `ρ > 1` the restricted series `K{X/ρ}` lie in `W`, and they surject onto
  `W ⧸ J` because the polynomials already do. When some power `ρ ^ m` lies in `|K×|`, for
  instance `ρ = ‖c‖ ^ (1 / m)` with `‖c‖ > 1`, the algebra `K{X/ρ}` is affinoid. So `W ⧸ J` is a
  quotient of an affinoid algebra, and it inherits a complete ultrametric residue norm.
* For each such affinoid radius `ρ`, the class of each variable `Xᵢ` in `W ⧸ J` has supremum
  seminorm at most `ρ`, since homomorphisms of affinoid algebras contract the supremum seminorm.
  These radii come arbitrarily close to `1`, so the seminorm is at most `1`.
  It is therefore power-bounded, and the universal property of `T` gives a continuous
  homomorphism `T → W ⧸ J` sending `Xᵢ` to its class.
* Composed with `W → T`, this homomorphism agrees with the projection `W → W ⧸ J` on the
  variables, so it is the projection: homomorphisms from `W` into a finite-dimensional algebra
  are determined by the variables (`washnitzerAlgebra.algHom_ext_of_isIntegral`).

Taking `J = 𝔪 ^ k` for the maximal ideals `𝔪` of `W`, the infinitesimal neighbourhoods of `W` and
`T` at every classical point agree, which gives flatness by
`Module.Flat.of_bijective_quotientMap_pow`. Faithfulness holds because every maximal ideal of `W`
generates a maximal ideal of `T`.

## Main results

* `TauCeti.Dagger.washnitzerAlgebra.quotientMap_map_toTate_bijective`: for every ideal `J` of
  finite codimension, the map `W ⧸ J → T ⧸ J T` is bijective.
* `TauCeti.Dagger.washnitzerAlgebra.faithfullyFlat_toTate`: `W → T` is faithfully flat.
* `Ideal.comap_map_toTate`: every ideal `J` of `W` satisfies `J T ∩ W = J`.

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §1, Proposition 1.5 and its proof.
* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §§6.1.1 and
  6.2.3, for the universal property of Tate algebras and power-bounded elements.
-/

public section

namespace TauCeti.Dagger.washnitzerAlgebra

open _root_.MvPowerSeries

variable {K σ : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Finite σ]

local notation "W " σ:max => washnitzerAlgebra σ K
local notation "T " σ:max => IsRestricted.subring (R := K) (fun _ : σ ↦ (1 : ℝ))
local notation "T[" ρ "] " σ:max => IsRestricted.subring (R := K) (fun _ : σ ↦ ρ)

/-- For a radius `ρ > 1`, every class of a finite quotient `W ⧸ J` is represented by a series
restricted at `ρ`, since it is represented by a polynomial. -/
private theorem surjective_mkₐ_comp_ofRestricted (J : Ideal (W σ))
    [Module.Finite K (W σ ⧸ J)] {ρ : ℝ} (hρ : 1 < ρ) :
    Function.Surjective
      ((Ideal.Quotient.mkₐ K J).comp (ofRestricted (σ := σ) hρ fun _ ↦ le_rfl)) := by
  have : Algebra.IsIntegral K (W σ ⧸ J) := Algebra.IsIntegral.of_finite K _
  intro x
  obtain ⟨p, rfl⟩ := surjective_mkₐ_comp_ofMvPolynomial J x
  refine ⟨TauCeti.MvPowerSeries.polynomialToRestricted (fun _ ↦ ρ) p, ?_⟩
  simp only [AlgHom.comp_apply]
  congr 1
  exact Subtype.ext (by simp [TauCeti.MvPowerSeries.coe_polynomialToRestricted])

/-- In an affinoid model `S` of a finite quotient `W ⧸ J`, the class of every variable has
supremum seminorm at most `1`: it is the image of the variable of `K{X/r}` for radii `r > 1`
arbitrarily close to `1`. -/
private theorem supSeminorm_le_one (J : Ideal (W σ)) {S : Type*}
    [CommRing S] [Algebra K S] (hS : IsAffinoidAlgebra K S) (e : (W σ ⧸ J) ≃ₐ[K] S) (i : σ) :
    supSeminorm K (e (Ideal.Quotient.mk J (X σ K i))) ≤ 1 := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hρ0 : 0 < ‖c‖ := zero_lt_one.trans hc
  -- For `m ≠ 0`, the radius `r = ‖c‖ ^ (1 / m)` is affinoid and bounds the seminorm.
  have key (m : ℕ) (hm : m ≠ 0) :
      supSeminorm K (e (Ideal.Quotient.mk J (X σ K i))) ^ m ≤ ‖c‖ := by
    have hr : 1 < ‖c‖ ^ (m : ℝ)⁻¹ := Real.one_lt_rpow hc (by positivity)
    have : Fact (0 < ‖c‖ ^ (m : ℝ)⁻¹) := ⟨zero_lt_one.trans hr⟩
    have hT : IsAffinoidAlgebra K (T[‖c‖ ^ (m : ℝ)⁻¹] σ) :=
      isAffinoidAlgebra_isRestricted_of_pow_eq_norm (r := fun _ : σ ↦ ‖c‖ ^ (m : ℝ)⁻¹)
        fun _ ↦ ⟨m, Nat.pos_of_ne_zero hm, Units.mk0 c (norm_pos_iff.mp hρ0),
          Real.rpow_inv_natCast_pow hρ0.le hm⟩
    let x : T[‖c‖ ^ (m : ℝ)⁻¹] σ := ⟨_root_.MvPowerSeries.X i, isRestricted_X _ i⟩
    let φ : T[‖c‖ ^ (m : ℝ)⁻¹] σ →ₐ[K] S :=
      e.toAlgHom.comp ((Ideal.Quotient.mkₐ K J).comp (ofRestricted hr fun _ ↦ le_rfl))
    have hx : ofRestricted hr (fun _ ↦ le_rfl) x = X σ K i :=
      Subtype.ext ((coe_ofRestricted hr _ x).trans (coe_X (R := K) i).symm)
    have hφ : φ x = e (Ideal.Quotient.mk J (X σ K i)) := by simp [φ, hx]
    have h1 := hT.supSeminorm_map_le hS φ x
    have h2 := hT.supSeminorm_le_norm x
    rw [_root_.MvPowerSeries.norm_X] at h2
    rw [hφ] at h1
    calc _ ≤ (‖c‖ ^ (m : ℝ)⁻¹) ^ m := pow_le_pow_left₀ (supSeminorm_nonneg _) (h1.trans h2) m
      _ = ‖c‖ := Real.rpow_inv_natCast_pow hρ0.le hm
  by_contra! h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖c‖ h
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hm
    exact hm.not_gt hc
  exact (key m hm0).not_gt hm

/-- Given a complete ultrametric normed affinoid model `S` of a finite quotient `W ⧸ J`, the
projection `W → W ⧸ J` extends along `W → T`, by the universal property of `T`. -/
private theorem exists_algHom_comp_toTate_eq_of_algEquiv (J : Ideal (W σ))
    [Module.Finite K (W σ ⧸ J)] {S : Type*} [NormedCommRing S] [NormedAlgebra K S]
    [IsUltrametricDist S] [CompleteSpace S] (hS : IsAffinoidAlgebra K S)
    (e : (W σ ⧸ J) ≃ₐ[K] S) :
    ∃ ψ : T σ →ₐ[K] W σ ⧸ J, ψ.comp (toTate σ K) = Ideal.Quotient.mkₐ K J := by
  have : Algebra.IsIntegral K (W σ ⧸ J) := Algebra.IsIntegral.of_finite K _
  -- Number the variables to apply the universal property of `K⟨X₁, …, Xₙ⟩`.
  let eσ := Finite.equivFin σ
  let b : Fin (Nat.card σ) → S := fun j ↦ e (Ideal.Quotient.mk J (X σ K (eσ.symm j)))
  have hb (j : Fin (Nat.card σ)) : TauCeti.Huber.IsPowerBounded (b j) :=
    (hS.isPowerBounded_iff_supSeminorm_le_one).mpr (supSeminorm_le_one J hS e _)
  let ψ₀ := isAffinoidAlgebra_self.restrictedLift hS (Algebra.ofId K S) hb
  let ren : T σ ≃ₐ[K] T (Fin (Nat.card σ)) := IsRestricted.renameAlgEquiv eσ (fun _ ↦ 1)
  refine ⟨e.symm.toAlgHom.comp (ψ₀.comp ren.toAlgHom), algHom_ext_of_isIntegral fun i ↦ ?_⟩
  have hren : ren (toTate σ K (X σ K i)) =
      ⟨_root_.MvPowerSeries.X (eσ i), isRestricted_X _ (eσ i)⟩ :=
    Subtype.ext <| (IsRestricted.coe_renameAlgEquiv eσ (fun _ ↦ (1 : ℝ)) _).trans <| by
      simp [rename_X]
  have hψ₀ : ψ₀ (ren (toTate σ K (X σ K i))) = b (eσ i) := by
    rw [hren]
    exact IsAffinoidAlgebra.restrictedLift_X _ hS _ hb _
  simpa [b] using congrArg e.symm hψ₀

/-- **A retraction of the Tate algebra onto a finite quotient of `W`.** For an ideal `J` of `W` of
finite codimension, the projection `W → W ⧸ J` extends along `W → T`. -/
private theorem exists_algHom_comp_toTate_eq (J : Ideal (W σ)) [Module.Finite K (W σ ⧸ J)] :
    ∃ ψ : T σ →ₐ[K] W σ ⧸ J, ψ.comp (toTate σ K) = Ideal.Quotient.mkₐ K J := by
  -- `W ⧸ J` is a quotient of the affinoid algebra `K{X/ρ}` for `ρ = ‖c‖ > 1`.
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hρ0 : 0 < ‖c‖ := zero_lt_one.trans hc
  have : Fact (0 < ‖c‖) := ⟨hρ0⟩
  let θ := (Ideal.Quotient.mkₐ K J).comp (ofRestricted (σ := σ) hc fun _ ↦ le_rfl)
  have hS : IsAffinoidAlgebra K (T[‖c‖] σ ⧸ RingHom.ker (θ : T[‖c‖] σ →+* W σ ⧸ J)) :=
    (isAffinoidAlgebra_isRestricted_of_pow_eq_norm (r := fun _ : σ ↦ ‖c‖) fun _ ↦
      ⟨1, one_pos, Units.mk0 c (norm_pos_iff.mp hρ0), pow_one _⟩).quotient _
  exact exists_algHom_comp_toTate_eq_of_algEquiv J hS
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_mkₐ_comp_ofRestricted J hc)).symm

/-- **Finite quotients of the Monsky–Washnitzer algebra and of the Tate algebra agree.** An ideal
`J` of `W` whose quotient is finite-dimensional over `K` satisfies `J T ∩ W = J`. -/
private theorem comap_map_toTate_of_finite (J : Ideal (W σ)) [Module.Finite K (W σ ⧸ J)] :
    (J.map (toTate σ K : W σ →+* T σ)).comap (toTate σ K : W σ →+* T σ) = J := by
  refine le_antisymm (fun f hf ↦ ?_) Ideal.le_comap_map
  obtain ⟨ψ, hψ⟩ := exists_algHom_comp_toTate_eq J
  -- `ψ` kills `J T`, because it kills the image of `J`.
  have hker : J.map (toTate σ K : W σ →+* T σ) ≤ RingHom.ker (ψ : T σ →+* W σ ⧸ J) :=
    Ideal.map_le_iff_le_comap.mpr fun j hj ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe,
        ← AlgHom.comp_apply, hψ,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hj
  have := hker hf
  rwa [RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply, hψ,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this

/-- **Finite quotients of the Monsky–Washnitzer algebra are quotients of the Tate algebra.** For an
ideal `J` of `W` of finite codimension, the map `W ⧸ J → T ⧸ J T` is bijective. -/
theorem quotientMap_map_toTate_bijective (J : Ideal (W σ)) [Module.Finite K (W σ ⧸ J)] :
    Function.Bijective (Ideal.quotientMapₐ (J.map (toTate σ K : W σ →+* T σ)) (toTate σ K)
      Ideal.le_comap_map) := by
  refine ⟨Ideal.quotientMap_injective' (H := Ideal.le_comap_map) (comap_map_toTate_of_finite J).le,
    fun y ↦ ?_⟩
  have : Module.Finite K
      (W σ ⧸ (J.map (toTate σ K : W σ →+* T σ)).comap (toTate σ K : W σ →+* T σ)) := by
    rw [comap_map_toTate_of_finite]
    infer_instance
  obtain ⟨x, hx⟩ := (quotientMap_toTate_bijective_of_finite (J.map (toTate σ K : W σ →+* T σ))).2 y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk J f, by simpa using hx⟩

/-- The infinitesimal neighbourhoods of `W` and `T` at a maximal ideal `𝔫` of `T` agree. -/
private theorem quotientMap_map_pow_comap_toTate_bijective (𝔫 : Ideal (T σ)) [𝔫.IsMaximal]
    (k : ℕ) : Function.Bijective (Ideal.quotientMap
      ((𝔫.comap (toTate σ K : W σ →+* T σ) ^ k).map (toTate σ K : W σ →+* T σ))
      (toTate σ K).toRingHom Ideal.le_comap_map) := by
  have : (𝔫.comap (toTate σ K : W σ →+* T σ)).IsMaximal :=
    isAffinoidAlgebra_tate.comap_isMaximal _ 𝔫
  have := finite_quotient_pow (𝔫.comap (toTate σ K : W σ →+* T σ)) k
  exact quotientMap_map_toTate_bijective (𝔫.comap (toTate σ K : W σ →+* T σ) ^ k)

/-- **The Tate algebra is faithfully flat over the Monsky–Washnitzer algebra.** -/
theorem faithfullyFlat_toTate : (toTate σ K).toRingHom.FaithfullyFlat := by
  have : IsNoetherianRing (T σ) := TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring
  -- After `algebraize`, `algebraMap (W σ) (T σ)` is `toTate σ K` by definition, so the statements
  -- about `toTate σ K` below are statements about the algebra structure.
  algebraize [(toTate σ K).toRingHom]
  have : Module.Flat (W σ) (T σ) := Module.Flat.of_bijective_quotientMap_pow fun 𝔫 _ k ↦
    quotientMap_map_pow_comap_toTate_bijective 𝔫 k
  refine (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr ⟨this, fun I hI h ↦ ?_⟩
  -- A proper ideal lies in a maximal ideal `m`, and `m T` is a maximal ideal of `T`.
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal hI
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at h
  have h' : I.map (toTate σ K : W σ →+* T σ) = ⊤ := h
  exact (isMaximal_map_toTate m).ne_top (top_le_iff.mp (h' ▸ Ideal.map_mono hIm))

/-- Extension to the Tate algebra followed by contraction recovers every ideal of the
Monsky–Washnitzer algebra, by faithful flatness. -/
@[simp]
theorem _root_.Ideal.comap_map_toTate (J : Ideal (W σ)) :
    (J.map (toTate σ K : W σ →+* T σ)).comap (toTate σ K : W σ →+* T σ) = J := by
  let := (toTate σ K).toRingHom.toAlgebra
  have : Module.FaithfullyFlat (W σ) (T σ) := faithfullyFlat_toTate
  exact J.comap_map_eq_self_of_faithfullyFlat (B := T σ)

end TauCeti.Dagger.washnitzerAlgebra
