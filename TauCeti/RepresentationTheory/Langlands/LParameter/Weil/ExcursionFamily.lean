/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ExcursionFamily.TorsionFree
public import TauCeti.RepresentationTheory.Langlands.LParameter.Weil.Discretization
import TauCeti.GroupTheory.CrossedCocycle.Inflation
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.FinitePresentation

/-!
# The discretized Weil group and condensed excursion families

Let `K` be a nonarchimedean local field with Weil group `W_K` and residue characteristic `p`. Let
`P` be a subgroup of wild inertia that is open in wild inertia and normal in `W_K`. Let `W_K⁰` be
the discretized Weil group for an arithmetic Frobenius lift `φ` and a topological generator of tame
inertia (`TauCeti.ClassFieldTheory.WeilDiscretization`). Let `R` be a noetherian profinite ring in
which `p` is invertible, for instance `ℤ_ℓ` with `ℓ ≠ p`. Let `G` be a closed subgroup of `GLₙ` over
`R` with an action of a discrete group `Q`, and let `W_K / P` act on `G` through a continuous
homomorphism to `Q`, such that `φ` acts by an automorphism of finite order.

This file shows that the abstract group `W_K⁰ / P` is a finitely generated discretization of the
topological group `W_K / P`, for crossed cocycles with values in `G`
(`TauCeti.InvariantWordAlgebra.IsDiscretization`). So the general results on discretizations apply
to these groups. If `G` is linearly reductive over the fractions of `R`, then the torsion-free
quotient of the algebra of excursion operators of `W_K⁰ / P` represents the condensed excursion
families of `W_K / P` (`TauCeti.InvariantWordAlgebra.IsDiscretization.torsionFreePointsEquiv`). It
does not depend on the choice of `W_K⁰`
(`TauCeti.InvariantWordAlgebra.IsDiscretization.torsionFreeQuotientEquiv`).

The continuity condition is on `W_K / P`, with the topology from `W_K`. There is no condition on the
group `W_K⁰ / P`.

## Main results

* `TauCeti.LParameter.fg_weilDiscretization_quotient`: the group `W_K⁰ / P` is finitely generated.
* `TauCeti.LParameter.isDiscretization_weilDiscretization_quotient`: it is a discretization of
  `W_K / P`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, proof of Theorem VIII.1.3 and the discussion after Proposition VIII.3.7.
-/

public section

open CategoryTheory Topology ValuativeRel WithConv
open TauCeti.CommHopfAlgCat (pointsAction)
open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilDiscretization
open TauCeti.InvariantWordAlgebra

universe u v w

namespace TauCeti.LParameter

variable {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Δ : Subgroup (tameQuotient K)} {P : Subgroup (WeilGroup K)}
  [P.Normal] (hPw : P ≤ (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K).range)
  (hP : IsOpen (P.comap (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K) :
    Set (wildInertiaSubgroup K)))
  {φ : WeilGroup K} (hφ : IsArithFrobeniusLift K (weilToAbsolute K φ)) {τ : inertiaSubgroup K}
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  (hΔ : Δ = Subgroup.closure {toTameQuotient K τ, toTameQuotient K (weilToAbsolute K φ)})

include hPw hP hφ hτ hΔ in
/-- The group `W_K⁰ / P` is finitely generated, for an open subgroup `P` of wild inertia that is
normal in `W_K`. -/
theorem fg_weilDiscretization_quotient :
    Group.FG (WeilDiscretization Δ ⧸ P.comap (toWeil Δ)) := by
  have hr := hφ.toTameQuotient_mul_toTameQuotient_mul_inv τ.property
  obtain rfl : Δ = (TameGroup.lift hr).range := by
    rw [hΔ, TameGroup.range_eq_closure, TameGroup.lift_τ, TameGroup.lift_arithFrob]
  have hle : P.comap (toWeil _) ≤ (ofWild (TameGroup.lift hr).range).range := fun x hx ↦ by
    obtain ⟨w, hw⟩ := hPw hx
    exact ⟨w, toWeil_injective _ (by simpa using hw)⟩
  -- `P` is the image of its preimage in wild inertia.
  have h : (P.comap (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K)).map
      (ofWild (TameGroup.lift hr).range) = P.comap (toWeil _) := by
    rw [← Subgroup.map_comap_eq_self hle, Subgroup.comap_comap]
    congr 2
    ext w
    simp
  have : (Subgroup.map (ofWild (TameGroup.lift hr).range)
      (P.comap (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K))).Normal :=
    h ▸ inferInstance
  have := isFinitelyPresented_quotient_of_tameGroupLift hφ τ
    (notMem_wildInertiaSubgroup_of_topologicalClosure_zpowers_eq_top hτ) _ hP
  exact .of_surjective _ (QuotientGroup.quotientMulEquivOfEq h).surjective

variable {R : Type v} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [IsNoetherianRing R] {H : _root_.CommHopfAlgCat.{u} R} {Q : Type*} [Group Q]
  [TopologicalSpace Q] [DiscreteTopology Q] {ρ : Q →* Aut H} {q : WeilGroup K ⧸ P →ₜ* Q} {n : ℕ}
  {f : GeneralLinear.coordinateHopfAlgebra R n →ₐc[R] H}

include hPw hP hφ hτ hΔ in
/-- **`W_K⁰ / P` is a discretization of `W_K / P`.** Its image is dense, and each crossed cocycle of
the abstract group `W_K⁰ / P` with values in `G(S)` extends to a condensed crossed cocycle of
`W_K / P`. For the extension, the crossed cocycle is inflated to `W_K⁰`, extended to an L-parameter
of `W_K` by `TauCeti.LParameter.exists_forall_apply_toWeil_eq`, and descended to `W_K / P`. -/
theorem isDiscretization_weilDiscretization_quotient (hf : Function.Surjective f)
    (hp : IsUnit (ringChar 𝓀[K] : R)) (hqφ : IsOfFinOrder (ρ (q φ))) :
    IsDiscretization (fun S ↦ pointsAction ρ S) (q : WeilGroup K ⧸ P →* Q)
      (QuotientGroup.map (P.comap (toWeil Δ)) P (toWeil Δ) le_rfl) := by
  let i := QuotientGroup.map (P.comap (toWeil Δ)) P (toWeil Δ) le_rfl
  let π : WeilGroup K →ₜ* WeilGroup K ⧸ P := ⟨QuotientGroup.mk' P, continuous_quot_mk⟩
  have hd := denseRange_toWeil_of_eq_closure hφ hτ hΔ
  refine ⟨Dense.mono (Set.range_comp_subset_range QuotientGroup.mk i)
    ((QuotientGroup.mk_surjective (s := P)).denseRange.comp hd π.continuous), fun S c ↦ ?_⟩
  have hη : IsOpen ((ρ.comp (q.comp π : WeilGroup K →* Q)).ker : Set (WeilGroup K)) := by
    rw [← MonoidHom.comap_ker]
    exact (isOpen_discrete _).preimage (q.comp π).continuous
  let c₀ : CrossedCocycle ((pointsAction ρ S).comp
      ((q.comp π : WeilGroup K →* Q).comp (toWeil Δ))) :=
    c.inflate fun _ ↦ rfl
  have hc₀ (x : WeilDiscretization Δ) : c₀ x = c x := c.inflate_apply _ x
  have hc₀P (w : wildInertiaSubgroup K) (hw : wildInertiaToWeil K w ∈ P) :
      c₀ (ofWild Δ w) = 1 :=
    c.inflate_apply_of_mem _ (by simpa using hw)
  obtain ⟨ψ, hψ⟩ := exists_forall_apply_toWeil_eq (η := q.comp π) hf hp hη hφ hqφ hτ hΔ c₀
    (Filter.mem_of_superset (hP.mem_nhds (one_mem _)) hc₀P)
  have hψP (p : WeilGroup K) (hp : p ∈ P) : ψ.toCrossedCocycle p = 1 := by
    obtain ⟨w, rfl⟩ := hPw hp
    rw [toCrossedCocycle_apply]
    simpa using (hψ (ofWild Δ w)).trans (hc₀P w hp)
  let c' : CrossedCocycle ((pointsAction ρ S).comp (q : WeilGroup K ⧸ P →* Q)) :=
    ψ.toCrossedCocycle.descend (fun _ ↦ rfl) hψP
  have hc' (γ : WeilGroup K) : c' γ = ψ γ :=
    (ψ.toCrossedCocycle.descend_apply (fun _ ↦ rfl) hψP γ).trans (ψ.toCrossedCocycle_apply γ)
  refine ⟨c', QuotientGroup.isOpenQuotientMap_mk.isCondensedFamily_iff.2
    ((congrArg IsCondensedFamily (funext hc')).mpr ψ.isCondensedFamily),
    fun d ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective d
  exact (hc' _).trans ((hψ x).trans (hc₀ x))

end TauCeti.LParameter
