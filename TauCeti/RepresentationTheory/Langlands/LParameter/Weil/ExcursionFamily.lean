/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CrossedCocycle.Discretization
public import TauCeti.RepresentationTheory.Langlands.LParameter.Weil.Discretization
import TauCeti.GroupTheory.CrossedCocycle.Inflation
import TauCeti.RepresentationTheory.Langlands.LParameter.Weil.FiniteWild

/-!
# The discretized Weil group and condensed excursion families

Let `K` be a nonarchimedean local field with Weil group `W_K` and residue characteristic `p`. Let
`P` be a subgroup of wild inertia that is open in wild inertia and normal in `W_K`. Let `W_K⁰` be
the discretized Weil group for an arithmetic Frobenius lift `φ` and a topological generator of tame
inertia (`TauCeti.ClassFieldTheory.WeilDiscretization`). Let `R` be a noetherian profinite ring in
which `p` is invertible, for instance `ℤ_ℓ` with `ℓ ≠ p`. Let `G` be a closed subgroup of `GLₙ` over
`R` with an action of a discrete group `Q`, and let `W_K / P` act on `G` through a continuous
homomorphism to `Q`, such that `φ` acts by an automorphism of finite order.

This file shows that the abstract group `W_K⁰ / P` is a discretization of the topological group
`W_K / P`, for crossed cocycles with values in `G` (`TauCeti.CrossedCocycle.IsDiscretization`). The
group `W_K⁰ / P` is finitely generated, because it is finitely presented
(`TauCeti.ClassFieldTheory.WeilDiscretization.isFinitelyPresented_quotient_comap_toWeil`). So the
general results on discretizations apply to these groups. Suppose that `G` has a left cointegral
with value `1` at the unit over the total ring of fractions of `R`; if this ring is a field, then
this means that `G` is linearly reductive over it. Then the torsion-free quotient of the algebra of
excursion operators of `W_K⁰ / P` represents the condensed excursion families of `W_K / P` with
values in torsion-free `R`-algebras
(`TauCeti.CrossedCocycle.IsDiscretization.torsionFreePointsEquiv`). This quotient does not depend on
the choice of `W_K⁰` (`TauCeti.CrossedCocycle.IsDiscretization.torsionFreeQuotientEquiv`).

The continuity condition is on `W_K / P`, with the topology from `W_K`. There is no condition on the
group `W_K⁰ / P`.

## Main results

* `TauCeti.LParameter.isDiscretization_weilDiscretization_quotient`: the group `W_K⁰ / P` is a
  discretization of `W_K / P`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, proof of Theorem VIII.1.3 and the discussion after Proposition VIII.3.7.
-/

public section

open CategoryTheory Topology ValuativeRel WithConv
open TauCeti.CommHopfAlgCat (pointsAction pointsAction_comp)
open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilDiscretization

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
  {R : Type v} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [IsNoetherianRing R] {H : _root_.CommHopfAlgCat.{u} R} {Q : Type*} [Group Q]
  [TopologicalSpace Q] [DiscreteTopology Q] {ρ : Q →* Aut H} {q : WeilGroup K ⧸ P →ₜ* Q} {n : ℕ}
  {f : GeneralLinear.coordinateHopfAlgebra R n →ₐc[R] H}

include hPw hP hφ hτ hΔ in
/-- **`W_K⁰ / P` is a discretization of `W_K / P`.** Its image is dense, and each crossed cocycle of
the abstract group `W_K⁰ / P` with values in `G(S)` extends to a condensed crossed cocycle of
`W_K / P`. The extension is the descent to `W_K / P` of the L-parameter of `W_K` that
`TauCeti.LParameter.finiteWildEquiv` attaches to the crossed cocycle. -/
theorem isDiscretization_weilDiscretization_quotient (hf : Function.Surjective f)
    (hp : IsUnit (ringChar 𝓀[K] : R)) (hqφ : IsOfFinOrder (ρ (q φ))) :
    CrossedCocycle.IsDiscretization (fun S ↦ pointsAction ρ S) (q : WeilGroup K ⧸ P →* Q)
      (QuotientGroup.map (P.comap (toWeil Δ)) P (toWeil Δ) le_rfl) := by
  let i := QuotientGroup.map (P.comap (toWeil Δ)) P (toWeil Δ) le_rfl
  let π := QuotientTopGroup.mk P
  have hi (x : WeilDiscretization Δ) : i x = (toWeil Δ x : WeilGroup K ⧸ P) :=
    QuotientGroup.map_mk _ _ _ _ x
  refine ⟨.of_comp (g := QuotientGroup.mk) ?_, fun S c ↦ ?_⟩
  · rw [show i ∘ QuotientGroup.mk = QuotientGroup.mk ∘ toWeil Δ from funext hi]
    -- By definition, `W_K / P` is the quotient by this setoid, with the quotient topology.
    let _ : Setoid (WeilGroup K) := QuotientGroup.leftRel P
    exact (denseRange_toWeil_of_eq_closure hφ hτ hΔ).quotient
  have hη : IsOpen ((ρ.comp (q.comp π : WeilGroup K →* Q)).ker : Set (WeilGroup K)) := by
    rw [← MonoidHom.comap_ker]
    exact (isOpen_discrete _).preimage (q.comp π).continuous
  -- The group `W_K⁰ / P`, with `P` as the image of a subgroup of wild inertia.
  have h := map_ofWild_comap_wildInertiaToWeil Δ hPw
  have : ((P.comap (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K)).map
      (ofWild Δ)).Normal := h ▸ inferInstance
  let e := QuotientGroup.quotientMulEquivOfEq h
  have he (x : WeilDiscretization Δ) : e x = x := QuotientGroup.quotientMulEquivOfEq_mk h x
  let ψ := finiteWildEquiv (A := S) (η := q.comp π)
    (ρ' := ρ.comp (((q : WeilGroup K ⧸ P →* Q).comp i).comp e.toMonoidHom))
    hf hp hη hφ hqφ hτ hΔ hP (fun x ↦ by simp [he, hi, π])
    (c.comapOfEq e.toMonoidHom
      ((MonoidHom.comp_assoc ..).trans (pointsAction_comp ρ _ S).symm))
  have hψ (x : WeilDiscretization Δ) : ψ.val (toWeil Δ x) = c x :=
    (finiteWildEquiv_apply_toWeil ..).trans ((c.comapOfEq_apply ..).trans (congrArg c (he x)))
  have hψP (p : WeilGroup K) (hp : p ∈ P) : ψ.val.toCrossedCocycle p = 1 := by
    obtain ⟨w, rfl⟩ := hPw hp
    exact (ψ.val.toCrossedCocycle_apply _).trans (ψ.property w hp)
  let c' : CrossedCocycle ((pointsAction ρ S).comp (q : WeilGroup K ⧸ P →* Q)) :=
    ψ.val.toCrossedCocycle.descend (fun _ ↦ rfl) hψP
  have hc' (γ : WeilGroup K) : c' γ = ψ.val γ :=
    (ψ.val.toCrossedCocycle.descend_apply _ hψP γ).trans (ψ.val.toCrossedCocycle_apply γ)
  refine ⟨c', QuotientGroup.isOpenQuotientMap_mk.isCondensedFamily_iff.2
    ((congrArg IsCondensedFamily (funext hc')).mpr ψ.val.isCondensedFamily), fun d ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective d
  exact (congrArg c' (hi x)).trans ((hc' _).trans (hψ x))

end TauCeti.LParameter
