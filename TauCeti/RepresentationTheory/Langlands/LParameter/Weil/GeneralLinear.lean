/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LParameter.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.LParameter.Weil.FiniteWild
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.FinitePresentation

/-!
# Semisimple L-parameters of the Weil group for the general linear group

Let `K` be a nonarchimedean local field with residue characteristic `p`, let `R` be a noetherian
profinite ring in which `p` is invertible, for instance `ℤ_ℓ` with `ℓ ≠ p`, and let `L` be an
algebraically closed field of characteristic zero over `R`, without a topology. Let `N` be a
subgroup of wild inertia that is normal in the Weil group `W_K` and open in wild inertia. This file
describes the semisimple L-parameters of `W_K` with values in `GL_d(L)` that are trivial on `N`, for
a discrete group `Q` that acts trivially on `GL_d`.

Let `W_K⁰` be the discretized Weil group for an arithmetic Frobenius lift `φ` and a topological
generator `τ` of tame inertia (`TauCeti.ClassFieldTheory.WeilDiscretization`). The abstract group
`W_K⁰ / N` is a finitely presented discretization of `W_K / N`. So the gauge classes of these
L-parameters correspond to the `L`-points of the coarse quotient of the scheme of homomorphisms
`W_K⁰ / N → GL_d` by conjugation. The point of an L-parameter is given by its restriction to `W_K⁰`.

Each L-parameter of `W_K` is trivial on such a subgroup `N`, which can be chosen in the kernel of
`W_K → Q`
(`TauCeti.LParameter.exists_normal_isOpen_comap_wildInertiaToWeil_forall_apply_eq_one`).
The bijection of semisimple classes with condensed excursion families of `W_K` needs no `N`: it is
`TauCeti.LParameter.semisimpleClassEquiv` for the group `W_K`.

## Main definitions

* `TauCeti.LParameter.weilSemisimpleClassEquivCocycleInvariants`: the bijection between classes of
  semisimple L-parameters that are trivial on `N` and points of the coarse quotient for `W_K⁰ / N`.

## Main results

* `TauCeti.LParameter.isDiscretization_weilDiscretization_quotient_generalLinear`: the group
  `W_K⁰ / N` is a discretization of `W_K / N` for `GL_d` with trivial action.
* `TauCeti.LParameter.weilSemisimpleClassEquivCocycleInvariants_mk_apply`: the value of the
  bijection.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.1 and Proposition VIII.3.8.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.2 and §2.1.
-/

public section

noncomputable section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.InvariantWordAlgebra Topology ValuativeRel WithConv
open TauCeti.ClassFieldTheory TauCeti.ClassFieldTheory.WeilDiscretization
open TauCeti.CommHopfAlgCat (pointsAction pointsAction_one)
open TauCeti.GeneralLinear

universe u v w

namespace TauCeti.LParameter

section Quotient

variable {R : Type u} [CommRing R] [TopologicalSpace R] {d : ℕ} {Q : Type v} [Group Q]
  [TopologicalSpace Q] {Γ : Type w} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
  [WeaklyLocallyCompactSpace Γ] {N : Subgroup Γ} [N.Normal] {η : Γ ⧸ N →ₜ* Q} {A : Type*} [Field A]
  [Algebra R A]

/-- Restriction to `Γ` is a bijection from the semisimple L-parameters of `Γ / N` to the semisimple
L-parameters of `Γ` that are trivial on `N`. -/
private def semisimpleQuotientEquiv :
    {ψ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A //
      (Representation.ofGL ψ.toGL).IsSemisimpleRepresentation} ≃
    {ψ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d))
        (η.comp (QuotientTopGroup.mk N)) A // (∀ γ ∈ N, ψ γ = 1) ∧
      (Representation.ofGL ψ.toGL).IsSemisimpleRepresentation} :=
  (quotientEquiv.subtypeEquiv fun ψ ↦ by
    rw [coe_quotientEquiv, toGL_comap, Representation.ofGL_comp]
    exact (MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _
      QuotientGroup.mk_surjective _).symm).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _)

private theorem coe_semisimpleQuotientEquiv
    (ψ : {ψ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A //
      (Representation.ofGL ψ.toGL).IsSemisimpleRepresentation}) :
    (semisimpleQuotientEquiv (N := N) ψ).val = (quotientEquiv ψ.val).val := by
  simp only [semisimpleQuotientEquiv, Equiv.trans_apply,
    Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe, Equiv.subtypeEquiv_apply]

end Quotient

variable {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [IsNoetherianRing R] {Δ : Subgroup (tameQuotient K)} {d : ℕ}
  {Q : Type v} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
  {N : Subgroup (WeilGroup K)} [N.Normal] {η : WeilGroup K ⧸ N →ₜ* Q}
  (hp : IsUnit (ringChar 𝓀[K] : R)) {φ : WeilGroup K}
  (hφ : IsArithFrobeniusLift K (weilToAbsolute K φ)) {τ : inertiaSubgroup K}
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  (hΔ : Δ = Subgroup.closure {toTameQuotient K τ, toTameQuotient K (weilToAbsolute K φ)})
  (hN : N ≤ (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K).range)
  (hNo : IsOpen (N.comap (wildInertiaToWeil K : wildInertiaSubgroup K →* WeilGroup K) :
    Set (wildInertiaSubgroup K)))

include hp hφ hτ hΔ hN hNo in
omit [TopologicalSpace Q] [DiscreteTopology Q] in
/-- The group `W_K⁰ / N` is a discretization of `W_K / N` for crossed cocycles with values in `GL_d`
with trivial action. Here `N` is a subgroup of wild inertia that is normal in `W_K` and open in wild
inertia. -/
theorem isDiscretization_weilDiscretization_quotient_generalLinear (q : WeilGroup K ⧸ N →* Q) :
    CrossedCocycle.IsDiscretization (H := coordinateHopfAlgebra R d) (k := R)
      (fun _ : CommAlgCat.{u} R ↦ (1 : Q →* MulAut _)) q
      (QuotientGroup.map (N.comap (toWeil Δ)) N (toWeil Δ) le_rfl) := by
  have h : CrossedCocycle.IsDiscretization (fun S : CommAlgCat.{u} R ↦
      pointsAction (1 : Q →* Aut (coordinateHopfAlgebra R d)) S) q
      (QuotientGroup.map (N.comap (toWeil Δ)) N (toWeil Δ) le_rfl) :=
    isDiscretization_weilDiscretization_quotient (f := .id R _) Function.surjective_id
      hp hφ hτ hΔ hN hNo (by simp) (by simp)
  exact (congrArg (CrossedCocycle.IsDiscretization (H := coordinateHopfAlgebra R d) (k := R) · q _)
    (funext fun S ↦ pointsAction_one (A := S))).mp h

variable {L : Type u} [Field L] [IsAlgClosed L] [CharZero L] [Algebra R L]

/-- **Semisimple L-parameters of bounded wild ramification are points of the coarse quotient.** Let
`N` be a subgroup of wild inertia that is normal in `W_K` and open in wild inertia, and let
`η : W_K / N → Q` be a continuous homomorphism to a discrete group that acts trivially on `GL_d`.
The gauge classes of semisimple L-parameters of `W_K` with values in `GL_d(L)` that are trivial on
`N` correspond to the homomorphisms to `L` from the ring of invariant functions on the homomorphisms
from `W_K⁰ / N` to `GL_d`. -/
def weilSemisimpleClassEquivCocycleInvariants :
    Quotient ((MulAction.orbitRel (WithConv (coordinateHopfAlgebra R d →ₐ[R] L))
        (LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d))
          (η.comp (QuotientTopGroup.mk N)) L)).comap
      (Subtype.val : {ψ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d))
          (η.comp (QuotientTopGroup.mk N)) L // (∀ w ∈ N, ψ w = 1) ∧
        (Representation.ofGL ψ.toGL).IsSemisimpleRepresentation} → _)) ≃
      (cocycleInvariants (pointsFunctor (R := R) (H := coordinateHopfAlgebra R d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) ((η : WeilGroup K ⧸ N →* Q).comp
          (QuotientGroup.map (N.comap (toWeil Δ)) N (toWeil Δ) le_rfl)) →ₐ[R] L) :=
  have := isFinitelyPresented_quotient_comap_toWeil_of_eq_closure hφ hΔ hN hNo
  (Quotient.congr semisimpleQuotientEquiv fun _ _ ↦ by
    simp only [Setoid.comap_rel, coe_semisimpleQuotientEquiv,
      orbitRel_coe_quotientEquiv_iff]).symm.trans <|
    semisimpleClassEquivCocycleInvariants
      (isDiscretization_weilDiscretization_quotient_generalLinear hp hφ hτ hΔ hN hNo _)

/-- The point of the coarse quotient of the class of `ψ` is the evaluation of invariant functions at
the restriction to `W_K⁰ / N` of the L-parameter of `W_K / N` that `ψ` defines. -/
@[simp]
theorem weilSemisimpleClassEquivCocycleInvariants_mk_apply
    (ψ : {ψ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d))
        (η.comp (QuotientTopGroup.mk N)) L // (∀ w ∈ N, ψ w = 1) ∧
      (Representation.ofGL ψ.toGL).IsSemisimpleRepresentation})
    (F : cocycleInvariants (pointsFunctor (R := R) (H := coordinateHopfAlgebra R d))
      (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) ((η : WeilGroup K ⧸ N →* Q).comp
        (QuotientGroup.map (N.comap (toWeil Δ)) N (toWeil Δ) le_rfl))) :
    weilSemisimpleClassEquivCocycleInvariants hp hφ hτ hΔ hN hNo (Quotient.mk _ ψ) F =
      F.val (.of R L) (.ofMonoidHom (toPoints R
        ((quotientEquiv.symm ⟨ψ.val, ψ.property.1⟩).toGL.comp
          (QuotientGroup.map (N.comap (toWeil Δ)) N (toWeil Δ) le_rfl))) fun _ _ ↦ rfl) := by
  have := isFinitelyPresented_quotient_comap_toWeil_of_eq_closure hφ hΔ hN hNo
  obtain ⟨χ, rfl⟩ := semisimpleQuotientEquiv.surjective ψ
  have hχ : quotientEquiv.symm ⟨(semisimpleQuotientEquiv χ).val,
      (semisimpleQuotientEquiv χ).property.1⟩ = χ.val :=
    (Equiv.symm_apply_eq _).2 <| Subtype.ext <| coe_semisimpleQuotientEquiv χ
  rw [hχ, weilSemisimpleClassEquivCocycleInvariants, Equiv.trans_apply,
    (Equiv.symm_apply_eq _).2 (Quotient.congr_mk semisimpleQuotientEquiv _ χ).symm]
  exact semisimpleClassEquivCocycleInvariants_mk_apply _ χ F

end TauCeti.LParameter
