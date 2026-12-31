/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Inflation
public import TauCeti.RepresentationTheory.Langlands.LParameter.Basic
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# L-parameters that are trivial on a normal subgroup

Let `Γ` be a topological group with a continuous homomorphism `η` to a topological group `Q` that
acts on an affine group `G`, and let `N` be an open normal subgroup of `Γ` on which the action is
trivial. The quotient `Γ ⧸ N` is discrete, so there is no continuity condition on its crossed
cocycles. Hence the L-parameters of `Γ` that are trivial on `N` are the crossed cocycles of the
abstract group `Γ ⧸ N`, by inflation. This is compatible with change of coefficients and, if `Q` is
discrete, with gauge.

As in `TauCeti/GroupTheory/CrossedCocycle/Inflation.lean`, the action `ρ'` of `Γ ⧸ N` in this
bijection is given with a hypothesis that it induces the action of `Γ`.

For a normal subgroup `N` that need not be open, the quotient `Γ ⧸ N` has the quotient topology.
Here it is not sufficient that `N` acts trivially: suppose that the homomorphism from `Γ` to `Q` is
the pullback of a continuous homomorphism `Γ ⧸ N → Q`. If `Γ` is weakly locally compact, the
L-parameters of `Γ` that are trivial on `N` are the L-parameters of the topological group `Γ ⧸ N`
for this homomorphism.

## Main definitions

* `TauCeti.LParameter.inflateEquiv`: the bijection for an open normal subgroup.
* `TauCeti.LParameter.quotientEquiv`: the bijection with the L-parameters of the topological group
  `Γ ⧸ N`, if the homomorphism to `Q` is defined on `Γ ⧸ N`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3.
-/

public section

open CategoryTheory WithConv
open TauCeti.CommHopfAlgCat (pointsAction pointsAction_congr mapValue_pointsAction)

namespace TauCeti.LParameter

variable {R : Type*} [CommRing R] [TopologicalSpace R] {H : _root_.CommHopfAlgCat R}
  {Γ Q : Type*} [Group Γ] [TopologicalSpace Γ] [Group Q] [TopologicalSpace Q]
  {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] {ρ : Q →* Aut H}
  {η : Γ →ₜ* Q} {N : Subgroup Γ} [N.Normal] {ρ' : Γ ⧸ N →* Aut H}

variable [SeparatelyContinuousMul Γ] (hN : IsOpen (N : Set Γ)) (hρ : ∀ γ : Γ, ρ' γ = ρ (η γ))

/-- **L-parameters trivial on an open normal subgroup.** Inflation is a bijection from the crossed
cocycles of the abstract group `Γ ⧸ N` onto the L-parameters of `Γ` that are trivial on the open
normal subgroup `N`. The action `ρ'` of `Γ ⧸ N` induces the action of `Γ`. -/
noncomputable def inflateEquiv :
    CrossedCocycle (pointsAction ρ' A) ≃ {φ : LParameter ρ η A // ∀ γ ∈ N, φ γ = 1} :=
  -- A crossed cocycle that is trivial on `N` is locally constant, so it is an L-parameter.
  (CrossedCocycle.inflateEquiv (fun γ ↦ pointsAction_congr (hρ γ) A)).trans
    { toFun c := ⟨⟨c.val, .of_isLocallyConstant <|
        CrossedCocycle.isLocallyConstant_iff_isOpen_ker.2 <| Subgroup.isOpen_mono
          (fun γ hγ ↦ CrossedCocycle.mem_ker.2 (c.property γ hγ)) hN⟩, c.property⟩
      invFun φ := ⟨φ.val.toCrossedCocycle, φ.property⟩ }

/-- The underlying crossed cocycle of an inflated L-parameter is the inflated crossed cocycle. -/
@[simp]
theorem toCrossedCocycle_inflateEquiv (d : CrossedCocycle (pointsAction ρ' A)) :
    (inflateEquiv hN hρ d).val.toCrossedCocycle =
      d.inflate (fun γ ↦ pointsAction_congr (hρ γ) A) := by
  simp [inflateEquiv]

@[simp]
theorem inflateEquiv_apply (d : CrossedCocycle (pointsAction ρ' A)) (γ : Γ) :
    (inflateEquiv hN hρ d).val γ = d γ := by
  rw [← toCrossedCocycle_apply, toCrossedCocycle_inflateEquiv, CrossedCocycle.inflate_apply]

@[simp]
theorem inflateEquiv_symm_apply (φ : {φ : LParameter ρ η A // ∀ γ ∈ N, φ γ = 1}) (γ : Γ) :
    (inflateEquiv hN hρ).symm φ γ = φ.val γ := by
  simp [inflateEquiv]

/-- Inflation commutes with change of coefficients. -/
@[simp]
theorem coe_inflateEquiv_map (f : A →ₐ[R] B) (d : CrossedCocycle (pointsAction ρ' A)) :
    (inflateEquiv hN hρ (d.map (AlgHom.mapValue f) (mapValue_pointsAction ρ' f))).val =
      (inflateEquiv hN hρ d).val.map f :=
  ext fun γ ↦ by simp

/-- Inflation commutes with gauge if `Q` is discrete. -/
@[simp]
theorem coe_inflateEquiv_smul [IsTopologicalRing R] [DiscreteTopology Q]
    (g : WithConv (H →ₐ[R] A)) (d : CrossedCocycle (pointsAction ρ' A)) :
    (inflateEquiv hN hρ (g • d)).val = g • (inflateEquiv hN hρ d).val :=
  toCrossedCocycle_injective <| by simp

section Quotient

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
  [WeaklyLocallyCompactSpace Γ] {N : Subgroup Γ} [N.Normal] {η : Γ ⧸ N →ₜ* Q}

/-- **L-parameters of a topological quotient.** Let `N` be a normal subgroup of `Γ`, not necessarily
open, and let the homomorphism from `Γ` to `Q` be the pullback of a continuous homomorphism
`η : Γ ⧸ N → Q`. Restriction along `Γ → Γ ⧸ N` is a bijection from the L-parameters of `Γ ⧸ N` for
`η` onto the L-parameters of `Γ` that are trivial on `N`. -/
noncomputable def quotientEquiv :
    LParameter ρ η A ≃
      {φ : LParameter ρ (η.comp (QuotientTopGroup.mk N)) A // ∀ γ ∈ N, φ γ = 1} where
  toFun ψ := ⟨ψ.comap _, fun γ hγ ↦ by
    rw [comap_apply, QuotientTopGroup.mk_apply, (QuotientGroup.eq_one_iff γ).2 hγ, apply_one]⟩
  invFun φ := ⟨φ.val.toCrossedCocycle.descend
      (fun γ ↦ congrArg (fun x ↦ pointsAction ρ A (η x)) (QuotientTopGroup.mk_apply N γ).symm)
      φ.property,
    QuotientGroup.isOpenQuotientMap_mk.isCondensedFamily_iff.2 <|
      (congrArg IsCondensedFamily <| funext fun γ ↦ (CrossedCocycle.descend_apply ..).trans
        (φ.val.toCrossedCocycle_apply γ)).mpr φ.val.isCondensedFamily⟩
  left_inv ψ := ext fun γ ↦ by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective γ
    exact (CrossedCocycle.descend_apply ..).trans <| ((ψ.comap _).toCrossedCocycle_apply γ).trans <|
      (comap_apply ψ _ γ).trans (congrArg ψ (QuotientTopGroup.mk_apply N γ))
  right_inv φ := Subtype.ext <| ext fun γ ↦ by
    rw [comap_apply, QuotientTopGroup.mk_apply]
    exact (CrossedCocycle.descend_apply ..).trans (φ.val.toCrossedCocycle_apply γ)

@[simp]
theorem coe_quotientEquiv (ψ : LParameter ρ η A) :
    (quotientEquiv ψ).val = ψ.comap (QuotientTopGroup.mk N) :=
  (rfl)

@[simp]
theorem quotientEquiv_symm_apply
    (φ : {φ : LParameter ρ (η.comp (QuotientTopGroup.mk N)) A // ∀ γ ∈ N, φ γ = 1}) (γ : Γ) :
    quotientEquiv.symm φ (γ : Γ ⧸ N) = φ.val γ :=
  (CrossedCocycle.descend_apply ..).trans (φ.val.toCrossedCocycle_apply γ)

/-- Two L-parameters of `Γ ⧸ N` are gauge equivalent if and only if their restrictions to `Γ`
are. -/
theorem orbitRel_coe_quotientEquiv_iff [IsTopologicalRing R] [DiscreteTopology Q]
    {ψ ψ' : LParameter ρ η A} :
    MulAction.orbitRel (WithConv (H →ₐ[R] A)) _ (quotientEquiv ψ).val (quotientEquiv ψ').val ↔
      MulAction.orbitRel (WithConv (H →ₐ[R] A)) _ ψ ψ' := by
  simp_rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, coe_quotientEquiv, ← comap_smul,
    ← coe_quotientEquiv, Subtype.val_injective.eq_iff, quotientEquiv.injective.eq_iff]

end Quotient

end TauCeti.LParameter
