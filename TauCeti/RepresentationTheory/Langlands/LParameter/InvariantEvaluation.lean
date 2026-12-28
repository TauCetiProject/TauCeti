/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.LocallyConstant
public import TauCeti.RepresentationTheory.Langlands.LParameter.Weil
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# L-parameters with discrete coefficients and the values of invariants

Let `G = Spec H` be a linearly reductive affine group over an algebraically closed field `k` with
the discrete topology. Let a discrete group `Q` act on `G`, and let `η : Γ → Q` be a continuous
homomorphism from a locally compact group, for instance the Weil group of a local field. An
L-parameter of `Γ` with values in `k` is a crossed cocycle that is a condensed family of points.
This file shows that the values of the invariants decide this condition. The crossed cocycle has to
satisfy a closed orbit condition, because the invariants do not see unipotent parts: there is a
tuple `δ` in `Γ` such that `c ∘ δ` has a closed orbit, and such that each gauge transformation that
fixes the values of `c` at `δ` fixes `c`.

For the Weil group the inertia group is compact. So the lift `γ ↦ (c γ, η γ)` takes finitely many
values on the inertia group if the invariants of `(δ, σ)` are constant for `σ` near `1`. The
continuity of `η` is not a hypothesis there, because the invariants also see the image in `Q`.

## Main results

* `TauCeti.CrossedCocycle.isCondensedFamily_iff_forall_isLocallyConstant_evalCocycle`: a crossed
  cocycle is a condensed family if and only if the values of its invariants are locally constant.
* `TauCeti.CrossedCocycle.finite_range_toSemidirectHom_inertia`: the image of the inertia group is
  finite.

## References

* G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, arXiv:1609.03491, Proposition 4.7.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory Topology
open TauCeti.CommHopfAlgCat (pointsAction)
open TauCeti.ClassFieldTheory
open TauCeti.InvariantWordAlgebra TauCeti.crossedCocycleFunctor

universe u v w

namespace TauCeti.CrossedCocycle

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {Q : Type v} [Group Q] {ρ : Q →* Aut H}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q)
    (x : 𝐏[k, H].obj R), 𝐏[k, H].map f (pointsAction ρ R q x) =
      pointsAction ρ T q (𝐏[k, H].map f x)}

section LocallyCompact

variable {Γ : Type w} [Group Γ] [TopologicalSpace Γ]
  [TopologicalSpace Q] [DiscreteTopology Q]
  {η : Γ →ₜ* Q} (c : CrossedCocycle ((pointsAction ρ k).comp (η : Γ →* Q)))
  {n : ℕ} {δ : Fin n → Γ}

/-- **Discrete coefficients: the invariants decide continuity.** Let `k` be discrete and let
`Spec H` be linearly reductive. Let `δ` be a tuple in the locally compact group `Γ` such that
`c ∘ δ` has a closed orbit, and such that each gauge transformation that fixes the values of `c` at
`δ` fixes `c`.
Then `c` is a condensed family, as an L-parameter has to be, if and only if the value of each
invariant is a locally constant function of the tuple. -/
theorem isCondensedFamily_iff_forall_isLocallyConstant_evalCocycle [WeaklyLocallyCompactSpace Γ]
    [TopologicalSpace k] [DiscreteTopology k]
    (hδ : HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) hφ (𝟙 _)
      (θ := (η : Γ →* Q).comp (FreeGroup.lift δ)) (c.comap (FreeGroup.lift δ)))
    (hstab : ∀ g : WithConv (H →ₐ[k] k), (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c)
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H) :
    IsCondensedFamily c ↔ ∀ (m : ℕ) (f : invariants 𝐏[k, H] (fun R ↦ pointsAction ρ R) hφ m),
      IsLocallyConstant fun γ : Fin m → Γ ↦
        evalCocycle (R := .of k k) c
          (ι 𝐏[k, H] (fun R ↦ pointsAction ρ R) hφ (η : Γ →* Q) γ f) := by
  have h₁ : IsCondensedFamily c ↔ IsLocallyConstant c :=
    isCondensedFamily_iff_isLocallyConstant_of_isOpen_torsionOf (R := k) (A := k)
      fun _ ↦ isOpen_discrete _
  have h₂ := InvariantWordAlgebra.isLocallyConstant_toSemidirectHom_iff
    (φ := fun R ↦ pointsAction ρ R) (hφ := hφ) (q := (η : Γ →* Q)) c hδ hstab hH
  have h₃ : IsLocallyConstant c.toSemidirectHom ↔ IsLocallyConstant c := by
    rw [c.isLocallyConstant_toSemidirectHom_iff]
    exact and_iff_left ((IsLocallyConstant.iff_continuous _).2 η.continuous_toFun)
  exact h₁.trans (h₃.symm.trans h₂)

end LocallyCompact

section WeilGroup

variable {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {η : WeilGroup K →* Q}
  (c : CrossedCocycle ((pointsAction ρ k).comp η)) {n : ℕ} {δ : Fin n → WeilGroup K}

/-- **Finite image of inertia.** Let `Spec H` be linearly reductive. Let `δ` be a tuple in the Weil
group such that `c ∘ δ` has a closed orbit, and such that each gauge transformation that fixes the
values of `c` at `δ` fixes `c`. If the value of each invariant at the tuple `(δ, σ)` is constant for
`σ` near `1`, then the lift `γ ↦ (c γ, η γ)` takes finitely many values on the inertia group. -/
theorem finite_range_toSemidirectHom_inertia
    (hδ : HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) hφ (𝟙 _)
      (θ := η.comp (FreeGroup.lift δ)) (c.comap (FreeGroup.lift δ)))
    (hstab : ∀ g : WithConv (H →ₐ[k] k), (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c)
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (h : ∀ f : invariants 𝐏[k, H] (fun R ↦ pointsAction ρ R) hφ (n + 1), ∀ᶠ σ in 𝓝 1,
      evalCocycle (R := .of k k) c (ι 𝐏[k, H] (fun R ↦ pointsAction ρ R) hφ η (Fin.snoc δ σ) f) =
        evalCocycle (R := .of k k) c
          (ι 𝐏[k, H] (fun R ↦ pointsAction ρ R) hφ η (Fin.snoc δ 1) f)) :
    (Set.range fun σ : inertiaSubgroup K ↦ c.toSemidirectHom (inertiaToWeil K σ)).Finite := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  have hker : IsOpen (c.toSemidirectHom.ker : Set (WeilGroup K)) :=
    isOpen_ker_toSemidirectHom (φ := fun R ↦ pointsAction ρ R) (hφ := hφ) (q := η) c hδ hstab hH h
  exact ((c.toSemidirectHom.isLocallyConstant_of_isOpen_ker hker).comp_continuous
    (isOpenEmbedding_inertiaToWeil K).continuous).range_finite

end WeilGroup

end TauCeti.CrossedCocycle

