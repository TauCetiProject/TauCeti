/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.LocallyConstant
public import TauCeti.RepresentationTheory.Langlands.LParameter.Weil.Basic

/-!
# The image of inertia and the values of invariants

Let `G = Spec H` be a linearly reductive affine group of finite type over an algebraically closed
field `k`. Let a group `Q` act on `G`, and let `η` be a homomorphism from the Weil group of a local
field to `Q`. Let `c` be a crossed cocycle of the Weil group with values in `G(k)`. This file shows
that the values of the invariants control the image of the inertia group.

The crossed cocycle has to satisfy a closed orbit condition, because invariants cannot distinguish a
nonclosed orbit from the closed orbit in its closure. The condition is that there is a tuple `δ` in
the Weil group such that `c ∘ δ` has a closed orbit, and such that each gauge transformation that
fixes the values of `c` at `δ` fixes `c`. Then the lift `γ ↦ (c γ, η γ)` has an open kernel if the
invariants of `(δ, σ)` are constant for `σ` near `1`. The inertia group is compact, so the lift
takes finitely many values on it. The continuity of `η` is not a hypothesis, because the invariants
also see the image in `Q`.

## Main results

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
open TauCeti.CommHopfAlgCat (pointsAction mapValue_pointsAction)
open TauCeti.ClassFieldTheory
open TauCeti.InvariantWordAlgebra TauCeti.crossedCocycleFunctor

universe u v w

namespace TauCeti.CrossedCocycle

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

/-- The action of `Q` on the points of `Spec H` is natural in the algebra of values. -/
local notation "natural[" ρ "]" =>
  fun _ _ f q x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) q x

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {Q : Type v} [Group Q] {ρ : Q →* Aut H}
variable {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {η : WeilGroup K →* Q}
  (c : CrossedCocycle ((pointsAction ρ k).comp η)) {n : ℕ} {δ : Fin n → WeilGroup K}

/-- **Finite image of inertia.** Let `Spec H` be linearly reductive and of finite type. Let `δ` be
a tuple in the Weil group such that `c ∘ δ` has a closed orbit, and such that each gauge
transformation that fixes the values of `c` at `δ` fixes `c`. If the value of each invariant at the
tuple `(δ, σ)` is constant for `σ` near `1`, then the lift `γ ↦ (c γ, η γ)` takes finitely many
values on the inertia group. -/
theorem finite_range_toSemidirectHom_inertia
    (hδ : HasClosedGaugeOrbit 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (𝟙 _)
      (θ := η.comp (FreeGroup.lift δ)) (c.comap (FreeGroup.lift δ)))
    (hstab : ∀ g : WithConv (H →ₐ[k] k), (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c)
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (h : ∀ f : invariants 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] (n + 1), ∀ᶠ σ in 𝓝 1,
      evalCocycle (R := .of k k) c
          (ι 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] η (Fin.snoc δ σ) f) =
        evalCocycle (R := .of k k) c
          (ι 𝐏[k, H] (fun R ↦ pointsAction ρ R) natural[ρ] η (Fin.snoc δ 1) f)) :
    (Set.range fun σ : inertiaSubgroup K ↦ c.toSemidirectHom (inertiaToWeil K σ)).Finite := by
  have hker : IsOpen (c.toSemidirectHom.ker : Set (WeilGroup K)) :=
    isOpen_ker_toSemidirectHom (φ := fun R ↦ pointsAction ρ R) (hφ := natural[ρ]) (q := η) c hδ
      hstab hH h
  simpa only [ker_weilDegree, ← range_inertiaToWeil, MonoidHom.coe_range, Set.range_comp'] using
    finite_image_ker_weilDegree c.toSemidirectHom hker

end TauCeti.CrossedCocycle
