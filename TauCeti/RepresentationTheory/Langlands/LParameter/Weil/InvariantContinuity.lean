/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Coordinate
public import TauCeti.RepresentationTheory.Langlands.LParameter.Weil.Basic

/-!
# Continuity of a parameter of the Weil group from its invariants

Let `W` be the Weil group of a nonarchimedean local field, and let `η` be a homomorphism from `W` to
a group `Q` that acts on an affine group `G = Spec H` over a topological ring `R`, for instance `R =
ℤ_ℓ`. Let `L` be a field that is an `R`-algebra. There is no topology on `L`. Let `c` be a crossed
cocycle of `W` with values in `G(L)`, for instance the lift of `η` to `G(L) ⋊ Q` that is
reconstructed from the values of invariants. The base change of `G` to `L` has to be linearly
reductive, geometrically reduced and of finite type. If `L` has characteristic zero, then it is
smooth, by `TauCeti.HopfAlgebra.smooth_of_charZero`, and so geometrically reduced.

This file shows that `c` is a condensed family of points if the values of the invariants are
FG-continuous: they lie in a finitely generated `R`-submodule of `L` and are continuous for its
module topology. If `Q` is discrete and `η` is continuous, then `c` is an L-parameter
(`TauCeti.LParameter`) as soon as it is a condensed family of points.

The crossed cocycle has to satisfy a closed orbit condition, because the invariants cannot
distinguish an orbit from the closed orbit in its closure. The condition is that there is a tuple
`δ` in `W` that determines the stabilizer of `c`
(`TauCeti.crossedCocycleFunctor.DeterminesStabilizer`) and such that the values of `c` at `δ` have a
closed orbit. By `TauCeti.crossedCocycleFunctor.exists_finset_determinesStabilizer`, each tuple can
be made longer so that it determines the stabilizer. The invariants are the invariants of the base
change of `G` to `L`, with the action of `Q` of `TauCeti.CommHopfAlgCat.baseChangeAction`.

Only the inertia group needs an argument, by `TauCeti.CrossedCocycle.isCondensedFamily_iff_inertia`.
So it is sufficient that the invariants of the tuples `(δ, σ)` are FG-continuous for `σ` in the
inertia group.

## Main results

* `TauCeti.CrossedCocycle.isCondensedFamily_of_fgContinuous_evalCocycle`: the statement above.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Proposition 11.7.
* G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, arXiv:1609.03491, Proposition 4.7.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.1 and Proposition VIII.3.8.
-/

public section

open CategoryTheory WithConv
open TauCeti.ClassFieldTheory TauCeti.CommHopfAlgCat TauCeti.crossedCocycleFunctor
open TauCeti.InvariantWordAlgebra

universe u v w

namespace TauCeti

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " B "]" => HopfAlgebra.pointsFunctor (R := k) (H := B)

/-- The action of `Q` on the points of `Spec H` is natural in the algebra of values. -/
local notation "natural[" ρ "]" =>
  fun _ _ f q x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) q x

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {L : Type u} [Field L] [Algebra R L]
  {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType L (baseChange (K := L) H)]
  [Algebra.IsGeometricallyReduced L (baseChange (K := L) H)]
  {Q : Type v} [Group Q] {ρ : Q →* Aut H}

/-- **Continuous invariants give a continuous parameter.** Let `G = Spec H` be an affine group over
the topological ring `R` with a linearly reductive and geometrically reduced base change of finite
type to the field `L`. Let `c` be a crossed cocycle of the Weil group with values in `G(L)`, for the
action through a homomorphism `η` to a group `Q`. Let `δ` be a tuple in the Weil group that
determines the stabilizer of `c`, and such that the values of `c` at `δ` have a closed orbit. If the
value of each invariant at the tuple `(δ, σ)` is FG-continuous for `σ` in the inertia group, then
`c` is a condensed family of points. If `Q` is discrete and `η` is continuous, then `c` is an
L-parameter, by `TauCeti.LParameter.mk`. -/
theorem CrossedCocycle.isCondensedFamily_of_fgContinuous_evalCocycle
    {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} L (baseChange (K := L) H))
    {η : WeilGroup K →* Q} (c : CrossedCocycle ((pointsAction ρ L).comp η))
    {n : ℕ} {δ : Fin n → WeilGroup K}
    (hδ : HasClosedGaugeOrbit 𝐏[L, baseChange (K := L) H]
      (fun S ↦ pointsAction (baseChangeAction L ρ) S) natural[baseChangeAction L ρ] (𝟙 _)
      (θ := η.comp (FreeGroup.lift δ))
      ((baseChangeCocycleEquiv L L ρ η c).comap (FreeGroup.lift δ)))
    (hstab : DeterminesStabilizer 𝐏[L, baseChange (K := L) H]
      (fun S ↦ (pointsAction (baseChangeAction L ρ) S).comp η)
      (fun _ _ f _ x ↦ mapValue_pointsAction (baseChangeAction L ρ) (CommAlgCat.Hom.hom f) _ x)
      (baseChangeCocycleEquiv L L ρ η c) (Set.range δ))
    (hinv : ∀ F : invariants 𝐏[L, baseChange (K := L) H]
        (fun S ↦ pointsAction (baseChangeAction L ρ) S) natural[baseChangeAction L ρ] (n + 1),
      FGContinuous R fun σ : inertiaSubgroup K ↦
        evalCocycle (R := .of L L) (baseChangeCocycleEquiv L L ρ η c)
          (ι _ _ natural[baseChangeAction L ρ] η
            (Fin.snoc δ (inertiaToWeil K σ)) F)) :
    IsCondensedFamily c := by
  refine (CrossedCocycle.isCondensedFamily_iff_inertia c).2 fun h ↦ ?_
  obtain ⟨F, hF⟩ := exists_invariants_forall_evalCocycle_eq
    (φ := fun S ↦ pointsAction (baseChangeAction L ρ) S) (hφ := natural[baseChangeAction L ρ])
    (q := η) hH (baseChangeCocycleEquiv L L ρ η c) hδ hstab (1 ⊗ₜ h)
  refine (congrArg (FGContinuous R) (funext fun σ ↦ ?_)).mp (hinv F)
  -- The value at `1 ⊗ h` of the base change of a point is the value of the point at `h`.
  exact (hF _).trans <| (congrArg (fun y : WithConv (baseChange (K := L) H →ₐ[L] L) ↦
    y.ofConv (1 ⊗ₜ h)) (baseChangeCocycleEquiv_apply ρ η c _)).trans <|
      (AlgHom.baseChangePointsMulEquiv_apply_tmul _ 1 h).trans (one_smul L _)

end TauCeti
