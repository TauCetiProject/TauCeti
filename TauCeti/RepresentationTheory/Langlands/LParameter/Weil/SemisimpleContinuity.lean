/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CrossedCocycle.ClosedOrbit
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.RepresentationTheory.Langlands.LParameter.Weil.InvariantContinuity
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.CartanDecomposition
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Continuity of a semisimple parameter of the Weil group from its invariants

Let `W` be the Weil group of a nonarchimedean local field, and let `η` be a homomorphism from `W` to
a finite group `Q` that acts on an affine group `G = Spec H` over a topological ring `R`, for
instance `R = ℤ_ℓ`. Let `L` be an algebraically closed field that is an `R`-algebra, without a
topology. The base change `G_L` of `G` to `L` has to be linearly reductive, geometrically reduced
and of finite type, and a homomorphism `D(X) → G_L` from a diagonalizable group has to have a Cartan
decomposition over valuation rings (`BialgHom.HasCartanDecomposition`). An example of `D(X)` is the
diagonal torus of `GLₙ`.

This file shows that a semisimple crossed cocycle `c` of `W` with values in `G(L)` is a condensed
family of points if the values of the invariants at `c` are FG-continuous on the inertia group. If
`Q` is discrete and `η` is continuous, then `c` is an L-parameter (`TauCeti.LParameter`). So a
semisimple parameter that is reconstructed as an abstract crossed cocycle from continuous
invariants is continuous. The convention is the relatively discrete one: the coordinates of `c` on
the inertia group lie in finitely generated `R`-submodules of `L` and are continuous for the module
topology.

`TauCeti.CrossedCocycle.isCondensedFamily_of_fgContinuous_evalCocycle` proves this for a crossed
cocycle, semisimple or not, together with a tuple in `W` that determines the stabilizer and has
values with a closed orbit. A semisimple crossed cocycle always has such a tuple, by
`TauCeti.CrossedCocycle.IsSemisimple.exists_hasClosedGaugeOrbit_and_determinesStabilizer`, although
`W` is not finitely generated as an abstract group.

If `L` has characteristic zero, then the general linear group satisfies all the conditions, for each
action of `Q`. For the other groups whose base change to `L` is of finite type, there are two
conditions to verify in characteristic zero: the linear reductivity and the Cartan decomposition.

## Main results

* `TauCeti.CrossedCocycle.IsSemisimple.isCondensedFamily_of_fgContinuous_evalCocycle`: the statement
  for a group `G` such that a homomorphism `D(X) → G_L` has a Cartan decomposition.
* `TauCeti.CrossedCocycle.IsSemisimple.isCondensedFamily_of_fgContinuous_evalCocycle_generalLinear`:
  the statement for `GLₙ` in characteristic zero.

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
open TauCeti.ClassFieldTheory TauCeti.CommHopfAlgCat TauCeti.InvariantWordAlgebra

universe u w x

namespace TauCeti

/-- The functor of points of the affine group `Spec B`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " B "]" => HopfAlgebra.pointsFunctor (R := k) (H := B)

/-- The action of `Q` on the points of `Spec H` is natural in the algebra of values. -/
local notation "natural[" ρ "]" =>
  fun _ _ f q x ↦ mapValue_pointsAction ρ (CommAlgCat.Hom.hom f) q x

namespace CrossedCocycle.IsSemisimple

variable {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Q : Type u} [Group Q] [Finite Q] {η : WeilGroup K →* Q}
  {L : Type u} [Field L] [IsAlgClosed L]

/-- **Continuous invariants give a continuous semisimple parameter.** Let `G = Spec H` be an affine
group over the topological ring `R`, with an action of a finite group `Q`, and let `L` be an
algebraically closed field over `R`. Let the base change of `G` to `L` be linearly reductive,
geometrically reduced and of finite type, and let `D(X) → G_L` have a Cartan decomposition.

Let `c` be a semisimple crossed cocycle of the Weil group with values in `G(L)`. If, for each tuple
`δ` in the Weil group, the value of each invariant at the tuple `(δ, σ)` is FG-continuous for `σ` in
the inertia group, then `c` is a condensed family of points. If `Q` is discrete and `η` is
continuous, then `c` is an L-parameter, by `TauCeti.LParameter.mk`. -/
theorem isCondensedFamily_of_fgContinuous_evalCocycle
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Algebra R L]
    {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType L (baseChange (K := L) H)]
    [Algebra.IsGeometricallyReduced L (baseChange (K := L) H)] {ρ : Q →* Aut H}
    {X : Type x} [CommGroup X] {π : baseChange (K := L) H →ₐc[L] MonoidAlgebra L X}
    (hπ : π.HasCartanDecomposition)
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} L (baseChange (K := L) H))
    {c : CrossedCocycle ((pointsAction ρ L).comp η)}
    (hc : (baseChangeCocycleEquiv L L ρ η c).IsSemisimple)
    (hinv : ∀ (n : ℕ) (δ : Fin n → WeilGroup K) (F : invariants 𝐏[L, baseChange (K := L) H]
        (fun S ↦ pointsAction (baseChangeAction L ρ) S) natural[baseChangeAction L ρ] (n + 1)),
      FGContinuous R fun σ : inertiaSubgroup K ↦
        evalCocycle (R := .of L L) (baseChangeCocycleEquiv L L ρ η c)
          (ι _ _ natural[baseChangeAction L ρ] η (Fin.snoc δ (inertiaToWeil K σ)) F)) :
    IsCondensedFamily c :=
  let ⟨n, δ, hδ, hstab⟩ := hc.exists_hasClosedGaugeOrbit_and_determinesStabilizer hπ
  c.isCondensedFamily_of_fgContinuous_evalCocycle hH hδ hstab (hinv n δ)

/-- **Continuous invariants give a continuous semisimple parameter of `GLₙ`.** Let a finite group
`Q` act on `GLₙ` over the topological ring `R` by any automorphisms of the algebraic group, and let
`L` be an algebraically closed field of characteristic zero over `R`. Let `c` be a semisimple
crossed cocycle of the Weil group with values in `GLₙ(L)`. If, for each tuple `δ` in the Weil group,
the value of each invariant at the tuple `(δ, σ)` is FG-continuous for `σ` in the inertia group,
then `c` is a condensed family of points. -/
theorem isCondensedFamily_of_fgContinuous_evalCocycle_generalLinear [CharZero L]
    {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Algebra R L] {m : ℕ}
    {ρ : Q →* Aut (GeneralLinear.coordinateHopfAlgebra R m)}
    {c : CrossedCocycle ((pointsAction ρ L).comp η)}
    (hc : (baseChangeCocycleEquiv L L ρ η c).IsSemisimple)
    (hinv : ∀ (n : ℕ) (δ : Fin n → WeilGroup K)
        (F : invariants 𝐏[L, baseChange (K := L) (GeneralLinear.coordinateHopfAlgebra R m)]
          (fun S ↦ pointsAction (baseChangeAction L ρ) S) natural[baseChangeAction L ρ] (n + 1)),
      FGContinuous R fun σ : inertiaSubgroup K ↦
        evalCocycle (R := .of L L) (baseChangeCocycleEquiv L L ρ η c)
          (ι _ _ natural[baseChangeAction L ρ] η (Fin.snoc δ (inertiaToWeil K σ)) F)) :
    IsCondensedFamily c := by
  let e := GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv R L m
  have : Algebra.FiniteType L (baseChange (K := L) (GeneralLinear.coordinateHopfAlgebra R m)) :=
    .equiv inferInstance e.symm.toAlgEquiv
  have : IsReduced (baseChange (K := L) (GeneralLinear.coordinateHopfAlgebra R m)) :=
    HopfAlgebra.isReduced_of_charZero L _
  exact hc.isCondensedFamily_of_fgContinuous_evalCocycle
    ((GeneralLinear.hasCartanDecomposition_diagonalTorusCoordinateMap L m).comp_bialgEquiv e)
    ((Coalgebra.isLinearlyReductive_iff_of_coalgEquiv L e.toCoalgEquiv).mpr
      (GeneralLinear.isLinearlyReductive_coordinateHopfAlgebra L m)) hinv

end CrossedCocycle.IsSemisimple

end TauCeti
