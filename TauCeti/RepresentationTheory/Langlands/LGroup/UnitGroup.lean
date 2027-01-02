/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.AbsoluteRootData
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.RootModel
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.InnerForm
public import TauCeti.RepresentationTheory.Langlands.LGroup.GeneralLinear
import TauCeti.RepresentationTheory.Langlands.LGroup.InnerTwist

/-!
# The L-group of the unit group of a central simple algebra

Let `A` be a central simple algebra of degree `n` over a field `k`. Its unit group `GL₁(A)` is an
inner twist of `GLₙ`, so it has the same L-group, which is `GLₙ(K) × W`. For example the unit group
of a quaternion algebra has the L-group of `GL₂`. So an L-parameter of `GL₁(A)` is an L-parameter of
`GLₙ`. This is the L-group side of the correspondence of Jacquet and Langlands.

The L-group of `GL₁(A)` is formed with an arbitrary absolute root datum of `GL₁(A)`, an arbitrary
pinned dual group over a field `R` of characteristic zero, and an arbitrary lift of the dual Galois
action.

## Main results

* `TauCeti.Langlands.LGroup.exists_continuousMulEquiv_generalLinear_of_isInnerTwist`: the L-group of
  an inner twist of `GLₙ` is `GLₙ(K) × W`.
* `TauCeti.Langlands.LGroup.exists_continuousMulEquiv_generalLinear_of_deg_eq`: the case of the unit
  group of a central simple algebra.

## References

* A. Borel, *Automorphic L-functions*, §2.
* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, §§14–16.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.GaloisPoints TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [Field k] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {n : ℕ}
  {R : Type u} [Field R] [CharZero R] {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.Smooth R H] {p : Pinning R H (n + 1)} {W : Type*} [Group W]
  {φ : W →* Field.absoluteGaloisGroup k}

/-- **The L-group of an inner twist `G` of `GL_{n+1}` is `GL_{n+1}(K) × W`.** The isomorphism is
`(g, w) ↦ (e⁻¹(g), w)` for an isomorphism `e` of the coordinate Hopf algebras of the dual group and
of `GL_{n+1}`. It is the pinned isomorphism over the canonical equivalence of the dual based root
data, where `GL_{n+1}` is pinned as its own dual group. -/
theorem exists_continuousMulEquiv_generalLinear_of_isInnerTwist
    {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    {ψ : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k)
        (GeneralLinear.coordinateHopfAlgebra k (n + 1))}
    (hψ : IsInnerTwist ψ) {D : AbsoluteRootData G ι X Y}
    {N : p.torus.RootModel p.borel D.base.flip}
    (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp φ))
    (K : Type*) [CommRing K] [Algebra R K] [TopologicalSpace K] [IsTopologicalRing K]
    [TopologicalSpace W] :
    ∃ (e : H ≅ GeneralLinear.coordinateHopfAlgebra R (n + 1))
      (E : LGroup L.coordinate K ≃ₜ* Matrix.GeneralLinearGroup (Fin (n + 1)) K × W),
      N.IsPinnedIso (GeneralLinear.dualRootModel R n)
          ((GeneralLinear.absoluteRootData k n).comparison D ψ).flip e ∧
        ∀ x, E x = (GeneralLinear.pointsMulEquiv (n + 1) (BialgHom.mapDomain e.inv.hom x.left),
          x.right) := by
  let D₀ := GeneralLinear.absoluteRootData k n
  -- The root datum and the base of `absoluteRootData k n` are the diagonal ones by definition. The
  -- type `RootModel` depends on them, so `base_absoluteRootData` cannot be rewritten in it.
  let N₀ : (GeneralLinear.standardPinning R n).torus.RootModel
      (GeneralLinear.standardPinning R n).borel D₀.base.flip := GeneralLinear.dualRootModel R n
  have h₀ : (D₀.base.dualGaloisAction D₀.basedGaloisAction).comp φ = 1 := by
    rw [D₀.basedGaloisAction_eq_one_iff.mpr (GeneralLinear.galoisAction_absoluteRootData k n),
      RootPairing.Base.dualGaloisAction_one, MonoidHom.one_comp]
  obtain ⟨e, he, E, -, hE⟩ :=
    exists_continuousMulEquiv_of_isInnerTwist hψ.symm L (N₀.trivialLift h₀) K
  rw [← D₀.symm_comparison D, RootPairing.Equiv.flip_symm, RootPairing.Equiv.symm_symm] at he
  exact ⟨e, E.trans (generalLinearContinuousMulEquiv (N₀.trivialLift_coordinate h₀) K), he,
    fun x ↦ by simp [hE]⟩

/-- **The L-group of the unit group of a central simple algebra `A` of degree `n + 1` is
`GL_{n+1}(K) × W`**, which is the L-group of `GL_{n+1}`. The isomorphism is `(g, w) ↦ (e⁻¹(g), w)`
for an isomorphism `e` of the coordinate Hopf algebras of the dual group and of `GL_{n+1}`. It is
the pinned isomorphism over the canonical equivalence of the dual based root data through an inner
twist `ψ` between the unit group and `GL_{n+1}`. -/
theorem exists_continuousMulEquiv_generalLinear_of_deg_eq {A : Type u} [Ring A] [Algebra k A]
    [Module.Finite k A] [Algebra.IsCentral k A] [IsSimpleRing A] (hn : Algebra.deg k A = n + 1)
    {D : AbsoluteRootData (.of k (UnitGroup.coordinateHopfAlgebra k A)) ι X Y}
    {N : p.torus.RootModel p.borel D.base.flip}
    (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp φ))
    (K : Type*) [CommRing K] [Algebra R K] [TopologicalSpace K] [IsTopologicalRing K]
    [TopologicalSpace W] :
    ∃ (ψ : CommHopfAlgCat.baseChange (K := AlgebraicClosure k)
          (UnitGroup.coordinateHopfAlgebra k A) ≅
        CommHopfAlgCat.baseChange (K := AlgebraicClosure k)
          (GeneralLinear.coordinateHopfAlgebra k (n + 1)))
      (e : H ≅ GeneralLinear.coordinateHopfAlgebra R (n + 1))
      (E : LGroup L.coordinate K ≃ₜ* Matrix.GeneralLinearGroup (Fin (n + 1)) K × W),
      IsInnerTwist ψ ∧
        N.IsPinnedIso (GeneralLinear.dualRootModel R n)
          ((GeneralLinear.absoluteRootData k n).comparison D ψ).flip e ∧
        ∀ x, E x = (GeneralLinear.pointsMulEquiv (n + 1) (BialgHom.mapDomain e.inv.hom x.left),
          x.right) :=
  let ⟨ψ, hψ⟩ := UnitGroup.exists_isInnerTwist_generalLinear hn
  let ⟨e, E, h⟩ := exists_continuousMulEquiv_generalLinear_of_isInnerTwist hψ L K
  ⟨ψ, e, E, hψ, h⟩

end TauCeti.Langlands.LGroup
