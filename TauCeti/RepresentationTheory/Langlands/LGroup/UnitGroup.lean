/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.AbsoluteRootData
public import TauCeti.RepresentationTheory.Langlands.LGroup.ChangeOfPinning
public import TauCeti.RepresentationTheory.Langlands.LGroup.GeneralLinear
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Pinning.RootModel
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

/-- **The L-group of an inner twist of `GL_{n+1}` is `GL_{n+1}(K) × W`.** The isomorphism is
`(g, w) ↦ (e(g), w)` for an isomorphism `e` of affine groups from the dual group to `GL_{n+1}`. -/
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
      ∀ x, E x = (GeneralLinear.pointsMulEquiv (n + 1) (BialgHom.mapDomain e.inv.hom x.left),
        x.right) := by
  let D₀ := GeneralLinear.absoluteRootData k n
  let N₀ : (GeneralLinear.standardPinning R n).torus.RootModel
      (GeneralLinear.standardPinning R n).borel D₀.base.flip := GeneralLinear.dualRootModel R n
  have h₀ : (D₀.base.dualGaloisAction D₀.basedGaloisAction).comp φ = 1 := by
    rw [D₀.basedGaloisAction_eq_one_iff.mpr (GeneralLinear.galoisAction_absoluteRootData k n),
      RootPairing.Base.dualGaloisAction_one, MonoidHom.one_comp]
  obtain ⟨e, E, -, hE⟩ := exists_continuousMulEquiv_of_isInnerTwist hψ (N₀.trivialLift h₀) L K
  have hE' (x : LGroup L.coordinate K) :
      E.symm x = ⟨BialgHom.mapDomain e.hom.hom x.left, x.right⟩ := by
    rw [ContinuousMulEquiv.symm_apply_eq, hE]
    refine SemidirectProduct.ext ?_ rfl
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp,
      e.inv_hom_id]
    simp
  exact ⟨e.symm, E.symm.trans (generalLinearContinuousMulEquiv (N₀.trivialLift_coordinate h₀) K),
    fun x ↦ by simp [hE']⟩

/-- **The L-group of the unit group of a central simple algebra `A` of degree `n + 1` is
`GL_{n+1}(K) × W`**, which is the L-group of `GL_{n+1}`. The isomorphism is `(g, w) ↦ (e(g), w)` for
an isomorphism `e` of affine groups from the dual group to `GL_{n+1}`. -/
theorem exists_continuousMulEquiv_generalLinear_of_deg_eq {A : Type u} [Ring A] [Algebra k A]
    [Module.Finite k A] [Algebra.IsCentral k A] [IsSimpleRing A] (hn : Algebra.deg k A = n + 1)
    {D : AbsoluteRootData (.of k (UnitGroup.coordinateHopfAlgebra k A)) ι X Y}
    {N : p.torus.RootModel p.borel D.base.flip}
    (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp φ))
    (K : Type*) [CommRing K] [Algebra R K] [TopologicalSpace K] [IsTopologicalRing K]
    [TopologicalSpace W] :
    ∃ (e : H ≅ GeneralLinear.coordinateHopfAlgebra R (n + 1))
      (E : LGroup L.coordinate K ≃ₜ* Matrix.GeneralLinearGroup (Fin (n + 1)) K × W),
      ∀ x, E x = (GeneralLinear.pointsMulEquiv (n + 1) (BialgHom.mapDomain e.inv.hom x.left),
        x.right) :=
  let ⟨_, hψ⟩ := UnitGroup.exists_isInnerTwist_generalLinear hn
  exists_continuousMulEquiv_generalLinear_of_isInnerTwist hψ L K

end TauCeti.Langlands.LGroup
