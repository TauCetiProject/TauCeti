/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.QuasiSplitUnitary
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unitary
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
import TauCeti.RepresentationTheory.Langlands.LGroup.InnerTwist

/-!
# The L-group of a unitary group

Let `k` be a perfect field, `ε` a continuous sign of its absolute Galois group, and `U` the
quasi-split unitary group in `n + 1` variables for `ε`
(`TauCeti.GeneralLinear.quasiSplitUnitary`). Let `W` be a group with a topology and with a
homomorphism `φ` to the absolute Galois group, for example the Weil group, and let `K` be a
commutative topological ring. This file shows that the L-group of `U` with coefficients in `K`, and
that of every inner twist of `U`, is the semidirect product `GL_{n+1}(K) ⋊ W`. Here `w` acts by
`g ↦ Q (g⁻¹)ᵀ Q⁻¹` if `ε (φ w) = -1`, where `Q` is the antidiagonal matrix with entries
`1, -1, 1, …` from the top row, and trivially if `ε (φ w) = 1`. The case of the group `U` itself is
that of the identity.

The L-group is formed with an arbitrary absolute root datum of the group, an arbitrary pinned dual
group over a field `R` of characteristic zero such that `K` is an `R`-algebra, and an arbitrary lift
of the dual Galois action.

## Main results

* `TauCeti.Langlands.LGroup.exists_continuousMulEquiv_unitary_of_isInnerTwist`: the L-group of an
  inner twist of the quasi-split unitary group.

## References

* A. Borel, *Automorphic L-functions*, §2.
* B. Conrad, *Reductive Group Schemes* (2014), Example 7.1.10.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.GaloisPoints TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [Field k] [PerfectField k] {n : ℕ}
  {ε : Field.absoluteGaloisGroup k →ₜ* ℤˣ} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {R : Type u} [Field R] [CharZero R] {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.Smooth R H] {p : Pinning R H (n + 1)} {W : Type*} [Group W]
  {φ : W →* Field.absoluteGaloisGroup k}

/-- **The L-group of an inner twist `G` of the quasi-split unitary group in `n + 1` variables is
`GL_{n+1}(K) ⋊ W`**, for a commutative topological ring `K` which is an algebra over the base field
`R` of the dual group, and a group `W` with a topology and a homomorphism `φ` to the absolute Galois
group, for example the Weil group. Here `w` acts through the sign `ε (φ w)` and the graph
automorphism. The isomorphism is `(g, w) ↦ (e⁻¹(g), w)` for an isomorphism `e` of the coordinate
Hopf algebras of the dual group and of `GL_{n+1}`. It is the pinned isomorphism over the canonical
equivalence of the dual based root data, where `GL_{n+1}` is pinned as its own dual group. The
equivalence is that from the absolute root datum of the unitary group with a splitting field `E₁` of
its torus. -/
theorem exists_continuousMulEquiv_unitary_of_isInnerTwist
    {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    {ψ : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k)
        (GeneralLinear.quasiSplitUnitary k n ε).obj}
    (hψ : IsInnerTwist ψ) (E₁ : FiniteGaloisIntermediateField k (AlgebraicClosure k))
    (hE₁ : splitTorusCommHopfAlgProperty E₁ (FiniteTypeCommHopfAlgCat.baseChange (K := E₁)
      (FiniteTypeCommHopfAlgCat.quotient (GeneralLinear.quasiSplitUnitary k n ε)
        (GeneralLinear.quasiSplitUnitaryTorus k n ε)))) {D : AbsoluteRootData G ι X Y}
    {N : p.torus.RootModel p.borel D.base.flip}
    (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp φ))
    (K : Type*) [CommRing K] [Algebra R K] [TopologicalSpace K] [IsTopologicalRing K]
    [TopologicalSpace W] :
    ∃ (e : H ≅ GeneralLinear.coordinateHopfAlgebra R (n + 1))
      (E : LGroup L.coordinate K ≃ₜ* Matrix.GeneralLinearGroup (Fin (n + 1)) K
        ⋊[(typeAGraphMulAut n K).comp ((ε : Field.absoluteGaloisGroup k →* ℤˣ).comp φ)] W),
      N.IsPinnedIso (GeneralLinear.dualRootModel R n)
          ((GeneralLinear.quasiSplitUnitaryAbsoluteRootData k n ε E₁ hE₁).comparison D ψ).flip e ∧
        ∀ x, E x =
          ⟨GeneralLinear.pointsMulEquiv (n + 1) (BialgHom.mapDomain e.inv.hom x.left),
            x.right⟩ := by
  let D₀ := GeneralLinear.quasiSplitUnitaryAbsoluteRootData k n ε E₁ hE₁
  let η : W →* ℤˣ := (ε : Field.absoluteGaloisGroup k →* ℤˣ).comp φ
  -- The root datum and the base of `D₀` are the diagonal ones by definition. The type `RootModel`
  -- depends on them, so `base_quasiSplitUnitaryAbsoluteRootData` cannot be rewritten in it.
  let N₀ : (GeneralLinear.standardPinning R n).torus.RootModel
      (GeneralLinear.standardPinning R n).borel D₀.base.flip := GeneralLinear.dualRootModel R n
  have h₀ : (GeneralLinear.diagonalRootBase.{u} n).dualGaloisAction
      ((GeneralLinear.diagonalRootBase.{u} n).oppositionAction.comp η) =
        (D₀.base.dualGaloisAction D₀.basedGaloisAction).comp φ :=
    ((GeneralLinear.diagonalRootBase.{u} n).dualGaloisAction_comp
      ((GeneralLinear.diagonalRootBase.{u} n).oppositionAction.comp
        (ε : Field.absoluteGaloisGroup k →* ℤˣ)) φ).trans <|
      congrArg (fun a ↦ ((GeneralLinear.diagonalRootBase.{u} n).dualGaloisAction a).comp φ)
        (GeneralLinear.basedGaloisAction_quasiSplitUnitaryAbsoluteRootData k n ε E₁ hE₁).symm
  obtain ⟨L₀, hL₀⟩ :
      ∃ L₀ : N₀.PinnedAction ((D₀.base.dualGaloisAction D₀.basedGaloisAction).comp φ),
      L₀.coordinate = (GeneralLinear.typeAGraphAction R n).comp η :=
    h₀ ▸ ⟨GeneralLinear.unitaryDualPinnedAction R n η,
      GeneralLinear.unitaryDualPinnedAction_coordinate R n η⟩
  obtain ⟨e, he, E, -, hE⟩ := exists_continuousMulEquiv_of_isInnerTwist hψ.symm L L₀ K
  rw [← D₀.symm_comparison D, RootPairing.Equiv.flip_symm, RootPairing.Equiv.symm_symm] at he
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : LGroup L₀.coordinate K ≃ₜ*
      Matrix.GeneralLinearGroup (Fin (n + 1)) K ⋊[(typeAGraphMulAut n K).comp η] W,
        ∀ x, E₀ x = ⟨GeneralLinear.pointsMulEquiv (n + 1) x.left, x.right⟩ := by
    rw [hL₀]
    exact ⟨unitaryContinuousMulEquiv R n η K, fun x ↦ by ext1 <;> simp⟩
  exact ⟨e, E.trans E₀, he, fun x ↦ by rw [ContinuousMulEquiv.trans_apply, hE, hE₀]⟩

end TauCeti.Langlands.LGroup
