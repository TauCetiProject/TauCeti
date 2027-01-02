/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.QuasiSplitUnitary
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unitary
import TauCeti.RepresentationTheory.Langlands.LGroup.ChangeOfPinning
import TauCeti.RepresentationTheory.Langlands.LGroup.InnerTwist

/-!
# The L-group of a unitary group

Let `k` be a field and `ε` a sign of its absolute Galois group. Let `G` be a form of `GL_{n+1}`
whose cocycle is, up to inner automorphisms, the action through `ε` and the graph automorphism. If
`k` is perfect and `ε` is continuous, these forms are the inner twists of the quasi-split unitary
group `U` in `n + 1` variables for `ε` (`TauCeti.GeneralLinear.quasiSplitUnitary`), which include
`U` itself. Let `W` be a group with a topology and with a homomorphism `φ` to the absolute Galois
group, for example the Weil group, and let `K` be a commutative topological ring. This file shows
that the L-group of `G` with coefficients in `K` is the semidirect product `GL_{n+1}(K) ⋊ W`. Here
`w` acts by `g ↦ Q (g⁻¹)ᵀ Q⁻¹` if `ε (φ w) = -1`, where `Q` is the antidiagonal matrix with entries
`1, -1, 1, …` from the top row, and trivially if `ε (φ w) = 1`.

The L-group is formed with an arbitrary absolute root datum of the group, an arbitrary pinned dual
group over a field `R` of characteristic zero such that `K` is an `R`-algebra, and an arbitrary lift
of the dual Galois action.

## Main results

* `TauCeti.Langlands.LGroup.exists_continuousMulEquiv_unitary`: the L-group of a form of `GL_{n+1}`
  whose cocycle is this action up to inner automorphisms.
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

variable {k : Type u} [Field k] {n : ℕ} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {R : Type u} [Field R] [CharZero R] {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.Smooth R H] {p : Pinning R H (n + 1)} {W : Type*} [Group W]
  {φ : W →* Field.absoluteGaloisGroup k} {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {D : AbsoluteRootData G ι X Y} {N : p.torus.RootModel p.borel D.base.flip}

/-- **The L-group of a unitary group in `n + 1` variables is `GL_{n+1}(K) ⋊ W`**, for a commutative
topological ring `K` which is an algebra over the base field `R` of the dual group, and a group `W`
with a topology and a homomorphism `φ` to the absolute Galois group, for example the Weil group.
Here the unitary group `G` is a form of `GL_{n+1}` whose cocycle is, up to inner automorphisms, the
action through a sign `ε` and the graph automorphism, and `w` acts through the sign `ε (φ w)` and
the graph automorphism. The isomorphism is `(g, w) ↦ (e⁻¹(g), w)` for an isomorphism `e` of the
coordinate Hopf algebras of the dual group and of `GL_{n+1}`. It is the pinned isomorphism over the
canonical equivalence of the dual based root data, where `GL_{n+1}` is pinned as its own dual
group. -/
theorem exists_continuousMulEquiv_unitary {ε : Field.absoluteGaloisGroup k →* ℤˣ}
    {ψ : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k)
        (GeneralLinear.coordinateHopfAlgebra k (n + 1))}
    (hψ : ∀ σ, ψ.formCocycle (Field.absoluteGaloisGroup.toAlgEquiv σ) *
      (CommHopfAlgCat.baseChangeAction (AlgebraicClosure k)
        ((GeneralLinear.typeAGraphAction k n).comp ε) σ)⁻¹ ∈
          (CommHopfAlgCat.baseChange (K := AlgebraicClosure k)
            (GeneralLinear.coordinateHopfAlgebra k (n + 1))).innerAut.range)
    (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp φ))
    (K : Type*) [CommRing K] [Algebra R K] [TopologicalSpace K] [IsTopologicalRing K]
    [TopologicalSpace W] :
    ∃ (e : H ≅ GeneralLinear.coordinateHopfAlgebra R (n + 1))
      (E : LGroup L.coordinate K ≃ₜ* Matrix.GeneralLinearGroup (Fin (n + 1)) K
        ⋊[(typeAGraphMulAut n K).comp (ε.comp φ)] W),
      N.IsPinnedIso (GeneralLinear.dualRootModel R n)
          ((GeneralLinear.absoluteRootData k n).comparison D ψ).flip e ∧
        ∀ x, E x =
          ⟨GeneralLinear.pointsMulEquiv (n + 1) (BialgHom.mapDomain e.inv.hom x.left),
            x.right⟩ := by
  let D₀ := GeneralLinear.absoluteRootData k n
  let a := (GeneralLinear.diagonalRootBase.{u} n).oppositionAction.comp ε
  -- The root datum and the base of `D₀` are the diagonal ones by definition. The types of the root
  -- models and of the Galois actions depend on them, so these equations cannot be rewritten.
  let N₀ : (GeneralLinear.standardPinning R n).torus.RootModel
      (GeneralLinear.standardPinning R n).borel D₀.base.flip := GeneralLinear.dualRootModel R n
  let a₀ : Field.absoluteGaloisGroup k →* D₀.base.basedAut := a
  have h₀ (σ) : (D₀.comparison D ψ).autCongr (a₀ σ : D₀.rootDatum.Aut) = D.galoisAction σ :=
    AbsoluteRootData.autCongr_comparison_ofSplit
      (H := FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k (n + 1)))
      (φ := (GeneralLinear.diagonalRootBase.{u} n).basedAut.subtype.comp a) _
      (GeneralLinear.splitMaximalTorus k (n + 1)) _ _ _ _ ψ
      (fun σ ↦ GeneralLinear.splitMaximalTorus_coordinateMap_comp_typeAGraphAction k n (ε σ)) D
      (hψ σ) (a σ).property
  obtain ⟨e, he, -⟩ := existsUnique_isPinnedIso_comparison N N₀ ψ.symm
  have ha (w) := D.base.coe_dualGaloisAction_of_autCongr D.basedGaloisAction
    (D.comparison D₀ ψ.symm) (a' := a₀) (g := φ w) <| by
      rw [D.coe_basedGaloisAction_apply, ← h₀, ← D₀.symm_comparison D,
        ← RootPairing.Equiv.autCongr_symm, MulEquiv.symm_apply_apply]
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : N₀.PinnedAction ((D₀.base.dualGaloisAction a₀).comp φ),
      L₀.coordinate = (GeneralLinear.typeAGraphAction R n).comp (ε.comp φ) :=
    (GeneralLinear.diagonalRootBase.{u} n).dualGaloisAction_comp a φ ▸
      ⟨GeneralLinear.unitaryDualPinnedAction R n (ε.comp φ),
        GeneralLinear.unitaryDualPinnedAction_coordinate R n (ε.comp φ)⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : LGroup L₀.coordinate K ≃ₜ*
      Matrix.GeneralLinearGroup (Fin (n + 1)) K ⋊[(typeAGraphMulAut n K).comp (ε.comp φ)] W,
        ∀ x, E₀ x = ⟨GeneralLinear.pointsMulEquiv (n + 1) x.left, x.right⟩ := by
    rw [hL₀]
    exact ⟨unitaryContinuousMulEquiv R n (ε.comp φ) K, fun x ↦ by ext1 <;> simp⟩
  refine ⟨e, (changeOfPinningContinuousMulEquiv K he L L₀ ha).trans E₀, ?_, fun x ↦ ?_⟩
  · rwa [← D₀.symm_comparison D, RootPairing.Equiv.flip_symm, RootPairing.Equiv.symm_symm] at he
  · rw [ContinuousMulEquiv.trans_apply, hE₀, changeOfPinningContinuousMulEquiv_apply,
      changeOfPinning_left, changeOfPinning_right]

/-- **The L-group of an inner twist `G` of the quasi-split unitary group in `n + 1` variables is
`GL_{n+1}(K) ⋊ W`**, where `w` acts through the sign `ε (φ w)` and the graph automorphism. This is
`TauCeti.Langlands.LGroup.exists_continuousMulEquiv_unitary` for the isomorphism of `G` with
`GL_{n+1}` over the algebraic closure which the inner twist gives. -/
theorem exists_continuousMulEquiv_unitary_of_isInnerTwist [PerfectField k]
    {ε : Field.absoluteGaloisGroup k →ₜ* ℤˣ}
    {ψ : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k)
        (GeneralLinear.quasiSplitUnitary k n ε).obj}
    (hψ : IsInnerTwist ψ)
    (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp φ))
    (K : Type*) [CommRing K] [Algebra R K] [TopologicalSpace K] [IsTopologicalRing K]
    [TopologicalSpace W] :
    ∃ (e : H ≅ GeneralLinear.coordinateHopfAlgebra R (n + 1))
      (E : LGroup L.coordinate K ≃ₜ* Matrix.GeneralLinearGroup (Fin (n + 1)) K
        ⋊[(typeAGraphMulAut n K).comp ((ε : Field.absoluteGaloisGroup k →* ℤˣ).comp φ)] W),
      N.IsPinnedIso (GeneralLinear.dualRootModel R n)
          ((GeneralLinear.absoluteRootData k n).comparison D
            (ψ ≪≫ GeneralLinear.quasiSplitUnitaryIso k n ε)).flip e ∧
        ∀ x, E x =
          ⟨GeneralLinear.pointsMulEquiv (n + 1) (BialgHom.mapDomain e.inv.hom x.left),
            x.right⟩ := by
  refine exists_continuousMulEquiv_unitary (fun σ ↦ ?_) L K
  rw [← GeneralLinear.formCocycle_quasiSplitUnitaryIso]
  refine isInnerTwist_trans_symm_iff.mp ?_ _
  rwa [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

end TauCeti.Langlands.LGroup
