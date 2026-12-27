/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RelativePosition.GaloisFixed
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Unramified
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.ZariskiDense

/-!
# Galois-fixed points of Schubert cells of the `B_dR⁺`-Grassmannian

Let `ℚ_p^{ur}` be the maximal unramified extension of `ℚ_p` inside `PadicAlgCl p`, `M` a finite
extension of `ℚ_p^{ur}`, and `G_M = Gal(PadicAlgCl p / M)`. Let `L` be the completion of `M`, that
is the field of `G_M`-invariants of `ℂ_p`, embedded in `B_dR⁺` as the ring of `G_M`-invariants. Let
`G` be a connected affine group of finite type over `L`, for example a reductive group, and `μ` a
cocharacter of `G`.

The points of the `B_dR⁺`-Grassmannian of `G` over `ℂ_p` are the cosets `G(B_dR) / G(B_dR⁺)`, and
the Schubert cell of `μ` consists of the cosets in `G(B_dR⁺) μ(ξ) G(B_dR⁺)`, for a uniformizer `ξ`
of `B_dR⁺`. We prove that the `G_M`-fixed points of the cell are classified by the parabolic
subgroup `P_G(-μ)` of the `p` for which `lim_{t → 0} μ(t)⁻¹ p μ(t)` exists: sending `g` to the coset
of `g μ(ξ)` is a bijection

`G(L) / P_G(-μ)(L) ≃ (G(B_dR⁺) μ(ξ) G(B_dR⁺) / G(B_dR⁺))^{G_M}`

(`TauCeti.PadicComplexInt.bDeRhamFixedSchubertCellEquiv`). No minuscule hypothesis on `μ` is needed.

This is the case `A = B_dR⁺` of `TauCeti.Cocharacter.fixedSchubertCellEquiv`. The two hypotheses of
that theorem hold: `G(L)` is Zariski dense in `G` because `L` is a complete nontrivially normed
field (`TauCeti.PadicComplexInt.vanishingIdeal_top_eq_bot_of_connectedSpace`), and the
`G_M`-invariant classes of `B_dR⁺` modulo ideals come from `L` by the theorems of Tate and Sen.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Proposition 19.4.2.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  arXiv:2208.07195, §3.6.
-/

public section

open IntermediateField _root_.PadicComplex

namespace TauCeti.PadicComplexInt

open Cocharacter

variable {p : ℕ} [hp : Fact p.Prime]
  {M : IntermediateField (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) (PadicAlgCl p)}

local notation "Γ" => PadicAlgCl p ≃ₐ[M] PadicAlgCl p
local notation "L" => FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]
local notation "A" => BDeRhamPlus 𝓞_ℂ_[p] p
local notation "B" => BDeRham 𝓞_ℂ_[p] p

private theorem smooth_of_finiteType (H : Type*) [CommRing H] [HopfAlgebra L H]
    [Algebra.FiniteType L H] : Algebra.Smooth L H :=
  (smoothCommHopfAlgProperty_iff (.of L H)).mp (smoothCommHopfAlgProperty_of_charZero L (.of L H))

/-- **Rational points over the completion of `M` are Zariski dense.** Let `L` be the field of
`G_M`-invariants of `ℂ_p`. On a connected affine group of finite type over `L` only the zero
function vanishes at all `L`-points. -/
theorem vanishingIdeal_top_eq_bot_of_connectedSpace {H : Type*} [CommRing H]
    [HopfAlgebra L H] [Algebra.FiniteType L H] [ConnectedSpace (PrimeSpectrum H)] :
    HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[L] L))) = ⊥ := by
  let : NontriviallyNormedField L := .ofNormNeOne
    ⟨p, by exact_mod_cast hp.out.ne_zero, by simpa using hp.out.ne_one⟩
  have hL : IsClosed (L : Set ℂ_[p]) := isClosed_fixedPoints_of_continuousConstSMul
  have : CompleteSpace L := hL.completeSpace_coe
  have := smooth_of_finiteType (M := M) H
  exact HopfIdeal.vanishingIdeal_eq_bot_of_isOpen isOpen_univ

variable [FiniteDimensional (maximalUnramifiedExtension ℚ_[p] (PadicAlgCl p)) M]

variable {H : Type} [CommRing H]
  [HopfAlgebra (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) H]
  [Algebra.FiniteType (FixedPoints.subfield (PadicAlgCl p ≃ₐ[M] PadicAlgCl p) ℂ_[p]) H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **Galois-fixed points of Schubert cells of the `B_dR⁺`-Grassmannian.** Let `M` be finite over
`ℚ_p^{ur}`, let `L` be its completion, and let `G` be a connected affine group of finite type over
`L`. For every cocharacter `l` of `G`, sending `g` to the coset of `g l(ξ)`, for a uniformizer `ξ`
of `B_dR⁺`, is a bijection from `G(L) / P_G(-l)(L)` to the `G_M`-fixed points of the Schubert cell
`G(B_dR⁺) l(ξ) G(B_dR⁺) / G(B_dR⁺)`. It is the same for all `ξ`, see
`coe_bDeRhamFixedSchubertCellEquiv_apply_mk`. -/
noncomputable def bDeRhamFixedSchubertCellEquiv (l : H →ₐc[L] LaurentPolynomial L) :
    WithConv (H →ₐ[L] L) ⧸ parabolic L l.oppositeCocharacter ≃
      (fixedSchubertCell Γ A l : Set (WithConv (H →ₐ[L] B) ⧸
        (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom L A B)).range)) :=
  have : IsFractionRing A B := bDeRham_isFractionRing p ℂ_[p] 𝓞_ℂ_[p]
  have := smooth_of_finiteType (M := M) H
  fixedSchubertCellEquiv vanishingIdeal_top_eq_bot_of_connectedSpace
    exists_sub_algebraMap_fixedPoints_mem_ideal l

/-- The bijection `bDeRhamFixedSchubertCellEquiv` sends the class of `g ∈ G(L)` to the coset of
`g l(ξ)`, for every uniformizer `ξ` of `B_dR⁺`. -/
theorem coe_bDeRhamFixedSchubertCellEquiv_apply_mk (l : H →ₐc[L] LaurentPolynomial L) {ξ : A}
    {t : Bˣ} (hξ : Irreducible ξ) (ht : algebraMap A B ξ = t) (g : WithConv (H →ₐ[L] L)) :
    (bDeRhamFixedSchubertCellEquiv l
      (g : WithConv (H →ₐ[L] L) ⧸ parabolic L l.oppositeCocharacter)).val =
        ((AlgHom.mapValue (Algebra.ofId L B) g * pointsHom B l t : WithConv (H →ₐ[L] B)) :
          WithConv (H →ₐ[L] B) ⧸
            (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom L A B)).range) :=
  have : IsFractionRing A B := bDeRham_isFractionRing p ℂ_[p] 𝓞_ℂ_[p]
  have := smooth_of_finiteType (M := M) H
  coe_fixedSchubertCellEquiv_apply_mk _ _ hξ ht g

/-- The inverse of `bDeRhamFixedSchubertCellEquiv`, the Białynicki-Birula map on `G_M`-fixed points,
sends the coset of `g l(ξ)`, for `g ∈ G(L)` and any uniformizer `ξ` of `B_dR⁺`, to the class of
`g`. -/
theorem bDeRhamFixedSchubertCellEquiv_symm_apply_mk (l : H →ₐc[L] LaurentPolynomial L) {ξ : A}
    {t : Bˣ} (hξ : Irreducible ξ) (ht : algebraMap A B ξ = t) (g : WithConv (H →ₐ[L] L)) :
    (bDeRhamFixedSchubertCellEquiv l).symm
      ⟨_, mk_mapValue_ofId_mul_pointsHom_mem_fixedSchubertCell hξ ht g⟩ = g :=
  (Equiv.symm_apply_eq _).mpr
    (Subtype.ext (coe_bDeRhamFixedSchubertCellEquiv_apply_mk l hξ ht g).symm)

end TauCeti.PadicComplexInt
