/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.Center
public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.PinnedAction
public import TauCeti.GroupTheory.CoinvariantsKer
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.LinearAlgebra.RootSystem.DualAction.FundamentalGroup
public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Vanishing
import TauCeti.LinearAlgebra.RootSystem.DualAction.Based
import TauCeti.GroupTheory.SemidirectProduct

/-!
# The centre of the dual group and central elements of the L-group

Let `P` be the based root datum of a reductive group `G`, with cocharacter lattice `Y`, and let a
group `W`, such as a Galois group or a Weil group, act on it by based automorphisms. The algebraic
fundamental group of `G` is `π₁ = Y ⧸ ℤΦ^∨`, with the action of `W` given by
`RootPairing.fundamentalGroupRepresentation`. Its group of coinvariants `(π₁)_W` is the target of
`RootPairing.hodgeSharp`, the projection from `Y`. Let `G' = Spec H` be a pinned group over a field
`k` with root datum `P.flip`, and lift the dual action of `W` to `G'` through automorphisms that
preserve the pinning. This file identifies `Z(G')` with `Hom(π₁, 𝔾ₘ)` compatibly with the actions of
`W`. So for every `k`-algebra `A` the points of `Z(G')(A)` fixed by `W` are the homomorphisms
`π₁ → Aˣ` that factor through the coinvariants of `W` on `π₁`. For `A = k` these points are the
central elements of the L-group `G'(k) ⋊ W` that lie in `G'(k)`, if `G'(k)` is Zariski dense.

Without the action, the identification of `Z(G')` is the case of the root datum `P.flip` of
`TauCeti.SplitMaximalTorus.RootModel.centerPointsMulEquiv`, because the root lattice of `P.flip` is
the coroot lattice of `P` (`RootPairing.rootSpan_flip`). A homomorphism `χ : π₁ → Aˣ` gives the
point of the dual torus that takes the value `χ [y]` at the character `y : Y`.

The homomorphism from `Hom((π₁)_W, Aˣ)` to `G'(A)` and the formula for the action of `W` on the
points given by homomorphisms `π₁ → Aˣ` are stated over any base ring with connected spectrum. The
results on central points need a field.

The last results assume that the maximal torus of `G'` contains the centre, which holds in
characteristic zero (`TauCeti.SplitMaximalTorus.definingIdeal_le_of_isCentral`). The comparison with
the centre of the L-group also assumes that `G'(k)` is Zariski dense, which holds if `k` is
algebraically closed (`TauCeti.HopfIdeal.vanishingIdeal_top`).

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.dualCenterPointsMulEquiv`: the points of `Z(G')(A)` are the
  homomorphisms `π₁ → Aˣ`.
* `TauCeti.SplitMaximalTorus.RootModel.coinvariantsPoints`: the homomorphism from
  `Hom((π₁)_W, Aˣ)` to `G'(A)`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.coinvariantsPointsMulEquiv`: the points of
  `Z(G')(A)` fixed by `W` are the homomorphisms `(π₁)_W → Aˣ`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.comapInlCenterMulEquiv`: the elements of `G'(k)`
  that are central in the L-group are the homomorphisms `(π₁)_W → kˣ`.

## Main results

* `TauCeti.Langlands.LGroup.comap_inl_center`: if `G(k)` is Zariski dense, the elements of `G(k)`
  that are central in the L-group are the central points fixed by the action.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.pointsAction_torusPoints_comp_mkQ`: the action
  of `W` on the points of the dual torus given by homomorphisms `π₁ → Aˣ` is dual to its action on
  `π₁`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.inl_torusPoints_comp_mkQ_mem_center_iff`: the
  point given by `χ : π₁ → Aˣ` is central in the L-group exactly when `χ` factors through the
  coinvariants.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.range_coinvariantsPoints`: the image of
  `coinvariantsPoints` is the group of central `A`-points fixed by `W`.

## References

* R. E. Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke Math. J. 51 (1984), §1.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §5.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998), §1.
-/

public section

noncomputable section

open WithConv TauCeti.CommHopfAlgCat TauCeti.Langlands

/-- **The central elements of the L-group in the group.** Let a group `W` act on an affine group `G`
over a field `k` whose rational points are Zariski dense. An element of `G(k)` is central in the
L-group `G(k) ⋊ W` exactly when it is a central point of `G` and fixed by `W`. -/
theorem TauCeti.Langlands.LGroup.comap_inl_center {k : Type*} [Field k]
    {H : _root_.CommHopfAlgCat k} {W : Type*} [Group W] (σ : W →* CategoryTheory.Aut H)
    (hk : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥) :
    (Subgroup.center (LGroup σ k)).comap SemidirectProduct.inl =
      HopfAlgebra.center k H k ⊓ ⨅ w, fixedSubgroup (pointsAction σ k w : _ →* _) := by
  ext g
  simp [SemidirectProduct.inl_mem_center_iff, Subgroup.mem_iInf,
    HopfAlgebra.isCentralPoint_iff_mem_center_of_vanishingIdeal_top_eq_bot hk]

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u}
  {P : RootDatum ι X Y} {b : P.Base} {r : ℕ}

section Coinvariants

variable [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Module.Projective k (Bialgebra.CotangentSpace k H)]
  {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (N : T.RootModel B b.flip)
  {W : Type*} [Group W] (a : W →* b.basedAut)

/-- The homomorphism from `Hom((π₁)_W, Aˣ)` to the points of the dual group over `A`, where `(π₁)_W`
is the group of coinvariants of `W` on `π₁ = Y ⧸ ℤΦ^∨`. A homomorphism `χ` goes to the point of the
dual torus that takes the value of `χ` at the class of `y` on each character `y : Y`. -/
def coinvariantsPoints (A : Type*) [CommRing A] [Algebra k A] :
    (Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) →* Aˣ) →*
        WithConv (H →ₐ[k] A) :=
  N.torusPoints.comp <| MonoidHom.compHom'
    (P.hodgeSharp (b.basedAut.subtype.comp a)).toAddMonoidHom.toMultiplicative

/-- The point attached to a homomorphism on the coinvariants is the point of the dual torus given by
its composite with the projection `RootPairing.hodgeSharp` from `Y` to `(π₁)_W`. -/
@[simp]
theorem coinvariantsPoints_apply {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) →* Aˣ) :
    N.coinvariantsPoints a A χ = N.torusPoints (χ.comp
      (P.hodgeSharp (b.basedAut.subtype.comp a)).toAddMonoidHom.toMultiplicative) :=
  (rfl)

/-- Distinct homomorphisms on the coinvariants give distinct points of the dual group. -/
theorem coinvariantsPoints_injective (A : Type*) [CommRing A] [Algebra k A] :
    Function.Injective (N.coinvariantsPoints a A) := fun χ ψ h ↦ by
  -- Writing groups multiplicatively does not change the underlying map.
  have hs : Function.Surjective
      (P.hodgeSharp (b.basedAut.subtype.comp a)).toAddMonoidHom.toMultiplicative :=
    P.hodgeSharp_surjective _
  rwa [coinvariantsPoints_apply, coinvariantsPoints_apply, N.torusPoints_injective.eq_iff,
    MonoidHom.cancel_right hs] at h

/-- The points attached to homomorphisms on the coinvariants are natural in the `k`-algebra. -/
theorem mapValue_coinvariantsPoints {A A' : Type*} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] (f : A →ₐ[k] A') (χ : Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) →* Aˣ) :
    f.mapValue (N.coinvariantsPoints a A χ) =
      N.coinvariantsPoints a A' ((Units.map f.toMonoidHom).comp χ) := by
  rw [coinvariantsPoints_apply, coinvariantsPoints_apply, N.mapValue_torusPoints,
    MonoidHom.comp_assoc]

end Coinvariants

section DualCenter

variable [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (N : T.RootModel B b.flip)

/-- The point of the dual torus given by a homomorphism `π₁ → Aˣ` is central in the dual group,
where `π₁ = Y ⧸ ℤΦ^∨`. -/
theorem isCentralPoint_torusPoints_comp_mkQ_corootSpan {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) : HopfAlgebra.IsCentralPoint
      (N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) :=
  -- The root lattice of `P.flip` is the coroot lattice of `P` by `RootPairing.rootSpan_flip`, an
  -- equality that holds by definition.
  N.isCentralPoint_torusPoints_comp_mkQ χ

variable (hZ : T.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H)
include hZ

/-- **The centre of the dual group is `Hom(π₁, 𝔾ₘ)`.** If the maximal torus of the dual group
contains the centre, the central `A`-points of the dual group are the homomorphisms `π₁ → Aˣ`,
where `π₁ = Y ⧸ ℤΦ^∨`. This is `centerPointsMulEquiv` for the root datum `P.flip`. It is natural in
`A` by `mapValue_dualCenterPointsMulEquiv`. -/
def dualCenterPointsMulEquiv (A : Type*) [CommRing A] [Algebra k A] :
    (Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) ≃* HopfAlgebra.center k H A :=
  -- The root lattice of `P.flip` is the coroot lattice of `P` by definition.
  N.centerPointsMulEquiv hZ A

/-- The central point attached to `χ : π₁ → Aˣ` is the point of the dual torus given by `χ` on the
classes of cocharacters. -/
@[simp]
theorem coe_dualCenterPointsMulEquiv_apply {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) :
    (N.dualCenterPointsMulEquiv hZ A χ : WithConv (H →ₐ[k] A)) =
      N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) :=
  -- The root lattice of `P.flip` is the coroot lattice of `P` by definition.
  N.coe_centerPointsMulEquiv_apply hZ χ

/-- The parametrization of the central points of the dual group is natural in the `k`-algebra. -/
theorem mapValue_dualCenterPointsMulEquiv {A A' : Type*} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] (f : A →ₐ[k] A') (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) :
    f.mapValue (N.dualCenterPointsMulEquiv hZ A χ : WithConv (H →ₐ[k] A)) =
      N.dualCenterPointsMulEquiv hZ A' ((Units.map f.toMonoidHom).comp χ) := by
  rw [coe_dualCenterPointsMulEquiv_apply, coe_dualCenterPointsMulEquiv_apply,
    N.mapValue_torusPoints, MonoidHom.comp_assoc]

end DualCenter

section PinnedAction

variable [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {p : Pinning k H r}
  {N : p.torus.RootModel p.borel b.flip}
  {W : Type*} [Group W] {a : W →* b.basedAut} (L : N.PinnedAction (b.dualGaloisAction a))
include L

/-- **The action on the points given by `π₁` is dual to the action on `π₁`.** For `χ : π₁ → Aˣ`, an
element `w` maps the point of the dual torus given by `χ` to the point given by `χ ∘ w⁻¹`, where `w`
acts on `π₁ = Y ⧸ ℤΦ^∨` through its action on cocharacters. Over a field these points are central
(`isCentralPoint_torusPoints_comp_mkQ_corootSpan`), and they are all central points if the torus
contains the centre (`dualCenterPointsMulEquiv`). -/
theorem PinnedAction.pointsAction_torusPoints_comp_mkQ
    {A : Type*} [CommRing A] [Algebra k A] (w : W)
    (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) :
    pointsAction L.coordinate A w
        (N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) =
      N.torusPoints (((P.fundamentalGroupRepresentation
        (b.basedAut.subtype.comp a)).toMulAut.dualAction Aˣ w χ).comp
          (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) := by
  rw [L.pointsAction_torusPoints]
  refine congrArg N.torusPoints (MonoidHom.ext fun y ↦ ?_)
  have h : P.flip.weightRepresentation b.flip.basedAut.subtype (b.dualGaloisAction a w)⁻¹
      y.toAdd = P.dualGaloisRepresentation (b.basedAut.subtype.comp a) w⁻¹ y.toAdd := by
    rw [← RootPairing.weightRepresentation_dualGaloisAction, ← b.subtype_comp_dualGaloisAction,
      ← map_inv, RootPairing.weightRepresentation_apply, RootPairing.weightRepresentation_apply,
      MonoidHom.comp_apply]
  rw [MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply, h, MonoidHom.comp_apply,
    MonoidHom.comp_apply, MonoidHom.dualAction_apply, Representation.toMulAut_symm_apply]
  refine congrArg χ (congrArg Multiplicative.ofAdd ?_)
  -- The projection `mkQ` sends `y` to its class.
  exact (P.fundamentalGroupRepresentation_mk _ w⁻¹ y.toAdd).symm

/-- The point of `G'(A)` given by `χ : π₁ → Aˣ` is fixed by `W` exactly when `χ` is trivial on the
kernel of the projection of `π₁` to its coinvariants. -/
theorem PinnedAction.forall_pointsAction_torusPoints_comp_mkQ_eq_iff
    {A : Type*} [CommRing A] [Algebra k A] (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) :
    (∀ w, pointsAction L.coordinate A w
        (N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) =
      N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) ↔
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a)).toMulAut.coinvariantsKer ≤
        χ.ker := by
  -- Writing groups multiplicatively does not change the underlying map.
  have hmk : Function.Surjective (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative :=
    (P.corootSpan ℤ).mkQ_surjective
  simp only [L.pointsAction_torusPoints_comp_mkQ, N.torusPoints_injective.eq_iff,
    MonoidHom.cancel_right hmk, MonoidHom.forall_dualAction_eq_iff]

end PinnedAction

variable [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H]
  {p : Pinning k H r} {N : p.torus.RootModel p.borel b.flip}
  {W : Type*} [Group W] {a : W →* b.basedAut} (L : N.PinnedAction (b.dualGaloisAction a))
include L

/-- **Central elements of the L-group.** The point of `G'(A)` given by `χ : π₁ → Aˣ` is central in
the L-group `G'(A) ⋊ W` exactly when `χ` is trivial on the kernel of the projection of `π₁` to its
coinvariants. -/
theorem PinnedAction.inl_torusPoints_comp_mkQ_mem_center_iff
    {A : Type*} [CommRing A] [Algebra k A] (χ : Multiplicative (Y ⧸ P.corootSpan ℤ) →* Aˣ) :
    (SemidirectProduct.inl
        (N.torusPoints (χ.comp (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) :
      LGroup L.coordinate A) ∈ Subgroup.center (LGroup L.coordinate A) ↔
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a)).toMulAut.coinvariantsKer ≤
        χ.ker := by
  have := p.reductive.reductiveCommHopfAlgProperty.geometricallyConnected.connectedSpace
  rw [SemidirectProduct.inl_mem_center_iff, L.forall_pointsAction_torusPoints_comp_mkQ_eq_iff]
  exact and_iff_right (HopfAlgebra.center_le_center
    (HopfAlgebra.mem_center.mpr (N.isCentralPoint_torusPoints_comp_mkQ_corootSpan χ)))

variable (hZ : p.torus.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H)
include hZ

/-- **The fixed points of the centre of the dual group.** For every `k`-algebra `A`, the central
`A`-points of `G'` fixed by `W` are the points of the dual torus given by homomorphisms
`(π₁)_W → Aˣ`. -/
theorem PinnedAction.range_coinvariantsPoints (A : Type*) [CommRing A] [Algebra k A] :
    (N.coinvariantsPoints a A).range = HopfAlgebra.center k H A ⊓
      ⨅ w, fixedSubgroup (pointsAction L.coordinate A w : _ →* _) := by
  have := p.reductive.reductiveCommHopfAlgProperty.geometricallyConnected.connectedSpace
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_iInf, mem_fixedSubgroup, MonoidHom.coe_ofClass]
  constructor
  · rintro ⟨χ, rfl⟩
    -- The projection `Y → (π₁)_W` factors through `π₁`.
    have h : χ.comp (P.hodgeSharp (b.basedAut.subtype.comp a)).toAddMonoidHom.toMultiplicative =
        (χ.comp (Representation.Coinvariants.mk (P.fundamentalGroupRepresentation
          (b.basedAut.subtype.comp a))).toAddMonoidHom.toMultiplicative).comp
          (P.corootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative := by
      ext y
      simp [RootPairing.hodgeSharp_apply]
    rw [coinvariantsPoints_apply, h, L.forall_pointsAction_torusPoints_comp_mkQ_eq_iff,
      MonoidHom.coinvariantsKer_le_ker_iff]
    exact ⟨HopfAlgebra.mem_center.mpr (N.isCentralPoint_torusPoints_comp_mkQ_corootSpan _),
      fun w x ↦ by simp [-RootPairing.fundamentalGroupRepresentation_comp]⟩
  · rintro ⟨hg, hfix⟩
    obtain ⟨χ, hχ⟩ := (N.dualCenterPointsMulEquiv hZ A).surjective ⟨g, hg⟩
    obtain rfl := (N.coe_dualCenterPointsMulEquiv_apply hZ χ).symm.trans (congrArg Subtype.val hχ)
    rw [L.forall_pointsAction_torusPoints_comp_mkQ_eq_iff,
      MonoidHom.coinvariantsKer_le_ker_iff] at hfix
    let ψ := Representation.Coinvariants.lift
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))
      χ.toAdditiveRight.toIntLinearMap fun w ↦ LinearMap.ext fun x ↦ by
        simpa using congrArg Additive.ofMul (hfix w (.ofAdd x))
    refine ⟨ψ.toAddMonoidHom.toMultiplicativeLeft, ?_⟩
    rw [coinvariantsPoints_apply]
    congr 1
    ext y
    simp [ψ, RootPairing.hodgeSharp_apply]

/-- **The fixed points of the centre of the dual group**, as an isomorphism: for every `k`-algebra
`A`, the group `Z(G')(A)^W` is isomorphic to `Hom((π₁)_W, Aˣ)`, where `(π₁)_W` is the group of
coinvariants of `W` on `π₁ = Y ⧸ ℤΦ^∨`. It is natural in `A` by `mapValue_coinvariantsPoints`. -/
def PinnedAction.coinvariantsPointsMulEquiv (A : Type*) [CommRing A] [Algebra k A] :
    (Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) →* Aˣ) ≃*
      ↥(HopfAlgebra.center k H A ⊓
        ⨅ w, fixedSubgroup (pointsAction L.coordinate A w : _ →* _)) :=
  (MonoidHom.ofInjective (N.coinvariantsPoints_injective a A)).trans
    (MulEquiv.subgroupCongr (L.range_coinvariantsPoints hZ A))

/-- The fixed central point attached to `χ : (π₁)_W → Aˣ` is the point `coinvariantsPoints` of the
dual torus. -/
@[simp]
theorem PinnedAction.coe_coinvariantsPointsMulEquiv_apply {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) →* Aˣ) :
    (L.coinvariantsPointsMulEquiv hZ A χ : WithConv (H →ₐ[k] A)) = N.coinvariantsPoints a A χ := by
  rw [coinvariantsPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply]

variable (hk : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥)
include hk

/-- **The central elements of the L-group in the dual group.** If the rational points of `G'` are
Zariski dense, the group of elements of `G'(k)` that are central in the L-group `G'(k) ⋊ W`, which
is the group `Z(G')(k)^W`, is isomorphic to `Hom((π₁)_W, kˣ)`. This is the case `A = k` of
`coinvariantsPointsMulEquiv`. -/
def PinnedAction.comapInlCenterMulEquiv :
    (Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) →* kˣ) ≃*
      (Subgroup.center (LGroup L.coordinate k)).comap SemidirectProduct.inl :=
  (L.coinvariantsPointsMulEquiv hZ k).trans
    (MulEquiv.subgroupCongr (LGroup.comap_inl_center L.coordinate hk).symm)

/-- The central element of the L-group attached to `χ : (π₁)_W → kˣ` is the point
`coinvariantsPoints` of the dual torus. -/
@[simp]
theorem PinnedAction.coe_comapInlCenterMulEquiv_apply
    (χ : Multiplicative (Representation.Coinvariants
      (P.fundamentalGroupRepresentation (b.basedAut.subtype.comp a))) →* kˣ) :
    (L.comapInlCenterMulEquiv hZ hk χ : WithConv (H →ₐ[k] k)) = N.coinvariantsPoints a k χ := by
  rw [comapInlCenterMulEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    coe_coinvariantsPointsMulEquiv_apply]

end TauCeti.SplitMaximalTorus.RootModel
