/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FixedSubmodule.Multiplicative
public import TauCeti.RepresentationTheory.Langlands.LGroup.CGroup.TorusRestriction
public import TauCeti.RepresentationTheory.Langlands.WeylTwist
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# The target of the canonical Satake isomorphism

Let `P` be a root datum with base `b` and automorphism `s`, for example that of an unramified
reductive group with the action of Frobenius, and let `q` be a unit of a commutative ring `k`.
Without a choice of a square root of `q`, the Satake transform of a spherical function is a function
on the dual torus that is invariant under the action of the relative Weyl group twisted by the
cocycle `RootPairing.fixedWeylTwist`. We relate these invariants to the C-group.

Let `G` be an affine group with a homomorphism from the torus with character group `N`, the lattice
of coweights of `P`, such that the restriction to `μ₂` of the cocharacter `Σ`, the sum of the
positive roots of `P`, is central in `G`. The dual group of `P` is an example. Let `τ` be an
endomorphism of `G` that acts on the torus through `s`. We show that the restriction
`p ↦ (t ↦ p(t λ(q)))` maps the functions on the fibre `d = q` of the C-group that are invariant
under twisted conjugation to the twisted Weyl invariants. Here `λ` is the splitting of `d` given by
`Σ`. We assume that the elements of the fixed Weyl group come from rational points of `G` that are
fixed by `τ`.

If `z² = q`, then `g ↦ p([(g, z)])` is a twisted class function on `G`, and its ordinary restriction
to the torus is the classical normalization. Both depend on `z`. The map above is obtained from the
classical one by the twist that multiplies the coefficient of the character `μ` by `z ^ ⟨Σ, μ⟩`. The
twist cancels the dependence on `z`.

## Main definitions

* `TauCeti.Langlands.CGroup.satakeRestrict`: the algebra map from the invariant functions on the
  fibre `d = q` to the twisted Weyl invariants.

## Main results

* `TauCeti.Langlands.CGroup.point_satakeRestrict`: its values at points of the dual torus.
* `TauCeti.Langlands.CGroup.mapDomain_satakeRestrict_eq_charTwist`: the comparison with the
  classical normalization.
* `TauCeti.Langlands.CGroup.satakeRestrict_injective_iff`: it is injective exactly when
  `torusRestrict` is, for which see `TauCeti.Langlands.CGroup.torusRestrict_injective`.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.
* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, preprint
  version, arXiv:1407.2346v1, §§7.8–7.9 and Theorem 7.9, for the formulation with the C-group.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3.
-/

public section

noncomputable section

open WithConv TauCeti.DiagonalizableGroup BialgHom RootPairing

namespace TauCeti.Langlands.CGroup

universe u w

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] [Finite ι] {P : RootPairing ι ℤ M N}
  {b : P.Base} {s : P.Aut}
  {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} [Module.Flat k H]
  {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2))}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative N)}
  (hψ : (π.cocharacter
    (P.toLinearMap (twoWeylVector P b)).toAddMonoidHom.toMultiplicative).restrictToRootsOfUnityGroup
      2 = ε)
  {τ : H →ₐc[k] H}
  (hτ : π.comp τ = (MonoidAlgebra.mapDomainBialgHom k
    s.coweightMap.toAddMonoidHom.toMultiplicative).comp π)
  (hW : ∀ w : P.fixedWeylGroup s, P.weylCoweightAction w ∈ weylGroupOfFixedPoints τ π)

include hW in
private theorem domCongr_torusRestrict_mem (q : kˣ) (p : fiberClassFunctions hε q τ) :
    MonoidAlgebra.domCongr k k s.coweightMap.fixedSubgroupEquivFixedSubmodule
        (torusRestrict hε hψ hτ q p) ∈
      (P.fixedWeylTwist s b q).monoidAlgebraInvariants := by
  refine (P.mem_monoidAlgebraInvariants_fixedWeylTwist_iff s b q).mpr fun w μ ↦ ?_
  obtain ⟨n, hnτ, hn⟩ := mem_weylGroupOfFixedPoints_iff_exists_conjugatesBy.mp (hW w)
  obtain ⟨δ, hδ⟩ := P.exists_twoWeylVector_comp_weylCoweightAction_eq b (w : P.weylGroup)
  let e := s.coweightMap.fixedSubgroupEquivFixedSubmodule
  have hδμ : P.toLinearMap (twoWeylVector P b) (P.fixedWeylCoweightAction s w μ).toAdd =
      2 * (δ (e.symm μ : Multiplicative N)).toAdd + P.toLinearMap (twoWeylVector P b) μ.toAdd := by
    simpa [e] using
      congrArg Multiplicative.toAdd (DFunLike.congr_fun hδ (e.symm μ : Multiplicative N))
  have h := algebraMap_coeff_torusRestrict_of_eq hε hψ hτ q hn hnτ
    (P.weylCoweightAction w).injective hδ (x := e.symm μ)
    (y := e.symm (P.fixedWeylCoweightAction s w μ)) (by simp [e]) p
  rw [Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at h
  rw [MonoidAlgebra.coeff_domCongr, MonoidAlgebra.coeff_domCongr, h, hδμ, add_sub_cancel_right,
    Int.mul_ediv_cancel_left _ two_ne_zero]

/-- **Restriction of invariant functions on the fibre `d = q` of the C-group to the dual torus**, as
an algebra map to the invariants of the twisted action of the fixed Weyl group. It sends `p` to
`t ↦ p(t λ(q))`, where `λ` is the splitting of `d` given by the sum of the positive roots, and does
not use a square root of `q`. -/
def satakeRestrict (q : kˣ) :
    fiberClassFunctions hε q τ →ₐ[k] (P.fixedWeylTwist s b q).monoidAlgebraInvariants :=
  ((MonoidAlgebra.domCongr k k s.coweightMap.fixedSubgroupEquivFixedSubmodule).toAlgHom.comp
    (torusRestrict hε hψ hτ q)).codRestrict _ fun p ↦ by
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      exact domCongr_torusRestrict_mem hε hψ hτ hW q p

/-- The function `satakeRestrict p` is `torusRestrict p`, with the characters fixed by `s` viewed as
elements of the fixed submodule of `N`. -/
@[simp]
theorem coe_satakeRestrict (q : kˣ) (p : fiberClassFunctions hε q τ) :
    (satakeRestrict hε hψ hτ hW q p : MonoidAlgebra k _) =
      MonoidAlgebra.domCongr k k s.coweightMap.fixedSubgroupEquivFixedSubmodule
        (torusRestrict hε hψ hτ q p) := by
  simp [satakeRestrict]

/-- As functions on the dual torus, `satakeRestrict p` and `torusRestrict p` are equal. -/
theorem mapDomain_satakeRestrict (q : kˣ) (p : fiberClassFunctions hε q τ) :
    MonoidAlgebra.mapDomain (P.fixedCoweightsSubtype s) (satakeRestrict hε hψ hτ hW q p) =
      MonoidAlgebra.mapDomain Subtype.val (torusRestrict hε hψ hτ q p) := by
  rw [coe_satakeRestrict, MonoidAlgebra.domCongr_eq_mapDomainRingHom,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_mapDomain]
  exact congrArg (MonoidAlgebra.mapDomain · _) (funext fun x ↦ by simp)

/-- The restriction `satakeRestrict` is injective exactly when `torusRestrict` is. -/
theorem satakeRestrict_injective_iff {q : kˣ} :
    Function.Injective (satakeRestrict hε hψ hτ hW q) ↔
      Function.Injective (torusRestrict hε hψ hτ q) := by
  rw [satakeRestrict, AlgHom.injective_codRestrict, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
    EquivLike.comp_injective]

/-- **The value of `satakeRestrict p` at a point `t` of the dual torus** is `p(t λ(q))`. -/
theorem point_satakeRestrict {A : Type w} [CommRing A] [Algebra k A] (q : kˣ)
    (χ : Multiplicative N →* Aˣ) (p : fiberClassFunctions hε q τ) :
    point (χ.comp (P.fixedCoweightsSubtype s))
        (satakeRestrict hε hψ hτ hW q p : MonoidAlgebra k _) =
      evalFiber (mapDomain (CentralPushout.inl hε _) (mapDomain π (toConv (point χ))) *
          splittingPoint hε hψ A (Units.map (algebraMap k A) q))
        (by simp) (p : FiberRing hε q) := by
  have h {Y : Type _} [Group Y] (f : Y →* Multiplicative N) (a : MonoidAlgebra k Y) :
      point (χ.comp f) a = point χ (MonoidAlgebra.mapDomain f a) := by
    have h : point (χ.comp f) = (point χ).comp (MonoidAlgebra.mapDomainAlgHom k k f) := by
      ext; simp
    rw [h, AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply]
  rw [← point_torusRestrict hε hψ hτ q χ p, h, h, mapDomain_satakeRestrict, Subgroup.coe_subtype]

/-- **Comparison with the classical normalization.** If `z² = q`, then `satakeRestrict p` is the
restriction to the dual torus of the twisted class function `g ↦ p([(g, z)])` on `G`, twisted by the
character `μ ↦ z ^ ⟨Σ, μ⟩`. -/
theorem mapDomain_satakeRestrict_eq_charTwist {q z : kˣ} (hz : z ^ 2 = q)
    (p : fiberClassFunctions hε q τ) :
    MonoidAlgebra.mapDomain (P.fixedCoweightsSubtype s) (satakeRestrict hε hψ hτ hW q p) =
      MonoidAlgebra.charTwist (P.flip.cocharacterHom (twoWeylVector P b) z)
        (π (fiberClassFunctionsEquivOfSq hε hz τ p : H)) := by
  rw [mapDomain_satakeRestrict, mapDomain_torusRestrict_eq_charTwist hε hψ hτ q hz]
  congr 2
  exact MonoidHom.ext fun x ↦ by simp

end TauCeti.Langlands.CGroup
