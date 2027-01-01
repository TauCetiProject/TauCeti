/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.FixedVectors.Dual
public import TauCeti.RingTheory.Prismatic.FCrystal.Dual
public import TauCeti.RingTheory.Prismatic.FCrystal.EtaleRealization.Basic
public import TauCeti.RingTheory.Prismatic.FCrystal.EtaleRealization.Galois
import TauCeti.RingTheory.WittVector.Complete
import TauCeti.RingTheory.WittVector.ResidueField

/-!
# The étale realisation of the dual F-crystal

Let `(A, I)` be a prism with Frobenius `φ`, `L = A[1/I]`, `k` an algebraically closed field of
characteristic `p` and `g : L →+* W(k)` compatible with the Frobenii on `A`, so that every
F-crystal `M` over `(A, I)` has an étale realisation `T(M) = (W(k) ⊗_A M)^{φ = 1}`, a finite free
`ℤ_[p]`-module. The étale realisation of the dual F-crystal `M^∨`, with the inverse transpose
Frobenius, is the `ℤ_[p]`-linear dual of `T(M)`:

`T(M^∨) ≅ T(M)^∨ = Hom_{ℤ_[p]}(T(M), ℤ_[p])`

(`TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationDualIso`). A fixed vector of
`W(k) ⊗_A M^∨ = (W(k) ⊗_A M)^∨` is a Frobenius-fixed linear form, and its values at the
Frobenius-fixed vectors are the Frobenius-fixed Witt vectors `ℤ_[p] ⊆ W(k)`. This pairing is
perfect because `W(k) ⊗_A M` has a basis of fixed vectors, by Lang's theorem. The isomorphism is
natural in `M` (`TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationDualIso_hom_map_dualMap`) and
Galois-equivariant: for a group `G` acting on `k` and fixing the image of `L`, it intertwines the
action on `T(M^∨)` with the contragredient of the action on `T(M)`
(`TauCeti.Prismatic.FCrystal.OverPrism.isIntertwiningMap_etaleRealizationDualIso`). Over the
Breuil–Kisin prism this is the duality `T(𝔐^∨) ≅ T(𝔐)^∨` of the `G_{K_∞}`-lattices of
Breuil–Kisin modules.

The hypothesis that `k` is algebraically closed cannot be dropped. The isomorphism is constructed
for any commutative ring `A` with an endomorphism `φ` and any `A`-algebra `L`, not only for prisms,
and in that generality take `k = 𝔽₂`, `A = L = W(𝔽₂)` with `φ` and `g` the identity, and the
F-crystal `A²` with Frobenius swapping the coordinates: the fixed vectors of `W(k) ⊗_A M` and of its
dual are spanned by the diagonal vectors, which pair to `2`.

## Main definitions

* `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationDualIso`: the isomorphism
  `T(M^∨) ≅ T(M)^∨`.

## Main results

* `TauCeti.Prismatic.FCrystal.OverPrism.padicConstants_etaleRealizationDualIso_hom_apply`: it pairs
  `f ∈ T(M^∨)` and `x ∈ T(M)` to `f x`.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationDualIso_hom_map_dualMap`: naturality.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleRealizationDualIso_hom_etaleRealizationRep` and
  `TauCeti.Prismatic.FCrystal.OverPrism.isIntertwiningMap_etaleRealizationDualIso`: Galois
  equivariance.

## References

* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), §7.
* J.-M. Fontaine, *Représentations p-adiques des corps locaux I*, in *The Grothendieck
  Festschrift II*, Progr. Math. 87, Birkhäuser, 1990, §A.1.2.
-/

public section

noncomputable section

open CategoryTheory IsLocalRing
open TauCeti.WittVector (padicConstants padicConstants_injective frobenius_padicConstants
  frobenius_eq_self_iff)

universe u

namespace TauCeti.Prismatic.FCrystal.OverPrism

variable {p : ℕ} [Fact p.Prime] {A L : Type u} [CommRing A] [CommRing L] [Algebra A L]
  {φ : A →+* A} {k : Type u} [Field k] [CharP k p] [IsAlgClosed k] (g : L →+* WittVector p k)
  (hg : (g.comp (algebraMap A L)).comp φ = WittVector.frobenius.comp (g.comp (algebraMap A L)))
  (M : OverPrism φ L)

/-- The pairing `((W(k) ⊗_A M)^∨)^{φ = 1} → ((W(k) ⊗_A M)^{φ = 1})^∨` of fixed vectors of the
étale Frobenius module of `M` is bijective. -/
private theorem bijective_etaleModule_fixedVectorsDualPairing :
    Function.Bijective (((etaleModule g hg).obj M).fixedVectorsDualPairing frobenius_padicConstants
      padicConstants_injective fun _ hx ↦ frobenius_eq_self_iff.mp hx) :=
  FrobeniusModuleCat.fixedVectorsDualPairing_bijective_of_residue_eq_pow
    (maximalIdeal _).fg_of_isNoetherianRing one_ne_zero
    (fun x ↦ by rw [pow_one, WittVector.residue_frobenius]) _ _ _ _

/-- **The étale realisation of the dual is the dual of the étale realisation**:
`T(M^∨) ≅ T(M)^∨ = Hom_{ℤ_[p]}(T(M), ℤ_[p])`, for `k` algebraically closed. A Frobenius-fixed
linear form `f` on `W(k) ⊗_A M` and a Frobenius-fixed vector `x` pair to the `p`-adic integer
`f x` (`TauCeti.Prismatic.FCrystal.OverPrism.padicConstants_etaleRealizationDualIso_hom_apply`). -/
def etaleRealizationDualIso :
    (etaleRealization g hg).obj M.dual ≅
      ModuleCat.of ℤ_[p] (Module.Dual ℤ_[p] ((etaleRealization g hg).obj M)) :=
  (etaleRealizationIsoFixedVectors g hg).app M.dual ≪≫
    (FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants).mapIso
      (etaleModuleDualIso g hg M) ≪≫
    (LinearEquiv.ofBijective _
      (bijective_etaleModule_fixedVectorsDualPairing g hg M)).toModuleIso ≪≫
    ((etaleRealizationIsoFixedVectors g hg).app M).toLinearEquiv.dualMap.toModuleIso

/-- The isomorphism `T(M^∨) ≅ T(M)^∨` pairs `f ∈ T(M^∨)` and `x ∈ T(M)` to the value of the linear
form `f` on `W(k) ⊗_A M` at `x`. -/
@[simp]
theorem padicConstants_etaleRealizationDualIso_hom_apply (f : (etaleRealization g hg).obj M.dual)
    (x : (etaleRealization g hg).obj M) :
    padicConstants p k ((etaleRealizationDualIso g hg M).hom f x) =
      (ModuleCat.extendScalarsDualIso (g.comp (algebraMap A L)) M.carrier).hom
        (etaleRealizationι g hg M.dual f) (etaleRealizationι g hg M x) := by
  -- Unfold the composite into the pairing of fixed vectors of the étale Frobenius module.
  have h : (etaleRealizationDualIso g hg M).hom f x =
      ((etaleModule g hg).obj M).fixedVectorsDualPairing frobenius_padicConstants
        padicConstants_injective (fun _ hx ↦ frobenius_eq_self_iff.mp hx)
        ((FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants).map
          (etaleModuleDualIso g hg M).hom ((etaleRealizationIsoFixedVectors g hg).hom.app M.dual f))
        ((etaleRealizationIsoFixedVectors g hg).hom.app M x) := by
    simp only [etaleRealizationDualIso, Functor.comp_obj, Iso.trans_hom, Iso.app_hom,
      Functor.mapIso_hom, LinearEquiv.toModuleIso_hom, ModuleCat.hom_comp,
      ConcreteCategory.hom_ofHom, LinearEquiv.comp_coe, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearEquiv.trans_apply,
      LinearEquiv.ofBijective_apply, LinearEquiv.dualMap_apply, Iso.toLinearEquiv_apply]
  rw [h]
  refine (FrobeniusModuleCat.map_fixedVectorsDualPairing_apply _ _ _ _ _ _).trans ?_
  have hx := fixedVectorsι_etaleRealizationIsoFixedVectors_hom_app g hg M x
  have hf := (FrobeniusModuleCat.fixedVectorsι_map _ _ (etaleModuleDualIso g hg M).hom
    ((etaleRealizationIsoFixedVectors g hg).hom.app M.dual f)).trans
      (by rw [etaleModuleDualIso_hom_hom_f, fixedVectorsι_etaleRealizationIsoFixedVectors_hom_app])
  -- The fixed vectors of the dual of the étale Frobenius module are linear forms on
  -- `W(k) ⊗_A M` only by unfolding the dual, so `hx` and `hf` cannot be rewritten inside
  -- `Module.Dual.eval`, which is evaluation; they are substituted with `congrArg₂`.
  exact congrArg₂ (fun m (f : Module.Dual (WittVector p k) _) ↦ f m) hx hf

/-- The isomorphism `T(M^∨) ≅ T(M)^∨` is natural in `M`: for `α : M ⟶ N`, the pairing of
`T(α^∨) f` with `x` is the pairing of `f` with `T(α) x`. -/
theorem etaleRealizationDualIso_hom_map_dualMap {N : OverPrism φ L} (α : M ⟶ N)
    (f : (etaleRealization g hg).obj N.dual) (x : (etaleRealization g hg).obj M) :
    (etaleRealizationDualIso g hg M).hom ((etaleRealization g hg).map (dualMap α) f) x =
      (etaleRealizationDualIso g hg N).hom f ((etaleRealization g hg).map α x) := by
  refine padicConstants_injective (p := p) (k := k) ?_
  rw [padicConstants_etaleRealizationDualIso_hom_apply,
    padicConstants_etaleRealizationDualIso_hom_apply, etaleRealizationι_map, etaleRealizationι_map,
    dualMap_hom_hom]
  exact ModuleCat.extendScalarsDualIso_hom_map_dualMap _ α.hom.hom _ _

section Galois

variable {G : Type*} [Monoid G] [MulSemiringAction G k] (hG : ∀ (γ : G) (s : L), γ • g s = g s)

/-- **The isomorphism `T(M^∨) ≅ T(M)^∨` is Galois-equivariant**: for a monoid `G` acting on `k` and
fixing the image of `L` in `W(k)`, the pairing of `T(M^∨)` with `T(M)` is `G`-invariant. -/
@[simp]
theorem etaleRealizationDualIso_hom_etaleRealizationRep (γ : G)
    (f : (etaleRealization g hg).obj M.dual) (x : (etaleRealization g hg).obj M) :
    (etaleRealizationDualIso g hg M).hom (etaleRealizationRep g hg hG M.dual γ f)
        (etaleRealizationRep g hg hG M γ x) =
      (etaleRealizationDualIso g hg M).hom f x := by
  refine padicConstants_injective (p := p) (k := k) ?_
  rw [padicConstants_etaleRealizationDualIso_hom_apply,
    padicConstants_etaleRealizationDualIso_hom_apply, etaleRealizationι_etaleRealizationRep,
    etaleRealizationι_etaleRealizationRep]
  -- The action on `W(k) ⊗_A M^∨` and `W(k) ⊗_A M` multiplies the pairing by `γ`, which fixes its
  -- value, a `p`-adic integer.
  refine (ModuleCat.extendScalarsDualIso_hom_smulLeft_smulLeft _ M.carrier
    (fun γ a ↦ hG γ (algebraMap A L a)) γ _ _).trans ?_
  rw [← padicConstants_etaleRealizationDualIso_hom_apply]
  exact WittVector.smul_padicConstants γ _

end Galois

/-- **The isomorphism `T(M^∨) ≅ T(M)^∨` is an isomorphism of representations**: for a group `G`
acting on `k` and fixing the image of `L` in `W(k)`, it intertwines the action on `T(M^∨)` with the
contragredient of the action on `T(M)`. -/
theorem isIntertwiningMap_etaleRealizationDualIso {G : Type*} [Group G] [MulSemiringAction G k]
    (hG : ∀ (γ : G) (s : L), γ • g s = g s) :
    (etaleRealizationRep g hg hG M.dual).IsIntertwiningMap (etaleRealizationRep g hg hG M).dual
      (etaleRealizationDualIso g hg M).hom.hom where
  isIntertwining γ f := LinearMap.ext fun x ↦ by
    -- Pair both sides with `x = γ (γ⁻¹ x)`.
    rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
    conv_lhs => rw [← (etaleRealizationRep g hg hG M).self_inv_apply γ x]
    exact etaleRealizationDualIso_hom_etaleRealizationRep g hg M hG γ f _

end TauCeti.Prismatic.FCrystal.OverPrism
