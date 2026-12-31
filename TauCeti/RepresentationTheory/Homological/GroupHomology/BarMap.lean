/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Homological.CoinvariantsTensor
public import TauCeti.RepresentationTheory.Homological.Resolution
import TauCeti.RepresentationTheory.Homological.GroupHomology.Naturality

/-!
# Change of groups on bar coinvariants

For `f : G →* H` and a compatible coefficient map `φ : A ⟶ Rep.res f B`, the map on bar
coinvariants sends `⟦a ⊗ c⟧` to `⟦φ(a) ⊗ f_*(c)⟧`. This file constructs it by transporting
Mathlib's inhomogeneous chain map across Amelia Livingston's `inhomogeneousChainsIso`, then
proves this tensor formula. Thus the construction works for arbitrary homomorphisms, including
ones for which restriction does not preserve projective representations.

The map is functorial in the pair `(f, φ)`. Along the identity homomorphism it is the functorial map
of bar coinvariants in the coefficients, so it is natural in `A` and in `B`.

The chain square and its induced homology square identify the algebraic change-of-group map
in comparisons with equivariant chains of a contractible free group action. Coefficients may
have nontrivial action. The bar map uses the existing
`TauCeti.Rep.barComplex.resChainMap`, which applies the homomorphism to all group labels.

The augmentation of the bar resolution induces the map `(A ⊗ P_0)_G ⟶ A_G`,
`⟦a ⊗ r[g]⟧ ↦ r • ⟦a⟧` (`Rep.barCoinvariantsAugmentation`). It vanishes on boundaries and commutes
with change of groups.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapters I.5 and III.8.
-/

public section

noncomputable section

open CategoryTheory Rep Representation Finsupp
open groupHomology

universe u

namespace MonoidHom

variable {k G H : Type u} [CommRing k] [Group G] [Group H]
  {A : Rep k G} {B : Rep k H}

/-- Change of groups on bar coinvariants. On tensor classes this applies the compatible
coefficient map in the first factor and relabels the bar chain in the second factor. -/
def barCoinvariantsMap (f : G →* H) (φ : A ⟶ res f B) :
    (barComplex k G).coinvariantsTensorObj A ⟶
      (barComplex k H).coinvariantsTensorObj B :=
  (inhomogeneousChainsIso A).inv ≫ chainsMap f φ ≫ (inhomogeneousChainsIso B).hom

/-- The inhomogeneous-to-bar chain identification commutes with change of groups and
compatible coefficient maps. -/
@[reassoc]
theorem inhomogeneousChainsIso_hom_barCoinvariantsMap (f : G →* H) (φ : A ⟶ res f B) :
    (inhomogeneousChainsIso A).hom ≫ f.barCoinvariantsMap φ =
      chainsMap f φ ≫ (inhomogeneousChainsIso B).hom := by
  simp [barCoinvariantsMap]

/-- The inverse chain identification also commutes with change of groups. -/
@[reassoc]
theorem barCoinvariantsMap_inhomogeneousChainsIso_inv (f : G →* H) (φ : A ⟶ res f B) :
    f.barCoinvariantsMap φ ≫ (inhomogeneousChainsIso B).inv =
      (inhomogeneousChainsIso A).inv ≫ chainsMap f φ := by
  simp [barCoinvariantsMap]

/-- On the class of a tensor with one bar basis vector, change of groups applies `φ` to the
coefficient and `f` to both the tuple and the group-ring label. -/
private theorem barCoinvariantsMap_f_mk_tmul_single (f : G →* H) (φ : A ⟶ res f B) (n : ℕ)
    (a : A) (x : Fin n → G) (g : G) (r : k) :
    (f.barCoinvariantsMap φ).f n
        (Coinvariants.mk _ (a ⊗ₜ[k] single x (MonoidAlgebra.single g r))) =
      Coinvariants.mk _ (φ.hom a ⊗ₜ[k]
        single (f ∘ x) (MonoidAlgebra.single (f g) r)) := by
  apply (coinvariantsTensorFreeLEquiv B (Fin n → H)).injective
  simp only [barCoinvariantsMap, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply,
    inhomogeneousChainsIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    HomologicalComplex.Hom.isoOfComponents_inv_f, Iso.symm_hom, Iso.symm_inv,
    LinearEquiv.toModuleIso_hom, LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.apply_symm_apply]
  -- Mathlib's equivalence is an abbreviation assembled with `LinearEquiv.ofLinearMap`.
  -- Present its forward map explicitly before applying the tensor-basis computation.
  change (chainsMap f φ).f n
      (coinvariantsTensorFreeToFinsupp A _ (Coinvariants.mk _
        (a ⊗ₜ[k] single x (MonoidAlgebra.single g r)))) =
    coinvariantsTensorFreeToFinsupp B _ (Coinvariants.mk _
      (φ.hom a ⊗ₜ[k] single (f ∘ x) (MonoidAlgebra.single (f g) r)))
  simp only [tensor_ρ]
  rw [coinvariantsTensorFreeToFinsupp_mk_tmul_single, chainsMap_f_single,
    coinvariantsTensorFreeToFinsupp_mk_tmul_single]
  congr 1
  rw [map_smul, Rep.hom_comm_apply]
  simp only [res_obj_ρ, MonoidHom.comp_apply, map_inv]

/-- On any tensor class the bar map is the tensor of the coefficient map and the existing
bar-resolution map, followed by passage to the target coinvariants. -/
-- State tensor classes in simp normal form, with the tensor representation explicit.
@[simp]
theorem barCoinvariantsMap_f_mk_tmul (f : G →* H) (φ : A ⟶ res f B)
    (n : ℕ) (a : A) (c : (Fin n → G) →₀ MonoidAlgebra k G) :
    (dsimp% only [Functor.mapHomologicalComplex_obj_X, Functor.postcompose₂_obj_obj_obj_obj,
      MonoidalCategory.curriedTensor_obj_obj, coinvariantsFunctor_obj_carrier, tensor_V, tensor_ρ]
      ((f.barCoinvariantsMap φ).f n
      (Coinvariants.mk (A.ρ.tprod (Representation.free k G (Fin n → G))) (a ⊗ₜ[k] c)))) =
      Coinvariants.mk (B.ρ.tprod (Representation.free k H (Fin n → H)))
        (φ.hom a ⊗ₜ[k] (((TauCeti.Rep.barComplex.resChainMap f).f n).hom c)) := by
  -- Compare linear maps before evaluating at `c`: each bar term is a free representation
  -- on tuples, so its two nested free-module universal properties reduce to basis vectors.
  have h : ∀ c : (Fin n → G) →₀ MonoidAlgebra k G,
      (f.barCoinvariantsMap φ).f n (Coinvariants.mk _ (a ⊗ₜ[k] c)) =
        Coinvariants.mk _ (φ.hom a ⊗ₜ[k]
          (TauCeti.Rep.barComplex.resHom f n).hom c) := by
    apply LinearMap.congr_fun (show
      ((f.barCoinvariantsMap φ).f n).hom ∘ₗ Coinvariants.mk _ ∘ₗ
          TensorProduct.mk k _ _ a =
        Coinvariants.mk _ ∘ₗ TensorProduct.mk k _ _ (φ.hom a) ∘ₗ
          (TauCeti.Rep.barComplex.resHom f n).hom.toLinearMap from ?_)
    refine lhom_ext' fun x ↦ MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext fun r ↦ ?_
    -- The extensionality lemmas insert linear `single` maps and the curried tensor map.
    -- State their applications on the underlying free modules to use the basis formula.
    change (f.barCoinvariantsMap φ).f n
        (Coinvariants.mk _ (a ⊗ₜ[k] single x (MonoidAlgebra.single g r))) =
      Coinvariants.mk _ (φ.hom a ⊗ₜ[k]
        (TauCeti.Rep.barComplex.resHom f n).hom (single x (MonoidAlgebra.single g r)))
    rw [barCoinvariantsMap_f_mk_tmul_single, TauCeti.Rep.barComplex.resHom_single]
  simpa only [MonoidalCategory.curriedTensor_obj_obj, tensor_ρ,
    TauCeti.Rep.barComplex.resChainMap_f] using h c

/-- The identity homomorphism and identity coefficient map induce the identity on bar
coinvariants. -/
@[simp]
theorem barCoinvariantsMap_id :
    (MonoidHom.id G).barCoinvariantsMap (𝟙 A) =
      𝟙 ((barComplex k G).coinvariantsTensorObj A) := by
  simp [barCoinvariantsMap]

/-- Change of groups on bar coinvariants respects composition of both the homomorphisms and
the compatible coefficient maps. -/
theorem barCoinvariantsMap_comp {K : Type u} [Group K] {C : Rep k K}
    (f : G →* H) (g : H →* K) (φ : A ⟶ res f B) (ψ : B ⟶ res g C) :
    (g.comp f).barCoinvariantsMap (φ ≫ (resFunctor f).map ψ) =
      f.barCoinvariantsMap φ ≫ g.barCoinvariantsMap ψ := by
  unfold barCoinvariantsMap
  rw [chainsMap_comp]
  simp [Category.assoc]

variable {A' : Rep k G} {B' : Rep k H}

/-- Along the identity homomorphism, the map on bar coinvariants is the functorial map in the
coefficients. -/
theorem barCoinvariantsMap_id_eq_coinvariantsTensorFunctor_map (φ : A ⟶ A') :
    (MonoidHom.id G).barCoinvariantsMap φ =
      (barComplex k G).coinvariantsTensorFunctor.map φ := by
  rw [← cancel_epi (inhomogeneousChainsIso A).hom, inhomogeneousChainsIso_hom_barCoinvariantsMap]
  exact TauCeti.groupHomology.inhomogeneousChainsIso_hom_naturality φ

/-- Change of groups on bar coinvariants is natural in the source coefficients. -/
@[reassoc]
theorem coinvariantsTensorFunctor_map_comp_barCoinvariantsMap (f : G →* H) (a : A' ⟶ A)
    (φ : A ⟶ res f B) :
    (barComplex k G).coinvariantsTensorFunctor.map a ≫ f.barCoinvariantsMap φ =
      f.barCoinvariantsMap (a ≫ φ) := by
  rw [← barCoinvariantsMap_id_eq_coinvariantsTensorFunctor_map]
  exact (barCoinvariantsMap_comp (MonoidHom.id G) f a φ).symm

/-- Change of groups on bar coinvariants is natural in the target coefficients. -/
@[reassoc]
theorem barCoinvariantsMap_comp_coinvariantsTensorFunctor_map (f : G →* H)
    (φ : A ⟶ res f B) (b : B ⟶ B') :
    f.barCoinvariantsMap φ ≫ (barComplex k H).coinvariantsTensorFunctor.map b =
      f.barCoinvariantsMap (φ ≫ (resFunctor f).map b) := by
  rw [← barCoinvariantsMap_id_eq_coinvariantsTensorFunctor_map]
  exact (barCoinvariantsMap_comp f (MonoidHom.id H) φ b).symm

/-- The induced map on the homology of bar coinvariants is Mathlib's change-of-group map
on group homology under the existing chain identifications. -/
@[reassoc]
theorem inhomogeneousChainsIso_homologyMap_barCoinvariantsMap (f : G →* H)
    (φ : A ⟶ res f B) (n : ℕ) :
    HomologicalComplex.homologyMap (inhomogeneousChainsIso A).hom n ≫
        HomologicalComplex.homologyMap (f.barCoinvariantsMap φ) n =
      groupHomology.map f φ n ≫
        HomologicalComplex.homologyMap (inhomogeneousChainsIso B).hom n := by
  dsimp only [groupHomology.map]
  rw [← HomologicalComplex.homologyMap_comp, inhomogeneousChainsIso_hom_barCoinvariantsMap,
    HomologicalComplex.homologyMap_comp]

end MonoidHom

namespace Rep

variable {k G H : Type u} [CommRing k] [Group G] [Group H]

/-- The augmentation `(A ⊗ P_0)_G ⟶ A_G` of the bar coinvariants of a representation `A`, induced
by the augmentation `P_0 = k[G] ⟶ k` of the bar resolution. -/
def barCoinvariantsAugmentation (A : Rep.{u} k G) :
    ((barComplex k G).coinvariantsTensorObj A).X 0 ⟶ (coinvariantsFunctor k G).obj A :=
  (inhomogeneousChainsIso A).inv.f 0 ≫ (chainsIso₀ A).hom ≫ (coinvariantsMk k G).app A

/-- Read on inhomogeneous chains, the augmentation of the bar coinvariants is the quotient map
`A ⟶ A_G` on the chains of degree `0`. -/
@[reassoc (attr := simp)]
lemma inhomogeneousChainsIso_hom_f_zero_comp_barCoinvariantsAugmentation (A : Rep.{u} k G) :
    (inhomogeneousChainsIso A).hom.f 0 ≫ barCoinvariantsAugmentation A =
      (chainsIso₀ A).hom ≫ (coinvariantsMk k G).app A := by
  rw [barCoinvariantsAugmentation, ← HomologicalComplex.comp_f_assoc, Iso.hom_inv_id,
    HomologicalComplex.id_f, Category.id_comp]

/-- The augmentation of the bar coinvariants vanishes on boundaries. -/
-- Not a simp lemma: `simp` first unfolds the differential on the left-hand side to the terms of
-- `ChainComplex.of` which define `Rep.barComplex`.
@[reassoc]
lemma d_comp_barCoinvariantsAugmentation (A : Rep.{u} k G) :
    ((barComplex k G).coinvariantsTensorObj A).d 1 0 ≫ barCoinvariantsAugmentation A = 0 := by
  rw [barCoinvariantsAugmentation, ← HomologicalComplex.Hom.comm_assoc,
    ← reassoc_of% groupHomology.comp_d₁₀_eq, groupHomology.d₁₀_comp_coinvariantsMk,
    Limits.comp_zero, Limits.comp_zero]

/-- The augmentation of the bar coinvariants commutes with change of groups. -/
@[reassoc]
lemma barCoinvariantsMap_f_zero_comp_barCoinvariantsAugmentation {A : Rep.{u} k G}
    {B : Rep.{u} k H} (f : G →* H) (φ : A ⟶ res f B) :
    (f.barCoinvariantsMap φ).f 0 ≫ barCoinvariantsAugmentation B =
      barCoinvariantsAugmentation A ≫ (coinvariantsFunctor k G).map φ ≫
        (coinvariantsCoresNatTrans f).app B := by
  have h : φ.toModuleCatHom ≫ (coinvariantsMk k H).app B =
      (coinvariantsMk k G).app A ≫ (coinvariantsFunctor k G).map φ ≫
        (coinvariantsCoresNatTrans f).app B := by
    ext a
    simpa using (coinvariantsCoresNatTrans_app_mk f B (φ.hom a)).symm
  rw [barCoinvariantsAugmentation, barCoinvariantsAugmentation, ← HomologicalComplex.comp_f_assoc,
    MonoidHom.barCoinvariantsMap_inhomogeneousChainsIso_inv, HomologicalComplex.comp_f]
  simp only [Category.assoc, groupHomology.chainsMap_f_0_comp_chainsIso₀_assoc, h]

/-- The augmentation of the bar coinvariants is natural in the representation. -/
@[reassoc]
lemma coinvariantsTensorFunctor_map_f_zero_comp_barCoinvariantsAugmentation {A A' : Rep.{u} k G}
    (φ : A ⟶ A') :
    ((barComplex k G).coinvariantsTensorFunctor.map φ).f 0 ≫ barCoinvariantsAugmentation A' =
      barCoinvariantsAugmentation A ≫ (coinvariantsFunctor k G).map φ := by
  rw [← MonoidHom.barCoinvariantsMap_id_eq_coinvariantsTensorFunctor_map]
  refine (barCoinvariantsMap_f_zero_comp_barCoinvariantsAugmentation (MonoidHom.id G) φ).trans ?_
  rw [coinvariantsCoresNatTrans_id_app]
  exact congrArg _ (Category.comp_id _)

/-- On the class of `a ⊗ r[g]`, the augmentation of the bar coinvariants is `r` times the class of
`a`. -/
-- State the tensor class in simp normal form, with the tensor representation explicit.
@[simp]
lemma barCoinvariantsAugmentation_mk_tmul_single (A : Rep.{u} k G) (a : A) (x : Fin 0 → G) (g : G)
    (r : k) :
    (dsimp% only [Functor.mapHomologicalComplex_obj_X, Functor.postcompose₂_obj_obj_obj_obj,
      MonoidalCategory.curriedTensor_obj_obj, coinvariantsFunctor_obj_carrier, tensor_V, tensor_ρ]
      ((barCoinvariantsAugmentation A).hom
        (Coinvariants.mk (A.ρ.tprod (Representation.free k G (Fin 0 → G)))
          (a ⊗ₜ[k] single x (MonoidAlgebra.single g r))))) =
      r • Coinvariants.mk A.ρ a := by
  have h : (inhomogeneousChainsIso A).inv.f 0 (coinvariantsTensorMk A ((barComplex k G).X 0) a
      (single x (MonoidAlgebra.single g r))) = single x (r • A.ρ g⁻¹ a) :=
    -- The components of the inverse of `inhomogeneousChainsIso` are `coinvariantsTensorFreeLEquiv`,
    -- by definition.
    coinvariantsTensorFreeToFinsupp_mk_tmul_single (A := A) a x g r
  rw [barCoinvariantsAugmentation]
  refine (congrArg ((chainsIso₀ A).hom ≫ (coinvariantsMk k G).app A).hom h).trans ?_
  simp [chainsIso₀, Unique.eq_default x]

end Rep
