/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Algebra.PointedMonoid
public import TauCeti.AlgebraicTopology.CyclicObject.Pointed
public import TauCeti.RingTheory.CyclicCohomology.Normalized.MixedComplex
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.MixedComplex.Cyclic.QuasiIso
import TauCeti.RingTheory.CyclicCohomology.Normalized.HochschildHomology

/-!
# The normalized Hochschild mixed complex and the cyclic bar construction

Let `A` be an algebra over a commutative ring `R`. Its cyclic bar construction is a cyclic module,
with terms `A^{⊗(n+1)}`, and so it has a mixed complex: the Hochschild chains with the Hochschild
boundary `b` and Connes' operator `B = (1 - T) s N`. The quotient by the degenerate chains is the
normalized Hochschild mixed complex of `A`, in which `B` is given by the shorter formula
`B = s N`, as the terms of `T s N` have a unit in a positive slot.

This file constructs the quotient map as a morphism of mixed complexes, natural in `A`, and shows
that it is a quasi-isomorphism. So the two mixed complexes have the same cyclic homology. For the
algebra `k(P)` of a monoid with zero `P`, the cyclic homology is therefore the reduced cyclic
homology of the cyclic pointed set `B^cy(P)`.

## Main definitions

* `TauCeti.normalizedHochschildChains.cyclicBarToMixedComplex R A`: the morphism of mixed complexes.
* `TauCeti.normalizedHochschildChains.cyclicBarCyclicHomologyIso k A q`: the isomorphism on cyclic
  homology.
* `TauCeti.reducedCyclicBarCyclicHomologyIso k P q`: the cyclic homology of `k(P)` over `k` is the
  reduced cyclic homology of `B^cy(P)` with coefficients in `k`.

## Main results

* `TauCeti.normalizedHochschildChains.quasiIso_cyclicBarToMixedComplex`: the comparison is a
  quasi-isomorphism.
* `TauCeti.normalizedHochschildChains.cyclicBarToMixedComplex_naturality`,
  `TauCeti.reducedCyclicBarCyclicHomologyIso_hom_naturality`: naturality.

## References

* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §§1.1.14, 2.1.7–2.1.9.
* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.
-/

public section

noncomputable section

open CategoryTheory Opposite PiTensorProduct ComplexShape

universe u v

namespace TauCeti

namespace normalizedHochschildChains
variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]

/-- The quotient map from `A^{⊗(n+1)}` to the normalized Hochschild chains. -/
def precyclicBarπ (n : ℕ) : (precyclicBar R A).obj n ⟶ (chainComplex R A).X n :=
  ModuleCat.ofHom (degenerateHochschildChains R A n).mkQ ≫ (chainComplexXIso R A n).inv

variable {R A} in
/-- The quotient map sends a pure tensor to its class. -/
@[simp]
lemma precyclicBarπ_tprod {n : ℕ} (a : Fin (n + 1) → A) :
    (chainComplexXIso R A n).hom.hom ((precyclicBarπ R A n).hom (tprod R a)) = tensor R A n a := by
  rw [precyclicBarπ, tensor_apply]
  exact Iso.inv_hom_id_apply _ _

/-- The quotient map commutes with the Hochschild boundaries. -/
lemma hochschildBoundary_comp_precyclicBarπ (n : ℕ) :
    (precyclicBar R A).hochschildBoundary n ≫ precyclicBarπ R A n =
      precyclicBarπ R A (n + 1) ≫ (chainComplex R A).d (n + 1) n := by
  rw [← cancel_mono (chainComplexXIso R A n).hom, Category.assoc, Category.assoc, chainComplex_d]
  refine precyclicBar.hom_ext fun a ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [precyclicBar.hochschildBoundary_tprod, hochschildCoboundary_apply, precyclicBarπ_tprod,
    ModuleCat.hom_ofHom, b_tensor]
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (precyclicBarπ_tprod _)

/-- On normalized chains, the operator `(1 - T) s N` of the precyclic bar construction, where `s` is
the contraction of the bar complex, is Connes' operator. -/
lemma cyclicNorm_comp_barContraction_comp_one_sub_cyclicOperator_comp_precyclicBarπ (n : ℕ) :
    ((precyclicBar R A).cyclicNorm n).asHom ≫ (precyclicBar.barContraction R A).hom n (n + 1) ≫
        (1 - (precyclicBar R A).cyclicOperator (n + 1)).asHom ≫ precyclicBarπ R A (n + 1) =
      precyclicBarπ R A n ≫ BFamily R A n (n + 1) := by
  rw [← cancel_mono (chainComplexXIso R A (n + 1)).hom, BFamily_succ]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine precyclicBar.hom_ext fun a ↦ ?_
  -- After the extra degeneracy, the rotation only gives degenerate tensors.
  have h (y : Fin (n + 1) → A) : (chainComplexXIso R A (n + 1)).hom.hom
      ((precyclicBarπ R A (n + 1)).hom ((1 - (precyclicBar R A).cyclicOperator (n + 1)).asHom.hom
        (tprod R (Fin.cons 1 y : Fin (n + 2) → A)))) = tensor R A (n + 1) (Fin.cons 1 y) := by
    have h₀ : tensor R A (n + 1) ((Fin.cons 1 y : Fin (n + 2) → A) ∘ (finRotate (n + 2)).symm) =
        0 :=
      tensor_eq_zero R A _ 1 one_ne_zero (by
        rw [Function.comp_apply, (Equiv.symm_apply_eq _).2 (finRotate_apply_zero).symm,
          Fin.cons_zero])
    simp only [PrecyclicObject.one_sub_cyclicOperator_asHom_hom, LinearMap.sub_apply,
      one_apply_eq_self, precyclicBar.cyclicOperator_tprod, map_sub, map_zsmul]
    rw [precyclicBarπ_tprod, precyclicBarπ_tprod, h₀, zsmul_zero, sub_zero]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [precyclicBarπ_tprod, ModuleCat.hom_ofHom, B_tensor, precyclicBar.cyclicNorm_tprod]
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [precyclicBar.barContraction_hom_tprod, h]

/-- The quotient map from the Hochschild complex of the cyclic bar construction of `A` to the
normalized Hochschild complex. -/
def cyclicBarChainMap : ((ConnesCyclicObject.toCyclicObject _).obj
      (algebraCyclicBar R A)).toPrecyclic.hochschildComplex ⟶ chainComplex R A where
  f n := (algebraCyclicBar.toPrecyclicIso R A).hom.app n ≫ precyclicBarπ R A n
  comm' := by
    rintro _ n rfl
    rw [PrecyclicObject.hochschildComplex_d, Category.assoc,
      ← hochschildBoundary_comp_precyclicBarπ, PrecyclicObject.Hom.comm_hochschildBoundary_assoc]

/-- In degree `n`, the quotient map is that of `A^{⊗(n+1)}`. -/
lemma cyclicBarChainMap_f (n : ℕ) : (cyclicBarChainMap R A).f n =
    (algebraCyclicBar.toPrecyclicIso R A).hom.app n ≫ precyclicBarπ R A n := (rfl)

/-- On pure tensors, the quotient map is that to the normalized Hochschild chains. -/
lemma cyclicBarChainMap_f_mk {n : ℕ} (x : Fin (n + 1) → A) :
    (chainComplexXIso R A n).hom.hom
      (((cyclicBarChainMap R A).f n).hom (algebraCyclicBar.mk R (a := .mk n) x)) =
        tensor R A n x := by
  rw [cyclicBarChainMap_f, algebraCyclicBar.toPrecyclicIso_hom_app]
  -- The term of degree `n` of the Hochschild complex is that of the cyclic object by definition.
  exact (congrArg _ (congrArg _ (algebraCyclicBar.objIso_hom_mk R (a := .mk n) _))).trans
    (precyclicBarπ_tprod _)

/-- The quotient map from the cyclic bar construction commutes with Connes' operators. -/
@[reassoc]
lemma cyclicBarChainMap_f_comp_BFamily (n : ℕ) :
    (cyclicBarChainMap R A).f n ≫ BFamily R A n (n + 1) =
      ((((ConnesCyclicObject.toCyclicObject _).obj
          (algebraCyclicBar R A)).toPrecyclic.cyclicNorm n).asHom ≫
        ((ConnesCyclicObject.toCyclicObject _).obj (algebraCyclicBar R A)).extraDegeneracy n ≫
          (1 - ((ConnesCyclicObject.toCyclicObject _).obj
            (algebraCyclicBar R A)).toPrecyclic.cyclicOperator (n + 1)).asHom) ≫
        (cyclicBarChainMap R A).f (n + 1) := by
  rw [cyclicBarChainMap_f, cyclicBarChainMap_f, Category.assoc,
    ← cyclicNorm_comp_barContraction_comp_one_sub_cyclicOperator_comp_precyclicBarπ]
  simp only [Category.assoc]
  rw [← PrecyclicObject.Hom.comm_cyclicNorm_assoc,
    ← algebraCyclicBar.extraDegeneracy_comp_toPrecyclicIso_hom_app_assoc]
  rw [PrecyclicObject.Hom.comm_one_sub_cyclicOperator_assoc]

/-- **The comparison of mixed complexes.** The morphism from the mixed complex `(b, B)` of the
cyclic bar construction of `A` to the normalized Hochschild mixed complex, given by the quotient by
the degenerate chains. -/
def cyclicBarToMixedComplex : ((ConnesCyclicObject.toCyclicObject _).obj
      (algebraCyclicBar R A)).mixedComplex ⟶ mixedComplex R A where
  hom := HomologicalComplex.extendMap (cyclicBarChainMap R A) embeddingDownNatDownInt
  comm_B i j := by
    by_cases hij : i + 1 = j
    · obtain ⟨n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
      · obtain rfl : j = (n + 1 : ℕ) := hij.symm
        rw [CyclicObject.mixedComplex_B,
          HomologicalComplex.extendMap_f _ _ (embeddingDownNatDownInt_f n),
          HomologicalComplex.extendMap_f _ _ (embeddingDownNatDownInt_f (n + 1))]
        dsimp only [mixedComplex]
        rw [MixedComplex.extendNat_B_natCast]
        simp [cyclicBarChainMap_f_comp_BFamily_assoc]
      · exact (HomologicalComplex.isZero_extend_embeddingDownNatDownInt_X _ hi).eq_of_src _ _
    · rw [MixedComplex.shape_B _ _ _ hij, MixedComplex.shape_B _ _ _ hij, Limits.comp_zero,
        Limits.zero_comp]

/-- The chain map underlying the comparison is the extension by zero of `cyclicBarChainMap`. -/
lemma cyclicBarToMixedComplex_hom : (cyclicBarToMixedComplex R A).hom =
    HomologicalComplex.extendMap (cyclicBarChainMap R A) embeddingDownNatDownInt := (rfl)

section Naturality

variable {R A} {A' : Type v} [Ring A'] [Algebra R A']

/-- The quotient map from the precyclic bar construction is natural in the algebra. -/
@[reassoc]
lemma precyclicBarMap_app_comp_precyclicBarπ (f : A →ₐ[R] A') (n : ℕ) :
    (precyclicBarMap (f : A →ₙₐ[R] A')).app n ≫ precyclicBarπ R A' n =
      precyclicBarπ R A n ≫ (chainMap f).f n := by
  rw [← cancel_mono (chainComplexXIso R A' n).hom, Category.assoc, Category.assoc, chainMap_f]
  refine precyclicBar.hom_ext fun a ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [precyclicBarMap_app_tprod, precyclicBarπ_tprod, precyclicBarπ_tprod, ModuleCat.hom_ofHom,
    map_tensor, AlgHom.coe_toNonUnitalAlgHom]

/-- The quotient map from the Hochschild complex of the cyclic bar construction is natural in the
algebra. -/
@[reassoc]
lemma cyclicBarChainMap_naturality (f : A →ₐ[R] A') :
    PrecyclicObject.hochschildComplexMap (CyclicObject.toPrecyclicMap
        ((ConnesCyclicObject.toCyclicObject _).map (algebraCyclicBarMap f))) ≫
        cyclicBarChainMap R A' =
      cyclicBarChainMap R A ≫ chainMap f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  have h := congrArg (fun φ ↦ φ.app n) (algebraCyclicBar.toPrecyclicIso_hom_naturality f)
  simp only [PrecyclicObject.comp_app] at h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, cyclicBarChainMap_f,
    cyclicBarChainMap_f, PrecyclicObject.hochschildComplexMap_f, Category.assoc,
    ← precyclicBarMap_app_comp_precyclicBarπ, reassoc_of% h]

/-- The comparison of mixed complexes is natural in the algebra. -/
@[reassoc]
lemma cyclicBarToMixedComplex_naturality (f : A →ₐ[R] A') :
    CyclicObject.mixedComplexMap
        ((ConnesCyclicObject.toCyclicObject _).map (algebraCyclicBarMap f)) ≫
        cyclicBarToMixedComplex R A' =
      cyclicBarToMixedComplex R A ≫ mixedComplexMap f := by
  refine MixedComplex.hom_ext ?_
  simp only [MixedComplex.comp_hom, cyclicBarToMixedComplex_hom, CyclicObject.mixedComplexMap_hom,
    mixedComplexMap_hom]
  have h := congrArg (HomologicalComplex.extendMap · embeddingDownNatDownInt)
    (cyclicBarChainMap_naturality f)
  simp only [HomologicalComplex.extendMap_comp] at h
  exact h

end Naturality

/-! ### The comparison is a quasi-isomorphism -/

section QuasiIso

variable (k B : Type u) [CommRing k] [Ring B] [Algebra k B]

/-- The comparison `hochschildSimplicialIso`, on Hochschild complexes. -/
private def hochschildChainComplexIsoCyclicBar : hochschildChainComplex k B B ≅
    ((ConnesCyclicObject.toCyclicObject _).obj
      (algebraCyclicBar k B)).toPrecyclic.hochschildComplex :=
  -- `toSimplicial` of a functor on `Λᵒᵖ` is that of its operator presentation by definition.
  (AlgebraicTopology.alternatingFaceMapComplex _).mapIso
      (algebraCyclicBar.hochschildSimplicialIso k B) ≪≫
    ((ConnesCyclicObject.toCyclicObject _).obj (algebraCyclicBar k B)).hochschildComplexIso.symm

variable {k B} in
private lemma hochschildChainComplexIsoCyclicBar_hom_f {n : ℕ} (a₀ : B) (x : Fin n → B) :
    ((hochschildChainComplexIsoCyclicBar k B).hom.f n).hom (a₀ ⊗ₜ tprod k x) =
      algebraCyclicBar.mk k (a := .mk n) (Fin.cons a₀ x) :=
  -- The component is, by definition, that of `hochschildSimplicialIso` followed by that of the
  -- inverse of `hochschildComplexIso`, which is the identity.
  (congrArg _ (algebraCyclicBar.hochschildSimplicialIso_hom_app_tmul_tprod a₀ x)).trans <|
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (CyclicObject.hochschildComplexIso_inv_f
      ((ConnesCyclicObject.toCyclicObject _).obj (algebraCyclicBar k B)) n)) _

/-- The quotient map onto the normalized complex, on the Hochschild chains with coefficients in `B`,
is the normalization of `TauCeti.normalizedBimoduleHochschildChainComplexπ`. -/
private lemma hochschildChainComplexIsoCyclicBar_hom_comp_cyclicBarChainMap :
    (hochschildChainComplexIsoCyclicBar k B).hom ≫ cyclicBarChainMap k B =
      normalizedBimoduleHochschildChainComplexπ k B B ≫
        (normalizedBimoduleHochschildChainComplexSelfIso k B).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [← cancel_mono (chainComplexXIso k B n).hom]
  refine ModuleCat.hom_ext (hochschildChains_hom_ext fun a₀ (x : Fin n → B) ↦ ?_)
  -- The components of the composites are the composites of the components by definition, so both
  -- sides are evaluated at `a₀ ⊗ x` one map at a time.
  have h₁ := congrArg (fun y ↦ (chainComplexXIso k B n).hom.hom
    (((cyclicBarChainMap k B).f n).hom y)) (hochschildChainComplexIsoCyclicBar_hom_f a₀ x)
  have h₂ := congrArg (normalizedBimoduleHochschildChainsSelfEquiv k B n)
    (normalizedBimoduleHochschildChainComplexπ_f_apply k B B (a₀ ⊗ₜ tprod k x))
  exact (h₁.trans (cyclicBarChainMap_f_mk k B _)).trans <| Eq.symm <|
    (normalizedBimoduleHochschildChainComplexSelfIso_hom_f_apply _).trans <|
      h₂.trans (normalizedBimoduleHochschildChainsSelfEquiv_mk_tmul_tprod a₀ x)

/-- **The normalization theorem** for the Hochschild complex of the cyclic bar construction. -/
instance quasiIso_cyclicBarChainMap : QuasiIso (cyclicBarChainMap k B) := by
  have h : QuasiIso (normalizedBimoduleHochschildChainComplexπ k B B ≫
        (normalizedBimoduleHochschildChainComplexSelfIso k B).hom) := inferInstance
  rwa [← hochschildChainComplexIsoCyclicBar_hom_comp_cyclicBarChainMap,
    quasiIso_iff_comp_left] at h

/-- **The comparison of mixed complexes is a quasi-isomorphism.** -/
theorem quasiIso_cyclicBarToMixedComplex :
    MixedComplex.quasiIso _ (cyclicBarToMixedComplex k B) := by
  rw [MixedComplex.mem_quasiIso_iff, cyclicBarToMixedComplex_hom]
  exact (HomologicalComplex.quasiIso_extendMap_iff _ _).2 inferInstance

/-- The cyclic homology of an algebra is that of its cyclic bar construction. -/
def cyclicBarCyclicHomologyIso (q : ℤ) :
    ((ConnesCyclicObject.toCyclicObject _).obj
        (algebraCyclicBar k B)).mixedComplex.cyclic.homology q ≅
      (mixedComplex k B).cyclic.homology q :=
  have := MixedComplex.quasiIso_cyclicMap (quasiIso_cyclicBarToMixedComplex k B)
  asIso (HomologicalComplex.homologyMap
    (MixedComplex.cyclicMap (cyclicBarToMixedComplex k B)) q)

/-- The identification of the cyclic homology is induced by the comparison of mixed complexes. -/
@[simp]
lemma cyclicBarCyclicHomologyIso_hom (q : ℤ) : (cyclicBarCyclicHomologyIso k B q).hom =
    HomologicalComplex.homologyMap (MixedComplex.cyclicMap (cyclicBarToMixedComplex k B)) q :=
  (rfl)

end QuasiIso

end normalizedHochschildChains

/-! ### Pointed monoid algebras -/

section PointedMonoid

open normalizedHochschildChains

variable (k P : Type u) [CommRing k] [MonoidWithZero P] (q : ℤ)

/-- **Cyclic homology of a pointed monoid algebra.** The cyclic homology of `k(P)` over `k` is the
reduced cyclic homology of `B^cy(P)` with coefficients in `k`. -/
def reducedCyclicBarCyclicHomologyIso :
    (CyclicObject.reducedCyclicHomology k q).obj
        ((ConnesCyclicObject.toCyclicObject _).obj (reducedCyclicBar P)) ≅
      (mixedComplex k (PointedMonoidAlgebra k P)).cyclic.homology q :=
  -- `toCyclicObject` commutes with postcomposition with `reducedFree k` by definition
  -- (`ConnesCyclicObject.toCyclicObject_comp_whiskering`).
  CyclicObject.reducedCyclicHomologyObjIso k q _ ≪≫
    (ConnesCyclicObject.toCyclicObject _ ⋙ CyclicObject.mixedComplexFunctor _ ⋙
      MixedComplex.cyclicFunctor _ ⋙ HomologicalComplex.homologyFunctor _ _ q).mapIso
        (reducedCyclicBarLinearIso k P) ≪≫ cyclicBarCyclicHomologyIso k _ q

/-- The identification of the cyclic homology of `k(P)` is induced by the linear splitting, followed
by the comparison of the cyclic bar construction with the normalized Hochschild mixed complex. -/
lemma reducedCyclicBarCyclicHomologyIso_hom :
    (reducedCyclicBarCyclicHomologyIso k P q).hom =
      (CyclicObject.reducedCyclicHomologyObjIso k q _).hom ≫
        (ConnesCyclicObject.toCyclicObject _ ⋙ CyclicObject.mixedComplexFunctor _ ⋙
          MixedComplex.cyclicFunctor _ ⋙ HomologicalComplex.homologyFunctor _ _ q).map
            (reducedCyclicBarLinearIso k P).hom ≫ (cyclicBarCyclicHomologyIso k _ q).hom :=
  (rfl)

/-- The inverse of the identification of the cyclic homology of `k(P)` is the inverse of the
comparison with the normalized Hochschild mixed complex, followed by the map induced by the inverse
of the linear splitting. -/
lemma reducedCyclicBarCyclicHomologyIso_inv :
    (reducedCyclicBarCyclicHomologyIso k P q).inv =
      ((cyclicBarCyclicHomologyIso k _ q).inv ≫
        (ConnesCyclicObject.toCyclicObject _ ⋙ CyclicObject.mixedComplexFunctor _ ⋙
          MixedComplex.cyclicFunctor _ ⋙ HomologicalComplex.homologyFunctor _ _ q).map
            (reducedCyclicBarLinearIso k P).inv) ≫
              (CyclicObject.reducedCyclicHomologyObjIso k q
                ((ConnesCyclicObject.toCyclicObject _).obj (reducedCyclicBar P))).inv :=
  (rfl)

variable {P}

/-- The identification of the cyclic homology of `k(P)` is natural in the monoid with zero. -/
@[reassoc]
lemma reducedCyclicBarCyclicHomologyIso_hom_naturality {Q : Type u} [MonoidWithZero Q]
    (φ : P →*₀ Q) :
    (CyclicObject.reducedCyclicHomology k q).map
        ((ConnesCyclicObject.toCyclicObject _).map (reducedCyclicBarMap φ)) ≫
        (reducedCyclicBarCyclicHomologyIso k Q q).hom =
      (reducedCyclicBarCyclicHomologyIso k P q).hom ≫ HomologicalComplex.homologyMap
        (MixedComplex.cyclicMap (mixedComplexMap (PointedMonoidAlgebra.map k φ))) q := by
  let F := ConnesCyclicObject.toCyclicObject (ModuleCat.{u} k) ⋙
    CyclicObject.mixedComplexFunctor _ ⋙ MixedComplex.cyclicFunctor _ ⋙
      HomologicalComplex.homologyFunctor _ _ q
  have h₁ : F.map (Functor.whiskerRight (reducedCyclicBarMap φ) (ModuleCat.reducedFree k)) ≫
      F.map (reducedCyclicBarLinearIso k Q).hom = F.map (reducedCyclicBarLinearIso k P).hom ≫
        F.map (algebraCyclicBarMap (PointedMonoidAlgebra.map k φ)) := by
    rw [← F.map_comp, ← F.map_comp, reducedCyclicBarLinearIso_hom_naturality]
  have h₂ : F.map (algebraCyclicBarMap (PointedMonoidAlgebra.map k φ)) ≫
      (cyclicBarCyclicHomologyIso k _ q).hom = (cyclicBarCyclicHomologyIso k _ q).hom ≫
        HomologicalComplex.homologyMap
          (MixedComplex.cyclicMap (mixedComplexMap (PointedMonoidAlgebra.map k φ))) q := by
    rw [cyclicBarCyclicHomologyIso_hom, cyclicBarCyclicHomologyIso_hom,
      ← HomologicalComplex.homologyMap_comp, ← MixedComplex.cyclicMap_comp,
      ← cyclicBarToMixedComplex_naturality, MixedComplex.cyclicMap_comp,
      HomologicalComplex.homologyMap_comp]
    -- The functor `F` sends a morphism to the induced map by definition.
    rfl
  refine (CyclicObject.reducedCyclicHomologyObjIso_hom_naturality_assoc k q _ _).trans <|
    (congrArg _ ?_).trans (Category.assoc _ _ _).symm
  -- The remaining morphisms are images under `F` by definition.
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h₁).trans <|
    (Category.assoc _ _ _).trans <| (congrArg _ h₂).trans (Category.assoc _ _ _).symm

end PointedMonoid

end TauCeti
