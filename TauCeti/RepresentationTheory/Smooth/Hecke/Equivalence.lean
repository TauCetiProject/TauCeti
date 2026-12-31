/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.Idempotented
public import TauCeti.RepresentationTheory.Smooth.Hecke.Module
import TauCeti.RingTheory.Idempotented.TensorProduct

/-!
# Recovering a smooth representation from a Hecke module

An idempotented Hecke algebra acts on a nondegenerate module `M`. If `e · m = m` for a
local unit `e`, the group action is `g · m = (λ_g e) · m`, where `λ_g e` is the left
translate of `e`. Left translation commutes with right convolution, so this action
uses the multiplication equivalence `H ⊗[H] M ≃ M` and is independent of the local unit.
The open stabilizer of `e` fixes `m`, giving a smooth representation.

* `TauCeti.HaarMeasureWithValues.representationOfHeckeModule` reconstructs the group action.
* `TauCeti.HaarMeasureWithValues.heckeModuleEquivalence` identifies smooth representations
  with nondegenerate Hecke modules by integration and reconstruction. Its unit and counit
  act as the identity on the underlying vectors.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, Theorem 2 and Lemma 4, pp. 12–13.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*,
  Springer, 2006, §4.2, Proposition 2, pp. 36–37.
-/

public section

noncomputable section

open CategoryTheory LocallyConstant
open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

universe u v w

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] (μ : HaarMeasureWithValues A G)

section Representation

variable {M : Type w} [AddCommGroup M] [Module (Unitization A (HeckeAlgebra μ)) M]
  [Module A M] [IsScalarTower A (Unitization A (HeckeAlgebra μ)) M]

/-- Left translation of a test function, followed by its action on the module. -/
private def translatedAction (g : G) : HeckeAlgebra μ →ₗ[A] Module.End A M :=
  (Algebra.lsmul A A M).toLinearMap ∘ₗ Unitization.inrHom A A (HeckeAlgebra μ) ∘ₗ
    (HeckeAlgebra.linearEquiv μ).symm.toLinearMap ∘ₗ compactlySupportedRep A G G A g ∘ₗ
    (HeckeAlgebra.linearEquiv μ).toLinearMap

private theorem translatedAction_apply (g : G) (f : HeckeAlgebra μ) (m : M) :
    translatedAction μ g f m =
      (↑(HeckeAlgebra.ofCompactlySupported (μ := μ)
        (compactlySupportedRep A G G A g f.toCompactlySupported)) :
        Unitization A (HeckeAlgebra μ)) • m := by
  simp [translatedAction, Algebra.lsmul_apply]

variable [IsIdempotented (HeckeAlgebra μ)] (hM : IsNondegenerate A (HeckeAlgebra μ) M)

/-- The operator acting on `f · m` by the left translate of `f` acting on `m`. -/
private def representationOfHeckeModuleOp (g : G) : Module.End A M :=
  have hH (f : HeckeAlgebra μ) : ∃ e : HeckeAlgebra μ, e * f = f := by
    obtain ⟨e, -, he⟩ := IsIdempotented.exists_isIdempotentElem {f}
    exact ⟨e, (he f (by simp)).1⟩
  (TensorOverSelf.lift (translatedAction μ g) fun f h m ↦ by
    simp only [translatedAction_apply, HeckeAlgebra.toCompactlySupported_mul,
      ← μ.convolution_compactlySupportedRep_left, smul_smul, ← Unitization.inr_mul]
    rw [← HeckeAlgebra.toCompactlySupported_mul,
      HeckeAlgebra.ofCompactlySupported_toCompactlySupported]).comp
    (TensorOverSelf.mulLinearEquiv hH hM).symm.toLinearMap

private theorem representationOfHeckeModuleOp_apply_smul (g : G) (f : HeckeAlgebra μ) (m : M) :
    representationOfHeckeModuleOp μ hM g ((f : Unitization A (HeckeAlgebra μ)) • m) =
      (↑(HeckeAlgebra.ofCompactlySupported (μ := μ)
        (compactlySupportedRep A G G A g f.toCompactlySupported)) :
        Unitization A (HeckeAlgebra μ)) • m := by
  have htmul (hH) : (TensorOverSelf.mulLinearEquiv hH hM).symm
      ((f : Unitization A (HeckeAlgebra μ)) • m) =
        BalancedTensorProduct.tmul A (Unitization A (HeckeAlgebra μ)) f m := by
    rw [LinearEquiv.symm_apply_eq, TensorOverSelf.mulLinearEquiv_apply, TensorOverSelf.mulMap_tmul]
  simp only [representationOfHeckeModuleOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    htmul, TensorOverSelf.lift_tmul, translatedAction_apply]

/-- The group representation on a nondegenerate Hecke module, obtained by translating
any local unit of the vector being acted on. -/
def representationOfHeckeModule : Representation A G M where
  toFun := representationOfHeckeModuleOp μ hM
  map_one' := by
    ext m
    obtain ⟨e, -, he⟩ := isNondegenerate_iff.1 hM m
    calc
      representationOfHeckeModuleOp μ hM 1 m =
          representationOfHeckeModuleOp μ hM 1 ((e : Unitization A (HeckeAlgebra μ)) • m) := by
        rw [he]
      _ = m := by
        rw [representationOfHeckeModuleOp_apply_smul, map_one, one_apply_eq_self]
        exact he
  map_mul' g h := by
    ext m
    obtain ⟨e, -, he⟩ := isNondegenerate_iff.1 hM m
    -- Expand both operators on the expression `e · m`, then compose translations.
    have key (k : G) := representationOfHeckeModuleOp_apply_smul μ hM k e m
    simp only [he] at key
    rw [mul_apply_eq_comp, key (g * h), key h, representationOfHeckeModuleOp_apply_smul]
    simp

/-- Acting by `g` on `f · m` translates the test function `f` on the left. -/
theorem representationOfHeckeModule_apply_smul (g : G) (f : HeckeAlgebra μ) (m : M) :
    representationOfHeckeModule μ hM g ((f : Unitization A (HeckeAlgebra μ)) • m) =
      (↑(HeckeAlgebra.ofCompactlySupported (μ := μ)
        (compactlySupportedRep A G G A g f.toCompactlySupported)) :
        Unitization A (HeckeAlgebra μ)) • m :=
  representationOfHeckeModuleOp_apply_smul μ hM g f m

/-- If `e` fixes `m`, then `g` acts on `m` by the translate of `e`. In particular,
for `e = e_U` the acting function is the indicator of `gU` divided by its volume. -/
theorem representationOfHeckeModule_apply_of_smul_eq (g : G) {e : HeckeAlgebra μ} {m : M}
    (he : (e : Unitization A (HeckeAlgebra μ)) • m = m) :
    representationOfHeckeModule μ hM g m =
      (↑(HeckeAlgebra.ofCompactlySupported (μ := μ)
        (compactlySupportedRep A G G A g e.toCompactlySupported)) :
        Unitization A (HeckeAlgebra μ)) • m := by
  conv_lhs => rw [← he]
  exact representationOfHeckeModule_apply_smul μ hM g e m

/-- On the image of the normalized indicator of `U`, the action of `g` is given by the
indicator of the left coset `gU`, scaled by the inverse of the volume of `U`. -/
theorem representationOfHeckeModule_apply_normalizedIndicator_smul (g : G) (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) (hvol : IsUnit (μ (U.toCompactOpens hU))) (m : M) :
    representationOfHeckeModule μ hM g
        ((↑(HeckeAlgebra.normalizedIndicator μ U hU hvol) :
          Unitization A (HeckeAlgebra μ)) • m) =
      (↑((↑hvol.unit⁻¹ : A) • HeckeAlgebra.ofCompactlySupported (μ := μ)
        ⟨compactOpenIndicator (g • U.toCompactOpens hU) 1,
          compactOpenIndicator_mem_compactlySupported _ _⟩) :
        Unitization A (HeckeAlgebra μ)) • m := by
  rw [representationOfHeckeModule_apply_smul, HeckeAlgebra.normalizedIndicator_eq_smul hvol,
    HeckeAlgebra.toCompactlySupported_smul, map_smul,
    compactlySupportedRep_apply_compactOpenIndicator, HeckeAlgebra.ofCompactlySupported_smul]

instance isSmooth_representationOfHeckeModule : (representationOfHeckeModule μ hM).IsSmooth where
  isOpen_stabilizer m := by
    obtain ⟨e, -, he⟩ := isNondegenerate_iff.1 hM m
    let ρ := compactlySupportedRep A G G A
    refine Subgroup.isOpen_mono ?_
      (Representation.IsSmooth.isOpen_stabilizer (ρ := ρ) e.toCompactlySupported)
    intro g hg
    rw [Representation.mem_stabilizer, representationOfHeckeModule_apply_of_smul_eq μ hM g he]
    rw [Representation.mem_stabilizer] at hg
    rw [hg]
    exact he

/-- Evaluating a test function by acting on `m` intertwines left translation with
the reconstructed group action. -/
private def moduleActionIntertwiningMap (m : M) :
    (compactlySupportedRep A G G A).IntertwiningMap (representationOfHeckeModule μ hM) where
  toLinearMap := ((Algebra.lsmul A A M).toLinearMap ∘ₗ Unitization.inrHom A A (HeckeAlgebra μ) ∘ₗ
    (HeckeAlgebra.linearEquiv μ).symm.toLinearMap).flip m
  isIntertwining' g := by
    ext f
    simpa [Algebra.lsmul_apply] using
      (representationOfHeckeModule_apply_smul μ hM g (HeckeAlgebra.ofCompactlySupported f) m).symm

private theorem moduleActionIntertwiningMap_apply (m : M) (f : compactlySupported A G A) :
    moduleActionIntertwiningMap μ hM m f =
      (↑(HeckeAlgebra.ofCompactlySupported (μ := μ) f) : Unitization A (HeckeAlgebra μ)) • m := by
  simp [moduleActionIntertwiningMap, Algebra.lsmul_apply]

/-- Integrating the reconstructed representation recovers the original action of every
Hecke function on the module. -/
@[simp]
theorem integratedAction_representationOfHeckeModule (f : HeckeAlgebra μ) (m : M) :
    integratedAction μ (representationOfHeckeModule μ hM) f.toCompactlySupported m =
      (f : Unitization A (HeckeAlgebra μ)) • m := by
  obtain ⟨e, -, he⟩ := isNondegenerate_iff.1 hM m
  have h := map_integratedAction μ (compactlySupportedRep A G G A)
    (moduleActionIntertwiningMap μ hM m) f.toCompactlySupported e.toCompactlySupported
  rw [integratedAction_regular, moduleActionIntertwiningMap_apply,
    moduleActionIntertwiningMap_apply] at h
  rw [← HeckeAlgebra.toCompactlySupported_mul] at h
  simp only [HeckeAlgebra.ofCompactlySupported_toCompactlySupported] at h
  rw [Unitization.inr_mul, mul_smul, he] at h
  exact h.symm

/-- Integrating and extending by coefficient scalars recovers the original unitization action. -/
@[simp]
theorem integratedActionAlgHom_representationOfHeckeModule
    (r : Unitization A (HeckeAlgebra μ)) (m : M) :
    integratedActionAlgHom μ (representationOfHeckeModule μ hM) r m = r • m := by
  rw [integratedActionAlgHom_apply, integratedAction_representationOfHeckeModule,
    ← IsScalarTower.algebraMap_smul (A := Unitization A (HeckeAlgebra μ)), ← add_smul,
    Unitization.algebraMap_eq_inl, Unitization.inl_fst_add_inr_snd_eq]

/-- Every Hecke module map intertwines the reconstructed group actions. -/
theorem map_representationOfHeckeModule {N : Type*} [AddCommGroup N]
    [Module (Unitization A (HeckeAlgebra μ)) N] [Module A N]
    [IsScalarTower A (Unitization A (HeckeAlgebra μ)) N]
    (hN : IsNondegenerate A (HeckeAlgebra μ) N) (f : M →ₗ[Unitization A (HeckeAlgebra μ)] N)
    (g : G) (m : M) :
    f (representationOfHeckeModule μ hM g m) = representationOfHeckeModule μ hN g (f m) := by
  obtain ⟨e, -, he⟩ := isNondegenerate_iff.1 hM m
  have hfe : (e : Unitization A (HeckeAlgebra μ)) • f m = f m := by rw [← map_smul, he]
  rw [representationOfHeckeModule_apply_of_smul_eq μ hM g he,
    representationOfHeckeModule_apply_of_smul_eq μ hN g hfe, map_smul]

end Representation

section Category

open scoped ModuleCat.Algebra

variable [IsIdempotented (HeckeAlgebra μ)]

/-- The functor from nondegenerate Hecke modules to smooth representations. It keeps the
underlying coefficient module and equips it with the reconstructed action of the group. -/
@[expose] def smoothRepOfHeckeModuleFunctor :
    NondegMod.{w} A (HeckeAlgebra μ) ⥤ SmoothRep.{w} A G where
  obj M := SmoothRep.of (representationOfHeckeModule μ M.isNondegenerate)
  map {M N} f := ObjectProperty.homMk (Rep.ofHom
    ⟨f.hom.hom.restrictScalars A,
      fun g ↦ LinearMap.ext <| map_representationOfHeckeModule μ M.isNondegenerate
        N.isNondegenerate f.hom.hom g⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The group action on the object of `smoothRepOfHeckeModuleFunctor` is the reconstructed
action on the original module. -/
@[simp]
theorem smoothRepOfHeckeModuleFunctor_obj_ρ (M : NondegMod.{w} A (HeckeAlgebra μ)) :
    ((smoothRepOfHeckeModuleFunctor μ).obj M).obj.ρ =
      representationOfHeckeModule μ M.isNondegenerate :=
  (rfl)

/-- The functor leaves the underlying function of a Hecke module map unchanged. -/
@[simp]
theorem smoothRepOfHeckeModuleFunctor_map_apply {M N : NondegMod.{w} A (HeckeAlgebra μ)}
    (f : M ⟶ N) (m : M.obj) :
    ((smoothRepOfHeckeModuleFunctor μ).map f).hom.hom m = f.hom.hom m :=
  (rfl)

instance linear_smoothRepOfHeckeModuleFunctor : (smoothRepOfHeckeModuleFunctor μ).Linear A where
  map_smul _ _ := rfl

variable {V : Type w} [AddCommGroup V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth]

/-- Recovering the group action on an integrated module gives the original group action. -/
theorem representationOfHeckeModule_heckeModule_apply
    [Module A (heckeModule μ ρ)]
    [IsScalarTower A (Unitization A (HeckeAlgebra μ)) (heckeModule μ ρ)]
    (hM : IsNondegenerate A (HeckeAlgebra μ) (heckeModule μ ρ)) (g : G) (v : heckeModule μ ρ) :
    representationOfHeckeModule μ hM g v = (ρ g (v : V) : heckeModule μ ρ) := by
  obtain ⟨e, -, he⟩ := isNondegenerate_iff.1 hM v
  have hfix : integratedAction μ ρ e.toCompactlySupported (v : V) = (v : V) := by
    rw [← integratedActionAlgHom_inr μ ρ e (v : V), ← heckeModule_smul μ ρ _ v]
    exact he
  let f : HeckeAlgebra μ :=
    .ofCompactlySupported (compactlySupportedRep A G G A g e.toCompactlySupported)
  -- The projection reads the translated function used to construct `f` above.
  have hf : f.toCompactlySupported = compactlySupportedRep A G G A g e.toCompactlySupported := rfl
  have htranslated : integratedAction μ ρ f.toCompactlySupported (v : V) = ρ g (v : V) := by
    rw [hf, integratedAction_compactlySupportedRep μ ρ g e.toCompactlySupported (v : V), hfix]
  rw [representationOfHeckeModule_apply_of_smul_eq μ hM g he, heckeModule_smul μ ρ f v,
    integratedActionAlgHom_inr μ ρ f (v : V)]
  exact htranslated

/-- Restricting the integrated action to the coefficient ring recovers the original scalars. -/
private def heckeModuleCoeffEquiv : V ≃ₗ[A] heckeModule μ ρ where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c v := (heckeModule_coeff_smul μ ρ c v).symm

/-- Integrating the reconstructed representation is the original module on the same carrier. -/
private def heckeModuleRoundTripEquiv (M : NondegMod.{w} A (HeckeAlgebra μ)) :
    heckeModule μ (representationOfHeckeModule μ M.isNondegenerate) ≃ₗ[
      Unitization A (HeckeAlgebra μ)] M.obj where
  toFun m := m
  invFun m := m
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := (heckeModule_smul μ _ r m).trans
    (integratedActionAlgHom_representationOfHeckeModule μ M.isNondegenerate r (m : M.obj))

end Category

section Equivalence

open scoped ModuleCat.Algebra

variable (hG : HasCofinalUnitProOrder A G) {U₀ : OpenSubgroup G}
  (hU₀ : IsCompact (U₀ : Set G)) (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀)))

/-- The integrated action identifies smooth representations with nondegenerate Hecke modules.
The inverse reconstructs the group action by translating local units. -/
def heckeModuleEquivalence : SmoothRep.{w} A G ≌ NondegMod.{w} A (HeckeAlgebra μ) := by
  letI := HeckeAlgebra.isIdempotented hG hU₀ h₀
  refine
    { functor := heckeModuleFunctor μ hG hU₀ h₀
      inverse := smoothRepOfHeckeModuleFunctor μ
      unitIso := NatIso.ofComponents (fun V ↦ SmoothRep.mkIso
        (heckeModuleCoeffEquiv μ V.obj.ρ) fun g ↦ ?_) fun f ↦ ?_
      counitIso := NatIso.ofComponents (fun M ↦
        (nondegenerateModuleProperty.{w} A (HeckeAlgebra μ)).fullyFaithfulι.preimageIso
          (heckeModuleRoundTripEquiv μ M).toModuleIso) fun f ↦ ?_
      functor_unitIso_comp := fun V ↦ ?_ }
  · ext v
    exact (representationOfHeckeModule_heckeModule_apply μ _ _ g v).symm
  · ext v
    rfl
  · ext m
    rfl
  · ext v
    rfl

/-- The forward functor of the equivalence is the integrated action. -/
@[simp]
theorem heckeModuleEquivalence_functor :
    (heckeModuleEquivalence μ hG hU₀ h₀).functor = heckeModuleFunctor μ hG hU₀ h₀ :=
  (rfl)

/-- The inverse functor of the equivalence reconstructs the group action. -/
@[simp]
theorem heckeModuleEquivalence_inverse :
    letI := HeckeAlgebra.isIdempotented hG hU₀ h₀
    (heckeModuleEquivalence μ hG hU₀ h₀).inverse = smoothRepOfHeckeModuleFunctor μ :=
  (rfl)

-- Both functors reuse the input carrier when equipping it with the new action. This gives
-- the carrier equalities by reduction here. The component formulas use these equalities
-- to transport vectors, so their statements also type-check when the equivalence is opaque.

/-- Integrating and then reconstructing preserves the underlying type of vectors. -/
theorem heckeModuleEquivalence_unit_carrier (V : SmoothRep.{w} A G) :
    (V.obj : Type w) =
      ((heckeModuleEquivalence μ hG hU₀ h₀).inverse.obj
        ((heckeModuleEquivalence μ hG hU₀ h₀).functor.obj V)).obj :=
  (rfl)

/-- Reconstructing and then integrating preserves the underlying type of vectors. -/
theorem heckeModuleEquivalence_counit_carrier (M : NondegMod.{w} A (HeckeAlgebra μ)) :
    (M.obj : Type w) =
      ((heckeModuleEquivalence μ hG hU₀ h₀).functor.obj
        ((heckeModuleEquivalence μ hG hU₀ h₀).inverse.obj M)).obj :=
  (rfl)

-- Match the applications before simp rewrites the functor composition and identity
-- implicit in the source and target of each component.

/-- The unit of the Hecke module equivalence keeps each vector under the carrier identification. -/
@[simp↓]
theorem heckeModuleEquivalence_unitIso_hom_app_hom_hom_apply
    (V : SmoothRep.{w} A G) (v : V.obj) :
    ((heckeModuleEquivalence μ hG hU₀ h₀).unitIso.hom.app V).hom.hom v =
      cast (heckeModuleEquivalence_unit_carrier μ hG hU₀ h₀ V) v :=
  (rfl)

/-- The inverse of the unit keeps each vector under the carrier identification. -/
@[simp↓]
theorem heckeModuleEquivalence_unitIso_inv_app_hom_hom_apply
    (V : SmoothRep.{w} A G)
    (v : ((heckeModuleEquivalence μ hG hU₀ h₀).inverse.obj
      ((heckeModuleEquivalence μ hG hU₀ h₀).functor.obj V)).obj) :
    ((heckeModuleEquivalence μ hG hU₀ h₀).unitIso.inv.app V).hom.hom v =
      cast (heckeModuleEquivalence_unit_carrier μ hG hU₀ h₀ V).symm v :=
  (rfl)

/-- The counit of the Hecke module equivalence keeps each vector under the carrier
identification. -/
@[simp↓]
theorem heckeModuleEquivalence_counitIso_hom_app_hom_hom_apply
    (M : NondegMod.{w} A (HeckeAlgebra μ))
    (m : ((heckeModuleEquivalence μ hG hU₀ h₀).functor.obj
      ((heckeModuleEquivalence μ hG hU₀ h₀).inverse.obj M)).obj) :
    ((heckeModuleEquivalence μ hG hU₀ h₀).counitIso.hom.app M).hom.hom m =
      cast (heckeModuleEquivalence_counit_carrier μ hG hU₀ h₀ M).symm m :=
  (rfl)

/-- The inverse of the counit keeps each vector under the carrier identification. -/
@[simp↓]
theorem heckeModuleEquivalence_counitIso_inv_app_hom_hom_apply
    (M : NondegMod.{w} A (HeckeAlgebra μ)) (m : M.obj) :
    ((heckeModuleEquivalence μ hG hU₀ h₀).counitIso.inv.app M).hom.hom m =
      cast (heckeModuleEquivalence_counit_carrier μ hG hU₀ h₀ M) m :=
  (rfl)

instance linear_heckeModuleEquivalence_functor :
    (heckeModuleEquivalence μ hG hU₀ h₀ : SmoothRep.{w} A G ≌ _).functor.Linear A :=
  inferInstanceAs ((heckeModuleFunctor μ hG hU₀ h₀ : SmoothRep.{w} A G ⥤ _).Linear A)

end Equivalence

end TauCeti.HaarMeasureWithValues
