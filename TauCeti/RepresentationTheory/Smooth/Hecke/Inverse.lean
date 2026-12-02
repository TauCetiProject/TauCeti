/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.Idempotented
public import TauCeti.RepresentationTheory.Smooth.Hecke.Module
public import TauCeti.RingTheory.Idempotented.Multiplier

/-!
# From nondegenerate Hecke modules to smooth representations

Let `G` be a locally profinite group, `A` a commutative ring such that `G` has a cofinal family of
compact open subgroups of pro-order invertible in `A` (`TauCeti.HasCofinalUnitProOrder A G`), and
`μ` an `A`-valued Haar measure giving one compact open subgroup a unit volume, so that the Hecke
algebra `H(G, A)` is idempotented (`TauCeti.HeckeAlgebra.isIdempotented`).

Left translation `(λ_g f)(x) = f(g⁻¹ x)` acts on `H(G, A)` by left multipliers,
`λ_g (f₁ ⋆ f₂) = λ_g f₁ ⋆ f₂` (`TauCeti.HeckeAlgebra.leftTranslation_mul`). So on a nondegenerate
`H(G, A)`-module `M`, `g · m = (λ_g e) · m` for any idempotent `e` fixing `m` defines a
representation of `G` (`TauCeti.multiplierRep`). For `e = e_U` this is the action
`g · m = (δ_g ⋆ e_U) · m` with `δ_g ⋆ e_U = μ(U)⁻¹ 1_{gU}`. Every `m` is fixed by the compact open
subgroups fixing such an `e` on the left, so the representation is smooth, and this gives a functor
`NondegMod A H(G, A) ⥤ SmoothRep A G` (`TauCeti.HaarMeasureWithValues.heckeModuleInverse`).

Starting from a smooth representation `V`, the integrated action of `λ_g e` is `ρ(g) (e · v)`, so
the construction returns `V` itself: the composite of `heckeModuleFunctor` with
`heckeModuleInverse` is isomorphic to the identity of `SmoothRep A G`
(`TauCeti.HaarMeasureWithValues.heckeModuleFunctorCompInverseIso`).

## Main definitions

* `TauCeti.HeckeAlgebra.leftTranslation μ`: the representation of `G` on `H(G, A)` by left
  translation.
* `TauCeti.HaarMeasureWithValues.heckeModuleInverse`: the functor
  `NondegMod A H(G, A) ⥤ SmoothRep A G`, `g · m = (λ_g e) · m`.
* `TauCeti.HaarMeasureWithValues.heckeModuleFunctorCompInverseIso`: the isomorphism
  `heckeModuleFunctor ⋙ heckeModuleInverse ≅ 𝟭 (SmoothRep A G)`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, Theorem 2 and Lemma 4, pp. 12–13.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.2, Propositions 1–2, pp. 35–37.
-/

public section

open CategoryTheory LocallyConstant Representation

universe w u v

namespace TauCeti

namespace HeckeAlgebra

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]

section Translation

variable [ContinuousConstSMul G G] (μ : HaarMeasureWithValues A G)

/-- **Left translation** on the Hecke algebra, `(λ_g f)(x) = f(g⁻¹ x)`. -/
@[expose] noncomputable def leftTranslation : Representation A G (HeckeAlgebra μ) where
  toFun g := (linearEquiv μ).symm.toLinearMap ∘ₗ compactlySupportedRep A G G A g ∘ₗ
    (linearEquiv μ).toLinearMap
  map_one' := LinearMap.ext fun f ↦ HeckeAlgebra.ext (by simp)
  map_mul' g₁ g₂ := LinearMap.ext fun f ↦ HeckeAlgebra.ext (by simp)

/-- Left translation on the Hecke algebra is `compactlySupportedRep` on the underlying
functions. -/
@[simp]
theorem toCompactlySupported_leftTranslation (g : G) (f : HeckeAlgebra μ) :
    (leftTranslation μ g f).toCompactlySupported =
      compactlySupportedRep A G G A g f.toCompactlySupported := by
  simp [leftTranslation]

end Translation

/-- **Left translations are left multipliers**: `λ_g (f₁ ⋆ f₂) = λ_g f₁ ⋆ f₂`. -/
theorem leftTranslation_mul [IsTopologicalGroup G] [T2Space G] (μ : HaarMeasureWithValues A G)
    (g : G) (f₁ f₂ : HeckeAlgebra μ) :
    leftTranslation μ g (f₁ * f₂) = leftTranslation μ g f₁ * f₂ :=
  HeckeAlgebra.ext (by
    simp [HaarMeasureWithValues.convolution_compactlySupportedRep_left])

/-- Every element of the Hecke algebra of a nonarchimedean group is fixed by left translation by
a compact open subgroup. -/
theorem exists_openSubgroup_forall_leftTranslation_eq [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] {μ : HaarMeasureWithValues A G} (f : HeckeAlgebra μ) :
    ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ ∀ u ∈ U, leftTranslation μ u f = f := by
  obtain ⟨U, hUc, hU⟩ := LocallyConstant.exists_isCompact_openSubgroup_forall_mul_eq
    (LocallyConstant.mem_compactlySupported.1 f.toCompactlySupported.property)
  refine ⟨U, hUc, fun u hu ↦ HeckeAlgebra.ext (Subtype.ext (LocallyConstant.ext fun x ↦ ?_))⟩
  rw [toCompactlySupported_leftTranslation, compactlySupportedRep_apply_coe, smul_eq_mul]
  exact (hU _ (U.inv_mem hu) x).1

/-- Left translation on the Hecke algebra of a nonarchimedean, weakly locally compact group is
smooth. -/
theorem isSmooth_leftTranslation [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]
    (μ : HaarMeasureWithValues A G) : IsSmooth (leftTranslation μ) :=
  ⟨fun f ↦ by
    obtain ⟨U, -, hU⟩ := exists_openSubgroup_forall_leftTranslation_eq f
    exact Subgroup.isOpen_mono (H₁ := (U : Subgroup G)) (fun u hu ↦ hU u hu) U.isOpen⟩

/-- **The Hecke algebra acts on itself by convolution.** The integrated action of `f` on the
left-translation representation of `H(G, A)` is left multiplication by `f`:
`∫ f(g) λ_g e dμ(g) = f ⋆ e`. -/
theorem integratedAction_leftTranslation [IsTopologicalGroup G] [T2Space G]
    (μ : HaarMeasureWithValues A G) [IsSmooth (leftTranslation μ)] (f e : HeckeAlgebra μ) :
    HaarMeasureWithValues.integratedAction μ (leftTranslation μ) f.toCompactlySupported e =
      f * e := by
  refine HeckeAlgebra.ext (Subtype.ext (LocallyConstant.ext fun x ↦ ?_))
  let ev : HeckeAlgebra μ →ₗ[A] A :=
    { toFun h := (h.toCompactlySupported : LocallyConstant G A) x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  change ev _ = _
  rw [HaarMeasureWithValues.integratedAction_apply,
    ← HaarMeasureWithValues.integral_comp_comm, toCompactlySupported_mul,
    HaarMeasureWithValues.convolution_apply]
  congr 1
  ext y
  simp only [compactlySupported.map_apply, Representation.orbitIntegrand_apply,
    compactlySupported.sliceRight_apply, HaarMeasureWithValues.convolutionKernel_apply, map_smul,
    smul_eq_mul]
  change _ * ((leftTranslation μ y e).toCompactlySupported : LocallyConstant G A) x = _
  rw [toCompactlySupported_leftTranslation, compactlySupportedRep_apply_coe, smul_eq_mul]

end HeckeAlgebra

namespace HaarMeasureWithValues

variable {A : Type u} {G : Type v} [CommRing A] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] (μ : HaarMeasureWithValues A G)
  (hG : HasCofinalUnitProOrder A G) {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
  (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀)))

/-- The functor `NondegMod A H(G, A) ⥤ Rep A G` sending a nondegenerate Hecke module `M` to its
underlying `A`-module with `g · m = (λ_g e) · m` for any idempotent `e` fixing `m`. -/
@[expose] noncomputable def heckeModuleRep : NondegMod.{w} A (HeckeAlgebra μ) ⥤ Rep.{w} A G :=
  haveI := HeckeAlgebra.isIdempotented hG hU₀ h₀
  NondegMod.multiplierRepFunctor (HeckeAlgebra.leftTranslation μ)
    (HeckeAlgebra.leftTranslation_mul μ)

/-- On a nondegenerate Hecke module, `g · m = (λ_g e) · m` for every `e` with `e · m = m`. -/
theorem heckeModuleRep_obj_ρ_apply_of_smul_eq (M : NondegMod.{w} A (HeckeAlgebra μ))
    {e : HeckeAlgebra μ} {m : M.obj} (hm : (e : Unitization A (HeckeAlgebra μ)) • m = m)
    (g : G) :
    ((heckeModuleRep μ hG hU₀ h₀).obj M).ρ g m =
      (HeckeAlgebra.leftTranslation μ g e : Unitization A (HeckeAlgebra μ)) • m :=
  haveI := HeckeAlgebra.isIdempotented hG hU₀ h₀
  NondegMod.multiplierRepObj_ρ_apply_of_smul_eq _ (HeckeAlgebra.leftTranslation_mul μ) M hm g

/-- **Nondegenerate Hecke modules are smooth representations.** A vector fixed by an idempotent
`e` is fixed by every compact open subgroup fixing `e` under left translation. -/
theorem isSmooth_heckeModuleRep_obj (M : NondegMod.{w} A (HeckeAlgebra μ)) :
    IsSmooth ((heckeModuleRep μ hG hU₀ h₀).obj M).ρ := by
  have := hG.nonarchimedeanGroup
  have := hG.locallyCompactSpace
  have := HeckeAlgebra.isIdempotented hG hU₀ h₀
  refine ⟨fun (m : M.obj) ↦ ?_⟩
  obtain ⟨e, -, hm⟩ := isNondegenerate_iff.1 M.isNondegenerate m
  obtain ⟨U, -, hU⟩ := HeckeAlgebra.exists_openSubgroup_forall_leftTranslation_eq e
  refine Subgroup.isOpen_mono (H₁ := (U : Subgroup G)) (fun u hu ↦ ?_) U.isOpen
  change ((heckeModuleRep μ hG hU₀ h₀).obj M).ρ u m = m
  rw [heckeModuleRep_obj_ρ_apply_of_smul_eq μ hG hU₀ h₀ M hm, hU u hu, hm]

/-- **The inverse of the Hecke-module functor**: the functor
`NondegMod A H(G, A) ⥤ SmoothRep A G` sending a nondegenerate Hecke module `M` to the smooth
representation `g · m = (λ_g e) · m`, for any idempotent `e` fixing `m`; for `e = e_U` this is
`(δ_g ⋆ e_U) · m`. -/
@[expose] noncomputable def heckeModuleInverse :
    NondegMod.{w} A (HeckeAlgebra μ) ⥤ SmoothRep.{w} A G :=
  ObjectProperty.lift _ (heckeModuleRep μ hG hU₀ h₀) (isSmooth_heckeModuleRep_obj μ hG hU₀ h₀)

/-- The functor `heckeModuleInverse` is the identity on underlying vectors of morphisms. -/
@[simp]
theorem heckeModuleInverse_map_hom_hom_apply {M N : NondegMod.{w} A (HeckeAlgebra μ)}
    (f : M ⟶ N) (m : M.obj) :
    ((heckeModuleInverse μ hG hU₀ h₀).map f).hom.hom m = f.hom.hom m :=
  rfl

/-- The unital extension of the integrated action sends `algebraMap A (A ⊕ H(G, A)) a` to
`a`. -/
theorem integratedActionAlgHom_algebraMap {V : Type w} [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) [ρ.IsSmooth] (a : A) (v : V) :
    integratedActionAlgHom μ ρ (algebraMap A _ a) v = a • v := by
  simp

/-- On the Hecke module of a smooth representation `V`, the action `g · v = (λ_g e) · v` of
`heckeModuleRep` is the action of `V`: `(λ_g e) · v = ρ(g) (e · v) = ρ(g) v`. -/
theorem heckeModuleRep_obj_heckeModuleFunctor_obj_ρ_apply (V : SmoothRep.{w} A G) (g : G)
    (v : V.obj.V) :
    ((heckeModuleRep μ hG hU₀ h₀).obj ((heckeModuleFunctor μ hG hU₀ h₀).obj V)).ρ g v =
      V.obj.ρ g v := by
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le ⟨V.obj.ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩
  have hunit := μ.isUnit_apply_toCompactOpens_of_hasUnitProOrder hU₀ h₀ hKc hKu
  set e := HeckeAlgebra.normalizedIndicator μ K hKc hunit
  have hv : integratedAction μ V.obj.ρ e.toCompactlySupported v = v :=
    integratedAction_normalizedIndicator_eq_self_of_forall μ V.obj.ρ hunit fun g hg ↦ hK hg
  have hm : (e : Unitization A (HeckeAlgebra μ)) • (show heckeModule μ V.obj.ρ from v) = v := by
    rw [heckeModule_smul, integratedActionAlgHom_inr]
    exact hv
  have hg : ((HeckeAlgebra.leftTranslation μ g e : HeckeAlgebra μ) :
      Unitization A (HeckeAlgebra μ)) • (show heckeModule μ V.obj.ρ from v) = V.obj.ρ g v := by
    rw [heckeModule_smul, integratedActionAlgHom_inr,
      HeckeAlgebra.toCompactlySupported_leftTranslation, integratedAction_compactlySupportedRep,
      hv]
  exact (heckeModuleRep_obj_ρ_apply_of_smul_eq μ hG hU₀ h₀ _ hm g).trans hg

/-- The underlying `A`-linear equivalence of `heckeModuleFunctorCompInverseIso` at `V`: the
identity of `V`. -/
noncomputable def heckeModuleFunctorCompInverseLinearEquiv (V : SmoothRep.{w} A G) :
    ((heckeModuleFunctor μ hG hU₀ h₀ ⋙ heckeModuleInverse μ hG hU₀ h₀).obj V).obj.V ≃ₗ[A]
      V.obj.V where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' a v := integratedActionAlgHom_algebraMap μ V.obj.ρ a v
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The Hecke-module functor followed by its inverse is the identity.** For a smooth
representation `V`, `(λ_g e) · v = ρ(g) (e · v) = ρ(g) v` whenever `e · v = v`. -/
noncomputable def heckeModuleFunctorCompInverseIso :
    heckeModuleFunctor μ hG hU₀ h₀ ⋙ heckeModuleInverse μ hG hU₀ h₀ ≅ 𝟭 (SmoothRep.{w} A G) :=
  NatIso.ofComponents
    (fun V ↦ SmoothRep.mkIso (heckeModuleFunctorCompInverseLinearEquiv μ hG hU₀ h₀ V)
      fun g ↦ LinearMap.ext fun v ↦
        heckeModuleRep_obj_heckeModuleFunctor_obj_ρ_apply μ hG hU₀ h₀ V g v)
    fun _ ↦ rfl

/-- **The integrated action recovers the module structure.** On the smooth representation
`heckeModuleInverse M` of a nondegenerate Hecke module `M`, the integrated action of `f` is the
action of `f` on `M`: `∫ f(g) (λ_g e) · m dμ(g) = (f ⋆ e) · m = f · m` for `e · m = m`. -/
theorem integratedAction_heckeModuleInverse_obj (M : NondegMod.{w} A (HeckeAlgebra μ))
    (f : HeckeAlgebra μ) (m : M.obj) :
    integratedAction μ ((heckeModuleInverse μ hG hU₀ h₀).obj M).obj.ρ f.toCompactlySupported m =
      ((f : Unitization A (HeckeAlgebra μ)) • m : M.obj) := by
  have := hG.nonarchimedeanGroup
  have := hG.locallyCompactSpace
  have := HeckeAlgebra.isIdempotented hG hU₀ h₀
  have := HeckeAlgebra.isSmooth_leftTranslation μ
  obtain ⟨e, -, hm⟩ := isNondegenerate_iff.1 M.isNondegenerate m
  have : IsSmooth (NondegMod.multiplierRepObj (HeckeAlgebra.leftTranslation μ)
      (HeckeAlgebra.leftTranslation_mul μ) M).ρ :=
    isSmooth_heckeModuleRep_obj μ hG hU₀ h₀ M
  have key := map_integratedAction μ (HeckeAlgebra.leftTranslation μ)
    (NondegMod.smulIntertwiningMap _ (HeckeAlgebra.leftTranslation_mul μ) M m)
    f.toCompactlySupported e
  rw [HeckeAlgebra.integratedAction_leftTranslation] at key
  have h₁ : NondegMod.smulIntertwiningMap _ (HeckeAlgebra.leftTranslation_mul μ) M m e = m := hm
  have h₂ : NondegMod.smulIntertwiningMap _ (HeckeAlgebra.leftTranslation_mul μ) M m (f * e) =
      ((f : Unitization A (HeckeAlgebra μ)) • m : M.obj) := by
    rw [NondegMod.smulIntertwiningMap_apply, Unitization.inr_mul, ← smul_smul, hm]
  exact (congrArg (integratedAction μ (NondegMod.multiplierRepObj _
    (HeckeAlgebra.leftTranslation_mul μ) M).ρ f.toCompactlySupported) h₁).symm.trans
    (key.symm.trans h₂)

/-- On the Hecke module of `heckeModuleInverse M`, the unitization `A ⊕ H(G, A)` acts as on
`M`. -/
theorem integratedActionAlgHom_heckeModuleInverse_obj (M : NondegMod.{w} A (HeckeAlgebra μ))
    (x : Unitization A (HeckeAlgebra μ)) (m : M.obj) :
    integratedActionAlgHom μ ((heckeModuleInverse μ hG hU₀ h₀).obj M).obj.ρ x m =
      (x • m : M.obj) := by
  have h : ((algebraMap A (Unitization A (HeckeAlgebra μ)) x.fst • m : M.obj) +
      ((x.snd : Unitization A (HeckeAlgebra μ)) • m : M.obj) : M.obj) = (x • m : M.obj) := by
    rw [← add_smul, Unitization.algebraMap_eq_inl, Unitization.inl_fst_add_inr_snd_eq]
  refine (integratedActionAlgHom_apply μ ((heckeModuleInverse μ hG hU₀ h₀).obj M).obj.ρ x
    (show ((heckeModuleInverse μ hG hU₀ h₀).obj M).obj.V from m)).trans ?_
  rw [integratedAction_heckeModuleInverse_obj]
  exact h

/-- The underlying linear equivalence of `heckeModuleInverseCompFunctorIso` at `M`: the identity
of `M`. -/
noncomputable def heckeModuleInverseCompFunctorLinearEquiv (M : NondegMod.{w} A (HeckeAlgebra μ)) :
    ((heckeModuleInverse μ hG hU₀ h₀ ⋙ heckeModuleFunctor μ hG hU₀ h₀).obj M).obj ≃ₗ[
      Unitization A (HeckeAlgebra μ)] M.obj where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' x m := integratedActionAlgHom_heckeModuleInverse_obj μ hG hU₀ h₀ M x m
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The inverse followed by the Hecke-module functor is the identity.** The integrated action of
`heckeModuleInverse M` is the action of `H(G, A)` on `M`. -/
noncomputable def heckeModuleInverseCompFunctorIso :
    heckeModuleInverse μ hG hU₀ h₀ ⋙ heckeModuleFunctor μ hG hU₀ h₀ ≅
      𝟭 (NondegMod.{w} A (HeckeAlgebra μ)) :=
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _
      (heckeModuleInverseCompFunctorLinearEquiv μ hG hU₀ h₀ M).toModuleIso)
    fun _ ↦ rfl

/-- **Smooth representations are nondegenerate Hecke modules.** If `G` has a cofinal family of
compact open subgroups of pro-order invertible in `A` and `μ` gives one compact open subgroup a
unit volume, then `V ↦ (V, f · v = ∫ f(g) ρ(g) v dμ(g))` is an equivalence of categories
`SmoothRep A G ≌ NondegMod A H(G, A)`, with inverse `g · m = (λ_g e) · m` for `e · m = m`. -/
noncomputable def heckeModuleEquivalence :
    SmoothRep.{w} A G ≌ NondegMod.{w} A (HeckeAlgebra μ) :=
  .mk (heckeModuleFunctor μ hG hU₀ h₀) (heckeModuleInverse μ hG hU₀ h₀)
    (heckeModuleFunctorCompInverseIso μ hG hU₀ h₀).symm
    (heckeModuleInverseCompFunctorIso μ hG hU₀ h₀)

end HaarMeasureWithValues

end TauCeti
