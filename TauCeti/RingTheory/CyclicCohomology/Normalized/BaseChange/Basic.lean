/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Multilinear.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.MixedComplex.Functor.Basic
public import TauCeti.RingTheory.CyclicCohomology.Normalized.MixedComplex
import TauCeti.LinearAlgebra.TensorProduct.ZSMul

/-!
# Base change of the normalized Hochschild mixed complex

Let `R → S` be a homomorphism of commutative rings and `A` an `R`-algebra. The normalized
Hochschild chains of the `S`-algebra `S ⊗[R] A` over `S` are the extension of scalars of those of
`A` over `R`, by

`s ⊗ (a₀ ⊗ ⋯ ⊗ aₙ) ↦ s • ((1 ⊗ a₀) ⊗ ⋯ ⊗ (1 ⊗ aₙ))`,

and this identification commutes with the Hochschild boundary `b` and with Connes' operator `B`.
Hence the normalized Hochschild mixed complex commutes with extension of scalars, with no flatness
hypothesis on `S` or on `A`; the statements on complexes assume that the universe of `S` contains
that of `R`. Flatness of `S` is needed only to pass to homology, which is
done in `TauCeti.RingTheory.CyclicCohomology.Normalized.BaseChange.Homology`.

## Main definitions

* `TauCeti.normalizedHochschildChains.baseChangeEquiv`: the `S`-linear equivalence
  `S ⊗[R] C_n(A/R) ≃ C_n(S ⊗[R] A / S)`.
* `TauCeti.normalizedHochschildChains.chainComplexBaseChangeIso`: the resulting isomorphism of
  normalized Hochschild complexes.
* `TauCeti.normalizedHochschildChains.mixedComplexBaseChangeIso`: the resulting isomorphism of
  normalized Hochschild mixed complexes.

## Main results

* `TauCeti.normalizedHochschildChains.b_comp_baseChangeEquiv`,
  `TauCeti.normalizedHochschildChains.B_comp_baseChangeEquiv`: compatibility with `b` and `B`.
* `TauCeti.normalizedHochschildChains.chainComplexBaseChangeIso_hom_naturality`,
  `TauCeti.normalizedHochschildChains.mixedComplexBaseChangeIso_hom_naturality`: naturality in the
  algebra.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1 and §2.1.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

section Cochains

variable {R A M : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoidWithOne A] [Module R A] [AddCommMonoid M] [Module R M] [Module S M]
  [IsScalarTower R S M] {n : ℕ}

/-- The extension of scalars of a normalized cochain is normalized. -/
theorem liftBaseChange_mem_normalizedHochschildCochains
    {φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M}
    (hφ : φ ∈ normalizedHochschildCochains R A M n) :
    φ.liftBaseChange S ∈ normalizedHochschildCochains S (S ⊗[R] A) M n := by
  rw [mem_normalizedHochschildCochains_iff] at hφ ⊢
  intro a i hi ha
  have h : (φ.liftBaseChange S).curryMid i 1 = 0 := MultilinearMap.ext_one_tmul fun m ↦ by
    have := φ.liftBaseChange_one_tmul S (i.insertNth 1 m)
    rw [hφ _ i hi (by simp)] at this
    rw [MultilinearMap.curryMid_apply_apply, zero_apply, ← this]
    congr 1
    exact Fin.insertNth_eq_iff.2 ⟨by simp [Algebra.TensorProduct.one_def], by
      ext; simp [Fin.removeNth]⟩
  have := congr($h (i.removeNth a))
  rwa [MultilinearMap.curryMid_apply_apply, ← ha, Fin.insertNth_self_removeNth] at this

end Cochains

namespace normalizedHochschildChains

section Chains

variable (R S A : Type*) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroupWithOne A]
  [Module R A]

/-- The `S`-linear map `S ⊗[R] C_n(A/R) → C_n(S ⊗[R] A / S)` underlying `baseChangeEquiv`. -/
private def baseChangeHom (n : ℕ) :
    S ⊗[R] normalizedHochschildChains R A n →ₗ[S] normalizedHochschildChains S (S ⊗[R] A) n :=
  LinearMap.liftBaseChange S (lift ⟨((tensor S (S ⊗[R] A) n).restrictScalars R).compLinearMap
    fun _ ↦ TensorProduct.mk R S A 1, mem_normalizedHochschildCochains_iff.2 fun a i hi ha ↦
      tensor_eq_zero _ _ _ i hi (by simp [ha, Algebra.TensorProduct.one_def])⟩)

private theorem baseChangeHom_tmul_tensor (n : ℕ) (s : S) (a : Fin (n + 1) → A) :
    baseChangeHom R S A n (s ⊗ₜ tensor R A n a) =
      s • tensor S (S ⊗[R] A) n fun i ↦ 1 ⊗ₜ a i := by
  simp [baseChangeHom]

/-- The inverse of `baseChangeHom`, by extension of scalars of the universal normalized cochain. -/
private def baseChangeInv (n : ℕ) :
    normalizedHochschildChains S (S ⊗[R] A) n →ₗ[S] S ⊗[R] normalizedHochschildChains R A n :=
  lift ⟨((TensorProduct.mk R S _ 1).compMultilinearMap (tensor R A n)).liftBaseChange S,
    liftBaseChange_mem_normalizedHochschildCochains S <|
      LinearMap.compMultilinearMap_mem_normalizedHochschildCochains _
        (tensor_mem_normalizedHochschildCochains R A n)⟩

private theorem baseChangeInv_tensor_tmul (n : ℕ) (s : Fin (n + 1) → S) (a : Fin (n + 1) → A) :
    baseChangeInv R S A n (tensor S (S ⊗[R] A) n fun i ↦ s i ⊗ₜ a i) =
      (∏ i, s i) ⊗ₜ tensor R A n a := by
  simp [baseChangeInv, smul_tmul']

variable {R S A} in
/-- An `S`-linear map on the normalized chains of `S ⊗[R] A` is determined by its values on the
tensors `(1 ⊗ a₀) ⊗ ⋯ ⊗ (1 ⊗ aₙ)`. -/
theorem baseChange_hom_ext {M : Type*} [AddCommGroup M] [Module S M] {n : ℕ}
    {f g : normalizedHochschildChains S (S ⊗[R] A) n →ₗ[S] M}
    (h : ∀ a : Fin (n + 1) → A, f (tensor S (S ⊗[R] A) n fun i ↦ 1 ⊗ₜ a i) =
      g (tensor S (S ⊗[R] A) n fun i ↦ 1 ⊗ₜ a i)) : f = g :=
  (cochainEquiv S (S ⊗[R] A) M n).injective <| Subtype.ext <|
    MultilinearMap.ext_one_tmul fun a ↦ by simpa using h a

/-- An `S`-linear map on `S ⊗[R] C_n(A/R)` is determined by its values on the elements
`1 ⊗ (a₀ ⊗ ⋯ ⊗ aₙ)`. -/
theorem baseChange_tensor_hom_ext {R S A M : Type*} [CommRing R] [CommSemiring S] [Algebra R S]
    [AddCommGroup A] [One A] [Module R A] [AddCommGroup M] [Module S M] {n : ℕ}
    {f g : S ⊗[R] normalizedHochschildChains R A n →ₗ[S] M}
    (h : ∀ a : Fin (n + 1) → A, f (1 ⊗ₜ tensor R A n a) = g (1 ⊗ₜ tensor R A n a)) : f = g := by
  let := Module.restrictScalars R S M
  have := IsScalarTower.restrictScalars R S M
  exact (LinearMap.liftBaseChangeEquiv S).symm.injective <| hom_ext fun a ↦ by simpa using h a

/-- **Base change of normalized Hochschild chains**: extending the scalars of `C_n(A/R)` along
`R → S` gives the normalized chains of `S ⊗[R] A` over `S`, by
`s ⊗ (a₀ ⊗ ⋯ ⊗ aₙ) ↦ s • ((1 ⊗ a₀) ⊗ ⋯ ⊗ (1 ⊗ aₙ))`. This involves only the module `A` and its
element `1`, not a multiplication. -/
def baseChangeEquiv (n : ℕ) :
    S ⊗[R] normalizedHochschildChains R A n ≃ₗ[S] normalizedHochschildChains S (S ⊗[R] A) n :=
  LinearEquiv.ofLinearMap (baseChangeHom R S A n) (baseChangeInv R S A n)
    (baseChange_hom_ext fun a ↦ by
      simp [baseChangeInv_tensor_tmul, baseChangeHom_tmul_tensor])
    (baseChange_tensor_hom_ext fun a ↦ by
      simp [baseChangeInv_tensor_tmul, baseChangeHom_tmul_tensor])

/-- The base change of normalized chains on pure tensors. -/
@[simp]
theorem baseChangeEquiv_tmul_tensor (n : ℕ) (s : S) (a : Fin (n + 1) → A) :
    baseChangeEquiv R S A n (s ⊗ₜ tensor R A n a) =
      s • tensor S (S ⊗[R] A) n fun i ↦ 1 ⊗ₜ a i :=
  baseChangeHom_tmul_tensor R S A n s a

/-- The inverse of the base change of normalized chains on pure tensors. -/
@[simp]
theorem baseChangeEquiv_symm_tensor_tmul (n : ℕ) (s : Fin (n + 1) → S) (a : Fin (n + 1) → A) :
    (baseChangeEquiv R S A n).symm (tensor S (S ⊗[R] A) n fun i ↦ s i ⊗ₜ a i) =
      (∏ i, s i) ⊗ₜ tensor R A n a :=
  baseChangeInv_tensor_tmul R S A n s a

/-- Base change of normalized chains commutes with Connes' operator. -/
theorem B_comp_baseChangeEquiv (n : ℕ) :
    B S (S ⊗[R] A) n ∘ₗ (baseChangeEquiv R S A n).toLinearMap =
      (baseChangeEquiv R S A (n + 1)).toLinearMap ∘ₗ (B R A n).baseChange S :=
  baseChange_tensor_hom_ext fun a ↦ by
    have h (k : ℕ) := Fin.comp_cons (TensorProduct.mk R S A 1) 1
      (a ∘ (finRotate (n + 1) ^ k).symm)
    simp only [Function.comp_def, mk_apply, ← Algebra.TensorProduct.one_def] at h
    simp [B_tensor, tmul_sum, tmul_zsmul, Function.comp_def, ← h]

end Chains

section Boundary

variable (R S A : Type*) [CommRing R] [CommRing S] [Algebra R S] [NonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Base change of normalized chains commutes with the Hochschild boundary. -/
theorem b_comp_baseChangeEquiv (n : ℕ) :
    b S (S ⊗[R] A) n ∘ₗ (baseChangeEquiv R S A (n + 1)).toLinearMap =
      (baseChangeEquiv R S A n).toLinearMap ∘ₗ (b R A n).baseChange S :=
  baseChange_tensor_hom_ext fun a ↦ by
    let f : A →ₙ* S ⊗[R] A := ⟨fun x ↦ 1 ⊗ₜ x, fun x y ↦ by simp⟩
    have h (i) : (fun j ↦ (1 : S) ⊗ₜ[R] hochschildFace i a j) = hochschildFace i fun j ↦ 1 ⊗ₜ a j :=
      comp_hochschildFace f i a
    simp [b_tensor, tmul_sum, tmul_zsmul, ← h]

end Boundary

/-- Base change of normalized chains is natural in the algebra. -/
theorem baseChangeEquiv_comp_baseChange_map {R A A' : Type*} (S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Ring A] [Algebra R A] [Ring A'] [Algebra R A']
    (f : A →ₐ[R] A') (n : ℕ) :
    (baseChangeEquiv R S A' n).toLinearMap ∘ₗ (map f n).baseChange S =
      map (Algebra.TensorProduct.map (AlgHom.id S S) f) n ∘ₗ
        (baseChangeEquiv R S A n).toLinearMap :=
  baseChange_tensor_hom_ext fun a ↦ by simp [Function.comp_def]

section Complex

open CategoryTheory

universe u v w

-- `chainComplex R A` consists of modules in the universe `max u w`, so its extension of scalars to
-- `S` and `chainComplex S (S ⊗[R] A)` have the same universe when that of `S` contains `u`
variable (R : Type u) (S : Type max u v) (A : Type w) [CommRing R] [CommRing S] [Algebra R S]
  [Ring A] [Algebra R A]

/-- In degree `n`, the extension of scalars of the normalized Hochschild complex of `A` is the
normalized Hochschild complex of `S ⊗[R] A` over `S`, through `baseChangeEquiv`. -/
def chainComplexXBaseChangeIso (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap R S)).obj ((chainComplex R A).X n) ≅
      (chainComplex S (S ⊗[R] A)).X n :=
  (ModuleCat.extendScalars (algebraMap R S)).mapIso (chainComplexXIso R A n) ≪≫
    ModuleCat.extendScalarsAlgebraMapIso _ ≪≫ (baseChangeEquiv R S A n).toModuleIso ≪≫
      (chainComplexXIso S (S ⊗[R] A) n).symm

variable {R S A} in
/-- `chainComplexXBaseChangeIso` intertwines the extension of scalars of a linear map `f` with a
map `g` as soon as `baseChangeEquiv` intertwines `f.baseChange S` with `g`. -/
private theorem extendScalars_map_comp_chainComplexXBaseChangeIso_hom {A' : Type w} [Ring A']
    [Algebra R A'] {m n : ℕ}
    {f : normalizedHochschildChains R A m →ₗ[R] normalizedHochschildChains R A' n}
    {g : normalizedHochschildChains S (S ⊗[R] A) m →ₗ[S] normalizedHochschildChains S (S ⊗[R] A') n}
    (h : g ∘ₗ (baseChangeEquiv R S A m).toLinearMap =
      (baseChangeEquiv R S A' n).toLinearMap ∘ₗ f.baseChange S) :
    (ModuleCat.extendScalars (algebraMap R S)).map ((chainComplexXIso R A m).hom ≫
        ModuleCat.ofHom f ≫ (chainComplexXIso R A' n).inv) ≫
        (chainComplexXBaseChangeIso R S A' n).hom =
      (chainComplexXBaseChangeIso R S A m).hom ≫ (chainComplexXIso S (S ⊗[R] A) m).hom ≫
        ModuleCat.ofHom g ≫ (chainComplexXIso S (S ⊗[R] A') n).inv := by
  have h' := congr(ModuleCat.ofHom $h)
  rw [ModuleCat.ofHom_comp, ModuleCat.ofHom_comp] at h'
  simp only [chainComplexXBaseChangeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    LinearEquiv.toModuleIso_hom, Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc,
    Iso.inv_hom_id_assoc]
  rw [ModuleCat.extendScalarsAlgebraMapIso_hom_naturality_assoc, ModuleCat.hom_ofHom,
    reassoc_of% h']

/-- **Base change of the normalized Hochschild complex**: extending the scalars of the normalized
Hochschild complex of `A` along `R → S` gives the normalized Hochschild complex of the `S`-algebra
`S ⊗[R] A`. No flatness is needed. -/
def chainComplexBaseChangeIso :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).obj (chainComplex R A) ≅
      chainComplex S (S ⊗[R] A) :=
  HomologicalComplex.Hom.isoOfComponents (chainComplexXBaseChangeIso R S A) (by
    rintro _ n rfl
    have hR := (Iso.eq_comp_inv _).2 (chainComplex_d R A n)
    have hS := (Iso.eq_comp_inv _).2 (chainComplex_d S (S ⊗[R] A) n)
    rw [Functor.mapHomologicalComplex_obj_d, hR, hS, Category.assoc, Category.assoc]
    exact (extendScalars_map_comp_chainComplexXBaseChangeIso_hom
      (b_comp_baseChangeEquiv R S A n)).symm)

/-- The components of `chainComplexBaseChangeIso` are the isomorphisms
`chainComplexXBaseChangeIso`. -/
@[simp]
theorem chainComplexBaseChangeIso_hom_f (n : ℕ) :
    (chainComplexBaseChangeIso R S A).hom.f n = (chainComplexXBaseChangeIso R S A n).hom :=
  (rfl)

/-- On elements, `chainComplexXBaseChangeIso` is `baseChangeEquiv`, through the identifications
`chainComplexXIso` of the terms of the two complexes. -/
theorem chainComplexXIso_hom_chainComplexXBaseChangeIso_hom_apply (n : ℕ) (s : S)
    (x : (chainComplex R A).X n) :
    (chainComplexXIso S (S ⊗[R] A) n).hom ((chainComplexXBaseChangeIso R S A n).hom
        ((ModuleCat.extendScalarsAlgebraMapIso (S := S) ((chainComplex R A).X n)).inv (s ⊗ₜ x))) =
      baseChangeEquiv R S A n (s ⊗ₜ (chainComplexXIso R A n).hom x) := by
  have h : (ModuleCat.extendScalarsAlgebraMapIso (S := S) ((chainComplex R A).X n)).inv ≫
      (chainComplexXBaseChangeIso R S A n).hom ≫ (chainComplexXIso S (S ⊗[R] A) n).hom =
      ModuleCat.ofHom ((chainComplexXIso R A n).hom.hom.baseChange S) ≫
        ModuleCat.ofHom (baseChangeEquiv R S A n).toLinearMap := by
    simp only [chainComplexXBaseChangeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      LinearEquiv.toModuleIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← ModuleCat.extendScalarsAlgebraMapIso_inv_naturality_assoc, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom h (s ⊗ₜ x)

/-- The components of the inverse of `chainComplexBaseChangeIso` are the inverses of the
isomorphisms `chainComplexXBaseChangeIso`. -/
@[simp]
theorem chainComplexBaseChangeIso_inv_f (n : ℕ) :
    (chainComplexBaseChangeIso R S A).inv.f n = (chainComplexXBaseChangeIso R S A n).inv :=
  (rfl)

variable {R A} in
/-- The base change of the normalized Hochschild complex is natural in the algebra. -/
@[reassoc]
theorem chainComplexBaseChangeIso_hom_naturality {A' : Type w} [Ring A'] [Algebra R A']
    (f : A →ₐ[R] A') :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).map (chainMap f) ≫
        (chainComplexBaseChangeIso R S A').hom =
      (chainComplexBaseChangeIso R S A).hom ≫
        chainMap (Algebra.TensorProduct.map (AlgHom.id S S) f) := by
  ext n : 1
  have hR := (Iso.eq_comp_inv _).2 (chainMap_f f n)
  have hS := (Iso.eq_comp_inv _).2 (chainMap_f (Algebra.TensorProduct.map (AlgHom.id S S) f) n)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    hR, hS, Category.assoc, Category.assoc]
  exact extendScalars_map_comp_chainComplexXBaseChangeIso_hom
    (baseChangeEquiv_comp_baseChange_map S f n).symm

/-- **Base change of the normalized Hochschild mixed complex**: extending the scalars of the
normalized Hochschild mixed complex of `A` along `R → S` gives that of the `S`-algebra
`S ⊗[R] A`. No flatness is needed. -/
def mixedComplexBaseChangeIso :
    (ModuleCat.extendScalars (algebraMap R S)).mapMixedComplex.obj (mixedComplex R A) ≅
      mixedComplex S (S ⊗[R] A) :=
  Functor.mapExtendNatIso _ _ _ _ _ _ _ _ _ (chainComplexBaseChangeIso R S A) fun a c ↦ by
    by_cases h : a + 1 = c
    · subst h
      simp only [chainComplexBaseChangeIso_hom_f, BFamily_succ]
      exact (extendScalars_map_comp_chainComplexXBaseChangeIso_hom
        (B_comp_baseChangeEquiv R S A a)).symm
    · rw [BFamily_of_ne _ _ _ _ h, BFamily_of_ne _ _ _ _ h, Functor.map_zero, Limits.comp_zero,
        Limits.zero_comp]

/-- The isomorphism of `b`-complexes underlying `mixedComplexBaseChangeIso` is the extension by
zero of `chainComplexBaseChangeIso`. -/
@[simp]
theorem mixedComplexBaseChangeIso_hom_hom :
    (mixedComplexBaseChangeIso R S A).hom.hom =
      (HomologicalComplex.mapExtendIso (ModuleCat.extendScalars (algebraMap R S))
          (chainComplex R A) ComplexShape.embeddingDownNatDownInt).hom ≫
        HomologicalComplex.extendMap (chainComplexBaseChangeIso R S A).hom
          ComplexShape.embeddingDownNatDownInt :=
  Functor.mapExtendNatIso_hom_hom ..

variable {R A} in
/-- The base change of the normalized Hochschild mixed complex is natural in the algebra. -/
@[reassoc]
theorem mixedComplexBaseChangeIso_hom_naturality {A' : Type w} [Ring A'] [Algebra R A']
    (f : A →ₐ[R] A') :
    (ModuleCat.extendScalars (algebraMap R S)).mapMixedComplex.map (mixedComplexMap f) ≫
        (mixedComplexBaseChangeIso R S A').hom =
      (mixedComplexBaseChangeIso R S A).hom ≫
        mixedComplexMap (Algebra.TensorProduct.map (AlgHom.id S S) f) := by
  have h := HomologicalComplex.mapExtendIso_hom_naturality_assoc
    (ModuleCat.extendScalars (algebraMap R S)) ComplexShape.embeddingDownNatDownInt (chainMap f)
    (HomologicalComplex.extendMap (chainComplexBaseChangeIso R S A').hom _)
  rw [← HomologicalComplex.extendMap_comp, chainComplexBaseChangeIso_hom_naturality,
    HomologicalComplex.extendMap_comp, ← Category.assoc] at h
  ext1
  rw [MixedComplex.comp_hom, MixedComplex.comp_hom, Functor.mapMixedComplex_map_hom,
    mixedComplexMap_hom, mixedComplexMap_hom, mixedComplexBaseChangeIso_hom_hom,
    mixedComplexBaseChangeIso_hom_hom]
  -- the complex underlying `mixedComplex` is the extension by zero of `chainComplex` by definition
  -- (`mixedComplex_complex`)
  exact h

end Complex

end normalizedHochschildChains

end TauCeti
