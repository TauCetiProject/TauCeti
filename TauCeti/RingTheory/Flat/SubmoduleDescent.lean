/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.Algebra.Module.Projective.Lift
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.Flat.ProjectiveDimension
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.QuotSMulTop

/-!
# Descent of submodules along a base change

Let `S` be an `R`-algebra and `ι : M → M'` a base change of an `R`-module `M` to `S`. A submodule
`N` of `M'` descends to `M` when it is spanned by the image of its contraction `ι⁻¹ N`. We give a
criterion for this by the usual descent condition: the two pullbacks of `N` to `S ⊗[R] M'` agree,
or rather one inclusion between them, that `x ↦ ∑ sᵢ ⊗ ι mᵢ` for `x = ∑ sᵢ • ι mᵢ` carries `N` into
the image of `S ⊗[R] N`. Since `N` is given inside `M'`, no cocycle condition is needed, and
instead of flatness of `S` it suffices that the injection `M ⧸ ι⁻¹ N → M' ⧸ N` stays injective
after tensoring with `S`.

The gain over flat descent is that this applies to maps `A → B` which are only flat modulo an
element `r`, such as `W(R) → W(S)` for a flat map `R → S` of perfect rings and `r = p`. If `r` is a
nonzerodivisor on `B` and `B ⧸ r B` is flat over `A ⧸ r A`, then tensoring with `B` preserves
injections whose cokernel is killed by a power of `r`. So a submodule `N` of `Bⁿ` containing
`r ^ m Bⁿ` descends to `Aⁿ` as soon as its first pullback is contained in the second over a ring `C`
on which `r` is a nonzerodivisor and which is `B ⊗[A] B` modulo `r`. If `A` is moreover
`(r)`-adically complete and `B ⧸ r B` is faithfully flat over `A ⧸ r A`, finite projectivity
descends as well.

## Main results

* `IsBaseChange.span_image_comap_eq_of_injective`: the descent criterion for submodules.
* `IsBaseChange.span_image_comap_eq_of_flat`: the criterion along a flat algebra.
* `TauCeti.dvd_of_algebraMap_dvd_algebraMap_of_faithfullyFlat_quotient`,
  `TauCeti.algebraMap_injective_of_faithfullyFlat_quotient_of_isHausdorff`: along algebras
  `A → B` which are faithfully flat modulo `r`, divisibility by `r` descends, and `A → B` is
  injective if `A` is separated and `B` has no `r`-torsion.
* `Module.finite_and_projective_of_tensorProduct_of_isAdicComplete`: finite projectivity descends
  along algebras which are faithfully flat modulo `r`, for separated modules without `r`-torsion.
* `LinearMap.lTensor_injective_of_pow_smul_mem_range`: tensoring with an algebra which is flat
  modulo `r` preserves injections whose cokernel is killed by a power of `r`.
* `Submodule.span_image_comap_compLeft_eq`: descent of submodules of `Bⁿ` containing `r ^ m Bⁿ`
  along algebras which are flat modulo `r`.
* `Submodule.finite_and_projective_comap_compLeft`: the descended submodule is finite projective
  when the given one is.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §4 and §8.
* [Stacks Project, Section 35.3](https://stacks.math.columbia.edu/tag/023F): descent for modules.
-/

public section

open TensorProduct Pointwise

namespace IsBaseChange

variable {R S M M' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module S M']
  [IsScalarTower R S M'] {ι : M →ₗ[R] M'}

/-- **Descent of submodules.** Let `ι : M → M'` be a base change along `R → S`, and `N` an
`S`-submodule of `M'`. Suppose that `M ⧸ ι⁻¹ N → M' ⧸ N` remains injective after tensoring with
`S`, and that the `S`-linear map `M' → S ⊗[R] M'` with `ι m ↦ 1 ⊗ ι m` carries `N` into the image
of `S ⊗[R] N`. Then `N` is spanned by the image of its contraction to `M`. -/
theorem span_image_comap_eq_of_injective (h : IsBaseChange S ι) (N : Submodule S M')
    (hinj : Function.Injective
      ((((N.restrictScalars R).comap ι).mapQ (N.restrictScalars R) ι le_rfl).lTensor S))
    (hdesc : ∀ x ∈ N, h.lift ((TensorProduct.mk R S M' 1) ∘ₗ ι) x ∈
      LinearMap.range ((N.restrictScalars R).subtype.lTensor S)) :
    Submodule.span S (ι '' ((N.restrictScalars R).comap ι)) = N := by
  set P := (N.restrictScalars R).comap ι
  set φ := P.mapQ (N.restrictScalars R) ι le_rfl
  refine le_antisymm (Submodule.span_le.mpr (Set.image_subset_iff.mpr fun _ hx ↦ hx))
    fun x hx ↦ ?_
  -- Both sides send `ι m` to `1 ⊗ [ι m]`.
  have hcomp : (((N.restrictScalars R).mkQ.baseChange S) ∘ₗ
      h.lift ((TensorProduct.mk R S M' 1) ∘ₗ ι)) =
      (φ.baseChange S ∘ₗ P.mkQ.baseChange S) ∘ₗ h.equiv.symm.toLinearMap := by
    refine h.algHom_ext _ _ fun m ↦ ?_
    simp [h.lift_eq, φ, IsBaseChange.equiv_symm_apply]
  -- So `x ∈ N` vanishes in `S ⊗ (M' ⧸ N)`, hence already in `S ⊗ (M ⧸ P)`.
  have hzero : P.mkQ.lTensor S (h.equiv.symm x) = 0 := by
    refine hinj ?_
    have h1 := LinearMap.congr_fun hcomp x
    obtain ⟨t, ht⟩ := hdesc x hx
    simp only [LinearMap.comp_apply, LinearMap.baseChange_eq_lTensor, ← ht] at h1
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      (LinearMap.exact_subtype_mkQ _).linearMap_comp_eq_zero] at h1
    simpa using h1.symm
  obtain ⟨t, ht⟩ := (lTensor_exact S (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective _).mp hzero
  rw [← h.equiv.apply_symm_apply x, ← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simpa only [map_add] using add_mem ha hb
  | tmul s m =>
    rw [LinearMap.lTensor_tmul, h.equiv_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, m.property, rfl⟩)

/-- **Descent of submodules along a flat algebra.** Let `ι : M → M'` be a base change along a flat
algebra `R → S`. An `S`-submodule `N` of `M'` is spanned by the image of its contraction to `M` if
the `S`-linear map `M' → S ⊗[R] M'` with `ι m ↦ 1 ⊗ ι m` carries `N` into the image of
`S ⊗[R] N`. -/
theorem span_image_comap_eq_of_flat [Module.Flat R S] (h : IsBaseChange S ι)
    (N : Submodule S M')
    (hdesc : ∀ x ∈ N, h.lift ((TensorProduct.mk R S M' 1) ∘ₗ ι) x ∈
      LinearMap.range ((N.restrictScalars R).subtype.lTensor S)) :
    Submodule.span S (ι '' ((N.restrictScalars R).comap ι)) = N :=
  h.span_image_comap_eq_of_injective N (Module.Flat.lTensor_preserves_injective_linearMap _
    ((Submodule.mapQ_injective_iff _ _ _ _).mpr le_rfl)) hdesc

end IsBaseChange

section FlatModulo

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {r : A}

/-- If `B ⧸ r B` is faithfully flat over `A ⧸ (r)`, then `A ⧸ (r) → B ⧸ r B` is injective: an
element of `A` is divisible by `r` as soon as its image in `B` is. -/
theorem TauCeti.dvd_of_algebraMap_dvd_algebraMap_of_faithfullyFlat_quotient
    [Module.FaithfullyFlat (A ⧸ Ideal.span {r}) (B ⧸ Ideal.span {r} • (⊤ : Submodule A B))]
    {a : A} (h : algebraMap A B r ∣ algebraMap A B a) : r ∣ a := by
  let k := A ⧸ Ideal.span {r}
  let M := B ⧸ Ideal.span {r} • (⊤ : Submodule A B)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  -- Multiplication by `a` vanishes on `B ⧸ r B`, hence on `A ⧸ (r)`.
  have ha (x : M) : Ideal.Quotient.mk (Ideal.span {r}) a • x = 0 := by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨c, hc⟩ := h
    rw [Module.Quotient.mk_smul_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨c * b, trivial, by simp [Algebra.smul_def, hc, mul_assoc]⟩
  have hl : LinearMap.mulLeft k (Ideal.Quotient.mk (Ideal.span {r}) a) = 0 := by
    rw [Module.FaithfullyFlat.zero_iff_lTensor_zero k M]
    refine TensorProduct.ext' fun x y ↦ ?_
    rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, ← smul_eq_mul, tmul_smul, smul_tmul', ha,
      zero_tmul, LinearMap.zero_apply]
  simpa using LinearMap.congr_fun hl 1

/-- If `A` is `(r)`-adically separated, `r` is a nonzerodivisor on `B`, and `B ⧸ r B` is faithfully
flat over `A ⧸ (r)`, then `A → B` is injective. -/
theorem TauCeti.algebraMap_injective_of_faithfullyFlat_quotient_of_isHausdorff
    [IsHausdorff (Ideal.span {r}) A]
    [Module.FaithfullyFlat (A ⧸ Ideal.span {r}) (B ⧸ Ideal.span {r} • (⊤ : Submodule A B))]
    (hB : IsSMulRegular B r) : Function.Injective (algebraMap A B) := by
  -- An element of the kernel is `r` times an element of the kernel.
  have key (k : ℕ) (a : A) (ha : algebraMap A B a = 0) : r ^ k ∣ a := by
    induction k generalizing a with
    | zero => simp
    | succ k ih =>
      obtain ⟨b, rfl⟩ := dvd_of_algebraMap_dvd_algebraMap_of_faithfullyFlat_quotient (B := B)
        (r := r) (ha ▸ dvd_zero _)
      rw [pow_succ']
      refine mul_dvd_mul_left r (ih b (hB ?_))
      simpa [Algebra.smul_def] using ha
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦
    IsHausdorff.haus ‹_› a fun k ↦ SModEq.zero.mpr ?_
  rw [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
  exact key k a ha

/-- **Descent of finite projectivity along algebras faithfully flat modulo `r`.** Let `A` be
`(r)`-adically complete and `B` an `A`-algebra such that `B ⧸ r B` is faithfully flat over
`A ⧸ (r)`. An `(r)`-adically separated `A`-module `M` without `r`-torsion is finite projective if
`B ⊗[A] M` is finite projective over `B`. -/
theorem Module.finite_and_projective_of_tensorProduct_of_isAdicComplete
    [IsAdicComplete (Ideal.span {r}) A]
    [Module.FaithfullyFlat (A ⧸ Ideal.span {r}) (B ⧸ Ideal.span {r} • (⊤ : Submodule A B))]
    {M : Type*} [AddCommGroup M] [Module A M] [IsHausdorff (Ideal.span {r}) M]
    (hr : IsSMulRegular M r) [Module.Finite B (B ⊗[A] M)] [Module.Projective B (B ⊗[A] M)] :
    Module.Finite A M ∧ Module.Projective A M := by
  let k := A ⧸ Ideal.span {r}
  let k' := k ⊗[A] B
  let := Algebra.TensorProduct.rightAlgebra (R := A) (A := k) (B := B)
  have : Module.FaithfullyFlat k k' := .of_linearEquiv _ _
    ((quotTensorEquivQuotSMul B (Ideal.span {r})).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective)
  let q : (k ⊗[A] M) ≃ₗ[k] M ⧸ Ideal.span {r} • (⊤ : Submodule A M) :=
    (quotTensorEquivQuotSMul M (Ideal.span {r})).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective
  -- `k' ⊗[k] (M ⧸ r M)` is the base change of `B ⊗[A] M` along `B → k'`.
  let e : k' ⊗[B] (B ⊗[A] M) ≃ₗ[k'] k' ⊗[k] (k ⊗[A] M) :=
    (AlgebraTensorModule.cancelBaseChange A B k' k' M).trans
      (AlgebraTensorModule.cancelBaseChange A k k' k' M).symm
  have : Module.Finite k' (k' ⊗[k] (k ⊗[A] M)) := .equiv e
  have : Module.Projective k' (k' ⊗[k] (k ⊗[A] M)) := .of_equiv e
  have : Module.Finite k (k ⊗[A] M) := .of_finite_tensorProduct_of_faithfullyFlat k'
  have : Module.FinitePresentation k' (k' ⊗[k] (k ⊗[A] M)) :=
    Module.finitePresentation_of_projective k' (k' ⊗[k] (k ⊗[A] M))
  have : Module.FinitePresentation k (k ⊗[A] M) :=
    .of_finitePresentation_tensorProduct_of_faithfullyFlat k'
  have : Module.Projective k (k ⊗[A] M) := .of_projective_tensorProduct k _ k'
  have : Module.Finite k (M ⧸ Ideal.span {r} • (⊤ : Submodule A M)) := .equiv q
  have : Module.Projective k (M ⧸ Ideal.span {r} • (⊤ : Submodule A M)) := .of_equiv q
  exact Module.finite_and_projective_of_quotient_smul_top hr

/-- If `r` is a nonzerodivisor on `B` and `B ⧸ r B` is flat over `A ⧸ (r)`, then tensoring with `B`
preserves injectivity of linear maps whose cokernel is killed by a power of `r`. -/
theorem LinearMap.lTensor_injective_of_pow_smul_mem_range (hB : IsSMulRegular B r)
    [Module.Flat (A ⧸ Ideal.span {r}) (B ⧸ Ideal.span {r} • (⊤ : Submodule A B))]
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {f : M →ₗ[A] N}
    (hf : Function.Injective f) {m : ℕ} (hm : ∀ y, r ^ m • y ∈ LinearMap.range f) :
    Function.Injective (f.lTensor B) := by
  have h : Function.Injective ((LinearMap.range f).subtype.rTensor B) :=
    (Ideal.span {r}).subtype_rTensor_injective_of_pow_smul_top_le
      hB.span_singleton_subtype_rTensor_injective m <| by
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
      rintro _ ⟨y, -, rfl⟩
      exact hm y
  -- Factor `f` as the isomorphism onto its range followed by the inclusion of the range.
  have hfac : f = (LinearMap.range f).subtype ∘ₗ (LinearEquiv.ofInjective f hf).toLinearMap :=
    LinearMap.ext fun x ↦ (LinearEquiv.ofInjective_apply (h := hf) f x).symm
  rw [LinearMap.lTensor_inj_iff_rTensor_inj, hfac, LinearMap.rTensor_comp]
  exact h.comp ((LinearEquiv.ofInjective f hf).rTensor B).injective

variable {C : Type*} [CommRing C] [Algebra A C] {κ : Type*}

/-- The `A`-linear map `B ⊗[A] Bⁿ → Cⁿ` with `b ⊗ v ↦ i₁ b • i₂ v`. -/
private noncomputable def coordMap (i₁ i₂ : B →ₐ[A] C) (κ : Type*) :
    B ⊗[A] (κ → B) →ₗ[A] κ → C :=
  LinearMap.pi fun k ↦
    (Algebra.TensorProduct.productMap i₁ i₂).toLinearMap ∘ₗ (LinearMap.proj k).lTensor B

variable {i₁ i₂ : B →ₐ[A] C}

private theorem coordMap_apply (x : B ⊗[A] (κ → B)) (k : κ) :
    coordMap i₁ i₂ κ x k =
      Algebra.TensorProduct.productMap i₁ i₂ ((LinearMap.proj k).lTensor B x) :=
  rfl

private theorem coordMap_smul (b : B) (x : B ⊗[A] (κ → B)) :
    coordMap i₁ i₂ κ (b • x) = i₁ b • coordMap i₁ i₂ κ x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h h' => rw [smul_add, map_add, h, h', map_add, smul_add]
  | tmul s v => ext k; simp [coordMap_apply, smul_tmul', mul_assoc]

/-- If `B ⊗[A] B → C` is injective modulo `r`, then so is `B ⊗[A] Bⁿ → Cⁿ`. -/
private theorem comap_coordMap_smul_top_le [Finite κ]
    (hinj : (r • ⊤ : Submodule A C).comap
      (Algebra.TensorProduct.productMap i₁ i₂).toLinearMap ≤ r • ⊤) :
    (r • ⊤ : Submodule A (κ → C)).comap (coordMap i₁ i₂ κ) ≤ r • ⊤ := by
  classical
  have := Fintype.ofFinite κ
  intro x hx
  have hid : ∑ k, (LinearMap.single A (fun _ : κ ↦ B) k).lTensor B ∘ₗ
      (LinearMap.proj k).lTensor B = LinearMap.id :=
    TensorProduct.ext' fun b v ↦ by
      simp [LinearMap.sum_apply, ← tmul_sum, Finset.univ_sum_single]
  have hx' : x = ∑ k, (LinearMap.single A (fun _ ↦ B) k).lTensor B
      ((LinearMap.proj k).lTensor B x) := by
    simpa [LinearMap.sum_apply] using (LinearMap.congr_fun hid x).symm
  rw [hx']
  refine sum_mem fun k _ ↦ ?_
  obtain ⟨w, -, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp <|
    hinj (x := (LinearMap.proj k).lTensor B x)
      ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w k, trivial, congrFun hw k⟩)
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨(LinearMap.single A (fun _ ↦ B) k).lTensor B y, trivial, by rw [← map_smul, hy]⟩

/-- If `B ⊗[A] B → C` is surjective modulo `r`, then the `C`-span of `i₂ N` comes from
`B ⊗[A] N` modulo `r`. -/
private theorem span_le_map_coordMap_sup
    (hsurj : LinearMap.range (Algebra.TensorProduct.productMap i₁ i₂).toLinearMap ⊔ r • ⊤ = ⊤)
    (N : Submodule B (κ → B)) :
    ((Submodule.span C ((i₂ ∘ ·) '' (N : Set (κ → B)))).restrictScalars A) ≤
      (LinearMap.range ((N.restrictScalars A).subtype.lTensor B)).map (coordMap i₁ i₂ κ) ⊔
        r • ⊤ := by
  suffices key : ∀ y ∈ Submodule.span C ((i₂ ∘ ·) '' (N : Set (κ → B))), ∀ c : C, c • y ∈
      (LinearMap.range ((N.restrictScalars A).subtype.lTensor B)).map (coordMap i₁ i₂ κ) ⊔
        r • ⊤ from fun y hy ↦ one_smul C y ▸ key y hy 1
  intro y hy
  induction hy using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => exact fun c ↦ by rw [smul_add]; exact add_mem (h c) (h' c)
  | smul c y _ h => exact fun c' ↦ smul_smul c' c y ▸ h (c' * c)
  | mem _ h =>
    obtain ⟨v, hv, rfl⟩ := h
    intro c
    obtain ⟨_, ⟨s, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp (hsurj ▸ Submodule.mem_top (x := c))
    obtain ⟨c', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    rw [add_smul, smul_assoc]
    refine add_mem (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_right (Submodule.smul_mem_pointwise_smul _ _ _ trivial))
    clear hw
    induction s using TensorProduct.inductionOn with
    | add _ _ h h' => rw [map_add, add_smul]; exact add_mem h h'
    | tmul a b =>
      refine ⟨a ⊗ₜ (b • v), ⟨a ⊗ₜ ⟨b • v, N.smul_mem b hv⟩, by simp⟩, ?_⟩
      ext k
      simp [coordMap_apply, mul_assoc]

/-- If `B ⊗[A] B → C` is bijective modulo `r` and `N` contains `r Bⁿ`, an element of `B ⊗[A] Bⁿ`
comes from `B ⊗[A] N` as soon as its image in `Cⁿ` lies in the `C`-span of `i₂ N`. -/
private theorem mem_range_lTensor_of_coordMap_mem [Finite κ] {N : Submodule B (κ → B)}
    (hN : ∀ v, r • v ∈ N)
    (hbij : Function.Bijective
      (QuotSMulTop.map r (Algebra.TensorProduct.productMap i₁ i₂).toLinearMap))
    {x : B ⊗[A] (κ → B)}
    (hx : coordMap i₁ i₂ κ x ∈ Submodule.span C ((i₂ ∘ ·) '' (N : Set (κ → B)))) :
    x ∈ LinearMap.range ((N.restrictScalars A).subtype.lTensor B) := by
  obtain ⟨_, ⟨t, ht, rfl⟩, w, hw, hadd⟩ := Submodule.mem_sup.mp <| span_le_map_coordMap_sup
    (QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mp hbij.2) N hx
  have hsub : x - t ∈ (r • ⊤ : Submodule A (B ⊗[A] (κ → B))) :=
    comap_coordMap_smul_top_le (QuotSMulTop.map_injective_iff_comap_smul_top_le.mp hbij.1) <| by
      rwa [Submodule.mem_comap, map_sub, ← hadd, add_sub_cancel_left]
  obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hsub
  rw [← sub_add_cancel x t, ← hz]
  refine add_mem ?_ ht
  let g : (κ → B) →ₗ[A] N.restrictScalars A :=
    LinearMap.codRestrict _ (r • LinearMap.id) fun v ↦ hN v
  have hg : (N.restrictScalars A).subtype ∘ₗ g = r • LinearMap.id := LinearMap.ext fun _ ↦ rfl
  exact ⟨g.lTensor B z, by rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hg]; simp⟩

namespace Submodule

variable [Finite κ] {m : ℕ} {N : Submodule B (κ → B)}

/-- **Descent of submodules along algebras flat modulo `r`.** Let `B` and `C` be `A`-algebras on
which `r : A` is a nonzerodivisor, such that `B ⧸ r B` is flat over `A ⧸ (r)`, and
`i₁, i₂ : B → C` two `A`-algebra maps such that `b ⊗ b' ↦ i₁ b * i₂ b'` is bijective modulo `r`. Let
`N` be a `B`-submodule of `Bⁿ` containing `r ^ m Bⁿ` with `i₁ N` contained in the `C`-span of
`i₂ N`. Then `N` is spanned by the vectors of `Aⁿ` lying in it. -/
theorem span_image_comap_compLeft_eq (hB : IsSMulRegular B r)
    [Module.Flat (A ⧸ Ideal.span {r}) (B ⧸ Ideal.span {r} • (⊤ : Submodule A B))]
    (hC : IsSMulRegular C r)
    (hbij : Function.Bijective
      (QuotSMulTop.map r (Algebra.TensorProduct.productMap i₁ i₂).toLinearMap))
    (hN : ∀ v, r ^ m • v ∈ N)
    (hdesc : ∀ v ∈ N, i₁ ∘ v ∈ span C ((i₂ ∘ ·) '' (N : Set (κ → B)))) :
    span B ((Algebra.linearMap A B).compLeft κ ''
      ((N.restrictScalars A).comap ((Algebra.linearMap A B).compLeft κ))) = N := by
  have h : IsBaseChange B ((Algebra.linearMap A B).compLeft κ) := .finitePow κ (.linearMap A B)
  refine h.span_image_comap_eq_of_injective N ?_ fun v hv ↦ ?_
  · refine LinearMap.lTensor_injective_of_pow_smul_mem_range hB
      ((mapQ_injective_iff _ _ _ _).mpr le_rfl) (m := m) fun y ↦ ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul,
      (Submodule.Quotient.mk_eq_zero (N.restrictScalars A)).mpr (hN v)]
    exact zero_mem _
  · refine mem_range_lTensor_of_coordMap_mem hN (hC.bijective_quotSMulTop_map_pow hbij m) ?_
    convert hdesc v hv using 1
    clear hv
    induction v using h.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]; ext; simp
    | smul b x hx => rw [map_smul, coordMap_smul, hx]; ext; simp
    | tmul v => ext k; simp [h.lift_eq, coordMap_apply]

/-- **Descent of finite projective submodules.** Let `A` be `(r)`-adically complete and `B` an
`A`-algebra on which `r` is a nonzerodivisor, with `B ⧸ r B` faithfully flat over `A ⧸ (r)`. Let
`N` be a `B`-submodule of `Bⁿ` which contains `r ^ m Bⁿ` and is spanned by the vectors of `Aⁿ` lying
in it, as in `Submodule.span_image_comap_compLeft_eq`. If `N` is finite projective over `B`, then
these vectors form a finite projective `A`-module. -/
theorem finite_and_projective_comap_compLeft [IsAdicComplete (Ideal.span {r}) A]
    (hB : IsSMulRegular B r)
    [Module.FaithfullyFlat (A ⧸ Ideal.span {r}) (B ⧸ Ideal.span {r} • (⊤ : Submodule A B))]
    (hN : ∀ v, r ^ m • v ∈ N)
    (hspan : span B ((Algebra.linearMap A B).compLeft κ ''
      ((N.restrictScalars A).comap ((Algebra.linearMap A B).compLeft κ))) = N)
    [Module.Finite B N] [Module.Projective B N] :
    Module.Finite A ((N.restrictScalars A).comap ((Algebra.linearMap A B).compLeft κ)) ∧
      Module.Projective A ((N.restrictScalars A).comap ((Algebra.linearMap A B).compLeft κ)) := by
  set P := (N.restrictScalars A).comap ((Algebra.linearMap A B).compLeft κ)
  have h : IsBaseChange B ((Algebra.linearMap A B).compLeft κ) := .finitePow κ (.linearMap A B)
  -- `B ⊗ P → B ⊗ Aⁿ ≃ Bⁿ` is injective with image `N`, because `r ^ m` kills `Aⁿ ⧸ P`.
  let g : B ⊗[A] P →ₗ[B] κ → B := h.equiv.toLinearMap ∘ₗ P.subtype.baseChange B
  have hg : g = (((Algebra.linearMap A B).compLeft κ) ∘ₗ P.subtype).liftBaseChange B := by
    ext; simp [g, h.equiv_tmul]
  have hinj : Function.Injective g := by
    refine h.equiv.injective.comp (LinearMap.lTensor_injective_of_pow_smul_mem_range hB
      P.injective_subtype (m := m) fun v ↦ ?_)
    rw [range_subtype, mem_comap, map_smul]
    exact hN _
  have hrange : LinearMap.range g = N := by
    rw [hg, LinearMap.range_liftBaseChange, LinearMap.range_comp, range_subtype, map_coe, hspan]
  let e : (B ⊗[A] P) ≃ₗ[B] N := (LinearEquiv.ofInjective g hinj).trans (.ofEq _ _ hrange)
  have : Module.Finite B (B ⊗[A] P) := .equiv e.symm
  have : Module.Projective B (B ⊗[A] P) := .of_equiv e.symm
  have : IsHausdorff (Ideal.span {r}) (κ → A) := .of_free _ _
  have hA : IsSMulRegular A r := fun x y hxy ↦
    TauCeti.algebraMap_injective_of_faithfullyFlat_quotient_of_isHausdorff hB <| hB <| by
      simpa [Algebra.smul_def] using congrArg (algebraMap A B) hxy
  exact Module.finite_and_projective_of_tensorProduct_of_isAdicComplete (B := B) (r := r)
    fun x y hxy ↦ Subtype.ext <| funext fun k ↦ hA (congrFun (congrArg Subtype.val hxy) k)

end Submodule

end FlatModulo
