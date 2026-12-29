/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGlueing.Counit
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.Algebra.Module.Shrink
import Mathlib.Basic.Countable.Small
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.RingTheory.FormalGlueing.Injectivity
import TauCeti.RingTheory.FormalGlueing.Modules
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Formal glueing is an equivalence

Let `R → S` be a flat ring homomorphism, `f` a finite family of elements of `R` generating the
ideal `I`, and suppose that `R ⧸ I → S ⧸ I S` is bijective. This file proves that the functor
`Can`, sending an `R`-module `M` to its glueing datum `(S ⊗[R] M, R[1/fᵢ] ⊗[R] M)`, is an
equivalence of categories from `R`-modules to glueing data for `R → S` and `f`: an `R`-module is
the same as a module `M'` over `S` together with modules `Mᵢ` over the `R[1/fᵢ]` and compatible
identifications of their localizations. For `S` the `I`-adic completion of a Noetherian ring `R`,
this glues a module from a module on the formal neighbourhood of `V(I)` and modules on the basic
opens `D(fᵢ)` covering its complement.

Full faithfulness of `Can` is `TauCeti.FormalGlueData.canFullyFaithful`. What remains is that every
glueing datum `D`, with module `M'` over `S` and module of compatible families `H⁰(D)`, is
`Can(H⁰(D))`. The chart components of the comparison are bijective for every `R → S`
(`TauCeti.FormalGlueData.bijective_canAdjunction_counit_app_chart`). Its component
`S ⊗[R] H⁰(D) → M'` over `S` becomes bijective after inverting each `fₖ`, so its kernel and
cokernel are `I`-power torsion. The kernel vanishes, as `H⁰(D)` and `M'` have the same `I`-power
torsion. The extension of `H⁰(D)` by the cokernel descends along `R → S`
(`LinearMap.exists_extension_of_injective_liftBaseChange`) to an `R`-module `E` with
`S ⊗[R] E = M'`, whose elements give compatible families; so `E = H⁰(D)` and the cokernel
vanishes.

The descent of extensions takes all modules in the universe of `R` and `S`, so the surjectivity
of the comparison, and with it the equivalence, are proved for glueing data whose modules live in
that universe.

## Main results

* `TauCeti.FormalGlueData.injective_liftBaseChange_fst_sections`: the comparison
  `S ⊗[R] H⁰(D) → M'` is injective.
* `TauCeti.FormalGlueData.bijective_liftBaseChange_fst_sections`: for glueing data in the
  universe of `R` and `S`, the comparison `S ⊗[R] H⁰(D) → M'` is bijective.
* `TauCeti.FormalGlueData.essSurj_can`: every glueing datum is isomorphic to `Can` of a module.
* `TauCeti.FormalGlueData.isEquivalence_can`: `Can` is an equivalence.
* `TauCeti.FormalGlueData.isIso_canAdjunction_counit`: when the index type of `f` also lives in the
  universe of `R` and `S`, the counit `Can(H⁰(D)) ⟶ D` of `Can ⊣ H⁰` is an isomorphism, so `Can`
  and `H⁰` are quasi-inverse equivalences.

## References

* [The Stacks Project, Proposition 15.91.16](https://stacks.math.columbia.edu/tag/05ER), formal
  glueing of modules.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

universe v₁ v₂ w u u₁ u₂

namespace TauCeti.FormalGlueData

section Comparison

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] [Algebra R S] {ι : Type w}
  {f : ι → R} (D : FormalGlueData.{v₁, v₂} R S f) (k : ι)

/-- The component `S ⊗[R] H⁰(D) → M'` over `S` of the comparison followed by the localization of
`M'` away from `fₖ` is the localization of `S ⊗[R] H⁰(D)` away from `fₖ`. -/
private theorem localization_comp_liftBaseChange_fst :
    ((TensorProduct.comm R _ _ ≪≫ₗ (D.formalIso k).restrictScalars R).toLinearMap ∘ₗ
        TensorProduct.mk R (Localization.Away (f k)) D.formal 1) ∘ₗ
      ((LinearMap.fst R _ _ ∘ₗ D.sections.subtype).liftBaseChange S).restrictScalars R =
    (D.sectionsChart k).lTensor S :=
  LinearMap.ext fun x ↦ by simpa using D.formalIso_liftBaseChange_fst_tmul_one k x

/-- An element of the kernel of `S ⊗[R] H⁰(D) → M'` is killed by a power of each `fₖ`. -/
private theorem exists_pow_smul_eq_zero_of_liftBaseChange_fst_eq_zero [Finite ι]
    {x : S ⊗[R] D.sections}
    (hx : (LinearMap.fst R _ _ ∘ₗ D.sections.subtype).liftBaseChange S x = 0) :
    ∃ n : ℕ, f k ^ n • x = 0 := by
  have h := congr($(localization_comp_liftBaseChange_fst D k) x)
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hx, map_zero] at h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := .powers (f k))
    (f := (D.sectionsChart k).lTensor S) (h.symm.trans (map_zero _).symm)
  exact ⟨n, by simpa [Submonoid.smul_def] using hn⟩

/-- Every element of `M'`, multiplied by a power of each `fₖ`, lies in the image of
`S ⊗[R] H⁰(D) → M'`. -/
private theorem exists_pow_smul_mem_range_liftBaseChange_fst [Finite ι] (y : D.formal) :
    ∃ n : ℕ, f k ^ n • y ∈
      LinearMap.range ((LinearMap.fst R _ _ ∘ₗ D.sections.subtype).liftBaseChange S) := by
  obtain ⟨⟨_, n, rfl⟩, x, hx⟩ := IsLocalizedModule.exists_smul_mem_range_of_map_surjective
    (.powers (f k)) _ _ (by
      rw [IsLocalizedModule.map_eq_id_of_comp_eq _ _ _
        (localization_comp_liftBaseChange_fst D k)]
      exact Function.surjective_id) y
  exact ⟨n, x, hx⟩

variable [Finite ι] [Module.Flat R S]
  (hI : Function.Bijective (Ideal.quotientMap ((Ideal.span (Set.range f)).map (algebraMap R S))
    (algebraMap R S) Ideal.le_comap_map))

include hI in
/-- **The comparison over `S` is injective.** If `R → S` is flat and induces an isomorphism modulo
the ideal generated by a finite family `f`, the map `S ⊗[R] H⁰(D) → M'` from the base change of the
module of compatible families of a glueing datum to its module over `S` is injective. -/
theorem injective_liftBaseChange_fst_sections :
    Function.Injective ((LinearMap.fst R _ _ ∘ₗ D.sections.subtype).liftBaseChange S) := by
  classical
  let G := (Set.finite_range f).toFinset
  have hG : Ideal.span (G : Set R) = Ideal.span (Set.range f) := by simp [G]
  rw [← hG] at hI
  refine (LinearMap.injective_liftBaseChange_iff_primaryComponent_and_localized _ G hI).mpr
    ⟨(injective_iff_map_eq_zero _).mpr fun p hp ↦ ?_, fun g hg ↦ ?_⟩
  · -- An `I`-power torsion compatible family vanishes on the charts, where the `fₖ` act
    -- invertibly; so it vanishes as soon as its component over `S` does.
    refine Subtype.ext (sections_ext hp fun k ↦ ?_)
    obtain ⟨n, hn⟩ := (Ideal.mem_primaryComponent_span_iff G).mp p.property (f k) (by simp [G])
    have hreg : IsSMulRegular (D.chart k) (f k) :=
      (bijective_smul_of_localizationAwayModule (r := f k) (Localization.Away (f k))).injective
    exact IsSMulRegular.right_eq_zero_of_smul (hreg.pow n) (by simpa using congr(($hn).val.2 k))
  · -- The kernel is killed by powers of `g = fₖ`, so it vanishes after inverting `g`.
    obtain ⟨k, rfl⟩ : g ∈ Set.range f := by simpa [G] using hg
    rw [LinearMap.localizedMap_injective_iff_subsingleton_localized_ker,
      LocalizedModule.subsingleton_iff]
    rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_liftBaseChange_fst_eq_zero D k hx
    exact ⟨algebraMap R S (f k) ^ n, ⟨n, rfl⟩, Subtype.ext (by simpa [← map_pow] using hn)⟩

end Comparison

section Surjectivity

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {ι : Type w} {f : ι → R}
  [Finite ι]
  (hI : Function.Bijective (Ideal.quotientMap ((Ideal.span (Set.range f)).map (algebraMap R S))
    (algebraMap R S) Ideal.le_comap_map))

/-- A linear map into a module on which `r` is regular vanishes at `e` if it vanishes on the image
of `i` and a power of `r` carries `e` into that image. -/
private theorem apply_eq_zero_of_comp_eq_zero {K E X : Type*} [AddCommGroup K] [Module R K]
    [AddCommGroup E] [Module R E] [AddCommGroup X] [Module R X] {i : K →ₗ[R] E} {L : E →ₗ[R] X}
    (hL : L ∘ₗ i = 0) {r : R} (hr : IsSMulRegular X r) {e : E}
    (he : ∃ n : ℕ, r ^ n • e ∈ LinearMap.range i) : L e = 0 := by
  obtain ⟨n, x, hx⟩ := he
  refine IsSMulRegular.right_eq_zero_of_smul (hr.pow n) ?_
  rw [← map_smul, ← hx]
  exact congr($hL x)

/-- If `i` is injective and a power of `r` carries every element of `E` into its image, then `i`
becomes bijective after inverting `r`. -/
private theorem bijective_localizedMap_of_exists_pow_smul_mem_range {K E : Type*} [AddCommGroup K]
    [Module R K] [AddCommGroup E] [Module R E] {i : K →ₗ[R] E} (hi : Function.Injective i) {r : R}
    (htors : ∀ e, ∃ n : ℕ, r ^ n • e ∈ LinearMap.range i) :
    Function.Bijective (LocalizedModule.map (.powers r) i) := by
  refine ⟨LocalizedModule.map_injective _ _ hi,
    (i.localizedMap_surjective_iff_subsingleton_localized_coker _).mpr
      (LocalizedModule.subsingleton_iff.mpr fun q ↦ ?_)⟩
  induction q using Submodule.Quotient.induction_on with
  | H e =>
    obtain ⟨n, hn⟩ := htors e
    exact ⟨r ^ n, ⟨n, rfl⟩, by rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]⟩

variable {D : FormalGlueData.{u, u} R S f} {E : Type u} [AddCommGroup E] [Module R E]
  {i : D.sections →ₗ[R] E} {φ : E →ₗ[R] D.formal}

/-- An extension `E` of `H⁰(D)` by `I`-power torsion has localizations away from the `fₖ` given by
the charts: this is the `R`-linear map `E → Mₖ` extending the projection `H⁰(D) → Mₖ`. -/
private def extensionChart (hi : Function.Injective i)
    (htors : ∀ e k, ∃ n : ℕ, f k ^ n • e ∈ LinearMap.range i) (k : ι) : E →ₗ[R] D.chart k :=
  (IsLocalizedModule.iso (.powers (f k)) (D.sectionsChart k)).toLinearMap ∘ₗ
    ((LinearEquiv.ofBijective _ (bijective_localizedMap_of_exists_pow_smul_mem_range hi
      (htors · k))).symm.restrictScalars R).toLinearMap ∘ₗ
    LocalizedModule.mkLinearMap (.powers (f k)) E

private theorem extensionChart_eq (hi : Function.Injective i)
    (htors : ∀ e k, ∃ n : ℕ, f k ^ n • e ∈ LinearMap.range i) (k : ι) (e : E) :
    extensionChart hi htors k e = IsLocalizedModule.iso (.powers (f k)) (D.sectionsChart k)
      ((LinearEquiv.ofBijective _ (bijective_localizedMap_of_exists_pow_smul_mem_range hi
        (htors · k))).symm (LocalizedModule.mk e 1)) := (rfl)

private theorem extensionChart_apply (hi : Function.Injective i)
    (htors : ∀ e k, ∃ n : ℕ, f k ^ n • e ∈ LinearMap.range i) (k : ι) (p : D.sections) :
    extensionChart hi htors k (i p) = p.val.2 k := by
  rw [extensionChart_eq, ← LocalizedModule.map_mk, LinearEquiv.ofBijective_symm_apply_apply,
    IsLocalizedModule.iso_mk_one, sectionsChart_apply]

/-- The image in `M'` and the images in the charts of an element of the extension `E` form a
compatible family. -/
private theorem mem_sections_extension (hi : Function.Injective i)
    (htors : ∀ e k, ∃ n : ℕ, f k ^ n • e ∈ LinearMap.range i)
    (hφi : φ ∘ₗ i = LinearMap.fst R _ _ ∘ₗ D.sections.subtype) (e : E) :
    (φ e, fun k ↦ extensionChart hi htors k e) ∈ D.sections := by
  -- Each condition is the vanishing of a linear map into a module on which some `fₖ` is regular,
  -- and it holds on the image of `H⁰(D)`, which a power of `fₖ` carries `e` into.
  refine mem_sections.mpr ⟨fun k ↦ sub_eq_zero.mp ?_, fun k l ↦ sub_eq_zero.mp ?_⟩
  · have hreg : IsSMulRegular (S ⊗[R] D.chart k) (f k) := by
      have hu : IsUnit (algebraMap R (Module.End R (D.chart k)) (f k)) :=
        (Module.End.isUnit_iff _).mpr
          (bijective_smul_of_localizationAwayModule (r := f k) (Localization.Away (f k)))
      exact ((Module.End.isUnit_iff _).mp
        (by simpa using hu.map (Module.End.lTensorAlgHom R (D.chart k) S))).injective
    refine apply_eq_zero_of_comp_eq_zero (i := i)
      (L := ((D.formalIso k).restrictScalars R).toLinearMap ∘ₗ
          (TensorProduct.mk R D.formal (Localization.Away (f k))).flip 1 ∘ₗ φ -
        TensorProduct.mk R S (D.chart k) 1 ∘ₗ extensionChart hi htors k) ?_ hreg (htors e k)
    refine LinearMap.ext fun p ↦ sub_eq_zero.mpr ?_
    simpa [extensionChart_apply, ← LinearMap.comp_apply φ i, hφi] using
      (mem_sections.mp p.property).1 k
  · have hreg : IsSMulRegular (Localization.Away (f k) ⊗[R] D.chart l) (f k) :=
      (bijective_smul_of_localizationAwayModule (r := f k) (Localization.Away (f k))).injective
    refine apply_eq_zero_of_comp_eq_zero (i := i)
      (L := (D.chartIso k l).toLinearMap ∘ₗ TensorProduct.mk R _ _ 1 ∘ₗ
          extensionChart hi htors k -
        TensorProduct.mk R _ _ 1 ∘ₗ extensionChart hi htors l) ?_ hreg (htors e k)
    refine LinearMap.ext fun p ↦ sub_eq_zero.mpr ?_
    simpa [extensionChart_apply] using (mem_sections.mp p.property).2 k l

/-- The compatible family of an element of the extension `E`: its image in `M'` and its images in
the charts. -/
private def extensionToSections (hi : Function.Injective i)
    (htors : ∀ e k, ∃ n : ℕ, f k ^ n • e ∈ LinearMap.range i)
    (hφi : φ ∘ₗ i = LinearMap.fst R _ _ ∘ₗ D.sections.subtype) : E →ₗ[R] D.sections :=
  (φ.prod (LinearMap.pi fun k ↦ extensionChart hi htors k)).codRestrict _
    (mem_sections_extension hi htors hφi)

private theorem extensionToSections_fst (hi : Function.Injective i)
    (htors : ∀ e k, ∃ n : ℕ, f k ^ n • e ∈ LinearMap.range i)
    (hφi : φ ∘ₗ i = LinearMap.fst R _ _ ∘ₗ D.sections.subtype) (e : E) :
    (extensionToSections hi htors hφi e).val.1 = φ e := (rfl)

private theorem extensionToSections_snd (hi : Function.Injective i)
    (htors : ∀ e k, ∃ n : ℕ, f k ^ n • e ∈ LinearMap.range i)
    (hφi : φ ∘ₗ i = LinearMap.fst R _ _ ∘ₗ D.sections.subtype) (e : E) (k : ι) :
    (extensionToSections hi htors hφi e).val.2 k = extensionChart hi htors k e := (rfl)

include hI in
/-- An extension `E` of `H⁰(D)` by `I`-power torsion, with base change `M'` compatibly with the
projection `H⁰(D) → M'`, is `H⁰(D)` itself. -/
private theorem surjective_of_extension [Module.Flat R S] (hi : Function.Injective i)
    (htors : ∀ e k, ∃ n : ℕ, f k ^ n • e ∈ LinearMap.range i) (hφ : IsBaseChange S φ)
    (hφi : φ ∘ₗ i = LinearMap.fst R _ _ ∘ₗ D.sections.subtype) : Function.Surjective i := by
  classical
  let j := extensionToSections hi htors hφi
  have hji (p : D.sections) : j (i p) = p :=
    sections_ext ((extensionToSections_fst hi htors hφi _).trans congr($hφi p)) fun k ↦
      (extensionToSections_snd hi htors hφi _ k).trans (extensionChart_apply hi htors k p)
  -- `j` is injective: an element of its kernel vanishes in the charts, so it is `I`-power torsion,
  -- and `φ` is injective on `I`-power torsion as its base change to `S` is bijective.
  let G := (Set.finite_range f).toFinset
  have hG : Ideal.span (G : Set R) = Ideal.span (Set.range f) := by simp [G]
  rw [← hG] at hI
  have hφtors := ((LinearMap.injective_liftBaseChange_iff_primaryComponent_and_localized φ G
    hI).mp hφ.liftBaseChange_injective).1
  have hj : Function.Injective j := by
    refine (injective_iff_map_eq_zero _).mpr fun e he ↦ ?_
    have htor : e ∈ (Ideal.span (G : Set R)).primaryComponent E := by
      refine (Ideal.mem_primaryComponent_span_iff G).mpr fun g hg ↦ ?_
      obtain ⟨k, rfl⟩ : g ∈ Set.range f := by simpa [G] using hg
      have hk : extensionChart hi htors k e = 0 :=
        (extensionToSections_snd hi htors hφi e k).symm.trans (by simpa using congr(($he).val.2 k))
      rw [extensionChart_eq, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff,
        ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hk
      obtain ⟨⟨_, hu⟩, hn⟩ := hk
      obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hu
      exact ⟨n, by simpa [Submonoid.smul_def] using hn⟩
    have := hφtors (a₁ := ⟨e, htor⟩) (a₂ := 0)
      (by simpa using (extensionToSections_fst hi htors hφi e).symm.trans congr(($he).val.1))
    simpa using congr(($this).val)
  exact fun e ↦ ⟨j e, hj (hji (j e))⟩

include hI in
/-- The extension of `H⁰(D)` by the cokernel of `S ⊗[R] H⁰(D) → M'`, which is `I`-power torsion,
descends along `R → S` to an extension `E` of `H⁰(D)` by `I`-power torsion with base change `M'`. -/
private theorem exists_extension_sections [Module.Flat R S] (D : FormalGlueData.{u, u} R S f) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E) (i : D.sections →ₗ[R] E)
      (φ : E →ₗ[R] D.formal), Function.Injective i ∧
        (∀ (e : E) k, ∃ n : ℕ, f k ^ n • e ∈ LinearMap.range i) ∧ IsBaseChange S φ ∧
        φ ∘ₗ i = LinearMap.fst R _ _ ∘ₗ D.sections.subtype := by
  classical
  -- Shrink `H⁰(D)` to the universe of `R` and `S`, where extensions descend.
  let eK := Shrink.linearEquiv.{u} R D.sections
  let c := LinearMap.fst R _ _ ∘ₗ D.sections.subtype ∘ₗ eK.toLinearMap
  have hc : c.liftBaseChange S =
      (LinearMap.fst R _ _ ∘ₗ D.sections.subtype).liftBaseChange S ∘ₗ
        eK.toLinearMap.baseChange S := by
    rw [← LinearMap.liftBaseChange_comp, LinearMap.comp_assoc]
  have hrange : LinearMap.range (c.liftBaseChange S) =
      LinearMap.range ((LinearMap.fst R _ _ ∘ₗ D.sections.subtype).liftBaseChange S) := by
    rw [hc, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.mpr (eK.baseChange R S _ _).surjective
  let G := (Set.finite_range f).toFinset
  have hG : Ideal.span (G : Set R) = Ideal.span (Set.range f) := by simp [G]
  have hQ : (Ideal.span (Set.range f)).primaryComponent
      (D.formal ⧸ LinearMap.range (c.liftBaseChange S)) = ⊤ := by
    rw [← hG, Submodule.eq_top_iff']
    rintro ⟨y⟩
    refine (Ideal.mem_primaryComponent_span_iff G).mpr fun g hg ↦ ?_
    obtain ⟨k, rfl⟩ : g ∈ Set.range f := by simpa [G] using hg
    obtain ⟨n, hn⟩ := exists_pow_smul_mem_range_liftBaseChange_fst D k y
    refine ⟨n, (Submodule.Quotient.mk_eq_zero _).mpr ?_⟩
    rw [hrange]
    simpa using hn
  obtain ⟨E, _, _, i, φ, hi, hE, hφ, hφi⟩ := LinearMap.exists_extension_of_injective_liftBaseChange
    c _ ⟨G, hG⟩ hI (by
      rw [hc]
      exact (injective_liftBaseChange_fst_sections D hI).comp (eK.baseChange R S _ _).injective) hQ
  refine ⟨E, inferInstance, inferInstance, i ∘ₗ eK.symm.toLinearMap, φ,
    hi.comp eK.symm.injective, fun e k ↦ ?_, hφ, ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr eK.symm.surjective)]
    obtain ⟨n, hn⟩ := (Ideal.mem_primaryComponent_span_iff G).mp
      (hG ▸ hE ▸ Submodule.mem_top (x := Submodule.Quotient.mk e)) (f k) (by simp [G])
    exact ⟨n, (Submodule.Quotient.mk_eq_zero _).mp (by simpa using hn)⟩
  · rw [← LinearMap.comp_assoc, hφi]
    ext p
    simp [c]

include hI in
/-- **The comparison over `S` is bijective.** If `R → S` is flat and induces an isomorphism modulo
the ideal generated by a finite family `f`, the map `S ⊗[R] H⁰(D) → M'` from the base change of
the module of compatible families of a glueing datum to its module over `S` is bijective. The
glueing datum is required to live in the universe of `R` and `S`. -/
@[stacks 05ER "the module over `S` of a glueing datum is recovered"]
theorem bijective_liftBaseChange_fst_sections [Module.Flat R S]
    (D : FormalGlueData.{u, u} R S f) :
    Function.Bijective ((LinearMap.fst R _ _ ∘ₗ D.sections.subtype).liftBaseChange S) := by
  refine ⟨injective_liftBaseChange_fst_sections D hI, ?_⟩
  -- The descended extension `E` is `H⁰(D)` itself, so the comparison is `S ⊗[R] E ≃ M'`.
  obtain ⟨E, _, _, i, φ, hi, htors, hφ, hφi⟩ := exists_extension_sections hI D
  rw [← hφi, LinearMap.liftBaseChange_comp, LinearMap.coe_comp]
  exact hφ.liftBaseChange_bijective.2.comp
    (LinearMap.lTensor_surjective S (surjective_of_extension hI hi htors hφ hφi))

end Surjectivity

section Equivalence

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {ι : Type w}
  {f : ι → R} [Finite ι]
  (hI : Function.Bijective (Ideal.quotientMap ((Ideal.span (Set.range f)).map (algebraMap R S))
    (algebraMap R S) Ideal.le_comap_map))

include hI in
/-- **Every glueing datum comes from a module.** If `R → S` is flat and induces an isomorphism
modulo the ideal generated by a finite family `f`, every glueing datum in the universe of `R` and
`S` is isomorphic to `Can` of an `R`-module, namely of its module of compatible families. -/
@[stacks 05ER "essential surjectivity of `Can`"]
theorem essSurj_can : (can.{u} R S f).EssSurj where
  mem_essImage D := by
    let eK := Shrink.linearEquiv.{u} R D.sections
    refine ⟨.of R (Shrink.{u} D.sections), ⟨@asIso _ _ _ _ (homOfSections eK.toLinearMap) ?_⟩⟩
    refine (isIso_iff_bijective _).mpr ⟨?_, fun k ↦ ?_⟩
    · rw [homOfSections_formal, ← LinearMap.comp_assoc, LinearMap.liftBaseChange_comp]
      exact (bijective_liftBaseChange_fst_sections hI D).comp (eK.baseChange R S _ _).bijective
    · have hk : (LinearMap.proj k ∘ₗ LinearMap.snd R _ _) ∘ₗ D.sections.subtype =
          D.sectionsChart k := LinearMap.ext fun p ↦ (sectionsChart_apply D k p).symm
      rw [homOfSections_chart, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hk,
        LinearMap.liftBaseChange_comp]
      exact ((isLocalizedModule_iff_isBaseChange (.powers (f k)) (Localization.Away (f k))
        (D.sectionsChart k)).mp inferInstance).liftBaseChange_bijective.comp
          (eK.baseChange R _ _ _).bijective

include hI in
/-- **Formal glueing of modules.** If `R → S` is flat and induces an isomorphism modulo the ideal
generated by a finite family `f`, the functor `Can` is an equivalence from `R`-modules to glueing
data for `R → S` and `f`, in the universe of `R` and `S`. -/
@[stacks 05ER]
theorem isEquivalence_can : (can.{u} R S f).IsEquivalence where
  faithful := (canFullyFaithful hI).faithful
  full := (canFullyFaithful hI).full
  essSurj := essSurj_can hI

end Equivalence

section Counit

variable {R S ι : Type u} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {f : ι → R}
  [Finite ι]
  (hI : Function.Bijective (Ideal.quotientMap ((Ideal.span (Set.range f)).map (algebraMap R S))
    (algebraMap R S) Ideal.le_comap_map))

include hI in
/-- If `R → S` is flat and induces an isomorphism modulo the ideal generated by a finite family `f`,
the counit `Can(H⁰(D)) ⟶ D` of `Can ⊣ H⁰` is an isomorphism, so `Can` and `H⁰` are quasi-inverse
equivalences. The adjunction takes the index type of `f` in the universe of `R` and `S`. -/
theorem isIso_canAdjunction_counit : IsIso (canAdjunction.{u} R S f).counit := by
  have := isEquivalence_can hI
  infer_instance

end Counit

end TauCeti.FormalGlueData
