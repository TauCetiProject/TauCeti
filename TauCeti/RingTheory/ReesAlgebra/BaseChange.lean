/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.PolynomialAlgebra
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
public import TauCeti.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.ReesAlgebra.Grading
public import TauCeti.RingTheory.TensorProduct.AlgEquiv
public import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Base change of the Rees algebra

Let `I` be an ideal of a commutative ring `R` and let `S` be an `R`-algebra, with extended ideal
`IS = I.map (algebraMap R S)`. Extending scalars from `R` to `S` compares the two Rees algebras:

`S ⊗[R] R[It] ⟶ S[(IS)t]`, `s ⊗ f ↦ s · f`,

where the coefficients of `f ∈ R[It] ⊆ R[X]` are mapped to `S`. This comparison is a surjective
homomorphism of graded `S`-algebras, for the grading `n ↦ (R[It]ₙ).baseChange S` of the source.
In degree `n` it is the multiplication map `S ⊗[R] Iⁿ ⟶ (IS)ⁿ`; when `S` is flat over `R` the
latter is injective, and the comparison is an isomorphism of graded algebras.

Geometrically, `Proj` of the Rees algebra is the blowup of `Spec R` along `V(I)`, so the
surjectivity makes the blowup of `Spec S` along `V(IS)` a closed subscheme of the base change of
the blowup of `Spec R`, and the flat case identifies the two. The comparison is the composite of
`S ⊗[R] R[It] ⟶ S ⊗[R] R[X]` with Mathlib's `polyEquivTensor'`.

## Main definitions

* `reesAlgebra.baseChangeHom I S`: the comparison `S ⊗[R] R[It] →ₐ[S] S[(IS)t]`.
* `reesAlgebra.baseChangeGradedAlgHom I S`: the same comparison as a graded algebra homomorphism.
* `reesAlgebra.baseChangeEquiv I S`: for flat `S`, the comparison as an algebra isomorphism.
* `reesAlgebra.baseChangeGradedAlgHomSymm I S`: for flat `S`, its inverse as a graded algebra
  homomorphism.

## Main results

* `reesAlgebra.coe_baseChangeHom_tmul`: the comparison sends `s ⊗ f` to `s · f`.
* `reesAlgebra.baseChangeHom_surjective`: the comparison is surjective.
* `reesAlgebra.baseChangeHom_injective`: for flat `S`, the comparison is injective.
* `reesAlgebra.baseChangeHom_mem_grade_iff`: for flat `S`, the comparison preserves and reflects
  degrees.
* `reesAlgebra.baseChangeHom_baseChangeEquiv_symm_apply`,
  `reesAlgebra.baseChangeEquiv_symm_baseChangeHom_apply`: for flat `S`, the comparison and the
  inverse of `reesAlgebra.baseChangeEquiv` cancel.

## References

* [The Stacks Project, Section *Blowing up*](https://stacks.math.columbia.edu/tag/01OF), where
  blowing up is shown to commute with flat base change.
-/

public section

open Polynomial
open scoped TensorProduct

namespace reesAlgebra

variable {R : Type*} [CommRing R] (I : Ideal R) (S : Type*) [CommRing S] [Algebra R S]

/-- The composite `S ⊗[R] R[It] ⟶ S ⊗[R] R[X] ≃ S[X]`, before restricting its codomain. -/
private noncomputable def toPolynomial : S ⊗[R] reesAlgebra I →ₐ[S] S[X] :=
  (polyEquivTensor' R S).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id S S) (reesAlgebra I).val)

private theorem toPolynomial_tmul (s : S) (f : reesAlgebra I) :
    toPolynomial I S (s ⊗ₜ f) = s • (f : R[X]).map (algebraMap R S) := by
  simp [toPolynomial]

/-- Extension of scalars of a polynomial in the Rees algebra lands in the Rees algebra of the
extended ideal. -/
private theorem toPolynomial_mem (x : S ⊗[R] reesAlgebra I) :
    toPolynomial I S x ∈ reesAlgebra (I.map (algebraMap R S)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add] using add_mem hx hy
  | tmul s f =>
    rw [toPolynomial_tmul, mem_reesAlgebra_iff]
    intro n
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_map, smul_eq_mul, ← Ideal.map_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ((mem_reesAlgebra_iff I _).mp f.property
        n))

/-- The comparison `S ⊗[R] R[It] →ₐ[S] S[(IS)t]` between the base change of the Rees algebra of
`I` and the Rees algebra of the extended ideal `IS`: it sends `s ⊗ f` to `s · f`, with the
coefficients of `f` mapped to `S` (`reesAlgebra.coe_baseChangeHom_tmul`). -/
noncomputable def baseChangeHom :
    S ⊗[R] reesAlgebra I →ₐ[S] reesAlgebra (I.map (algebraMap R S)) :=
  (toPolynomial I S).codRestrict _ (toPolynomial_mem I S)

private theorem coe_baseChangeHom (x : S ⊗[R] reesAlgebra I) :
    (baseChangeHom I S x : S[X]) = toPolynomial I S x :=
  (rfl)

/-- The comparison sends `s ⊗ f` to `s · f`, with the coefficients of `f` mapped to `S`. -/
@[simp]
theorem coe_baseChangeHom_tmul (s : S) (f : reesAlgebra I) :
    (baseChangeHom I S (s ⊗ₜ f) : S[X]) = s • (f : R[X]).map (algebraMap R S) := by
  rw [coe_baseChangeHom, toPolynomial_tmul]

/-- **The comparison of Rees algebras is surjective**: the Rees algebra of `IS` is generated over
`S` by the monomials `a t` with `a ∈ I`. -/
theorem baseChangeHom_surjective : Function.Surjective (baseChangeHom I S) := by
  let φ : S ⊗[R] reesAlgebra I →ₐ[S] S[X] := (reesAlgebra _).val.comp (baseChangeHom I S)
  -- the monomials `c t` with `c ∈ IS` lie in the range, as `IS` is spanned by the image of `I`
  have hmon {c : S} (hc : c ∈ I.map (algebraMap R S)) : monomial 1 c ∈ φ.range := by
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨a, ha, rfl⟩ := hc
      exact ⟨1 ⊗ₜ monomialDegreeOne ha, by simp [φ]⟩
    | zero => simp
    | add c d _ _ hc hd => simpa only [map_add] using φ.range.add_mem hc hd
    | smul s c _ hc =>
      have := φ.range.smul_mem hc s
      rwa [smul_monomial] at this
  have hle : reesAlgebra (I.map (algebraMap R S)) ≤ φ.range := by
    rw [← adjoin_monomial_eq_reesAlgebra, Algebra.adjoin_le_iff]
    rintro - ⟨c, hc, rfl⟩
    exact hmon hc
  intro f
  obtain ⟨x, hx⟩ := hle f.property
  exact ⟨x, Subtype.ext hx⟩

/-- **The comparison of Rees algebras is injective after flat base change**: for flat `S`, the
inclusion `R[It] ⊆ R[X]` stays injective after tensoring with `S`. -/
theorem baseChangeHom_injective [Module.Flat R S] : Function.Injective (baseChangeHom I S) := by
  have hmap : ⇑(Algebra.TensorProduct.map (AlgHom.id S S) (reesAlgebra I).val) =
      ⇑((reesAlgebra I).val.toLinearMap.lTensor S) :=
    funext fun x ↦ (AlgHom.lTensor_toLinearMap_apply S (reesAlgebra I).val x).symm
  have hinj : Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id S S) (reesAlgebra I).val) := by
    rw [hmap]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  intro x y hxy
  refine hinj ((polyEquivTensor' R S).symm.injective ?_)
  simpa only [coe_baseChangeHom, toPolynomial, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] using
    congr_arg Subtype.val hxy

/-- The comparison sends the base change of the degree `n` piece of `R[It]` into the degree `n`
piece of `S[(IS)t]`. -/
theorem baseChangeHom_mem_grade {n : ℕ} {x : S ⊗[R] reesAlgebra I}
    (hx : x ∈ (grade I n).baseChange S) :
    baseChangeHom I S x ∈ grade (I.map (algebraMap R S)) n := by
  rw [Submodule.baseChange_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    obtain ⟨r, hr, hrf⟩ := mem_grade_iff.mp hf
    refine mem_grade_iff.mpr ⟨algebraMap R S r, ?_, ?_⟩
    · rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hr
    · simp [← hrf]
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul s x _ hx => simpa only [map_smul] using Submodule.smul_mem _ s hx

/-- The comparison `S ⊗[R] R[It] ⟶ S[(IS)t]` as a homomorphism of graded `S`-algebras, for the
grading `n ↦ (R[It]ₙ).baseChange S` of the source. -/
noncomputable def baseChangeGradedAlgHom :
    (fun n ↦ (grade I n).baseChange S) →ₐᵍ[S] grade (I.map (algebraMap R S)) where
  __ := baseChangeHom I S
  map_mem := baseChangeHom_mem_grade I S

/-- The graded comparison has the comparison `reesAlgebra.baseChangeHom` as underlying map. -/
@[simp]
theorem baseChangeGradedAlgHom_apply (x : S ⊗[R] reesAlgebra I) :
    baseChangeGradedAlgHom I S x = baseChangeHom I S x :=
  (rfl)

/-- The graded comparison of Rees algebras is surjective. -/
theorem baseChangeGradedAlgHom_surjective : Function.Surjective (baseChangeGradedAlgHom I S) :=
  baseChangeHom_surjective I S

variable {I S} in
/-- For flat `S`, the comparison of Rees algebras preserves and reflects degrees. -/
@[simp]
theorem baseChangeHom_mem_grade_iff [Module.Flat R S] {n : ℕ} {x : S ⊗[R] reesAlgebra I} :
    baseChangeHom I S x ∈ grade (I.map (algebraMap R S)) n ↔ x ∈ (grade I n).baseChange S :=
  Graded.map_mem_iff_of_injective (baseChangeGradedAlgHom I S) (baseChangeHom_injective I S)

/-- **Rees algebras commute with flat base change**: for flat `S`, the comparison
`S ⊗[R] R[It] ≃ₐ[S] S[(IS)t]` is an isomorphism. -/
noncomputable def baseChangeEquiv [Module.Flat R S] :
    S ⊗[R] reesAlgebra I ≃ₐ[S] reesAlgebra (I.map (algebraMap R S)) :=
  AlgEquiv.ofBijective (baseChangeHom I S)
    ⟨baseChangeHom_injective I S, baseChangeHom_surjective I S⟩

/-- The isomorphism `reesAlgebra.baseChangeEquiv` is the comparison `reesAlgebra.baseChangeHom`. -/
@[simp]
theorem baseChangeEquiv_apply [Module.Flat R S] (x : S ⊗[R] reesAlgebra I) :
    baseChangeEquiv I S x = baseChangeHom I S x :=
  (rfl)

/-- For flat `S`, the inverse of the comparison `S ⊗[R] R[It] ≃ₐ[S] S[(IS)t]` as a homomorphism of
graded `S`-algebras. -/
noncomputable def baseChangeGradedAlgHomSymm [Module.Flat R S] :
    grade (I.map (algebraMap R S)) →ₐᵍ[S] (fun n ↦ (grade I n).baseChange S) where
  __ := (baseChangeEquiv I S).symm.toAlgHom
  map_mem {_ x} hx := by
    rw [← baseChangeHom_mem_grade_iff]
    simpa [← baseChangeEquiv_apply] using hx

/-- The inverse graded comparison is the inverse of `reesAlgebra.baseChangeEquiv`. -/
@[simp]
theorem baseChangeGradedAlgHomSymm_apply [Module.Flat R S]
    (x : reesAlgebra (I.map (algebraMap R S))) :
    baseChangeGradedAlgHomSymm I S x = (baseChangeEquiv I S).symm x :=
  (rfl)

/-- For flat `S`, the comparison undoes the inverse of `reesAlgebra.baseChangeEquiv`. -/
@[simp]
theorem baseChangeHom_baseChangeEquiv_symm_apply [Module.Flat R S]
    (x : reesAlgebra (I.map (algebraMap R S))) :
    baseChangeHom I S ((baseChangeEquiv I S).symm x) = x :=
  (baseChangeEquiv I S).apply_symm_apply x

/-- For flat `S`, the inverse of `reesAlgebra.baseChangeEquiv` undoes the comparison. -/
@[simp]
theorem baseChangeEquiv_symm_baseChangeHom_apply [Module.Flat R S] (x : S ⊗[R] reesAlgebra I) :
    (baseChangeEquiv I S).symm (baseChangeHom I S x) = x :=
  (baseChangeEquiv I S).symm_apply_apply x

/-- For flat `S`, the inverse graded comparison is a right inverse of the graded comparison. -/
theorem baseChangeGradedAlgHom_rightInverse [Module.Flat R S] :
    Function.RightInverse (baseChangeGradedAlgHomSymm I S) (baseChangeGradedAlgHom I S) :=
  (baseChangeEquiv I S).apply_symm_apply

/-- For flat `S`, the inverse graded comparison is a left inverse of the graded comparison. -/
theorem baseChangeGradedAlgHom_leftInverse [Module.Flat R S] :
    Function.LeftInverse (baseChangeGradedAlgHomSymm I S) (baseChangeGradedAlgHom I S) :=
  (baseChangeEquiv I S).symm_apply_apply

section Injective

variable {I S}

/-- When the comparison of Rees algebras is injective, it preserves and reflects degrees. -/
theorem baseChangeHom_mem_grade_iff_of_injective
    (hinj : Function.Injective (baseChangeHom I S)) {n : ℕ} {x : S ⊗[R] reesAlgebra I} :
    baseChangeHom I S x ∈ grade (I.map (algebraMap R S)) n ↔ x ∈ (grade I n).baseChange S :=
  Graded.map_mem_iff_of_injective (baseChangeGradedAlgHom I S) hinj

variable (I S)

/-- When the comparison of Rees algebras is injective, it is an `S`-algebra isomorphism
`S ⊗[R] R[It] ≃ₐ[S] S[(IS)t]`. -/
noncomputable def baseChangeEquivOfInjective
    (hinj : Function.Injective (baseChangeHom I S)) :
    S ⊗[R] reesAlgebra I ≃ₐ[S] reesAlgebra (I.map (algebraMap R S)) :=
  AlgEquiv.ofBijective (baseChangeHom I S) ⟨hinj, baseChangeHom_surjective I S⟩

/-- `reesAlgebra.baseChangeEquivOfInjective` is `reesAlgebra.baseChangeHom`. -/
@[simp] theorem baseChangeEquivOfInjective_apply
    (hinj : Function.Injective (baseChangeHom I S)) (x : S ⊗[R] reesAlgebra I) :
    baseChangeEquivOfInjective I S hinj x = baseChangeHom I S x := (rfl)

/-- When `baseChangeHom` is injective, its inverse as a graded `S`-algebra homomorphism. -/
noncomputable def baseChangeGradedAlgHomSymmOfInjective
    (hinj : Function.Injective (baseChangeHom I S)) :
    grade (I.map (algebraMap R S)) →ₐᵍ[S] (fun n ↦ (grade I n).baseChange S) where
  __ := (baseChangeEquivOfInjective I S hinj).symm.toAlgHom
  map_mem {_ x} hx := by
    rw [← baseChangeHom_mem_grade_iff_of_injective hinj]
    simpa [← baseChangeEquivOfInjective_apply I S hinj] using hx

/-- The inverse graded comparison equals `(baseChangeEquivOfInjective I S hinj).symm`. -/
@[simp] theorem baseChangeGradedAlgHomSymmOfInjective_apply
    (hinj : Function.Injective (baseChangeHom I S)) (x : reesAlgebra (I.map (algebraMap R S))) :
    baseChangeGradedAlgHomSymmOfInjective I S hinj x =
      (baseChangeEquivOfInjective I S hinj).symm x := (rfl)

/-- When `baseChangeHom` is injective, the inverse graded comparison is a right inverse. -/
theorem baseChangeGradedAlgHom_rightInverse_of_injective
    (hinj : Function.Injective (baseChangeHom I S)) :
    Function.RightInverse (baseChangeGradedAlgHomSymmOfInjective I S hinj)
      (baseChangeGradedAlgHom I S) :=
  (baseChangeEquivOfInjective I S hinj).apply_symm_apply

/-- When `baseChangeHom` is injective, the inverse graded comparison is a left inverse. -/
theorem baseChangeGradedAlgHom_leftInverse_of_injective
    (hinj : Function.Injective (baseChangeHom I S)) :
    Function.LeftInverse (baseChangeGradedAlgHomSymmOfInjective I S hinj)
      (baseChangeGradedAlgHom I S) :=
  (baseChangeEquivOfInjective I S hinj).symm_apply_apply

private theorem baseChangeHom_injective_of_lTensor_injective
    (hinj : Function.Injective ((reesAlgebra I).val.toLinearMap.lTensor S)) :
    Function.Injective (baseChangeHom I S) := by
  rw [show ⇑((reesAlgebra I).val.toLinearMap.lTensor S) =
      ⇑(Algebra.TensorProduct.map (AlgHom.id S S) (reesAlgebra I).val) from
    funext fun x ↦ AlgHom.lTensor_toLinearMap_apply S (reesAlgebra I).val x] at hinj
  intro x y hxy
  refine hinj ((polyEquivTensor' R S).symm.injective ?_)
  simpa only [coe_baseChangeHom, toPolynomial, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] using
    congr_arg Subtype.val hxy

/-- **The Rees algebra of the unit ideal commutes with arbitrary base change.** For `I = ⊤`,
`baseChangeHom` is injective for every `R`-algebra `S` without a flatness assumption. -/
theorem baseChangeHom_injective_top : Function.Injective (baseChangeHom (⊤ : Ideal R) S) := by
  refine baseChangeHom_injective_of_lTensor_injective (⊤ : Ideal R) S ?_
  let ρ : R[X] →ₗ[R] reesAlgebra (⊤ : Ideal R) :=
    { toFun := fun f ↦ ⟨f, by rw [mem_reesAlgebra_iff]; intro n; rw [Ideal.top_pow]; trivial⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact Function.LeftInverse.injective (g := ρ.lTensor S) fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ hx hy => simp [hx, hy]

end Injective

section NonFlat

open scoped TensorProduct

private noncomputable def baseChangeTensorEquiv {A A' R S : Type*} [CommRing A] [CommRing A']
    [CommRing R] [CommRing S] [Algebra A A'] [Algebra A R] [Algebra A S] [Algebra A' S]
    [Algebra R S] [IsScalarTower A R S] [IsScalarTower A A' S]
    (hbc : IsBaseChange A' (IsScalarTower.toAlgHom A R S).toLinearMap)
    (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] :
    S ⊗[R] M ≃ₗ[A] A' ⊗[A] M :=
  let eR := hbc.algEquiv.ofCommRight fun _ ↦ by simp [IsBaseChange.algEquiv_tmul]
  (TensorProduct.congr eR.symm.toLinearEquiv (.refl R M)).restrictScalars A ≪≫ₗ
    (TensorProduct.comm R (R ⊗[A] A') M).restrictScalars A ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A R R M A').restrictScalars A ≪≫ₗ
    TensorProduct.comm A M A'

private theorem baseChangeTensorEquiv_tmul {A A' R S : Type*} [CommRing A] [CommRing A']
    [CommRing R] [CommRing S] [Algebra A A'] [Algebra A R] [Algebra A S] [Algebra A' S]
    [Algebra R S] [IsScalarTower A R S] [IsScalarTower A A' S]
    (hbc : IsBaseChange A' (IsScalarTower.toAlgHom A R S).toLinearMap)
    (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    (a' : A') (r : R) (m : M) :
    baseChangeTensorEquiv hbc M (hbc.algEquiv (a' ⊗ₜ r) ⊗ₜ m) = a' ⊗ₜ (r • m) := by
  let eR := hbc.algEquiv.ofCommRight fun _ ↦ by simp [IsBaseChange.algEquiv_tmul]
  have he : eR.symm (hbc.algEquiv (a' ⊗ₜ r)) = r ⊗ₜ[A] a' := by
    rw [AlgEquiv.symm_apply_eq]; simp [eR]
  change (TensorProduct.comm A M A')
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A R R M A')
      ((TensorProduct.comm R (R ⊗[A] A') M) (eR.symm (hbc.algEquiv (a' ⊗ₜ r)) ⊗ₜ m))) = _
  rw [he]; simp

/-- **Non-flat base change criterion from an `A`-linear retraction.** If `S` is the base change of
`R` along `A → A'` and the inclusion `R[It] ⊆ R[X]` admits an `A`-linear retraction, then
`baseChangeHom I S` is injective. -/
theorem baseChangeHom_injective_of_retraction
    {A A' R S : Type*} [CommRing A] [CommRing A'] [CommRing R] [CommRing S]
    [Algebra A A'] [Algebra A R] [Algebra A S] [Algebra A' S] [Algebra R S]
    [IsScalarTower A R S] [IsScalarTower A A' S]
    (hbc : IsBaseChange A' (IsScalarTower.toAlgHom A R S).toLinearMap)
    (I : Ideal R) (ρ : R[X] →ₗ[A] reesAlgebra I)
    (hρ : ∀ f : reesAlgebra I, ρ (f : R[X]) = f) :
    Function.Injective (baseChangeHom I S) := by
  refine baseChangeHom_injective_of_lTensor_injective I S ?_
  let eI := baseChangeTensorEquiv hbc (reesAlgebra I)
  let eP := baseChangeTensorEquiv hbc R[X]
  refine Function.LeftInverse.injective
      (g := eI.symm.toLinearMap ∘ₗ ρ.lTensor A' ∘ₗ eP.toLinearMap) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add]; exact congrArg₂ (· + ·) hx hy
  | tmul s f =>
    obtain ⟨u, rfl⟩ := hbc.algEquiv.surjective s
    induction u using TensorProduct.inductionOn with
    | add _ _ hu hv => rw [map_add, TensorProduct.add_tmul, map_add, map_add, hu, hv]
    | tmul a' r =>
      change eI.symm ((ρ.lTensor A') (eP (hbc.algEquiv (a' ⊗ₜ r) ⊗ₜ (f : R[X])))) = _
      rw [baseChangeTensorEquiv_tmul, LinearMap.lTensor_tmul,
        show r • (f : R[X]) = (r • f : reesAlgebra I) from rfl, hρ,
        ← baseChangeTensorEquiv_tmul hbc (reesAlgebra I) a' r f, eI.symm_apply_apply]

private theorem coeff_truncPow_sum {A σ : Type*} [CommRing A] (n : ℕ) (p : MvPolynomial σ A)
    (d : σ →₀ ℕ) :
    (∑ e ∈ p.support with n ≤ e.degree, MvPolynomial.monomial e (p.coeff e)).coeff d =
      if n ≤ d.degree then p.coeff d else 0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.2 h2 |
    exact (MvPolynomial.notMem_support_iff.mp fun hs ↦ h1 ⟨hs, h2⟩).symm

private noncomputable def idealOfVarsTruncPow (A σ : Type*) [CommRing A] (n : ℕ) :
    MvPolynomial σ A →ₗ[A] MvPolynomial σ A where
  toFun p := ∑ e ∈ p.support with n ≤ e.degree, MvPolynomial.monomial e (p.coeff e)
  map_add' p q := by
    ext d; rw [coeff_truncPow_sum]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_truncPow_sum]
    split_ifs <;> simp
  map_smul' a p := by
    ext d; rw [coeff_truncPow_sum]
    simp only [RingHom.id_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      coeff_truncPow_sum, smul_eq_mul]
    split_ifs <;> simp

private lemma coeff_rawReesSum {A σ : Type*} [CommRing A] (f : (MvPolynomial σ A)[X]) (n : ℕ) :
    (f.sum fun m c ↦ Polynomial.monomial m (idealOfVarsTruncPow A σ m c)).coeff n =
      idealOfVarsTruncPow A σ n (f.coeff n) := by
  rw [Polynomial.coeff_sum, Polynomial.sum_def]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]

private noncomputable def idealOfVarsReesRetraction (A σ : Type*) [CommRing A] :
    (MvPolynomial σ A)[X] →ₗ[A] reesAlgebra (MvPolynomial.idealOfVars σ A) where
  toFun f := ⟨f.sum fun m c ↦ Polynomial.monomial m (idealOfVarsTruncPow A σ m c), by
    rw [mem_reesAlgebra_iff]; intro n; rw [coeff_rawReesSum, MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    change (idealOfVarsTruncPow A σ n (f.coeff n)).coeff d = 0
    rw [show (idealOfVarsTruncPow A σ n (f.coeff n)).coeff d =
        if n ≤ d.degree then (f.coeff n).coeff d else 0 from coeff_truncPow_sum n _ d]
    simp [Nat.not_le.mpr hd]⟩
  map_add' f g := Subtype.ext <| AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun n ↦ by
    change _ = (_ + _ : (MvPolynomial σ A)[X]).coeff n
    rw [coeff_rawReesSum, Polynomial.coeff_add, Polynomial.coeff_add, coeff_rawReesSum,
      coeff_rawReesSum, map_add]
  map_smul' a f := Subtype.ext <| AddMonoidAlgebra.ext <| DFunLike.ext _ _ fun n ↦ by
    change _ = (a • _ : (MvPolynomial σ A)[X]).coeff n
    rw [coeff_rawReesSum, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
      coeff_rawReesSum, map_smul]

/-- **Non-flat base change for the origin of affine space.** For any ring homomorphism `A →+* A'`,
`reesAlgebra (MvPolynomial.idealOfVars σ A)` commutes with base change to `P'`. -/
theorem baseChangeHom_injective_mvPolynomial_idealOfVars
    {A A' σ : Type*} [CommRing A] [CommRing A'] [Algebra A A']
    {P' : Type*} [CommRing P'] [Algebra A P'] [Algebra A' P'] [Algebra (MvPolynomial σ A) P']
    [IsScalarTower A (MvPolynomial σ A) P'] [IsScalarTower A A' P']
    (hbc : IsBaseChange A' (IsScalarTower.toAlgHom A (MvPolynomial σ A) P').toLinearMap) :
    Function.Injective (baseChangeHom (MvPolynomial.idealOfVars σ A) P') := by
  refine baseChangeHom_injective_of_retraction hbc (MvPolynomial.idealOfVars σ A)
    (idealOfVarsReesRetraction A σ) fun f ↦ Subtype.ext <| AddMonoidAlgebra.ext <|
      DFunLike.ext _ _ fun n ↦ ?_
  have hmem := (MvPolynomial.mem_pow_idealOfVars_iff' n _).mp
    ((mem_reesAlgebra_iff _ _).mp f.property n)
  change ((f : (MvPolynomial σ A)[X]).sum fun m c ↦
      Polynomial.monomial m (idealOfVarsTruncPow A σ m c)).coeff n =
    (f : (MvPolynomial σ A)[X]).coeff n
  rw [coeff_rawReesSum]; ext d
  dsimp [idealOfVarsTruncPow]; rw [coeff_truncPow_sum n _ d]
  split_ifs with hd
  · rfl
  · exact (hmem d (Nat.lt_of_not_ge hd)).symm

/-- **Transporting Rees algebra base-change injectivity along flat extensions.** Given a
commutative square `P → B → B'` = `P → P' → B'` with `B` flat over `P` and `B'` flat over `P'`,
if `baseChangeHom I₀ P'` is injective, then `baseChangeHom (I₀.map (algebraMap P B)) B'` is
also injective. -/
theorem baseChangeHom_injective_of_flat_of_injective
    {P P' B B' : Type*} [CommRing P] [CommRing P'] [CommRing B] [CommRing B']
    [Algebra P P'] [Algebra P B] [Algebra P B'] [Algebra P' B'] [Algebra B B']
    [IsScalarTower P B B'] [IsScalarTower P P' B']
    [Module.Flat P B] [Module.Flat P' B']
    (I₀ : Ideal P) (hinj : Function.Injective (baseChangeHom I₀ P')) :
    Function.Injective (baseChangeHom (I₀.map (algebraMap P B)) B') := by
  let J := I₀.map (algebraMap P B); let I₀' := I₀.map (algebraMap P P')
  let ψ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B' B')
    (baseChangeEquiv I₀ B).toLinearEquiv
  let E : B' ⊗[B] reesAlgebra J ≃ₗ[B'] reesAlgebra (I₀'.map (algebraMap P' B')) :=
    ψ.symm ≪≫ₗ TensorProduct.AlgebraTensorModule.cancelBaseChange P B B' B' (reesAlgebra I₀) ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange P P' B' B' (reesAlgebra I₀)).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B' B')
        (baseChangeEquivOfInjective I₀ P' hinj).toLinearEquiv ≪≫ₗ
      (baseChangeEquiv I₀' B').toLinearEquiv
  have hEq : (reesAlgebra (J.map (algebraMap B B'))).val.toLinearMap.comp
      (baseChangeHom J B').toLinearMap =
      (reesAlgebra (I₀'.map (algebraMap P' B'))).val.toLinearMap.comp E.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨u, rfl⟩ := ψ.surjective x
    induction u using TensorProduct.inductionOn with
    | add _ _ hu hv => simp [map_add, hu, hv]
    | tmul b' y => induction y using TensorProduct.inductionOn with
      | add _ _ hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
      | tmul b f =>
        have hL : (baseChangeHom J B' (b' ⊗ₜ baseChangeHom I₀ B (b ⊗ₜ f)) : B'[X]) =
            Polynomial.C (algebraMap B B' b * b') * (f : P[X]).map (algebraMap P B') := by
          rw [coe_baseChangeHom_tmul, coe_baseChangeHom_tmul, Polynomial.smul_eq_C_mul,
            Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
            ← IsScalarTower.algebraMap_eq P B B', ← mul_assoc, mul_comm (Polynomial.C b') _,
            ← Polynomial.C_mul]
        exact hL.trans (by
          change _ = (E (ψ (b' ⊗ₜ (b ⊗ₜ f))) : B'[X])
          simp [E, coe_baseChangeHom_tmul, Algebra.smul_def, Polynomial.algebraMap_eq,
            Polynomial.map_map, ← IsScalarTower.algebraMap_eq P P' B'])
  exact fun x y hxy ↦ E.injective (Subtype.val_injective ((LinearMap.congr_fun hEq x).symm.trans
    ((congrArg Subtype.val hxy).trans (LinearMap.congr_fun hEq y))))

end NonFlat

end reesAlgebra
