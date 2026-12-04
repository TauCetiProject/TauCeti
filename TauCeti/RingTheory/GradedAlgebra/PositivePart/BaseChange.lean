/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.RingTheory.GradedAlgebra.PositivePart
import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# The indecomposables commute with extension of scalars

Let `A = ⨁ₚ Aᵖ` be a `ℤ`-graded `R`-algebra and `S` a commutative `R`-algebra, and grade
`S ⊗[R] A` by the extensions of scalars `S ⊗[R] Aᵖ` of the homogeneous components (Mathlib's
`GradedAlgebra.baseChange`). The positive part and the decomposables of `S ⊗[R] A` are the
extensions of scalars of those of `A`, and the indecomposables `Q(A) = A⁺ ⧸ A⁺ · A⁺` commute with
extension of scalars: `s ⊗ [a] ↦ [s ⊗ a]` is an `S`-linear equivalence
`S ⊗[R] Q(A) ≃ Q(S ⊗[R] A)`, which restricts to equivalences `S ⊗[R] Qᵖ(A) ≃ Qᵖ(S ⊗[R] A)` of the
homogeneous components and is natural in linear maps inducing maps on indecomposables.

No flatness of `S` is needed, unlike for Mathlib's comparison `Ideal.tensorCotangentHom` of the
cotangent spaces of an ideal of a commutative ring: `A⁺` is a direct summand of `A`, and the inverse
equivalence is induced by the `R`-linear map `A → Q(A)` that is the class map on `A⁺` and kills the
homogeneous components of degree `≤ 0`.

For the rational cohomology algebra of a compact Lie group, of a compact dual symmetric space or of
an arithmetic group, this identifies the real and complex degree-`p` indecomposables, on which
Borel compares invariant forms, with the extensions of scalars of the rational ones, so that their
determinant lines carry rational structures.

## Main definitions

* `TauCeti.Indecomposables.baseChangeEquiv`: the equivalence `S ⊗[R] Q(A) ≃ₗ[S] Q(S ⊗[R] A)`.
* `TauCeti.Indecomposables.homogeneousBaseChangeEquiv`: its restriction
  `S ⊗[R] Qᵖ(A) ≃ₗ[S] Qᵖ(S ⊗[R] A)` to the degree-`p` indecomposables.

## Main results

* `TauCeti.positivePart_baseChange`, `TauCeti.positivePart_mul_positivePart_baseChange`: the
  positive part and the decomposables of `S ⊗[R] A` are the extensions of scalars of those of `A`.
* `TauCeti.Indecomposables.map_baseChange_homogeneousSubmodule`: the equivalence carries the
  extension of scalars of `Qᵖ(A)` onto `Qᵖ(S ⊗[R] A)`.
* `TauCeti.map_baseChange_positivePart_le`,
  `TauCeti.map_baseChange_positivePart_mul_positivePart_le`: the extension of scalars of a linear
  map inducing a map on indecomposables induces one too.
* `TauCeti.Indecomposables.baseChangeEquiv_comp_baseChange_map`: the equivalence is natural in
  linear maps inducing maps on indecomposables.

## References

* A. Borel, *Cohomologie de SLₙ et valeurs de fonctions zêta aux points entiers*, Ann. Scuola
  Norm. Sup. Pisa 4 (1977), §1.3, for the rational structure on the indecomposables of a real
  cohomology algebra.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
  (S : Type*) [CommSemiring S] [Algebra R S]

/-- The positive part of `S ⊗[R] A` is the extension of scalars of the positive part of `A`. -/
theorem positivePart_baseChange :
    positivePart (fun p => (𝒜 p).baseChange S) = (positivePart 𝒜).baseChange S :=
  le_antisymm (positivePart_le_iff.2 fun _ hp =>
      Submodule.baseChange_mono S fun _ => mem_positivePart_of_mem hp)
    (Submodule.baseChange_le_iff_le_comap.2 <| positivePart_le_iff.2 fun _ hp _ ha =>
      mem_positivePart_of_mem hp (Submodule.tmul_mem_baseChange_of_mem _ ha))

/-- The decomposables of `S ⊗[R] A` are the extension of scalars of the decomposables of `A`. -/
theorem positivePart_mul_positivePart_baseChange :
    positivePart (fun p => (𝒜 p).baseChange S) * positivePart (fun p => (𝒜 p).baseChange S) =
      (positivePart 𝒜 * positivePart 𝒜).baseChange S := by
  rw [Submodule.baseChange_mul, positivePart_baseChange]

variable {𝒜 S}

/-- A tensor `s ⊗ a` with `a ∈ A⁺` lies in the positive part of `S ⊗[R] A`. -/
theorem tmul_mem_positivePart_baseChange (s : S) {a : A} (ha : a ∈ positivePart 𝒜) :
    s ⊗ₜ[R] a ∈ positivePart (fun p => (𝒜 p).baseChange S) :=
  positivePart_baseChange 𝒜 S ▸ Submodule.tmul_mem_baseChange_of_mem s ha

variable {B : Type*} [Semiring B] [Algebra R B] {ℬ : ℤ → Submodule R B} {f : A →ₗ[R] B}

/-- If `f : A → B` carries `A⁺` into `B⁺`, then its extension of scalars carries `(S ⊗[R] A)⁺` into
`(S ⊗[R] B)⁺`. -/
theorem map_baseChange_positivePart_le (hf : (positivePart 𝒜).map f ≤ positivePart ℬ) :
    (positivePart fun p => (𝒜 p).baseChange S).map (f.baseChange S) ≤
      positivePart fun p => (ℬ p).baseChange S := by
  rw [positivePart_baseChange, positivePart_baseChange, ← Submodule.baseChange_map]
  exact Submodule.baseChange_mono S hf

/-- If `f : A → B` carries `A⁺ · A⁺` into `B⁺ · B⁺`, then its extension of scalars carries the
decomposables of `S ⊗[R] A` into those of `S ⊗[R] B`. -/
theorem map_baseChange_positivePart_mul_positivePart_le
    (hf' : (positivePart 𝒜 * positivePart 𝒜).map f ≤ positivePart ℬ * positivePart ℬ) :
    (positivePart (fun p => (𝒜 p).baseChange S) * positivePart fun p => (𝒜 p).baseChange S).map
        (f.baseChange S) ≤
      positivePart (fun p => (ℬ p).baseChange S) * positivePart fun p => (ℬ p).baseChange S := by
  rw [positivePart_mul_positivePart_baseChange, positivePart_mul_positivePart_baseChange,
    ← Submodule.baseChange_map]
  exact Submodule.baseChange_mono S hf'

end Semiring

namespace Indecomposables

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜]

section Proj

variable (𝒜) in
/-- The class map `A⁺ → Q(A)`, extended to `A` by zero on the homogeneous components of degree
`≤ 0`. -/
private def proj : A →ₗ[R] Indecomposables 𝒜 :=
  DirectSum.toModule R ℤ _ (fun p => if hp : 0 < p then
      mk 𝒜 ∘ₗ Submodule.inclusion fun _ => mem_positivePart_of_mem hp else 0) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

private theorem proj_of_mem {p : ℤ} (hp : 0 < p) {a : A} (ha : a ∈ 𝒜 p) :
    proj 𝒜 a = mk 𝒜 ⟨a, mem_positivePart_of_mem hp ha⟩ := by
  rw [proj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem 𝒜 ha, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  simp [hp, Submodule.inclusion_apply]

/-- On `A⁺` the extended class map is the class map. -/
private theorem proj_coe (a : positivePart 𝒜) : proj 𝒜 a = mk 𝒜 a := by
  suffices h : positivePart 𝒜 ≤
      (LinearMap.ker (proj 𝒜 ∘ₗ (positivePart 𝒜).subtype - mk 𝒜)).map (positivePart 𝒜).subtype by
    obtain ⟨b, hb, hba⟩ := h a.property
    obtain rfl : b = a := Subtype.ext hba
    simpa [sub_eq_zero] using hb
  exact positivePart_le_iff.2 fun p hp a ha =>
    ⟨⟨a, mem_positivePart_of_mem hp ha⟩, by simp [proj_of_mem hp ha], rfl⟩

private theorem proj_eq_zero {a : A} (ha : a ∈ positivePart 𝒜 * positivePart 𝒜) :
    proj 𝒜 a = 0 :=
  (proj_coe ⟨a, positivePart_mul_positivePart_le ha⟩).trans (mk_eq_zero_iff.2 ha)

end Proj

variable (S : Type*) [CommRing S] [Algebra R S]

/-- The `R`-linear map `Q(A) → Q(S ⊗[R] A)`, `[a] ↦ [1 ⊗ a]`. -/
private def toBaseChange :
    Indecomposables 𝒜 →ₗ[R] Indecomposables (fun p => (𝒜 p).baseChange S) :=
  lift ((proj (fun p => (𝒜 p).baseChange S)).restrictScalars R ∘ₗ
      (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toLinearMap) fun a ha b hb => by
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeRight_apply]
    exact proj_eq_zero (positivePart_mul_positivePart_baseChange 𝒜 S ▸
      Submodule.tmul_mem_baseChange_of_mem _ (Submodule.mul_mem_mul ha hb))

private theorem toBaseChange_mk (a : positivePart 𝒜) :
    toBaseChange S (mk 𝒜 a) =
      mk _ ⟨(1 : S) ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange 1 a.property⟩ := by
  rw [toBaseChange, lift_mk]
  exact proj_coe (𝒜 := fun p => (𝒜 p).baseChange S)
    ⟨_, tmul_mem_positivePart_baseChange 1 a.property⟩

omit [GradedAlgebra 𝒜] in
private theorem smul_mk_one_tmul (s : S) (a : positivePart 𝒜) :
    s • mk (fun p => (𝒜 p).baseChange S)
        ⟨(1 : S) ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange 1 a.property⟩ =
      mk _ ⟨s ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange s a.property⟩ := by
  rw [← map_smul]
  congr 1
  ext
  simp [smul_tmul']

/-- The `S`-linear map `Q(S ⊗[R] A) → S ⊗[R] Q(A)` induced by the extended class map. -/
private def ofBaseChange :
    Indecomposables (fun p => (𝒜 p).baseChange S) →ₗ[S] S ⊗[R] Indecomposables 𝒜 :=
  lift ((proj 𝒜).baseChange S) fun a ha b hb => by
    have h : (positivePart 𝒜 * positivePart 𝒜).baseChange S ≤
        LinearMap.ker ((proj 𝒜).baseChange S) :=
      Submodule.baseChange_le_iff_le_comap.2 fun x hx => by simp [proj_eq_zero hx]
    exact LinearMap.mem_ker.1
      (h (positivePart_mul_positivePart_baseChange 𝒜 S ▸ Submodule.mul_mem_mul ha hb))

private theorem ofBaseChange_mk (s : S) (a : positivePart 𝒜) :
    ofBaseChange S (mk _ ⟨s ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange s a.property⟩) =
      s ⊗ₜ[R] mk 𝒜 a := by
  rw [ofBaseChange, lift_mk, Submodule.coe_mk, LinearMap.baseChange_tmul, proj_coe]

/-- The surjection `S ⊗[R] A⁺ → (S ⊗[R] A)⁺`, `s ⊗ a ↦ s ⊗ a`. -/
private def tensorPositivePart :
    S ⊗[R] positivePart 𝒜 →ₗ[S] positivePart (fun p => (𝒜 p).baseChange S) :=
  (LinearEquiv.ofEq _ _ (positivePart_baseChange 𝒜 S).symm).toLinearMap ∘ₗ
    (positivePart 𝒜).toBaseChange S

omit [GradedAlgebra 𝒜] in
private theorem tensorPositivePart_surjective :
    Function.Surjective (tensorPositivePart (𝒜 := 𝒜) S) := by
  rw [tensorPositivePart, LinearMap.coe_comp]
  exact (LinearEquiv.surjective _).comp (Submodule.toBaseChange_surjective _ _)

omit [GradedAlgebra 𝒜] in
private theorem tensorPositivePart_tmul (s : S) (a : positivePart 𝒜) :
    tensorPositivePart S (s ⊗ₜ[R] a) =
      ⟨s ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange s a.property⟩ :=
  (rfl)

/-- **The indecomposables commute with extension of scalars**: for a `ℤ`-graded `R`-algebra `A`
and a commutative `R`-algebra `S`, the map `s ⊗ [a] ↦ [s ⊗ a]` is an `S`-linear equivalence
`S ⊗[R] Q(A) ≃ Q(S ⊗[R] A)`, where `S ⊗[R] A` is graded by the `S ⊗[R] Aᵖ`. -/
def baseChangeEquiv :
    S ⊗[R] Indecomposables 𝒜 ≃ₗ[S] Indecomposables (fun p => (𝒜 p).baseChange S) :=
  LinearEquiv.ofLinearMap ((toBaseChange S).liftBaseChange S) (ofBaseChange S)
    (hom_ext fun x => by
      obtain ⟨y, rfl⟩ := tensorPositivePart_surjective S x
      induction y with
      | tmul s a =>
        rw [tensorPositivePart_tmul, LinearMap.comp_apply, ofBaseChange_mk,
          LinearMap.liftBaseChange_tmul, toBaseChange_mk, smul_mk_one_tmul, LinearMap.id_apply]
      | add y z hy hz => simp only [map_add, hy, hz])
    (TensorProduct.AlgebraTensorModule.ext fun s q => by
      obtain ⟨a, rfl⟩ := mk_surjective q
      rw [LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, toBaseChange_mk, map_smul,
        ofBaseChange_mk, smul_tmul', smul_eq_mul, mul_one, LinearMap.id_apply])

/-- The equivalence `S ⊗[R] Q(A) ≃ Q(S ⊗[R] A)` sends `s ⊗ [a]` to `[s ⊗ a]`. -/
@[simp]
theorem baseChangeEquiv_tmul_mk (s : S) (a : positivePart 𝒜) :
    baseChangeEquiv S (s ⊗ₜ[R] mk 𝒜 a) =
      mk _ ⟨s ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange s a.property⟩ := by
  rw [baseChangeEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.liftBaseChange_tmul, toBaseChange_mk,
    smul_mk_one_tmul]

/-- The inverse of `S ⊗[R] Q(A) ≃ Q(S ⊗[R] A)` sends `[s ⊗ a]` to `s ⊗ [a]`. -/
@[simp]
theorem baseChangeEquiv_symm_mk_tmul (s : S) (a : positivePart 𝒜) :
    (baseChangeEquiv S).symm
        (mk _ ⟨s ⊗ₜ[R] (a : A), tmul_mem_positivePart_baseChange s a.property⟩) =
      s ⊗ₜ[R] mk 𝒜 a := by
  rw [LinearEquiv.symm_apply_eq, baseChangeEquiv_tmul_mk]

section Map

variable {B : Type*} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
  {f : A →ₗ[R] B}

/-- **Naturality** of `S ⊗[R] Q(A) ≃ Q(S ⊗[R] A)`: it intertwines the extension of scalars of the
map `Q(f)` induced by `f : A → B` with the map induced by the extension of scalars of `f`. -/
theorem baseChangeEquiv_comp_baseChange_map (hf : (positivePart 𝒜).map f ≤ positivePart ℬ)
    (hf' : (positivePart 𝒜 * positivePart 𝒜).map f ≤ positivePart ℬ * positivePart ℬ) :
    (baseChangeEquiv S).toLinearMap ∘ₗ (map f hf hf').baseChange S =
      map (f.baseChange S) (map_baseChange_positivePart_le hf)
          (map_baseChange_positivePart_mul_positivePart_le hf') ∘ₗ
        (baseChangeEquiv S).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun s q => ?_
  obtain ⟨a, rfl⟩ := mk_surjective q
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, map_mk, LinearEquiv.coe_toLinearMap,
    baseChangeEquiv_tmul_mk]

end Map

/-- The equivalence `S ⊗[R] Q(A) ≃ Q(S ⊗[R] A)` carries the extension of scalars of the degree-`p`
indecomposables of `A` onto the degree-`p` indecomposables of `S ⊗[R] A`. -/
theorem map_baseChange_homogeneousSubmodule (p : ℤ) :
    ((homogeneousSubmodule 𝒜 p).baseChange S).map (baseChangeEquiv S).toLinearMap =
      homogeneousSubmodule (fun p => (𝒜 p).baseChange S) p := by
  have h : DirectSum.IsInternal fun q =>
      ((homogeneousSubmodule 𝒜 q).baseChange S).map (baseChangeEquiv S).toLinearMap :=
    (DirectSum.IsInternal.baseChange (homogeneousSubmodule 𝒜)
      (isInternal_homogeneousSubmodule (𝒜 := 𝒜))).map_linearEquiv _
  let := h.chooseDecomposition
  let := (isInternal_homogeneousSubmodule (𝒜 := fun p => (𝒜 p).baseChange S)).chooseDecomposition
  -- Both families are internal direct sum decompositions of `Q(S ⊗[R] A)`, so it suffices that
  -- the first is contained in the second.
  refine congrFun (DirectSum.Decomposition.eq_of_subset (fun q =>
    ((homogeneousSubmodule 𝒜 q).baseChange S).map (baseChangeEquiv S).toLinearMap)
    (homogeneousSubmodule (fun p => (𝒜 p).baseChange S)) fun q => ?_) p
  refine Submodule.map_le_iff_le_comap.2 (Submodule.baseChange_le_iff_le_comap.2 fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := mem_homogeneousSubmodule_iff.1 hx
  simpa using mk_mem_homogeneousSubmodule (Submodule.tmul_mem_baseChange_of_mem (1 : S) ha)

/-- **The degree-`p` indecomposables commute with extension of scalars**: the restriction
`S ⊗[R] Qᵖ(A) ≃ Qᵖ(S ⊗[R] A)` of `TauCeti.Indecomposables.baseChangeEquiv`. -/
def homogeneousBaseChangeEquiv (p : ℤ) :
    S ⊗[R] homogeneousSubmodule 𝒜 p ≃ₗ[S]
      homogeneousSubmodule (fun p => (𝒜 p).baseChange S) p :=
  (LinearEquiv.ofBijective _
      (DirectSum.IsInternal.toBaseChange_bijective (homogeneousSubmodule 𝒜)
        (isInternal_homogeneousSubmodule (𝒜 := 𝒜)) p)).trans <|
    ((baseChangeEquiv S).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (map_baseChange_homogeneousSubmodule S p))

/-- The equivalence of degree-`p` indecomposables is the restriction of the equivalence of all
indecomposables. -/
@[simp]
theorem coe_homogeneousBaseChangeEquiv_tmul (p : ℤ) (s : S) (x : homogeneousSubmodule 𝒜 p) :
    (homogeneousBaseChangeEquiv S p (s ⊗ₜ[R] x) : Indecomposables fun p => (𝒜 p).baseChange S) =
      baseChangeEquiv S (s ⊗ₜ[R] (x : Indecomposables 𝒜)) :=
  (rfl)

end Indecomposables

end TauCeti
