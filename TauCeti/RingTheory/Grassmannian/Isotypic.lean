/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Projective.MatrixAlgebra
public import TauCeti.RingTheory.Grassmannian.DeterminantLocus
public import TauCeti.RingTheory.Grassmannian.Pi

import TauCeti.LinearAlgebra.Matrix.Module.Submodule
import TauCeti.LinearAlgebra.Submodule.Pi.Coordinate

/-!
# Grassmannian points stable under a product of matrix algebras

Let a product of matrix algebras `∀ i, Matrix (m i) (m i) R` act on a module `M` which in suitable
coordinates `M ≃ₗ[R] (∀ i, m i → W i)` is a sum over `i` of `m i` copies of `W i`, the `i`th matrix
algebra acting on the `i`th summand. The sizes `m i` and the modules `W i` may differ. By Morita
equivalence, if no `m i` is empty, the stable submodules of `M` are the families of submodules `P i`
of `W i`, one for each factor. This file proves the corresponding statement for
the points of the Grassmannian of `M` over an `R`-algebra `A`, that is, for submodules with finite
projective quotients.

The rank of the quotient of `M` only sees the sum of the `|m i| * d i`, for `d i` the rank of the
quotient by `P i`.
To separate them one uses the determinants of the elements of the algebra on the quotient of `M`:
they form the polynomial `∏ i, det (x i) ^ d i` in the entries of `x`, whose exponents are the
individual ranks. This is why the moduli problems of Kottwitz and of Rapoport and Zink impose a
condition on a determinant: over a field which splits the algebra, it fixes the type of the
quotient.

## Main definitions

* `Module.Grassmannian.isotypicCoords`: the coordinates on the base changes of `M`.
* `Module.Grassmannian.isotypicPoint`: the point of the Grassmannian of `M` attached to a family of
  points of the Grassmannians of the `W i`.

## Main results

* `Module.Grassmannian.isotypicPoint_injective`, `Module.Grassmannian.map_isotypicPoint`: the family
  is determined by its point, and the construction commutes with base change.
* `Module.Grassmannian.map_toSubmodule_isotypicPoint_le`: a map which acts through
  `∀ i, Matrix (m i) (m i) R` in coordinates preserves these points.
* `Module.Grassmannian.map_toSubmodule_isotypicPoint_le_iff`: a map which is a unit of
  `∀ i, Matrix (m i) (m i) R` in coordinates carries one such point into another only if the two
  families are equal.
* `Module.Grassmannian.quotientDetPoly_isotypicPoint`: the determinant polynomial of the action on
  the quotient.
* `Module.Grassmannian.exists_isotypicPoint_eq_iff`: the points obtained in this way are those which
  are stable under the action and have the expected determinant polynomial.
* `Module.Grassmannian.forall_mem_isotypicPoint_baseChange_eq_zero_iff`: for a bilinear form on `M`
  which in coordinates pairs the `i`th summand with the `σ i`th one through a form on the
  multiplicity space, orthogonality of two such points is orthogonality of the two families, if the
  matrix algebras have size at least one.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §5.
* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), 3.23 and Definition 3.27.
-/

public section

universe w

open Module TensorProduct MvPolynomial
open scoped Matrix.Module Module.Grassmannian

namespace Module.Grassmannian

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
  (e : M ≃ₗ[R] (∀ i, m i → W i)) (A : Type w) [CommRing A] [Algebra R A]

/-- **Coordinates on a base change.** Coordinates `e : M ≃ₗ[R] (∀ i, m i → W i)` on `M` give
coordinates `A ⊗[R] M ≃ₗ[A] (∀ i, m i → A ⊗[R] W i)` on its base change to an `R`-algebra `A`. -/
noncomputable def isotypicCoords : A ⊗[R] M ≃ₗ[A] (∀ i, m i → A ⊗[R] W i) :=
  (e.baseChange R A _ _).trans ((piRight R A A fun i ↦ m i → W i).trans
    (LinearEquiv.piCongrRight fun i ↦ piRight R A A fun _ : m i ↦ W i))

@[simp]
theorem isotypicCoords_tmul (x : A) (v : M) (i : ι) (a : m i) :
    isotypicCoords e A (x ⊗ₜ v) i a = x ⊗ₜ e v i a := by
  simp [isotypicCoords]

variable {e A}

/-- If `f` corresponds in coordinates to the action of `y : ∀ i, Matrix (m i) (m i) R`, then so
does its base change. -/
theorem isotypicCoords_baseChange {M' : Type*} [AddCommGroup M'] [Module R M']
    {e' : M' ≃ₗ[R] (∀ i, m i → W i)} {f : M →ₗ[R] M'} {y : ∀ i, Matrix (m i) (m i) R}
    (hf : ∀ v, e' (f v) = y • e v) (x : A ⊗[R] M) :
    isotypicCoords e' A (f.baseChange A x) = y • isotypicCoords e A x := by
  induction x with
  | add x₁ x₂ hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact (smul_add y (isotypicCoords e A x₁) _).symm
  | tmul x v =>
    ext i a
    simp [hf, tmul_sum, tmul_smul]

variable {r : ℕ} {d : ι → ℕ} (hr : r = ∑ i, Fintype.card (m i) * d i)

omit [DecidableEq ι] [∀ i, DecidableEq (m i)] in
include hr in
private theorem sum_sum_eq : ∑ i, ∑ _ : m i, d i = r := by
  simp [hr]

variable (e) in
/-- **The isotypic point of a family.** In coordinates `M ≃ₗ[R] (∀ i, m i → W i)`, a family of
points `P i` of the Grassmannians of `A ⊗[R] W i`, with quotients of rank `d i`, defines the
submodule of `A ⊗[R] M` of the vectors whose coordinates at `(i, a)` lie in `P i`
(`Module.Grassmannian.mem_isotypicPoint_iff`). Its quotient is the direct sum over `i` of `m i`
copies of the quotient by `P i`, so it has rank `∑ i, |m i| * d i`. -/
noncomputable def isotypicPoint (P : ∀ i, G(d i, A ⊗[R] W i; A)) : G(r, A ⊗[R] M; A) :=
  cast (congrArg (fun k ↦ G(k, A ⊗[R] M; A)) (sum_sum_eq hr))
    ((e.symm.baseChange R A _ _).grassmannianCongr
      (piBaseChange fun i ↦ piBaseChange fun _ : m i ↦ P i))

@[simp]
theorem mem_isotypicPoint_iff {P : ∀ i, G(d i, A ⊗[R] W i; A)} {x : A ⊗[R] M} :
    x ∈ (isotypicPoint e hr P).toSubmodule ↔
      ∀ i a, isotypicCoords e A x i a ∈ (P i).toSubmodule := by
  rw [isotypicPoint, toSubmodule_cast (sum_sum_eq hr),
    LinearEquiv.toSubmodule_grassmannianCongr_apply, Submodule.mem_map_equiv]
  simp [isotypicCoords, ← LinearEquiv.baseChange_symm, piRight_apply,
    piRightHom_apply_eq_lTensor_proj]

/-- A family is determined by its isotypic point. -/
theorem isotypicPoint_injective [∀ i, Nonempty (m i)] :
    Function.Injective (isotypicPoint e hr (A := A) (d := d)) := by
  intro P P' h
  simpa [isotypicPoint, funext_iff] using h

/-- The formation of the isotypic point commutes with base change. -/
@[simp]
theorem map_isotypicPoint {B : Type w} [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (P : ∀ i, G(d i, A ⊗[R] W i; A)) :
    map f (isotypicPoint e hr P) = isotypicPoint e hr fun i ↦ map f (P i) := by
  rw [isotypicPoint, map_cast f (sum_sum_eq hr), map_grassmannianCongr_baseChange,
    map_piBaseChange]
  simp only [map_piBaseChange, isotypicPoint]

/-- A map `f : M → M'` which acts in coordinates through an element of `∀ i, Matrix (m i) (m i) R`
carries the isotypic point of a family into the isotypic point of the same family. -/
theorem map_toSubmodule_isotypicPoint_le {M' : Type*} [AddCommGroup M'] [Module R M']
    {e' : M' ≃ₗ[R] (∀ i, m i → W i)} {f : M →ₗ[R] M'} {y : ∀ i, Matrix (m i) (m i) R}
    (hf : ∀ v, e' (f v) = y • e v) (P : ∀ i, G(d i, A ⊗[R] W i; A)) :
    (isotypicPoint e hr P).toSubmodule.map (f.baseChange A) ≤
      (isotypicPoint e' hr P).toSubmodule := by
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  rw [mem_isotypicPoint_iff] at hx
  rw [Submodule.mem_comap, mem_isotypicPoint_iff, isotypicCoords_baseChange hf]
  exact fun i ↦ Matrix.Module.smul_apply_mem (y i) (hx i)

/-- **Maps between isotypic points.** Let `f : M → M'` act in coordinates through a unit of
`∀ i, Matrix (m i) (m i) R`. If the base change of `f` maps the isotypic point of `P` into that of
`P'`, then `P = P'`, and conversely. -/
theorem map_toSubmodule_isotypicPoint_le_iff [∀ i, Nonempty (m i)] {M' : Type*} [AddCommGroup M']
    [Module R M'] {e' : M' ≃ₗ[R] (∀ i, m i → W i)} {f : M →ₗ[R] M'}
    {u : (∀ i, Matrix (m i) (m i) R)ˣ}
    (hf : ∀ v, e' (f v) = (u : ∀ i, Matrix (m i) (m i) R) • e v)
    {P P' : ∀ i, G(d i, A ⊗[R] W i; A)} :
    (isotypicPoint e hr P).toSubmodule.map (f.baseChange A) ≤ (isotypicPoint e' hr P').toSubmodule ↔
      P = P' := by
  refine ⟨fun h ↦ funext fun i ↦ eq_of_le fun x hx ↦ ?_,
    fun h ↦ h ▸ map_toSubmodule_isotypicPoint_le hr hf P⟩
  -- lift the vector with all coordinates at `i` equal to `x` through the action of the unit
  let y : ∀ i, m i → A ⊗[R] W i := Pi.single i fun _ ↦ x
  have hy (j : ι) (a : m j) : y j a ∈ (P j).toSubmodule := by
    rcases eq_or_ne j i with rfl | hj <;> simp [y, *]
  let v : ∀ i, Matrix (m i) (m i) R := ↑u⁻¹
  have hv : (u : ∀ i, Matrix (m i) (m i) R) • v • y = y := smul_inv_smul u y
  have hz : (isotypicCoords e A).symm (v • y) ∈ (isotypicPoint e hr P).toSubmodule := by
    rw [mem_isotypicPoint_iff, LinearEquiv.apply_symm_apply]
    exact fun j ↦ Matrix.Module.smul_apply_mem (v j) (hy j)
  have h' := Submodule.map_le_iff_le_comap.1 h hz
  rw [Submodule.mem_comap, mem_isotypicPoint_iff, isotypicCoords_baseChange hf,
    LinearEquiv.apply_symm_apply, hv] at h'
  simpa [y] using h' i (Classical.arbitrary (m i))

section DetPoly

variable {κ : Type*} [Fintype κ] {ρ : κ → ∀ i, Matrix (m i) (m i) R} {φ : κ → Module.End R M}
  (hφ : ∀ k v, e (φ k v) = ρ k • e v)
include hφ

omit [Fintype κ] in
/-- Isotypic points are stable under endomorphisms acting through
`∀ i, Matrix (m i) (m i) R`. -/
theorem mem_invtSubmodule_isotypicPoint (P : ∀ i, G(d i, A ⊗[R] W i; A)) (k : κ) :
    (isotypicPoint e hr P).toSubmodule ∈ Module.End.invtSubmodule ((φ k).baseChange A) :=
  (Module.End.mem_invtSubmodule_iff_map_le _).2 (map_toSubmodule_isotypicPoint_le hr (hφ k) P)

/-- The determinant polynomial on the quotient by a point whose membership is tested coordinatewise
by surjections `g i : A ⊗[R] W i → Q i`. -/
private theorem quotientDetPoly_eq_of_mem_iff {Q : ι → Type*} [∀ i, AddCommGroup (Q i)]
    [∀ i, Module A (Q i)] [∀ i, Module.Finite A (Q i)] [∀ i, Module.Projective A (Q i)]
    {g : ∀ i, A ⊗[R] W i →ₗ[A] Q i} (hg : ∀ i, Function.Surjective (g i))
    {N : G(r, A ⊗[R] M; A)}
    (hN : ∀ k, N.toSubmodule ∈ Module.End.invtSubmodule ((φ k).baseChange A))
    (hgN : ∀ x, x ∈ N.toSubmodule ↔ ∀ i a, g i (isotypicCoords e A x i a) = 0) :
    quotientDetPoly N φ hN = LinearMap.projectiveDetPoly fun k ↦
      Algebra.lsmul A A (∀ i, m i → Q i) fun i ↦ (ρ k i).map (algebraMap R A) := by
  let q : (∀ i, m i → A ⊗[R] W i) →ₗ[A] (∀ i, m i → Q i) :=
    LinearMap.piMap fun i ↦ LinearMap.piMap fun _ ↦ g i
  have hq : Function.Surjective q :=
    Function.Surjective.piMap fun i ↦ Function.Surjective.piMap fun _ ↦ hg i
  refine quotientDetPoly_eq_projectiveDetPoly (Q := ∀ i, m i → Q i) N φ hN
    (g := q ∘ₗ (isotypicCoords e A).toLinearMap)
    (by simpa using hq.comp (isotypicCoords e A).surjective) ?_
    fun k ↦ LinearMap.ext fun x ↦ funext fun i ↦ funext fun a ↦ ?_
  · ext x
    simp [hgN, q, funext_iff]
  · simp only [LinearMap.coe_comp, Algebra.lsmul_coe, LinearMap.coe_piMap,
      LinearEquiv.coe_toLinearMap, Function.comp_apply, Pi.smul_apply', Pi.map_apply,
      Matrix.Module.smul_apply, Matrix.map_apply, isotypicCoords_baseChange (hφ k), map_sum, q]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← algebraMap_smul A (ρ k i a j) (isotypicCoords e A x i j), map_smul]

/-- **The determinant polynomial of an isotypic point** is `∏ i, det (∑ k, X k • ρ k i) ^ d i`. -/
theorem quotientDetPoly_isotypicPoint (P : ∀ i, G(d i, A ⊗[R] W i; A)) :
    quotientDetPoly (isotypicPoint e hr P) φ (mem_invtSubmodule_isotypicPoint hr hφ P) =
      MvPolynomial.map (algebraMap R A)
        (∏ i, (∑ k, (X k : MvPolynomial κ R) • (ρ k i).map C).det ^ d i) := by
  rw [quotientDetPoly_eq_of_mem_iff hφ (g := fun i ↦ (P i).toSubmodule.mkQ)
    (fun i ↦ (P i).toSubmodule.mkQ_surjective) _ (by simp)]
  exact LinearMap.projectiveDetPoly_lsmul_pi_matrix ρ fun i ↦ (P i).rankAtStalk_eq

/-- **The determinant condition for a split order.** Let the endomorphisms `φ k` of `M` act in
coordinates through a family `ρ` which spans the product of matrix algebras
`∀ i, Matrix (m i) (m i) R`. A point `N` of the Grassmannian of `M` is isotypic, for quotients of
ranks `d i`, exactly when it is stable under the `φ k` and their determinant polynomial on the
quotient by `N` is
`∏ i, det (∑ k, X k • ρ k i) ^ d i`. -/
theorem exists_isotypicPoint_eq_iff [∀ i, Nonempty (m i)] (hρ : Submodule.span R (Set.range ρ) = ⊤)
    (N : G(r, A ⊗[R] M; A)) :
    (∃ P, isotypicPoint e hr P = N) ↔
      ∃ hN : ∀ k, N.toSubmodule ∈ Module.End.invtSubmodule ((φ k).baseChange A),
        quotientDetPoly N φ hN = MvPolynomial.map (algebraMap R A)
          (∏ i, (∑ k, (X k : MvPolynomial κ R) • (ρ k i).map C).det ^ d i) := by
  refine ⟨?_, fun ⟨hN, hdet⟩ ↦ ?_⟩
  · rintro ⟨P, rfl⟩
    exact ⟨mem_invtSubmodule_isotypicPoint hr hφ P, quotientDetPoly_isotypicPoint hr hφ P⟩
  let a₀ (i : ι) := Classical.arbitrary (m i)
  let N' := (isotypicCoords e A).grassmannianCongr N
  have hN' (x) : x ∈ N'.toSubmodule ↔ (isotypicCoords e A).symm x ∈ N.toSubmodule := by
    simp [N', Submodule.map_equiv_eq_comap_symm]
  have hstab (k : κ) (x) (hx : x ∈ N'.toSubmodule) : ρ k • x ∈ N'.toSubmodule := by
    rw [hN'] at hx ⊢
    have h := hN k hx
    rwa [Submodule.mem_comap, ← LinearEquiv.symm_apply_apply (isotypicCoords e A)
      ((φ k).baseChange A _), isotypicCoords_baseChange (hφ k),
      LinearEquiv.apply_symm_apply] at h
  have hpi := Submodule.eq_pi_pi_comap_single_of_forall_smul_mem hρ hstab a₀
  set P := fun i ↦ (N'.toSubmodule.comap (LinearMap.single A (fun i ↦ m i → A ⊗[R] W i) i)).comap
    (LinearMap.single A (fun _ ↦ A ⊗[R] W i) (a₀ i))
  have hmem (x) : x ∈ N'.toSubmodule ↔ ∀ i a, x i a ∈ P i := by
    rw [hpi]
    simp only [Submodule.mem_pi, Set.mem_univ, true_imp_iff, P]
  have _ (i : ι) : Module.Finite A ((A ⊗[R] W i) ⧸ P i) := by
    have hN'P := N'.finite_quotient
    rw [hpi] at hN'P
    have _ := Submodule.finite_quotient_of_finite_quotient_pi
      (fun i ↦ Submodule.pi Set.univ fun _ : m i ↦ P i) (Set.mem_univ i)
    exact Submodule.finite_quotient_of_finite_quotient_pi (fun _ : m i ↦ P i) (Set.mem_univ (a₀ i))
  have _ (i : ι) : Module.Projective A ((A ⊗[R] W i) ⧸ P i) := by
    have hN'P := N'.projective_quotient
    rw [hpi] at hN'P
    have _ := Submodule.projective_quotient_of_projective_quotient_pi
      (fun i ↦ Submodule.pi Set.univ fun _ : m i ↦ P i) (Set.mem_univ i)
    exact Submodule.projective_quotient_of_projective_quotient_pi (fun _ : m i ↦ P i)
      (Set.mem_univ (a₀ i))
  have hNP (x) : x ∈ N.toSubmodule ↔ ∀ i a, isotypicCoords e A x i a ∈ P i := by
    rw [← hmem, hN', LinearEquiv.symm_apply_apply]
  rw [quotientDetPoly_eq_of_mem_iff hφ (Q := fun i ↦ (A ⊗[R] W i) ⧸ P i)
    (g := fun i ↦ (P i).mkQ) (fun i ↦ (P i).mkQ_surjective) _ (fun x ↦ by simp [hNP]),
    LinearMap.projectiveDetPoly_lsmul_pi_matrix_eq_iff ρ hρ] at hdet
  exact ⟨fun i ↦ ⟨P i, inferInstance, inferInstance, hdet i⟩,
    ext <| Submodule.ext fun x ↦ by rw [mem_isotypicPoint_iff, hNP]⟩

end DetPoly

section Form

variable {σ : ι → ι} {l : Type*} [Fintype l] [DecidableEq l] {V : Type*} [AddCommGroup V]
  [Module R V] {e e' : M ≃ₗ[R] (ι → l → V)} {ω : LinearMap.BilinForm R M}
  {ψ : ι → LinearMap.BilinForm R V}

/-- Suppose that a bilinear form `ω` on `M` pairs, in two systems of coordinates, the `i`th summand
of the first argument, after the action of `y : ι → Matrix l l R`, with the `σ i`th summand of the
second, through the form `ψ i`. Then so does its base change. -/
theorem baseChange_apply_eq_sum_isotypicCoords {y : ι → Matrix l l R}
    (hω : ∀ v w, ω v w = ∑ i, ∑ a, ψ i ((y • e v) i a) (e' w (σ i) a)) (v w : A ⊗[R] M) :
    ω.baseChange A v w = ∑ i, ∑ a, (ψ i).baseChange A ((y • isotypicCoords e A v) i a)
      (isotypicCoords e' A w (σ i) a) := by
  induction v with
  | add v₁ v₂ h₁ h₂ =>
    have h := smul_add y (isotypicCoords e A v₁) (isotypicCoords e A v₂)
    simp only [map_add, LinearMap.add_apply, h₁, h₂, ← Finset.sum_add_distrib, h, Pi.add_apply]
  | tmul c v =>
    induction w with
    | add w₁ w₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂, ← Finset.sum_add_distrib, Pi.add_apply]
    | tmul c' w =>
      have h (i : ι) (a : l) : (y • isotypicCoords e A (c ⊗ₜ v)) i a = c ⊗ₜ (y • e v) i a := by
        simp [tmul_sum, tmul_smul]
      simp only [h, isotypicCoords_tmul, LinearMap.BilinForm.baseChange_tmul, hω, Finset.sum_smul]

/-- **Orthogonal isotypic points.** Let `l` be nonempty, and let a bilinear form `ω` on `M` pair, in
two systems of coordinates, the `i`th summand of the first argument, after the action of a unit of
`ι → Matrix l l R`, with the `σ i`th summand of the second, through the form `ψ i`. The isotypic
points of `P` and `P'` are orthogonal for `ω` exactly when `P i` and `P' (σ i)` are orthogonal for
`ψ i` for every `i`. -/
theorem forall_mem_isotypicPoint_baseChange_eq_zero_iff [Nonempty l] {u : (ι → Matrix l l R)ˣ}
    (hω : ∀ v w, ω v w = ∑ i, ∑ a, ψ i (((u : ι → Matrix l l R) • e v) i a) (e' w (σ i) a))
    {r' : ℕ} {d' : ι → ℕ} (hr : r = ∑ i, Fintype.card l * d i)
    (hr' : r' = ∑ i, Fintype.card l * d' i) (P : ∀ i, G(d i, A ⊗[R] V; A))
    (P' : ∀ i, G(d' i, A ⊗[R] V; A)) :
    (∀ v ∈ (isotypicPoint e hr P).toSubmodule, ∀ w ∈ (isotypicPoint e' hr' P').toSubmodule,
      ω.baseChange A v w = 0) ↔
    ∀ i, ∀ x ∈ (P i).toSubmodule, ∀ y ∈ (P' (σ i)).toSubmodule, (ψ i).baseChange A x y = 0 := by
  simp only [mem_isotypicPoint_iff]
  refine ⟨fun h i x hx y hy ↦ ?_, fun h v hv w hw ↦ ?_⟩
  · -- test on vectors with a single nonzero coordinate, moved by the inverse of the unit
    let a₀ := Classical.arbitrary l
    let v : ι → l → A ⊗[R] V := Pi.single i (Pi.single a₀ x)
    let w : ι → l → A ⊗[R] V := Pi.single (σ i) (Pi.single a₀ y)
    have hv (j : ι) (a : l) : v j a ∈ (P j).toSubmodule := by
      rcases eq_or_ne j i with rfl | hj
      · rcases eq_or_ne a a₀ with rfl | ha <;> simp [v, *]
      · simp [v, hj]
    have hw (j : ι) (a : l) : w j a ∈ (P' j).toSubmodule := by
      rcases eq_or_ne j (σ i) with rfl | hj
      · rcases eq_or_ne a a₀ with rfl | ha <;> simp [w, *]
      · simp [w, hj]
    have key := h ((isotypicCoords e A).symm ((↑u⁻¹ : ι → Matrix l l R) • v))
      (fun j ↦ by
        rw [LinearEquiv.apply_symm_apply]
        exact Matrix.Module.smul_apply_mem ((↑u⁻¹ : ι → Matrix l l R) j) (hv j))
      ((isotypicCoords e' A).symm w) (by simpa using hw)
    rw [baseChange_apply_eq_sum_isotypicCoords hω, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, ← Units.smul_def, ← Units.smul_def, smul_inv_smul,
      Finset.sum_eq_single i (fun j _ hj ↦ by simp [v, hj]) (by simp),
      Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [v, ha]) (by simp)] at key
    simpa [v, w] using key
  · rw [baseChange_apply_eq_sum_isotypicCoords hω]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦
      h i _ (Matrix.Module.smul_apply_mem ((u : ι → Matrix l l R) i) (hv i) a) _ (hw (σ i) a)

end Form

end Module.Grassmannian
