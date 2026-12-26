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

Let a product of matrix algebras `ι → Matrix m m R` act on a module `M` which in suitable
coordinates `M ≃ₗ[R] (ι → m → W)` is a sum over `ι` of `m` copies of `W`, the `i`th matrix algebra
acting on the `i`th summand. By Morita equivalence the stable submodules of `M` are the families
`P i` of submodules of `W`, one for each factor. This file proves the corresponding statement for
the points of the Grassmannian of `M` over an `R`-algebra `A`, that is, for submodules with finite
projective quotients.

The rank of the quotient of `M` only sees the sum of the ranks `d i` of the quotients by the `P i`.
To separate them one uses the determinants of the elements of the algebra on the quotient of `M`:
they form the polynomial `∏ i, det (x i) ^ d i` in the entries of `x`, whose exponents are the
individual ranks. This is why the moduli problems of Kottwitz and of Rapoport and Zink impose a
condition on a determinant: over a field which splits the algebra, it fixes the type of the
quotient.

## Main definitions

* `Module.Grassmannian.isotypicCoords`: the coordinates on the base changes of `M`.
* `Module.Grassmannian.isotypicPoint`: the point of the Grassmannian of `M` attached to a family of
  points of the Grassmannians of `W`.

## Main results

* `Module.Grassmannian.isotypicPoint_injective`, `Module.Grassmannian.map_isotypicPoint`: the family
  is determined by its point, and the construction commutes with base change.
* `Module.Grassmannian.map_toSubmodule_isotypicPoint_le`: a map which acts through
  `ι → Matrix m m R` in coordinates preserves these points.
* `Module.Grassmannian.map_toSubmodule_isotypicPoint_le_iff`: a map which is a unit of
  `ι → Matrix m m R` in coordinates carries one such point into another only if the two families
  are equal.
* `Module.Grassmannian.quotientDetPoly_isotypicPoint`: the determinant polynomial of the action on
  the quotient.
* `Module.Grassmannian.exists_isotypicPoint_eq_iff`: the points obtained in this way are those which
  are stable under the action and have the expected determinant polynomial.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §5.
* M. Rapoport, Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141 (1996), 3.23.
-/

public section

universe w

open Module TensorProduct MvPolynomial
open scoped Matrix.Module Module.Grassmannian

namespace Module.Grassmannian

variable {R M W m ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup W]
  [Module R W] [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι]
  (e : M ≃ₗ[R] (ι → m → W)) (A : Type w) [CommRing A] [Algebra R A]

/-- **Coordinates on a base change.** Coordinates `e : M ≃ₗ[R] (ι → m → W)` on `M` give coordinates
`A ⊗[R] M ≃ₗ[A] (ι → m → A ⊗[R] W)` on its base change to an `R`-algebra `A`. -/
noncomputable def isotypicCoords : A ⊗[R] M ≃ₗ[A] (ι → m → A ⊗[R] W) :=
  (e.baseChange R A _ _).trans ((piRight R A A fun _ : ι ↦ m → W).trans
    (LinearEquiv.piCongrRight fun _ ↦ piRight R A A fun _ : m ↦ W))

@[simp]
theorem isotypicCoords_tmul (x : A) (v : M) (i : ι) (a : m) :
    isotypicCoords e A (x ⊗ₜ v) i a = x ⊗ₜ e v i a := by
  simp [isotypicCoords]

variable {e A}

/-- If `f` corresponds in coordinates to the action of `y : ι → Matrix m m R`, then so does its base
change. -/
theorem isotypicCoords_baseChange {M' : Type*} [AddCommGroup M'] [Module R M']
    {e' : M' ≃ₗ[R] (ι → m → W)} {f : M →ₗ[R] M'} {y : ι → Matrix m m R}
    (hf : ∀ v, e' (f v) = y • e v) (x : A ⊗[R] M) :
    isotypicCoords e' A (f.baseChange A x) = y • isotypicCoords e A x := by
  induction x with
  | add x₁ x₂ hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact (smul_add y (isotypicCoords e A x₁) _).symm
  | tmul x v =>
    ext i a
    simp [hf, tmul_sum, tmul_smul]

variable {B : Type w} [CommRing B] [Algebra R B]

/-- The coordinates on the base changes of `M` are natural in the algebra. -/
theorem isotypicCoords_rTensor (f : A →ₐ[R] B) (x : A ⊗[R] M) (i : ι) (a : m) :
    isotypicCoords e B (f.toLinearMap.rTensor M x) i a =
      f.toLinearMap.rTensor W (isotypicCoords e A x i a) := by
  induction x with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x v => simp

variable {r : ℕ} {d : ι → ℕ} (hr : r = Fintype.card m * ∑ i, d i)

private theorem mem_toSubmodule_cast_iff {k k' : ℕ} (h : k = k') (N : G(k, M; R)) (x : M) :
    x ∈ (h ▸ N : G(k', M; R)).toSubmodule ↔ x ∈ N.toSubmodule := by
  subst h
  rfl

variable (e) in
/-- **The isotypic point of a family.** In coordinates `M ≃ₗ[R] (ι → m → W)`, a family of points
`P i` of the Grassmannians of `A ⊗[R] W`, with quotients of rank `d i`, defines the submodule of
`A ⊗[R] M` of the vectors whose coordinates at `(i, a)` lie in `P i`
(`Module.Grassmannian.mem_isotypicPoint_iff`). Its quotient is the direct sum over `i` of `m` copies
of the quotients by the `P i`, so it has rank `|m| ∑ i, d i`. -/
noncomputable def isotypicPoint (P : ∀ i, G(d i, A ⊗[R] W; A)) : G(r, A ⊗[R] M; A) :=
  (show ∑ i, ∑ _ : m, d i = r by simp [hr, Finset.mul_sum]) ▸
    (isotypicCoords e A).symm.grassmannianCongr (pi fun i ↦ pi fun _ : m ↦ P i)

@[simp]
theorem mem_isotypicPoint_iff {P : ∀ i, G(d i, A ⊗[R] W; A)} {x : A ⊗[R] M} :
    x ∈ (isotypicPoint e hr P).toSubmodule ↔
      ∀ i a, isotypicCoords e A x i a ∈ (P i).toSubmodule := by
  simp [isotypicPoint, mem_toSubmodule_cast_iff, Submodule.map_equiv_eq_comap_symm,
    Submodule.mem_pi]

/-- A family is determined by its isotypic point. -/
theorem isotypicPoint_injective [Nonempty m] :
    Function.Injective (isotypicPoint e hr (A := A) (d := d)) := by
  intro P P' h
  ext i x
  have h' := SetLike.ext_iff.1 (congrArg toSubmodule h)
    ((isotypicCoords e A).symm (Pi.single i fun _ ↦ x))
  have key (P : ∀ i, G(d i, A ⊗[R] W; A)) :
      (∀ j a, (Pi.single i fun _ ↦ x : ι → m → A ⊗[R] W) j a ∈ (P j).toSubmodule) ↔
        x ∈ (P i).toSubmodule := by
    refine ⟨fun h ↦ by simpa using h i (Classical.arbitrary m), fun h j a ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  simpa only [mem_isotypicPoint_iff, LinearEquiv.apply_symm_apply, key] using h'

/-- The formation of the isotypic point commutes with base change. -/
@[simp]
theorem map_isotypicPoint (f : A →ₐ[R] B) (P : ∀ i, G(d i, A ⊗[R] W; A)) :
    map f (isotypicPoint e hr P) = isotypicPoint e hr fun i ↦ map f (P i) := by
  refine eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_isotypicPoint_iff] at hx ⊢
  intro i a
  rw [isotypicCoords_rTensor]
  exact rTensor_mem_map f (hx i a)

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinatewise membership in a family of submodules is stable under matrices. -/
private theorem smul_apply_mem (y : ι → Matrix m m R) {P : ∀ i, G(d i, A ⊗[R] W; A)}
    {x : ι → m → A ⊗[R] W} (hx : ∀ i a, x i a ∈ (P i).toSubmodule) (i : ι) (a : m) :
    (y • x) i a ∈ (P i).toSubmodule :=
  sum_mem fun b _ ↦ Submodule.smul_of_tower_mem _ _ (hx i b)

/-- A map `f : M → M'` which acts in coordinates through an element of `ι → Matrix m m R` carries
the isotypic point of a family into the isotypic point of the same family. -/
theorem map_toSubmodule_isotypicPoint_le {M' : Type*} [AddCommGroup M'] [Module R M']
    {e' : M' ≃ₗ[R] (ι → m → W)} {f : M →ₗ[R] M'} {y : ι → Matrix m m R}
    (hf : ∀ v, e' (f v) = y • e v) (P : ∀ i, G(d i, A ⊗[R] W; A)) :
    (isotypicPoint e hr P).toSubmodule.map (f.baseChange A) ≤
      (isotypicPoint e' hr P).toSubmodule := by
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  rw [mem_isotypicPoint_iff] at hx
  rw [Submodule.mem_comap, mem_isotypicPoint_iff, isotypicCoords_baseChange hf]
  exact smul_apply_mem _ hx

/-- **Maps between isotypic points.** Let `f : M → M'` act in coordinates through a unit of
`ι → Matrix m m R`. If the base change of `f` maps the isotypic point of `P` into that of `P'`, then
`P = P'`, and conversely. -/
theorem map_toSubmodule_isotypicPoint_le_iff [Nonempty m] {M' : Type*} [AddCommGroup M']
    [Module R M'] {e' : M' ≃ₗ[R] (ι → m → W)} {f : M →ₗ[R] M'} {u : (ι → Matrix m m R)ˣ}
    (hf : ∀ v, e' (f v) = (u : ι → Matrix m m R) • e v) {P P' : ∀ i, G(d i, A ⊗[R] W; A)} :
    (isotypicPoint e hr P).toSubmodule.map (f.baseChange A) ≤ (isotypicPoint e' hr P').toSubmodule ↔
      P = P' := by
  refine ⟨fun h ↦ funext fun i ↦ eq_of_le fun x hx ↦ ?_,
    fun h ↦ h ▸ map_toSubmodule_isotypicPoint_le hr hf P⟩
  -- lift the vector with all coordinates at `i` equal to `x` through the action of the unit
  let y : ι → m → A ⊗[R] W := Pi.single i fun _ ↦ x
  have hy (j : ι) (a : m) : y j a ∈ (P j).toSubmodule := by
    rcases eq_or_ne j i with rfl | hj <;> simp [y, *]
  have hz : (isotypicCoords e A).symm ((↑u⁻¹ : ι → Matrix m m R) • y) ∈
      (isotypicPoint e hr P).toSubmodule := by
    rw [mem_isotypicPoint_iff, LinearEquiv.apply_symm_apply]
    exact smul_apply_mem _ hy
  have h' := Submodule.map_le_iff_le_comap.1 h hz
  rw [Submodule.mem_comap, mem_isotypicPoint_iff, isotypicCoords_baseChange hf,
    LinearEquiv.apply_symm_apply, smul_smul, Units.mul_inv, one_smul] at h'
  simpa [y] using h' i (Classical.arbitrary m)

omit [Fintype m] [DecidableEq m] [Fintype ι] [DecidableEq ι] in
/-- If a submodule of `ι → m → V` with finite projective quotient consists of the vectors with
entries at `(i, a)` in `P i`, then the `P i` have finite projective quotients. -/
private theorem finite_and_projective_quotient_of_mem_iff {V : Type*} [AddCommGroup V] [Module A V]
    {N : Submodule A (ι → m → V)} [Module.Finite A ((ι → m → V) ⧸ N)]
    [Module.Projective A ((ι → m → V) ⧸ N)] {P : ι → Submodule A V}
    (hN : ∀ x, x ∈ N ↔ ∀ i a, x i a ∈ P i) (a₀ : m) (i : ι) :
    Module.Finite A (V ⧸ P i) ∧ Module.Projective A (V ⧸ P i) := by
  classical
  let N₁ := N.comap (LinearMap.single A (fun _ ↦ m → V) i)
  have hN₁ (y : m → V) : y ∈ N₁ ↔ ∀ a, y a ∈ P i := by
    rw [Submodule.mem_comap, hN]
    refine ⟨fun h a ↦ by simpa using h i a, fun h j a ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have h₁ (x) (hx : x ∈ N) : Pi.single i (x i) ∈ N :=
    (hN₁ (x i)).2 ((hN x).1 hx i)
  have hP (v : V) : Pi.single a₀ v ∈ N₁ ↔ v ∈ P i := by
    rw [hN₁]
    refine ⟨fun h ↦ by simpa using h a₀, fun h a ↦ ?_⟩
    rcases eq_or_ne a a₀ with rfl | ha <;> simp [*]
  have h₂ (y) (hy : y ∈ N₁) : Pi.single a₀ (y a₀) ∈ N₁ := (hP _).2 ((hN₁ y).1 hy a₀)
  have hcomap : N₁.comap (LinearMap.single A (fun _ ↦ V) a₀) = P i := Submodule.ext hP
  have _ := Submodule.finite_quotient_comap_single i h₁
  have _ := Submodule.projective_quotient_comap_single i h₁
  exact hcomap ▸ ⟨Submodule.finite_quotient_comap_single a₀ h₂,
    Submodule.projective_quotient_comap_single a₀ h₂⟩

section DetPoly

variable {κ : Type*} [Fintype κ] {ρ : κ → ι → Matrix m m R} {φ : κ → Module.End R M}
  (hφ : ∀ k v, e (φ k v) = ρ k • e v)
include hφ

omit [Fintype κ] in
/-- Isotypic points are stable under endomorphisms acting through `ι → Matrix m m R`. -/
theorem mem_invtSubmodule_isotypicPoint (P : ∀ i, G(d i, A ⊗[R] W; A)) (k : κ) :
    (isotypicPoint e hr P).toSubmodule ∈ Module.End.invtSubmodule ((φ k).baseChange A) :=
  (Module.End.mem_invtSubmodule_iff_map_le _).2 (map_toSubmodule_isotypicPoint_le hr (hφ k) P)

/-- The determinant polynomial on the quotient by a point whose membership is tested coordinatewise
by surjections `g i : A ⊗[R] W → Q i`. -/
private theorem quotientDetPoly_eq_of_mem_iff {Q : ι → Type*} [∀ i, AddCommGroup (Q i)]
    [∀ i, Module A (Q i)] [∀ i, Module.Finite A (Q i)] [∀ i, Module.Projective A (Q i)]
    {g : ∀ i, A ⊗[R] W →ₗ[A] Q i} (hg : ∀ i, Function.Surjective (g i))
    {N : G(r, A ⊗[R] M; A)}
    (hN : ∀ k, N.toSubmodule ∈ Module.End.invtSubmodule ((φ k).baseChange A))
    (hgN : ∀ x, x ∈ N.toSubmodule ↔ ∀ i a, g i (isotypicCoords e A x i a) = 0) :
    quotientDetPoly N φ hN = LinearMap.projectiveDetPoly fun k ↦
      Algebra.lsmul A A (∀ i, m → Q i) fun i ↦ (ρ k i).map (algebraMap R A) := by
  let q : (ι → m → A ⊗[R] W) →ₗ[A] (∀ i, m → Q i) :=
    LinearMap.piMap fun i ↦ LinearMap.piMap fun _ ↦ g i
  have hq : Function.Surjective q :=
    Function.Surjective.piMap fun i ↦ Function.Surjective.piMap fun _ ↦ hg i
  refine quotientDetPoly_eq_projectiveDetPoly (Q := ∀ i, m → Q i) N φ hN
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
theorem quotientDetPoly_isotypicPoint (P : ∀ i, G(d i, A ⊗[R] W; A)) :
    quotientDetPoly (isotypicPoint e hr P) φ (mem_invtSubmodule_isotypicPoint hr hφ P) =
      MvPolynomial.map (algebraMap R A)
        (∏ i, (∑ k, (X k : MvPolynomial κ R) • (ρ k i).map C).det ^ d i) := by
  rw [quotientDetPoly_eq_of_mem_iff hφ (g := fun i ↦ (P i).toSubmodule.mkQ)
    (fun i ↦ (P i).toSubmodule.mkQ_surjective) _ (by simp)]
  exact LinearMap.projectiveDetPoly_lsmul_pi_matrix ρ fun i ↦ (P i).rankAtStalk_eq

/-- **The determinant condition for a split order.** Let the endomorphisms `φ k` of `M` act in
coordinates through a family `ρ` which spans the product of matrix algebras `ι → Matrix m m R`. A
point `N` of the Grassmannian of `M` is isotypic, for quotients of ranks `d i`, exactly when it is
stable under the `φ k` and their determinant polynomial on the quotient by `N` is
`∏ i, det (∑ k, X k • ρ k i) ^ d i`. -/
theorem exists_isotypicPoint_eq_iff [Nonempty m] (hρ : Submodule.span R (Set.range ρ) = ⊤)
    (N : G(r, A ⊗[R] M; A)) :
    (∃ P, isotypicPoint e hr P = N) ↔
      ∃ hN : ∀ k, N.toSubmodule ∈ Module.End.invtSubmodule ((φ k).baseChange A),
        quotientDetPoly N φ hN = MvPolynomial.map (algebraMap R A)
          (∏ i, (∑ k, (X k : MvPolynomial κ R) • (ρ k i).map C).det ^ d i) := by
  refine ⟨?_, fun ⟨hN, hdet⟩ ↦ ?_⟩
  · rintro ⟨P, rfl⟩
    exact ⟨mem_invtSubmodule_isotypicPoint hr hφ P, quotientDetPoly_isotypicPoint hr hφ P⟩
  let a₀ := Classical.arbitrary m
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
  set P := fun i ↦ (N'.toSubmodule.comap (LinearMap.single A (fun _ ↦ m → A ⊗[R] W) i)).comap
    (LinearMap.single A (fun _ ↦ A ⊗[R] W) a₀)
  have hmem (x) : x ∈ N'.toSubmodule ↔ ∀ i a, x i a ∈ P i := by
    rw [hpi]
    simp only [Submodule.mem_pi, Set.mem_univ, true_imp_iff, P]
  have hfin (i : ι) := finite_and_projective_quotient_of_mem_iff hmem a₀ i
  have _ (i : ι) := (hfin i).1
  have _ (i : ι) := (hfin i).2
  have hNP (x) : x ∈ N.toSubmodule ↔ ∀ i a, isotypicCoords e A x i a ∈ P i := by
    rw [← hmem, hN', LinearEquiv.symm_apply_apply]
  rw [quotientDetPoly_eq_of_mem_iff hφ (Q := fun i ↦ (A ⊗[R] W) ⧸ P i)
    (g := fun i ↦ (P i).mkQ) (fun i ↦ (P i).mkQ_surjective) _ (fun x ↦ by simp [hNP]),
    LinearMap.projectiveDetPoly_lsmul_pi_matrix_eq_iff ρ hρ] at hdet
  exact ⟨fun i ↦ ⟨P i, inferInstance, inferInstance, hdet i⟩,
    ext <| Submodule.ext fun x ↦ by rw [mem_isotypicPoint_iff, hNP]⟩

end DetPoly

end Module.Grassmannian
