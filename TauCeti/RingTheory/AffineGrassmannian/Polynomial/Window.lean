/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Bounded
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.LinearAlgebra.End.MulGenerator
import TauCeti.RingTheory.Polynomial.Projective

/-!
# Lattices with poles bounded by a monic polynomial, in a finite window

Let `R` be a commutative ring, `Q` a monic polynomial over `R` and `A` a commutative `R`-algebra.
The *window* `(R[X] ⧸ Q) ^ ι` is a finite free `R`-module with an endomorphism, multiplication by
`X`. An `A[X]`-submodule `L` of `A[X] ^ ι` that contains `Q A[X] ^ ι` is determined by its image in
the base change `A ⊗[R] (R[X] ⧸ Q) ^ ι` of the window, an `A`-submodule stable under `X`. We show
that `L` is finitely generated and projective over `A[X]` exactly when the quotient `A[X] ^ ι ⧸ L`
is projective over `A`, and that the resulting correspondence is compatible with base change in `A`.

For a monic polynomial `S`, multiplication by `S` turns the lattices with
`S A[X] ^ ι ⊆ Λ ⊆ S⁻¹ A[X] ^ ι` into such submodules for `Q = S ^ 2`. So they correspond to the
stable submodules with finite projective quotient of a finite free module defined over `R`.

## Main declarations

* `TauCeti.AffineGrassmannian.windowMap`: the reduction map `A[X] ^ ι → A ⊗[R] (R[X] ⧸ Q) ^ ι`.
* `TauCeti.AffineGrassmannian.fg_and_projective_iff_projective_quotient`: finite projectivity of
  `L` over `A[X]` is projectivity of the quotient over `A`.
* `TauCeti.AffineGrassmannian.submoduleWindowEquiv`: the correspondence between submodules of
  `A[X] ^ ι` and of the window.
* `TauCeti.AffineGrassmannian.map_windowMap_span`: its compatibility with base change.
* `TauCeti.ProjectiveLattice.boundedByWindowEquiv`: the lattices with poles bounded by `S`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1, for
  the analogous windows of formal lattices.
-/

public section

open Polynomial TensorProduct Module

namespace TauCeti.AffineGrassmannian

variable {R : Type*} [CommRing R] (Q : R[X]) (ι : Type*)

/-- Multiplication by the class of `X` on `(R[X] ⧸ Q) ^ ι`. -/
noncomputable def windowShift : Module.End R (ι → AdjoinRoot Q) :=
  Algebra.lsmul R R (ι → AdjoinRoot Q) (AdjoinRoot.root Q)

/-- The window endomorphism multiplies by the class of `X`. -/
@[simp]
theorem windowShift_apply (m : ι → AdjoinRoot Q) : windowShift Q ι m = AdjoinRoot.root Q • m :=
  (rfl)

variable [Finite ι] (A : Type*) [CommRing A] [Algebra R A]

omit [Finite ι] in
/-- The base change of `AdjoinRoot Q` sends `a ⊗ p` to the class of `a p`. -/
private theorem algebraTensorAlgEquiv_tmul_mk (a : A) (p : R[X]) :
    AdjoinRoot.algebraTensorAlgEquiv A Q (a ⊗ₜ AdjoinRoot.mk Q p) =
      AdjoinRoot.mk (Q.map (algebraMap R A)) (C a * p.map (algebraMap R A)) := by
  rw [show a ⊗ₜ[R] AdjoinRoot.mk Q p = a • ((1 : A) ⊗ₜ AdjoinRoot.mk Q p) by simp [smul_tmul'],
    map_smul, AdjoinRoot.algebraTensorAlgEquiv_one_tmul_mk, map_mul, AdjoinRoot.mk_C,
    Algebra.smul_def, AdjoinRoot.algebraMap_eq]

/-- Base change of the window `(R[X] ⧸ Q) ^ ι` to `A` is `(A[X] ⧸ Q) ^ ι`. -/
noncomputable def windowBaseChangeEquiv :
    A ⊗[R] (ι → AdjoinRoot Q) ≃ₗ[A] (ι → AdjoinRoot (Q.map (algebraMap R A))) :=
  letI := Fintype.ofFinite ι
  letI := Classical.decEq ι
  (TensorProduct.piRight R A A fun _ : ι ↦ AdjoinRoot Q).trans
    (LinearEquiv.piCongrRight fun _ ↦ (AdjoinRoot.algebraTensorAlgEquiv A Q).toLinearEquiv)

/-- The base change of the window is computed coordinatewise. -/
@[simp]
theorem windowBaseChangeEquiv_tmul (a : A) (m : ι → AdjoinRoot Q) (i : ι) :
    windowBaseChangeEquiv Q ι A (a ⊗ₜ m) i =
      AdjoinRoot.algebraTensorAlgEquiv A Q (a ⊗ₜ m i) := by
  simp [windowBaseChangeEquiv]

/-- The reduction map `A[X] ^ ι → A ⊗[R] (R[X] ⧸ Q) ^ ι`. -/
noncomputable def windowMap : (ι → A[X]) →ₗ[A] A ⊗[R] (ι → AdjoinRoot Q) :=
  (windowBaseChangeEquiv Q ι A).symm.toLinearMap ∘ₗ
    (AdjoinRoot.mkₐ (Q.map (algebraMap R A))).toLinearMap.compLeft ι

variable {Q ι A}

/-- In coordinates, the reduction map takes classes modulo `Q`. -/
@[simp]
theorem windowBaseChangeEquiv_windowMap (x : ι → A[X]) (i : ι) :
    windowBaseChangeEquiv Q ι A (windowMap Q ι A x) i =
      AdjoinRoot.mk (Q.map (algebraMap R A)) (x i) := by
  simp [windowMap]

variable (Q ι A) in
/-- The reduction map is surjective. -/
theorem windowMap_surjective : Function.Surjective (windowMap Q ι A) :=
  (windowBaseChangeEquiv Q ι A).symm.surjective.comp
    AdjoinRoot.mk_surjective.comp_left

/-- The kernel of the reduction map is `Q A[X] ^ ι`. -/
theorem windowMap_eq_zero_iff {x : ι → A[X]} :
    windowMap Q ι A x = 0 ↔ ∃ y : ι → A[X], Q.map (algebraMap R A) • y = x := by
  rw [← (windowBaseChangeEquiv Q ι A).map_eq_zero_iff, funext_iff]
  simp only [windowBaseChangeEquiv_windowMap, Pi.zero_apply, AdjoinRoot.mk_eq_zero, dvd_def,
    funext_iff, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec.symm⟩,
    fun ⟨y, hy⟩ i ↦ ⟨y i, (hy i).symm⟩⟩

/-- The reduction map takes multiplication by `X` to the endomorphism of the window. -/
theorem windowMap_X_smul (x : ι → A[X]) :
    windowMap Q ι A ((X : A[X]) • x) = (windowShift Q ι).baseChange A (windowMap Q ι A x) := by
  have h (z : A ⊗[R] (ι → AdjoinRoot Q)) (i : ι) :
      windowBaseChangeEquiv Q ι A ((windowShift Q ι).baseChange A z) i =
        AdjoinRoot.root (Q.map (algebraMap R A)) * windowBaseChangeEquiv Q ι A z i := by
    induction z with
    | tmul a m =>
      rw [LinearMap.baseChange_tmul, windowBaseChangeEquiv_tmul, windowBaseChangeEquiv_tmul,
        ← AdjoinRoot.algebraTensorAlgEquiv_one_tmul_root, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp
    | add z w hz hw => simp [hz, hw, mul_add]
  refine (windowBaseChangeEquiv Q ι A).injective (funext fun i ↦ ?_)
  rw [h, windowBaseChangeEquiv_windowMap, windowBaseChangeEquiv_windowMap, Pi.smul_apply,
    smul_eq_mul, map_mul, AdjoinRoot.mk_X]

omit [Finite ι] in
/-- For `Q` monic, the window `(R[X] ⧸ Q) ^ ι` has rank `deg Q * #ι` at every prime of `R`. -/
theorem rankAtStalk_window [Fintype ι] (hQ : Q.Monic) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (ι → AdjoinRoot Q) p = Q.natDegree * Fintype.card ι := by
  have : Nontrivial R := p.nontrivial
  have := hQ.free_adjoinRoot
  have := hQ.finite_adjoinRoot
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Module.finrank_pi_fintype,
    Finset.sum_const, (AdjoinRoot.powerBasis' hQ).finrank, AdjoinRoot.powerBasis'_dim,
    Finset.card_univ, smul_eq_mul, mul_comm, Nat.cast_id]

section BaseChange

variable {B : Type*} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- The reduction maps for `A` and `B` agree along an algebra map `A → B`. -/
theorem windowMap_mapRingHom (x : ι → A[X]) :
    windowMap Q ι B (Polynomial.map (algebraMap A B) ∘ x) =
      (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor (ι → AdjoinRoot Q)
        (windowMap Q ι A x) := by
  let φ : AdjoinRoot (Q.map (algebraMap R A)) →+* AdjoinRoot (Q.map (algebraMap R B)) :=
    AdjoinRoot.map (algebraMap A B) _ _ (by rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq])
  have hφ (p : A[X]) : φ (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (p.map (algebraMap A B)) := by
    refine congr($(Polynomial.ringHom_ext (f := φ.comp (AdjoinRoot.mk _))
      (g := (AdjoinRoot.mk _).comp (mapRingHom (algebraMap A B))) (fun a ↦ ?_) ?_) p)
    · simp [φ]
    · simp [φ]
  have h (z : A ⊗[R] (ι → AdjoinRoot Q)) (i : ι) : windowBaseChangeEquiv Q ι B
      ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor (ι → AdjoinRoot Q) z) i =
        φ (windowBaseChangeEquiv Q ι A z i) := by
    induction z with
    | tmul a m =>
      obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (m i)
      rw [LinearMap.rTensor_tmul, windowBaseChangeEquiv_tmul, windowBaseChangeEquiv_tmul, ← hp,
        algebraTensorAlgEquiv_tmul_mk, algebraTensorAlgEquiv_tmul_mk, hφ, Polynomial.map_mul,
        Polynomial.map_map, map_C, ← IsScalarTower.algebraMap_eq]
      simp
    | add z w hz hw => simp [hz, hw]
  refine (windowBaseChangeEquiv Q ι B).injective (funext fun i ↦ ?_)
  rw [h, windowBaseChangeEquiv_windowMap, windowBaseChangeEquiv_windowMap, hφ, Function.comp_apply]

/-- **Base change of window submodules.** The image in the window over `B` of the `B[X]`-span of the
image of `L ⊆ A[X] ^ ι` is the `B`-span of the image of the window submodule of `L`. -/
theorem map_windowMap_span (L : Submodule A[X] (ι → A[X])) :
    ((Submodule.span B[X] ((Polynomial.map (algebraMap A B) ∘ ·) '' (L : Set (ι → A[X])))
      ).restrictScalars B).map (windowMap Q ι B) =
      Submodule.span B ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor (ι → AdjoinRoot Q) ''
        ((L.restrictScalars A).map (windowMap Q ι A) : Set (A ⊗[R] (ι → AdjoinRoot Q)))) := by
  set S := (Polynomial.map (algebraMap A B) ∘ ·) '' (L : Set (ι → A[X]))
  -- The image of `L` is stable under `X`, so its spans over `B` and over `B[X]` agree.
  have hS : (Submodule.span B[X] S).restrictScalars B = Submodule.span B S := by
    refine le_antisymm ?_ (Submodule.span_le_restrictScalars B B[X] S)
    have hX : Submodule.span B S ∈ (Algebra.lsmul B B (ι → B[X]) (X : B[X])).invtSubmodule := by
      rw [Module.End.mem_invtSubmodule, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.subset_span ⟨(X : A[X]) • x, L.smul_mem X hx, funext fun i ↦ by simp⟩
    let W := invtSubmoduleLsmulOrderIso (ι → B[X]) Polynomial.adjoin_X ⟨_, hX⟩
    have hW : Submodule.span B[X] S ≤ W := Submodule.span_le.mpr fun x hx ↦
      (mem_invtSubmoduleLsmulOrderIso _ _).mpr (Submodule.subset_span hx)
    exact fun x hx ↦ (mem_invtSubmoduleLsmulOrderIso _ _).mp (hW hx)
  rw [hS, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  simp only [windowMap_mapRingHom, Submodule.coe_restrictScalars]

end BaseChange

/-- The image in the window of an `A[X]`-submodule of `A[X] ^ ι` is stable. -/
private theorem map_windowMap_mem_invtSubmodule (L : Submodule A[X] (ι → A[X])) :
    (L.restrictScalars A).map (windowMap Q ι A) ∈
      Module.End.invtSubmodule ((windowShift Q ι).baseChange A) := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(X : A[X]) • x, L.smul_mem X hx, windowMap_X_smul x⟩

section Quotient

variable {L : Submodule A[X] (ι → A[X])}

/-- A submodule containing `Q A[X] ^ ι` is the preimage of its image in the window. -/
theorem comap_windowMap_map (hL : ∀ x, Q.map (algebraMap R A) • x ∈ L) :
    ((L.restrictScalars A).map (windowMap Q ι A)).comap (windowMap Q ι A) =
      L.restrictScalars A := by
  refine Submodule.comap_map_eq_self fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := windowMap_eq_zero_iff.mp hx
  exact hL y

/-- The quotient by a submodule containing `Q A[X] ^ ι` is computed in the window. -/
noncomputable def quotientWindowEquiv (hL : ∀ x, Q.map (algebraMap R A) • x ∈ L) :
    ((ι → A[X]) ⧸ L) ≃ₗ[A]
      (A ⊗[R] (ι → AdjoinRoot Q)) ⧸ (L.restrictScalars A).map (windowMap Q ι A) :=
  (Submodule.Quotient.restrictScalarsEquiv A L).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ, comap_windowMap_map hL])).trans <|
      (((L.restrictScalars A).map (windowMap Q ι A)).mkQ ∘ₗ
        windowMap Q ι A).quotKerEquivOfSurjective
          ((Submodule.mkQ_surjective _).comp (windowMap_surjective Q ι A))

/-- **Finite projectivity of submodules containing a monic multiple.** Let `Q` be monic and let
`L ⊆ A[X] ^ ι` contain `Q A[X] ^ ι`. Then `L` is finitely generated and projective over `A[X]`
exactly when `A[X] ^ ι ⧸ L` is projective over `A`. -/
theorem fg_and_projective_iff_projective_quotient (hQ : Q.Monic)
    (hL : ∀ x, Q.map (algebraMap R A) • x ∈ L) :
    L.FG ∧ Module.Projective A[X] L ↔ Module.Projective A ((ι → A[X]) ⧸ L) := by
  constructor
  · rintro ⟨-, hproj⟩
    refine LinearMap.projective_of_monic_annihilator L.subtype L.mkQ L.subtype_injective
      L.mkQ_surjective (LinearMap.exact_subtype_mkQ L) (hQ.map (algebraMap R A))
      (fun q ↦ Commute.all _ q) fun x ↦ ?_
    induction x using Submodule.Quotient.induction_on with
    | _ x => exact (Submodule.Quotient.mk_eq_zero L).mpr (hL x)
  · intro hproj
    have := hQ.finite_adjoinRoot
    have : Module.Finite A ((ι → A[X]) ⧸ L) := .equiv (quotientWindowEquiv hL).symm
    have := Module.finitePresentation_of_projective A ((ι → A[X]) ⧸ L)
    have := finitePresentation_of_finitePresentation A ((ι → A[X]) ⧸ L)
    refine ⟨?_, projective_of_projective_quotient L⟩
    simpa using Module.FinitePresentation.fg_ker L.mkQ L.mkQ_surjective

end Quotient

section Preimage

variable {N : Submodule A (A ⊗[R] (ι → AdjoinRoot Q))}
  (hN : N ∈ Module.End.invtSubmodule ((windowShift Q ι).baseChange A))

/-- The preimage in `A[X] ^ ι` of a stable submodule of the window, as an `A[X]`-submodule. -/
private noncomputable def windowPreimage : Submodule A[X] (ι → A[X]) :=
  invtSubmoduleLsmulOrderIso (k := A) (ι → A[X]) (z := X) Polynomial.adjoin_X
    ⟨N.comap (windowMap Q ι A), by
      rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hN ⊢
      intro x hx
      have h := hN _ hx
      rwa [← windowMap_X_smul] at h⟩

private theorem restrictScalars_windowPreimage :
    (windowPreimage hN).restrictScalars A = N.comap (windowMap Q ι A) :=
  restrictScalars_invtSubmoduleLsmulOrderIso _ _

/-- The preimage of a stable submodule contains `Q A[X] ^ ι`. -/
private theorem smul_mem_windowPreimage (x : ι → A[X]) :
    Q.map (algebraMap R A) • x ∈ windowPreimage hN := by
  rw [← Submodule.restrictScalars_mem A, restrictScalars_windowPreimage, Submodule.mem_comap,
    windowMap_eq_zero_iff.mpr ⟨x, rfl⟩]
  exact N.zero_mem

/-- The preimage of a stable submodule with projective quotient is finite projective. -/
private theorem fg_and_projective_windowPreimage (hQ : Q.Monic)
    [Module.Projective A ((A ⊗[R] (ι → AdjoinRoot Q)) ⧸ N)] :
    (windowPreimage hN).FG ∧ Module.Projective A[X] (windowPreimage hN) := by
  refine (fg_and_projective_iff_projective_quotient hQ (smul_mem_windowPreimage hN)).mpr
    (.of_equiv ((quotientWindowEquiv (smul_mem_windowPreimage hN)).trans
      (Submodule.quotEquivOfEq _ N ?_)).symm)
  rw [restrictScalars_windowPreimage, Submodule.map_comap_eq_of_surjective
    (windowMap_surjective Q ι A)]

end Preimage

variable (ι A) in
/-- **Submodules containing a monic multiple are stable submodules of a finite window.** For `Q`
monic, the finitely generated projective `A[X]`-submodules `L` of `A[X] ^ ι` that contain
`Q A[X] ^ ι` correspond to the `A`-submodules of `A ⊗[R] (R[X] ⧸ Q) ^ ι` that are stable under
multiplication by `X` and have finite projective quotient. A submodule `L` goes to its image. -/
noncomputable def submoduleWindowEquiv (hQ : Q.Monic) :
    {L : Submodule A[X] (ι → A[X]) // L.FG ∧ Module.Projective A[X] L ∧
      ∀ x, Q.map (algebraMap R A) • x ∈ L} ≃
    {N : Submodule A (A ⊗[R] (ι → AdjoinRoot Q)) //
      Module.Finite A ((A ⊗[R] (ι → AdjoinRoot Q)) ⧸ N) ∧
      Module.Projective A ((A ⊗[R] (ι → AdjoinRoot Q)) ⧸ N) ∧
      N ∈ Module.End.invtSubmodule ((windowShift Q ι).baseChange A)} where
  toFun L := ⟨(L.val.restrictScalars A).map (windowMap Q ι A),
    have := hQ.finite_adjoinRoot
    inferInstance,
    have := (fg_and_projective_iff_projective_quotient hQ L.property.2.2).mp
      ⟨L.property.1, L.property.2.1⟩
    .of_equiv (quotientWindowEquiv L.property.2.2),
    map_windowMap_mem_invtSubmodule L.val⟩
  invFun N :=
    have := N.property.2.1
    have h := fg_and_projective_windowPreimage N.property.2.2 hQ
    ⟨windowPreimage N.property.2.2, h.1, h.2, smul_mem_windowPreimage N.property.2.2⟩
  left_inv L := Subtype.ext <| Submodule.restrictScalars_injective A _ _ <|
    (restrictScalars_windowPreimage (map_windowMap_mem_invtSubmodule L.val)).trans
      (comap_windowMap_map L.property.2.2)
  right_inv N := Subtype.ext <|
    (congrArg (Submodule.map (windowMap Q ι A))
      (restrictScalars_windowPreimage N.property.2.2)).trans <|
      Submodule.map_comap_eq_of_surjective (windowMap_surjective Q ι A) _

/-- The window submodule attached to `L` is its image. -/
@[simp]
theorem coe_submoduleWindowEquiv_apply (hQ : Q.Monic)
    (L : {L : Submodule A[X] (ι → A[X]) // L.FG ∧ Module.Projective A[X] L ∧
      ∀ x, Q.map (algebraMap R A) • x ∈ L}) :
    (submoduleWindowEquiv ι A hQ L).val = (L.val.restrictScalars A).map (windowMap Q ι A) :=
  (rfl)

/-- The submodule of `A[X] ^ ι` attached to a window submodule `N` is its preimage. -/
@[simp]
theorem mem_submoduleWindowEquiv_symm_apply (hQ : Q.Monic)
    (N : {N : Submodule A (A ⊗[R] (ι → AdjoinRoot Q)) //
      Module.Finite A ((A ⊗[R] (ι → AdjoinRoot Q)) ⧸ N) ∧
      Module.Projective A ((A ⊗[R] (ι → AdjoinRoot Q)) ⧸ N) ∧
      N ∈ Module.End.invtSubmodule ((windowShift Q ι).baseChange A)}) {x : ι → A[X]} :
    x ∈ ((submoduleWindowEquiv ι A hQ).symm N).val ↔ windowMap Q ι A x ∈ N.val :=
  mem_invtSubmoduleLsmulOrderIso _ _

end TauCeti.AffineGrassmannian

namespace TauCeti.ProjectiveLattice

open TauCeti.AffineGrassmannian

variable {R : Type*} [CommRing R] {S : R[X]} (ι : Type*) [Finite ι] {A : Type*} [CommRing A]
  [Algebra R A] {K : Type*} [CommRing K] [Algebra A[X] K] [FaithfulSMul A[X] K] (hS : S.Monic)
  (hs : IsUnit (algebraMap A[X] K (S.map (algebraMap R A))))

/-- **Lattices with poles bounded by a monic polynomial.** Let `S` be a monic polynomial over `R`,
invertible in `K ⊇ A[X]`. The lattices `Λ ⊆ K ^ ι` with `S A[X] ^ ι ⊆ Λ ⊆ S⁻¹ A[X] ^ ι` correspond
to the `A`-submodules of `A ⊗[R] (R[X] ⧸ S ^ 2) ^ ι` that are stable under multiplication by `X` and
have finite projective quotient. A lattice `Λ` goes to the image of `S Λ ⊆ A[X] ^ ι`. -/
noncomputable def boundedByWindowEquiv :
    {Λ : ProjectiveLattice A[X] K (ι → K) // Λ.IsBoundedBy (S.map (algebraMap R A))} ≃
      {N : Submodule A (A ⊗[R] (ι → AdjoinRoot (S * S))) //
        Module.Finite A ((A ⊗[R] (ι → AdjoinRoot (S * S))) ⧸ N) ∧
        Module.Projective A ((A ⊗[R] (ι → AdjoinRoot (S * S))) ⧸ N) ∧
        N ∈ Module.End.invtSubmodule ((windowShift (S * S) ι).baseChange A)} :=
  (boundedByEquiv ι hs).trans <|
    (Equiv.subtypeEquivRight fun _ ↦ by rw [Polynomial.map_mul]).trans <|
      submoduleWindowEquiv ι A (hS.mul hS)

/-- The window submodule of a bounded lattice `Λ` is the image of `S Λ ⊆ A[X] ^ ι`. -/
@[simp]
theorem coe_boundedByWindowEquiv_apply
    (Λ : {Λ : ProjectiveLattice A[X] K (ι → K) // Λ.IsBoundedBy (S.map (algebraMap R A))}) :
    (boundedByWindowEquiv ι hS hs Λ).val =
      ((Λ.val.scaledSubmodule (S.map (algebraMap R A))).restrictScalars A).map
        (windowMap (S * S) ι A) :=
  (coe_submoduleWindowEquiv_apply (hS.mul hS) _).trans <|
    congrArg (fun L ↦ (L.restrictScalars A).map (windowMap (S * S) ι A))
      (coe_boundedByEquiv_apply hs Λ)

/-- The bounded lattice of a window submodule `N` consists of the vectors `S⁻¹ x` with
`x ∈ A[X] ^ ι` of class in `N`. -/
@[simp]
theorem mem_boundedByWindowEquiv_symm_apply
    (N : {N : Submodule A (A ⊗[R] (ι → AdjoinRoot (S * S))) //
      Module.Finite A ((A ⊗[R] (ι → AdjoinRoot (S * S))) ⧸ N) ∧
      Module.Projective A ((A ⊗[R] (ι → AdjoinRoot (S * S))) ⧸ N) ∧
      N ∈ Module.End.invtSubmodule ((windowShift (S * S) ι).baseChange A)}) {v : ι → K} :
    v ∈ ((boundedByWindowEquiv ι hS hs).symm N).val ↔ ∃ x : ι → A[X],
      windowMap (S * S) ι A x ∈ N.val ∧ algebraMap A[X] K ∘ x = S.map (algebraMap R A) • v :=
  (mem_boundedByEquiv_symm_apply hs _).trans <| exists_congr fun _ ↦
    and_congr_left' (mem_submoduleWindowEquiv_symm_apply (hS.mul hS) _)

end TauCeti.ProjectiveLattice
