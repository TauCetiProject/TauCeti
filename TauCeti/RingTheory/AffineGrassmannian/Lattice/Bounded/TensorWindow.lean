/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded.BaseChange
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.CoefficientWindow
public import TauCeti.RingTheory.LaurentSeries.Module.CoefficientWindow
public import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Submodule.Correspondence
import TauCeti.RingTheory.Grassmannian.BaseChange

/-!
# Bounded lattices as stable kernels in a scalar-extended coefficient window

Let `R` be a commutative ring, `A` a commutative `R`-algebra and `ι` a finite type. The
Grassmannians of the loop Grassmannian charts are built over `R` from the native coefficient
window `latticeQuotient R (ι → R) a b` of `R`-valued Laurent coefficients in degrees `[a,b)`,
with its truncated multiplication by `X`. Their `A`-points are submodules of the scalar
extension `A ⊗[R] latticeQuotient R (ι → R) a b`. The bounded lattices over `A` are described
instead by submodules of the Laurent window `X ^ a A⟦X⟧^ι / X ^ b A⟦X⟧^ι`
(`TauCeti.ProjectiveLattice.boundedEquiv`).

This file compares the two. `TauCeti.LaurentSeries.piLatticeQuotientTensorEquiv` identifies the
two windows by their coefficients. It turns the scalar extension of the truncated shift into
multiplication by `X`, and scalar extension along `A → B` into the coefficientwise map of
Laurent windows. Composing with `TauCeti.ProjectiveLattice.boundedEquiv`,
`TauCeti.ProjectiveLattice.boundedTensorEquiv` identifies the lattices over `A` bounded by `N`
with the submodules of `A ⊗[R] latticeQuotient R (ι → R) (-N) N` that the shift preserves and
whose quotient is finite projective over `A`. This identification commutes with arbitrary base
change of `A` (`TauCeti.ProjectiveLattice.boundedTensorEquiv_baseChange`). Raising the bound from
`N` to `N + 1` takes the inverse image under the upper projection followed by the image under
the lower inclusion of windows (`TauCeti.ProjectiveLattice.boundedTensorEquiv_succ`). For any
submodule `K` of the smaller window, this gives a submodule `K'` of the larger one. For a Laurent
vector `v`, the class of `v` in the larger window agrees modulo `K'` with the coefficientwise lift
of its class in the smaller one
(`mk_sub_baseChange_windowTransitionInclusion_comp_section_mk_mem_map_comap` in the namespace
`TauCeti.AffineGrassmannian`), and the lowest coefficient of its class is the coefficient of
`X ^ (-N - 1)` of `v`
(`TauCeti.AffineGrassmannian.baseChange_windowTransitionLowestCoeff_symm_mk`).

The quotient by the submodule of `Λ` is `X ^ (-N) A⟦X⟧^ι ⧸ Λ`
(`TauCeti.ProjectiveLattice.quotientBoundedTensorEquiv`), and powers of the shift detect the
inclusions `X ^ k Λ ⊆ Λ'` between bounded lattices
(`TauCeti.ProjectiveLattice.map_shift_pow_boundedTensorEquiv_le_iff`). In particular the submodules
are ordered as the lattices, and the subquotient of the window cut out by the submodules of `Λ` and
`Λ' ≤ Λ` is `Λ ⧸ Λ'` (`TauCeti.ProjectiveLattice.subquotientBoundedTensorEquiv`).

If `X ^ (-N) A⟦X⟧^ι ⧸ Λ` has constant rank, the kernel of `Λ` is a point of a Grassmannian of the
window over `R` (`TauCeti.ProjectiveLattice.boundedGrassmannianPoint`). This point commutes with
base change of `A` (`TauCeti.ProjectiveLattice.boundedGrassmannianPoint_baseChange`), as base change
preserves the ranks of quotients of lattices
(`TauCeti.ProjectiveLattice.rankAtStalk_relQuotient_baseChange`).

No flatness or reducedness is assumed; the test algebras may have nilpotents.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

noncomputable section

universe u

open scoped LaurentSeries Module.Grassmannian PowerSeries TensorProduct
open HahnSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
  {ι : Type*} [Finite ι] {a b : ℤ}

variable (R A ι a b) in
/-- The scalar extension of the native coefficient window of `ι → R` in degrees `[a,b)` is the
Laurent window `X ^ a A⟦X⟧^ι / X ^ b A⟦X⟧^ι`: after extending the coefficients of the window
(`TauCeti.HahnModule.latticeQuotientBaseChange`), both are identified with the coefficients in
`[a,b)` of the coordinates. -/
def piLatticeQuotientTensorEquiv :
    A ⊗[R] HahnModule.latticeQuotient R (ι → R) a b ≃ₗ[A]
      (piLattice A ι a ⧸ (piLattice A ι b).comap (piLattice A ι a).subtype) :=
  (HahnModule.latticeQuotientBaseChange R (ι → R) A a b).trans <|
    (HahnModule.latticeQuotientEquiv A (A ⊗[R] (ι → R)) a b).trans <|
      have := Fintype.ofFinite ι
      open scoped Classical in
      (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.piScalarRight R A A ι).trans <|
        ({ Equiv.piComm fun (_ : Finset.Ico a b) (_ : ι) ↦ A with
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl } :
          (Finset.Ico a b → ι → A) ≃ₗ[A] (ι → Finset.Ico a b → A)).trans
          (piLatticeQuotientEquiv A ι a b).symm

/-- In coordinates the comparison reads off the coordinates of the coefficients of the
scalar-extended window. -/
private theorem piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv
    (y : A ⊗[R] HahnModule.latticeQuotient R (ι → R) a b) (i : ι) (k : Finset.Ico a b) :
    piLatticeQuotientEquiv A ι a b (piLatticeQuotientTensorEquiv R A ι a b y) i k =
      TensorProduct.piScalarRightHom R A A ι
        (HahnModule.latticeQuotientEquiv A (A ⊗[R] (ι → R)) a b
          (HahnModule.latticeQuotientBaseChange R (ι → R) A a b y) k) i := by
  simp [piLatticeQuotientTensorEquiv, Function.swap, LinearEquiv.piCongrRight_apply]

/-- The coordinates of a pure tensor are the scaled coordinates of the jet. -/
@[simp]
theorem piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv_tmul (x : A)
    (q : HahnModule.latticeQuotient R (ι → R) a b) (i : ι) (k : Finset.Ico a b) :
    piLatticeQuotientEquiv A ι a b (piLatticeQuotientTensorEquiv R A ι a b (x ⊗ₜ q)) i k =
      HahnModule.latticeQuotientEquiv R (ι → R) a b q k i • x := by
  rw [piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv,
    HahnModule.latticeQuotientEquiv_baseChange_tmul, TensorProduct.piScalarRightHom_tmul]

/-- The comparison carries the scalar extension of the truncated shift to multiplication
by `X`. -/
@[simp]
theorem piLatticeQuotientTensorEquiv_shift
    (y : A ⊗[R] HahnModule.latticeQuotient R (ι → R) a b) :
    piLatticeQuotientTensorEquiv R A ι a b
        ((HahnModule.latticeQuotientShift R (ι → R) a b).baseChange A y) =
      (PowerSeries.X : A⟦X⟧) • piLatticeQuotientTensorEquiv R A ι a b y := by
  apply (piLatticeQuotientEquiv A ι a b).injective
  funext i k
  rw [piLatticeQuotientEquiv_X_smul, piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv,
    HahnModule.latticeQuotientBaseChange_shift, HahnModule.latticeQuotientEquiv_shift]
  split_ifs
  · rw [piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv]
  · simp

/-- In coordinates the comparison carries the lower inclusion of windows to extension by zero. -/
@[simp]
theorem piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv_inclusion {a' : ℤ} (h : a' ≤ a)
    (y : A ⊗[R] HahnModule.latticeQuotient R (ι → R) a b) (i : ι) (k : Finset.Ico a' b) :
    piLatticeQuotientEquiv A ι a' b (piLatticeQuotientTensorEquiv R A ι a' b
        ((HahnModule.latticeQuotientInclusion R (ι → R) h b).baseChange A y)) i k =
      if hk : a ≤ (k : ℤ) then
        piLatticeQuotientEquiv A ι a b (piLatticeQuotientTensorEquiv R A ι a b y) i
          ⟨k, Finset.mem_Ico.mpr ⟨hk, (Finset.mem_Ico.mp k.property).2⟩⟩
      else 0 := by
  rw [piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv,
    HahnModule.latticeQuotientBaseChange_inclusion, HahnModule.latticeQuotientEquiv_inclusion]
  split_ifs
  · rw [piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv]
  · simp

/-- In coordinates the comparison carries the upper projection of windows to restriction. -/
@[simp]
theorem piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv_projection {b' : ℤ} (h : b ≤ b')
    (y : A ⊗[R] HahnModule.latticeQuotient R (ι → R) a b') (i : ι) (k : Finset.Ico a b) :
    piLatticeQuotientEquiv A ι a b (piLatticeQuotientTensorEquiv R A ι a b
        ((HahnModule.latticeQuotientProjection R (ι → R) a h).baseChange A y)) i k =
      piLatticeQuotientEquiv A ι a b' (piLatticeQuotientTensorEquiv R A ι a b' y) i
        ⟨k, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp k.property).1,
          lt_of_lt_of_le (Finset.mem_Ico.mp k.property).2 h⟩⟩ := by
  rw [piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv,
    HahnModule.latticeQuotientBaseChange_projection, HahnModule.latticeQuotientEquiv_projection,
    piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv]

/-- The comparison carries the lower inclusion of windows to the inclusion of Laurent jets. -/
theorem piLatticeQuotientTensorEquiv_inclusion_symm_mk {a' : ℤ} (h : a' ≤ a)
    (v : piLattice A ι a) :
    piLatticeQuotientTensorEquiv R A ι a' b
        ((HahnModule.latticeQuotientInclusion R (ι → R) h b).baseChange A
          ((piLatticeQuotientTensorEquiv R A ι a b).symm (Submodule.Quotient.mk v))) =
      Submodule.Quotient.mk ⟨v, piLattice_antitone h v.property⟩ := by
  apply (piLatticeQuotientEquiv A ι a' b).injective
  funext i k
  rw [piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv_inclusion, LinearEquiv.apply_symm_apply]
  simp only [piLatticeQuotientEquiv_mk]
  split_ifs with hk
  · rfl
  · exact ((mem_lattice_iff.mp (mem_piLattice_iff.mp v.property i)) _ (by omega)).symm

/-- The comparison carries the upper projection of windows to the projection of Laurent jets. -/
theorem piLatticeQuotientTensorEquiv_projection_symm_mk {b' : ℤ} (h : b ≤ b')
    (v : piLattice A ι a) :
    piLatticeQuotientTensorEquiv R A ι a b
        ((HahnModule.latticeQuotientProjection R (ι → R) a h).baseChange A
          ((piLatticeQuotientTensorEquiv R A ι a b').symm (Submodule.Quotient.mk v))) =
      Submodule.Quotient.mk v := by
  apply (piLatticeQuotientEquiv A ι a b).injective
  funext i k
  rw [piLatticeQuotientEquiv_piLatticeQuotientTensorEquiv_projection, LinearEquiv.apply_symm_apply,
    piLatticeQuotientEquiv_mk, piLatticeQuotientEquiv_mk]

variable {B : Type*} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- Scalar extension along `A → B` corresponds to the coefficientwise map of Laurent windows. -/
@[simp]
theorem piLatticeQuotientTensorEquiv_rTensor
    (y : A ⊗[R] HahnModule.latticeQuotient R (ι → R) a b) :
    piLatticeQuotientTensorEquiv R B ι a b
        ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor _ y) =
      piLatticeQuotientMap A B ι a b (piLatticeQuotientTensorEquiv R A ι a b y) := by
  apply (piLatticeQuotientEquiv B ι a b).injective
  funext i k
  rw [piLatticeQuotientEquiv_map]
  induction y using TensorProduct.inductionOn with
  | tmul x q => simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  | add y z hy hz => simp only [map_add, Pi.add_apply, hy, hz]

omit [Algebra A B] [IsScalarTower R A B] in
/-- Scalar extension along a homomorphism `φ` of `R`-algebras sends the tensor of the class of a
Laurent vector `v` to the tensor of the class of its coefficientwise image. -/
theorem rTensor_piLatticeQuotientTensorEquiv_symm_mk (φ : A →ₐ[R] B) (v : piLattice A ι a) :
    φ.toLinearMap.rTensor _
        ((piLatticeQuotientTensorEquiv R A ι a b).symm (Submodule.Quotient.mk v)) =
      (piLatticeQuotientTensorEquiv R B ι a b).symm (Submodule.Quotient.mk
        ⟨fun i ↦ HahnSeries.mapRingHom (φ : A →+* B) (v.val i),
          map_mem_piLattice v.property⟩) := by
  algebraize [(φ : A →+* B)]
  have : IsScalarTower R A B := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have h := piLatticeQuotientTensorEquiv_rTensor (B := B)
    ((piLatticeQuotientTensorEquiv R A ι a b).symm (Submodule.Quotient.mk v))
  rw [LinearEquiv.apply_symm_apply, piLatticeQuotientMap_mk] at h
  -- the algebra structure of `B` over `A` is the one defined by `φ`
  exact (LinearEquiv.eq_symm_apply _).2 h

end TauCeti.LaurentSeries

namespace TauCeti.AffineGrassmannian

/-! ### Classes of Laurent vectors in consecutive windows -/

open TauCeti.LaurentSeries

variable (R : Type*) [CommRing R] (n N : ℕ) {A : Type*} [CommRing A] [Algebra R A]

/-- For `v ∈ X ^ (-N) A⟦X⟧ⁿ`, the class of `v` in the window `[-N-1,N+1)` agrees with the
coefficientwise lift of its class in the window `[-N,N)`, modulo the submodule which `K` gives. -/
theorem mk_sub_baseChange_windowTransitionInclusion_comp_section_mk_mem_map_comap
    (K : Submodule A (A ⊗[R] HahnModule.latticeQuotient R (Fin n → R) (-(N : ℤ)) N))
    (v : piLattice A (Fin n) (-(N : ℤ))) :
    (piLatticeQuotientTensorEquiv R A (Fin n) (-((N : ℤ) + 1)) ((N : ℤ) + 1)).symm
          (Submodule.Quotient.mk ⟨v, piLattice_antitone (by omega) v.property⟩) -
        (windowTransitionInclusion R n N ∘ₗ windowTransitionSection R n N).baseChange A
          ((piLatticeQuotientTensorEquiv R A (Fin n) (-(N : ℤ)) N).symm
            (Submodule.Quotient.mk v)) ∈
      (K.comap ((windowTransitionProjection R n N).baseChange A)).map
        ((windowTransitionInclusion R n N).baseChange A) := by
  -- compare both classes with the class of `v` in the window `[-N,N+1)`
  have h := Submodule.sub_mem_map_comap
    (baseChange_windowTransitionProjection_comp_section R n N A)
    ((windowTransitionInclusion R n N).baseChange A) K
    ((piLatticeQuotientTensorEquiv R A (Fin n) (-(N : ℤ)) ((N : ℤ) + 1)).symm
      (Submodule.Quotient.mk v))
  rwa [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    (LinearEquiv.eq_symm_apply _).2 (piLatticeQuotientTensorEquiv_inclusion_symm_mk _ v),
    (LinearEquiv.eq_symm_apply _).2 (piLatticeQuotientTensorEquiv_projection_symm_mk _ v)] at h

/-- The scalar extension of the lowest coefficient of the window `[-N-1,N+1)` reads the lowest
coefficient of the corresponding Laurent jet. -/
theorem piScalarRight_baseChange_windowTransitionLowestCoeff
    (y : A ⊗[R] HahnModule.latticeQuotient R (Fin n → R) (-((N : ℤ) + 1)) ((N : ℤ) + 1))
    (i : Fin n) :
    TensorProduct.piScalarRight R A A (Fin n)
        ((windowTransitionLowestCoeff R n N).baseChange A y) i =
      piLatticeQuotientEquiv A (Fin n) _ _ (piLatticeQuotientTensorEquiv R A (Fin n) _ _ y) i
        ⟨-((N : ℤ) + 1), Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ := by
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, Pi.add_apply, hy, hz]
  | tmul x w => simp

/-- On the class of `v ∈ X ^ (-N - 1) A⟦X⟧ⁿ`, the scalar extension of the lowest coefficient is the
coefficient of `X ^ (-N - 1)` of `v`. -/
theorem baseChange_windowTransitionLowestCoeff_symm_mk
    (v : piLattice A (Fin n) (-((N : ℤ) + 1))) :
    (windowTransitionLowestCoeff R n N).baseChange A
        ((piLatticeQuotientTensorEquiv R A (Fin n) (-((N : ℤ) + 1)) ((N : ℤ) + 1)).symm
          (Submodule.Quotient.mk v)) =
      (TensorProduct.piScalarRight R A A (Fin n)).symm
        fun i ↦ (v.val i).coeff (-((N : ℤ) + 1)) := by
  rw [LinearEquiv.eq_symm_apply]
  funext k
  rw [piScalarRight_baseChange_windowTransitionLowestCoeff, LinearEquiv.apply_symm_apply,
    piLatticeQuotientEquiv_mk]

end TauCeti.AffineGrassmannian

namespace TauCeti.ProjectiveLattice

open TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
  {ι : Type*} [Finite ι] {N : ℕ}

/-- Transport of the `X`-stable submodules with finite projective quotient of the Laurent window
to the shift-stable submodules of the scalar-extended native window. -/
private def stableTensorSubmoduleEquiv :
    {W : Submodule A (boundedLatticeQuotient A ι N) //
        (∀ w ∈ W, (PowerSeries.X : A⟦X⟧) • w ∈ W) ∧
          Module.Projective A (boundedLatticeQuotient A ι N ⧸ W)} ≃
      {K : Submodule A (A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) //
        Module.Finite A ((A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) ⧸ K) ∧
        Module.Projective A ((A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) ⧸ K) ∧
        K ∈ Module.End.invtSubmodule
          ((HahnModule.latticeQuotientShift R (ι → R) (-(N : ℤ)) N).baseChange A)} where
  toFun W :=
    have := W.property.2
    have hW : (W.val.comap (piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).toLinearMap).map
        (piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).toLinearMap = W.val :=
      Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _) _
    have : Module.Projective A
        (_ ⧸ W.val.comap (piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).toLinearMap) :=
      .of_equiv (Submodule.Quotient.equiv _ _ _ hW).symm
    ⟨W.val.comap (piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).toLinearMap, inferInstance,
      inferInstance, (Module.End.mem_invtSubmodule _).mpr fun y hy ↦ by
        rw [Submodule.mem_comap, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
          piLatticeQuotientTensorEquiv_shift]
        exact W.property.1 _ hy⟩
  invFun K :=
    have := K.property.2.1
    ⟨K.val.map (piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).toLinearMap, fun w hw ↦ by
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
        refine Submodule.mem_map.mpr ⟨_, K.property.2.2 hy, ?_⟩
        exact piLatticeQuotientTensorEquiv_shift y,
      .of_equiv (Submodule.Quotient.equiv _ _ _ rfl)⟩
  left_inv W := Subtype.ext (Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _) _)
  right_inv K := Subtype.ext (Submodule.comap_map_eq_of_injective (LinearEquiv.injective _) _)

variable (R ι N) in
/-- **Bounded lattices as stable kernels of a scalar-extended window.** The lattices over `A`
bounded by `N` correspond to the submodules `K` of `A ⊗[R] latticeQuotient R (ι → R) (-N) N`
that the scalar extension of the truncated shift preserves and whose quotient is finite
projective over `A`. The kernel of `Λ` consists of the tensors whose Laurent jet lies in `Λ`
(`TauCeti.ProjectiveLattice.mem_boundedTensorEquiv_apply_iff`). -/
def boundedTensorEquiv :
    {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N} ≃
      {K : Submodule A (A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) //
        Module.Finite A ((A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) ⧸ K) ∧
        Module.Projective A ((A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) ⧸ K) ∧
        K ∈ Module.End.invtSubmodule
          ((HahnModule.latticeQuotientShift R (ι → R) (-(N : ℤ)) N).baseChange A)} :=
  (boundedEquiv A ι N).trans (stableTensorSubmoduleEquiv (R := R) A)

/-- The kernel of a bounded lattice is the inverse image of its submodule of the Laurent
window. -/
theorem coe_boundedTensorEquiv_apply
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}) :
    (boundedTensorEquiv R A ι N Λ).val =
      (boundedEquiv A ι N Λ).val.comap
        (piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).toLinearMap :=
  (rfl)

/-- A tensor lies in the kernel of a bounded lattice `Λ` exactly when its Laurent jet lies in the
image of `Λ`. -/
@[simp]
theorem mem_boundedTensorEquiv_apply_iff
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N})
    (y : A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) :
    y ∈ (boundedTensorEquiv R A ι N Λ).val ↔
      piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N y ∈
        jetSubmodule N Λ.val.toSubmodule := by
  rw [coe_boundedTensorEquiv_apply, Submodule.mem_comap, coe_boundedEquiv_apply,
    Submodule.restrictScalars_mem, LinearEquiv.coe_toLinearMap]

/-- The class of a tensor representing `v` lies in the kernel of `Λ` exactly when `v ∈ Λ`. -/
theorem symm_mk_mem_boundedTensorEquiv_apply_iff
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N})
    (v : piLattice A ι (-(N : ℤ))) :
    (piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).symm (Submodule.Quotient.mk v) ∈
        (boundedTensorEquiv R A ι N Λ).val ↔ (v : ι → A⸨X⸩) ∈ Λ.val := by
  rw [mem_boundedTensorEquiv_apply_iff, LinearEquiv.apply_symm_apply,
    mk_mem_jetSubmodule_iff (isBounded_iff.mp Λ.property).1, mem_toSubmodule]

/-- The lattice of a stable kernel `K` consists of the vectors of `X ^ (-N) A⟦X⟧^ι` whose class
corresponds to a tensor of `K`. -/
theorem mem_boundedTensorEquiv_symm_apply_iff
    (K : {K : Submodule A (A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) //
      Module.Finite A ((A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) ⧸ K) ∧
      Module.Projective A ((A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) ⧸ K) ∧
      K ∈ Module.End.invtSubmodule
        ((HahnModule.latticeQuotientShift R (ι → R) (-(N : ℤ)) N).baseChange A)})
    {v : ι → A⸨X⸩} :
    v ∈ ((boundedTensorEquiv R A ι N).symm K).val ↔
      ∃ hv : v ∈ piLattice A ι (-(N : ℤ)),
        (piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).symm
          (Submodule.Quotient.mk ⟨v, hv⟩) ∈ K.val := by
  obtain ⟨Λ, rfl⟩ := (boundedTensorEquiv R A ι N).surjective K
  rw [Equiv.symm_apply_apply]
  constructor
  · intro hv
    have hv' := (isBounded_iff.mp Λ.property).2 hv
    exact ⟨hv', (symm_mk_mem_boundedTensorEquiv_apply_iff A Λ ⟨v, hv'⟩).mpr hv⟩
  · rintro ⟨hv, h⟩
    exact (symm_mk_mem_boundedTensorEquiv_apply_iff A Λ ⟨v, hv⟩).mp h

variable (R) in
/-- **The quotient by the kernel of a bounded lattice.** The quotient of the scalar-extended window
by the kernel of a lattice `Λ` bounded by `N` is `X ^ (-N) A⟦X⟧^ι ⧸ Λ`. -/
def quotientBoundedTensorEquiv
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}) :
    ((A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) ⧸
        (boundedTensorEquiv R A ι N Λ).val) ≃ₗ[A]
      piLattice A ι (-(N : ℤ)) ⧸ Λ.val.toSubmodule.comap (piLattice A ι (-(N : ℤ))).subtype :=
  (Submodule.Quotient.equiv _ _ (piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N) <| by
      rw [coe_boundedTensorEquiv_apply, coe_boundedEquiv_apply]
      exact Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _) _).trans
    (quotientJetEquiv (isBounded_iff.mp Λ.property).1)

/-- The comparison sends the class of a tensor representing `v` to the class of `v`. -/
@[simp]
theorem quotientBoundedTensorEquiv_mk_symm_mk
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N})
    (v : piLattice A ι (-(N : ℤ))) :
    quotientBoundedTensorEquiv R A Λ (Submodule.Quotient.mk
        ((piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).symm (Submodule.Quotient.mk v))) =
      Submodule.Quotient.mk v := by
  simp [quotientBoundedTensorEquiv]

/-- The quotient of the scalar-extended window by the kernel of `Λ` has the rank of
`X ^ (-N) A⟦X⟧^ι ⧸ Λ` at every prime. -/
theorem rankAtStalk_quotient_boundedTensorEquiv
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}) :
    Module.rankAtStalk (R := A) ((A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N) ⧸
        (boundedTensorEquiv R A ι N Λ).val) =
      Module.rankAtStalk (R := A) (RelQuotient (windowLattice A ι N) Λ.val) := by
  dsimp only [RelQuotient]
  rw [Module.rankAtStalk_eq_of_equiv (quotientBoundedTensorEquiv R A Λ), toSubmodule_windowLattice]

section GrassmannianPoint

variable {A} {r : ℕ}

variable (R) in
/-- **The Grassmannian point of a bounded lattice.** A lattice `Λ` bounded by `N` for which
`X ^ (-N) A⟦X⟧^ι ⧸ Λ` has constant rank `r` over `A` defines a point over `A` of the Grassmannian of
quotients of rank `r` of the window `X ^ (-N) R⟦X⟧^ι ⧸ X ^ N R⟦X⟧^ι`, namely the kernel of `Λ`. -/
def boundedGrassmannianPoint
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N})
    (h : ∀ 𝔭, Module.rankAtStalk (R := A) (RelQuotient (windowLattice A ι N) Λ.val) 𝔭 = r) :
    G(r, A ⊗[R] HahnModule.latticeQuotient R (ι → R) (-(N : ℤ)) N; A) where
  toSubmodule := (boundedTensorEquiv R A ι N Λ).val
  finite_quotient := (boundedTensorEquiv R A ι N Λ).property.1
  projective_quotient := (boundedTensorEquiv R A ι N Λ).property.2.1
  rankAtStalk_eq 𝔭 := (congrFun (rankAtStalk_quotient_boundedTensorEquiv A Λ) 𝔭).trans (h 𝔭)

/-- The submodule of the Grassmannian point of a bounded lattice is the kernel of the lattice. -/
@[simp]
theorem toSubmodule_boundedGrassmannianPoint
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N})
    (h : ∀ 𝔭, Module.rankAtStalk (R := A) (RelQuotient (windowLattice A ι N) Λ.val) 𝔭 = r) :
    (boundedGrassmannianPoint R Λ h).toSubmodule = (boundedTensorEquiv R A ι N Λ).val :=
  (rfl)

/-- A bounded lattice is determined by its Grassmannian point. -/
@[simp]
theorem boundedGrassmannianPoint_inj
    {Λ Λ' : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}}
    {h : ∀ 𝔭, Module.rankAtStalk (R := A) (RelQuotient (windowLattice A ι N) Λ.val) 𝔭 = r}
    {h' : ∀ 𝔭, Module.rankAtStalk (R := A) (RelQuotient (windowLattice A ι N) Λ'.val) 𝔭 = r} :
    boundedGrassmannianPoint R Λ h = boundedGrassmannianPoint R Λ' h' ↔ Λ = Λ' := by
  rw [Module.Grassmannian.ext_iff, toSubmodule_boundedGrassmannianPoint,
    toSubmodule_boundedGrassmannianPoint, Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq]

end GrassmannianPoint

/-- **Multiplication by `X ^ k` on kernels.** The scalar extension of the `k`-th power of the
truncated shift carries the kernel of `Λ` into the kernel of `Λ'` exactly when `X ^ k Λ ⊆ Λ'`. For
`k = 0` this says that the kernels are ordered as the lattices. -/
theorem map_shift_pow_boundedTensorEquiv_le_iff (k : ℕ)
    {Λ Λ' : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}} :
    (boundedTensorEquiv R A ι N Λ).val.map
        ((HahnModule.latticeQuotientShift R (ι → R) (-(N : ℤ)) N ^ k).baseChange A) ≤
          (boundedTensorEquiv R A ι N Λ').val ↔
      ∀ v ∈ Λ.val, (PowerSeries.X ^ k : A⟦X⟧) • v ∈ Λ'.val := by
  set e := piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N
  have hshift (v : piLattice A ι (-(N : ℤ))) :
      (HahnModule.latticeQuotientShift R (ι → R) (-(N : ℤ)) N ^ k).baseChange A
          (e.symm (Submodule.Quotient.mk v)) =
        e.symm (Submodule.Quotient.mk ((PowerSeries.X ^ k : A⟦X⟧) • v)) := by
    rw [LinearEquiv.eq_symm_apply, LinearMap.baseChange_pow]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, piLatticeQuotientTensorEquiv_shift, ih, pow_succ',
        mul_smul]
      -- `X` acts on classes through representatives.
      rfl
  rw [Submodule.map_le_iff_le_comap]
  refine ⟨fun h v hv ↦ ?_, fun h y hy ↦ ?_⟩
  · have hv' := (isBounded_iff.mp Λ.property).2 hv
    have := h ((symm_mk_mem_boundedTensorEquiv_apply_iff A Λ ⟨v, hv'⟩).mpr hv)
    rw [Submodule.mem_comap, hshift, symm_mk_mem_boundedTensorEquiv_apply_iff] at this
    exact this
  · obtain ⟨y, rfl⟩ := e.symm.surjective y
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.mem_comap, hshift, symm_mk_mem_boundedTensorEquiv_apply_iff]
    exact h _ ((symm_mk_mem_boundedTensorEquiv_apply_iff A Λ v).mp hy)

/-- The kernels of bounded lattices are ordered as the lattices. -/
@[simp]
theorem boundedTensorEquiv_le_boundedTensorEquiv_iff
    {Λ Λ' : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}} :
    boundedTensorEquiv R A ι N Λ ≤ boundedTensorEquiv R A ι N Λ' ↔ Λ ≤ Λ' := by
  simpa only [← Subtype.coe_le_coe, pow_zero, Module.End.one_eq_id, LinearMap.baseChange_id,
    Submodule.map_id, one_smul, ← IsMemLE.le_iff_mem_imp_mem] using
      map_shift_pow_boundedTensorEquiv_le_iff (R := R) A (Λ := Λ) (Λ' := Λ') 0

/-- The isomorphism of windows carries the kernel of `Λ` onto the image of `Λ`. -/
private theorem map_boundedTensorEquiv
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}) :
    (boundedTensorEquiv R A ι N Λ).val.map
        (piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).toLinearMap =
      (jetSubmodule N Λ.val.toSubmodule).restrictScalars A := by
  rw [coe_boundedTensorEquiv_apply, coe_boundedEquiv_apply]
  exact Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _) _

omit [Finite ι] in
/-- A bounded lattice is the inverse image of its image in the window. -/
private theorem map_subtype_comap_mkQ_jetSubmodule
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}) :
    ((jetSubmodule N Λ.val.toSubmodule).comap (Submodule.mkQ _)).map
      (piLattice A ι (-(N : ℤ))).subtype = Λ.val.toSubmodule := by
  rw [← jetPreimage_eq]
  exact jetPreimage_jetSubmodule (isBounded_iff.mp Λ.property).1 (isBounded_iff.mp Λ.property).2

variable (R) in
/-- **Subquotients of the window.** For lattices `Λ` and `Λ'` bounded by `N`, the subquotient of the
scalar-extended window cut out by their kernels is `Λ ⧸ (Λ ∩ Λ')`, which is `Λ ⧸ Λ'` when
`Λ' ≤ Λ`. -/
def subquotientBoundedTensorEquiv
    (Λ Λ' : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}) :
    (boundedTensorEquiv R A ι N Λ).val.Subquotient (boundedTensorEquiv R A ι N Λ').val ≃ₗ[A]
      RelQuotient Λ.val Λ'.val :=
  (Submodule.Subquotient.congr _ (map_boundedTensorEquiv A Λ)
    (map_boundedTensorEquiv A Λ')).trans <|
    (Submodule.Quotient.restrictScalarsEquiv A
      ((jetSubmodule N Λ'.val.toSubmodule).comap (jetSubmodule N Λ.val.toSubmodule).subtype)).trans
    (((Submodule.quotientSubquotientEquiv _ _).symm.trans
      (Submodule.subquotientEquivOfEq _ _ _ _ (map_subtype_comap_mkQ_jetSubmodule A Λ')
        (map_subtype_comap_mkQ_jetSubmodule A Λ))).restrictScalars A)

/-- The comparison sends the class of a tensor representing `v ∈ Λ` to the class of `v`. -/
@[simp]
theorem subquotientBoundedTensorEquiv_mk_symm_mk
    (Λ Λ' : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N})
    (v : Λ.val.toSubmodule) :
    subquotientBoundedTensorEquiv R A Λ Λ' (Submodule.Quotient.mk
        ⟨(piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).symm
          (Submodule.Quotient.mk ⟨v, (isBounded_iff.mp Λ.property).2 v.property⟩),
          (symm_mk_mem_boundedTensorEquiv_apply_iff A Λ _).2 v.property⟩) =
      Submodule.Quotient.mk v := by
  let w : piLattice A ι (-(N : ℤ)) := ⟨v, (isBounded_iff.mp Λ.property).2 v.property⟩
  have hw : Submodule.Quotient.mk w ∈ jetSubmodule N Λ.val.toSubmodule :=
    (mk_mem_jetSubmodule_iff (isBounded_iff.mp Λ.property).1 w).2 v.property
  let x : (boundedTensorEquiv R A ι N Λ).val :=
    ⟨(piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N).symm (Submodule.Quotient.mk w),
      (symm_mk_mem_boundedTensorEquiv_apply_iff A Λ w).2 v.property⟩
  -- the four factors of `subquotientBoundedTensorEquiv`
  let e₁ := Submodule.Subquotient.congr _ (map_boundedTensorEquiv (R := R) A Λ)
    (map_boundedTensorEquiv (R := R) A Λ')
  let e₂ := Submodule.Quotient.restrictScalarsEquiv A
    ((jetSubmodule N Λ'.val.toSubmodule).comap (jetSubmodule N Λ.val.toSubmodule).subtype)
  let e₃ := (Submodule.quotientSubquotientEquiv (jetSubmodule N Λ'.val.toSubmodule)
    (jetSubmodule N Λ.val.toSubmodule)).symm
  let e₄ := Submodule.subquotientEquivOfEq _ _ _ _ (map_subtype_comap_mkQ_jetSubmodule A Λ')
    (map_subtype_comap_mkQ_jetSubmodule A Λ)
  have h₁ : e₁ (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨Submodule.Quotient.mk w, hw⟩ :=
    (Submodule.Subquotient.congr_mk _ _ _ _).trans
      (congrArg _ (Subtype.ext (LinearEquiv.apply_symm_apply _ _)))
  calc
    -- By definition the equivalence is the composite of `e₁`, `e₂` and the restriction of scalars
    -- to `A` of the composite of `e₃` and `e₄`. The target of `e₁` is the quotient by the inverse
    -- image of a submodule with scalars restricted to `A`, which is by definition the submodule
    -- with restricted scalars in the source of `e₂`.
    _ = e₄ (e₃ (e₂ (e₁ (Submodule.Quotient.mk x)))) := rfl
    _ = e₄ (e₃ (e₂ (Submodule.Quotient.mk ⟨Submodule.Quotient.mk w, hw⟩))) :=
      congrArg (fun y ↦ e₄ (e₃ (e₂ y))) h₁
    _ = e₄ (e₃ (Submodule.Quotient.mk ⟨Submodule.Quotient.mk w, hw⟩)) :=
      congrArg (fun y ↦ e₄ (e₃ y)) (Submodule.Quotient.restrictScalarsEquiv_mk ..)
    _ = e₄ (Submodule.Quotient.mk ⟨w, w, hw, rfl⟩) :=
      congrArg e₄ (Submodule.quotientSubquotientEquiv_symm_mk _ _ ⟨w, hw⟩)
    _ = Submodule.Quotient.mk v := Submodule.subquotientEquivOfEq_mk ..

/-- **Raising the pole bound.** For a lattice bounded by `N`, its kernel at the bound `N + 1` is
obtained from its kernel at `N` by taking the inverse image under the upper projection
`[-N,N+1) → [-N,N)` and then the image under the lower inclusion `[-N,N+1) → [-N-1,N+1)`. -/
theorem boundedTensorEquiv_succ
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}) :
    (boundedTensorEquiv R A ι (N + 1) ⟨Λ.val, Λ.property.mono N.le_succ⟩).val =
      ((boundedTensorEquiv R A ι N Λ).val.comap
        ((HahnModule.latticeQuotientProjection R (ι → R) (-(N : ℤ))
          (by omega : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ))).baseChange A)).map
        ((HahnModule.latticeQuotientInclusion R (ι → R)
          (by omega : -((N + 1 : ℕ) : ℤ) ≤ -N) ((N + 1 : ℕ) : ℤ)).baseChange A) := by
  have hb := isBounded_iff.mp Λ.property
  have hb' := isBounded_iff.mp (Λ.property.mono N.le_succ)
  ext y
  obtain ⟨y, rfl⟩ := (piLatticeQuotientTensorEquiv R A ι (-((N + 1 : ℕ) : ℤ))
    ((N + 1 : ℕ) : ℤ)).symm.surjective y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [symm_mk_mem_boundedTensorEquiv_apply_iff A ⟨Λ.val, Λ.property.mono N.le_succ⟩ v]
  constructor
  · -- a representative `v ∈ Λ` already lies in `X ^ (-N) A⟦X⟧^ι`
    intro hvΛ
    have hv : (v : ι → A⸨X⸩) ∈ piLattice A ι (-(N : ℤ)) := hb.2 hvΛ
    refine Submodule.mem_map.mpr ⟨(piLatticeQuotientTensorEquiv R A ι (-(N : ℤ))
      ((N + 1 : ℕ) : ℤ)).symm (Submodule.Quotient.mk ⟨v, hv⟩), ?_, ?_⟩
    · rw [Submodule.mem_comap, mem_boundedTensorEquiv_apply_iff,
        piLatticeQuotientTensorEquiv_projection_symm_mk, mk_mem_jetSubmodule_iff hb.1]
      exact hvΛ
    · apply (piLatticeQuotientTensorEquiv R A ι (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)).injective
      rw [LinearEquiv.apply_symm_apply, piLatticeQuotientTensorEquiv_inclusion_symm_mk]
  · intro hz'
    obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hz'
    obtain ⟨z, rfl⟩ := (piLatticeQuotientTensorEquiv R A ι (-(N : ℤ))
      ((N + 1 : ℕ) : ℤ)).symm.surjective z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.mem_comap, mem_boundedTensorEquiv_apply_iff,
      piLatticeQuotientTensorEquiv_projection_symm_mk, mk_mem_jetSubmodule_iff hb.1] at hz
    have h := congrArg (piLatticeQuotientTensorEquiv R A ι (-((N + 1 : ℕ) : ℤ))
      ((N + 1 : ℕ) : ℤ)) hzy
    rw [LinearEquiv.apply_symm_apply, piLatticeQuotientTensorEquiv_inclusion_symm_mk,
      Submodule.Quotient.eq] at h
    -- `v` and `w` differ by an element of `X ^ (N + 1) A⟦X⟧^ι ⊆ Λ`
    have hvw := hb'.1 h
    have := Λ.val.toSubmodule.sub_mem hz hvw
    simpa using this

section BaseChange

variable {B : Type u} [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

attribute [local instance] instAlgebraPowerSeries instAlgebraLaurentSeries
  instIsScalarTowerPowerSeriesLaurentSeries
  instIsLocalizationPowerSeriesAlgebraMapSubmonoidPowersXLaurentSeries

/-- **Naturality of the stable kernels.** The kernel of the base change of a bounded lattice
along `A → B` is the kernel of the scalar extension of the quotient of its kernel over `A`. -/
theorem boundedTensorEquiv_baseChange
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}) :
    (boundedTensorEquiv R B ι N
      ⟨Λ.val.baseChange B⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
        (.finitePow ι (.linearMap A⸨X⸩ B⸨X⸩)), Λ.property.baseChange⟩).val =
      (Module.Grassmannian.baseChangeMkQ B (boundedTensorEquiv R A ι N Λ).val).ker := by
  set eA := piLatticeQuotientTensorEquiv R A ι (-(N : ℤ)) N
  set eB := piLatticeQuotientTensorEquiv R B ι (-(N : ℤ)) N
  rw [Module.Grassmannian.ker_baseChangeMkQ]
  apply Submodule.map_injective_of_injective eB.injective
  rw [Submodule.map_span, ← Set.image_comp]
  rw [coe_boundedTensorEquiv_apply]
  rw [Submodule.map_comap_eq_of_surjective eB.surjective, boundedEquiv_baseChange]
  have himage : (eB.toLinearMap ∘ (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor _) ''
      ((boundedTensorEquiv R A ι N Λ).val : Set _) =
        piLatticeQuotientMap A B ι (-(N : ℤ)) N '' (boundedEquiv A ι N Λ).val := by
    rw [show eB.toLinearMap ∘ (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor _ =
        piLatticeQuotientMap A B ι (-(N : ℤ)) N ∘ eA from
      funext fun y ↦ piLatticeQuotientTensorEquiv_rTensor y, Set.image_comp]
    congr 1
    rw [coe_boundedTensorEquiv_apply, Submodule.comap_coe, LinearEquiv.coe_toLinearMap]
    exact Set.image_preimage_eq _ eA.surjective
  rw [himage]

variable {A} in
/-- **Base change of quotients of lattices.** For lattices `Λ' ≤ Λ` over `A` and an `A`-algebra `B`,
the rank over `B` of the quotient of their base changes is the rank over `A` of `Λ ⧸ Λ'` at the
image of the given prime. -/
theorem rankAtStalk_relQuotient_baseChange
    {Λ Λ' : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)} (h : Λ' ≤ Λ) (𝔮 : PrimeSpectrum B) :
    Module.rankAtStalk (R := B) (RelQuotient
        (Λ.baseChange B⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
          (.finitePow ι (.linearMap A⸨X⸩ B⸨X⸩)))
        (Λ'.baseChange B⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
          (.finitePow ι (.linearMap A⸨X⸩ B⸨X⸩)))) 𝔮 =
      Module.rankAtStalk (R := A) (RelQuotient Λ Λ') (𝔮.comap (algebraMap A B)) := by
  -- For the quotients of `X ^ (-N) A⟦X⟧^ι` this is base change of the quotients by the kernels.
  have key {N : ℕ} {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)} (hΛ : Λ.IsBounded N) :
      Module.rankAtStalk (R := B) (RelQuotient (windowLattice B ι N)
          (Λ.baseChange B⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
            (.finitePow ι (.linearMap A⸨X⸩ B⸨X⸩)))) 𝔮 =
        Module.rankAtStalk (R := A) (RelQuotient (windowLattice A ι N) Λ)
          (𝔮.comap (algebraMap A B)) := by
    obtain ⟨_, _, _⟩ := (boundedTensorEquiv A A ι N ⟨Λ, hΛ⟩).property
    rw [← rankAtStalk_quotient_boundedTensorEquiv (R := A) B ⟨_, hΛ.baseChange⟩,
      ← rankAtStalk_quotient_boundedTensorEquiv (R := A) A ⟨Λ, hΛ⟩,
      boundedTensorEquiv_baseChange A ⟨Λ, hΛ⟩,
      Module.Grassmannian.rankAtStalk_quotient_ker_baseChangeMkQ]
  obtain ⟨N₁, h₁⟩ := Λ.exists_isBounded
  obtain ⟨N₂, h₂⟩ := Λ'.exists_isBounded
  have hΛ := h₁.mono (le_max_left N₁ N₂)
  have hA := congrFun (rankAtStalk_relQuotient_eq_add hΛ.le_windowLattice h)
    (𝔮.comap (algebraMap A B))
  have hB := congrFun (rankAtStalk_relQuotient_eq_add
    (hΛ.baseChange (A := B)).le_windowLattice (baseChange_mono _ _ h)) 𝔮
  rw [Pi.add_apply, ← key hΛ, ← key (h₂.mono (le_max_right N₁ N₂))] at hA
  exact Nat.add_right_cancel (hB.symm.trans hA)

variable {A} in
/-- **Naturality of the Grassmannian point of a bounded lattice.** The point of the base change of a
lattice along `A → B` is the base change of its point. -/
theorem boundedGrassmannianPoint_baseChange {r : ℕ}
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N})
    (h : ∀ 𝔭, Module.rankAtStalk (R := A) (RelQuotient (windowLattice A ι N) Λ.val) 𝔭 = r) :
    boundedGrassmannianPoint R ⟨Λ.val.baseChange B⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
        (.finitePow ι (.linearMap A⸨X⸩ B⸨X⸩)), Λ.property.baseChange⟩
        (fun 𝔮 ↦ by rw [← baseChange_windowLattice (R := A),
          rankAtStalk_relQuotient_baseChange Λ.property.le_windowLattice, h]) =
      Module.Grassmannian.map (IsScalarTower.toAlgHom R A B) (boundedGrassmannianPoint R Λ h) := by
  refine Module.Grassmannian.ext ?_
  rw [toSubmodule_boundedGrassmannianPoint, boundedTensorEquiv_baseChange,
    Module.Grassmannian.map_toAlgHom_toSubmodule, toSubmodule_boundedGrassmannianPoint]

/-- Raising the pole bound commutes with base change: the scalar extension of the kernel of a
lattice at the bound `N + 1` is obtained from the scalar extension of its kernel at `N` by the
inverse image under the upper projection and the image under the lower inclusion of windows. -/
theorem ker_baseChangeMkQ_boundedTensorEquiv_succ
    (Λ : {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩) // Λ.IsBounded N}) :
    (Module.Grassmannian.baseChangeMkQ B
      (boundedTensorEquiv R A ι (N + 1) ⟨Λ.val, Λ.property.mono N.le_succ⟩).val).ker =
      ((Module.Grassmannian.baseChangeMkQ B (boundedTensorEquiv R A ι N Λ).val).ker.comap
        ((HahnModule.latticeQuotientProjection R (ι → R) (-(N : ℤ))
          (by omega : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ))).baseChange B)).map
        ((HahnModule.latticeQuotientInclusion R (ι → R)
          (by omega : -((N + 1 : ℕ) : ℤ) ≤ -N) ((N + 1 : ℕ) : ℤ)).baseChange B) := by
  rw [← boundedTensorEquiv_baseChange, ← boundedTensorEquiv_baseChange]
  exact boundedTensorEquiv_succ B ⟨_, Λ.property.baseChange⟩

end BaseChange

end TauCeti.ProjectiveLattice
