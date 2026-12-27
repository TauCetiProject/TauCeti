/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.IndexTwo
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.GroupTheory.GroupAction.Involution
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GraphAutomorphism
public import TauCeti.RepresentationTheory.ConjugateSelfDual
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.LinearAlgebra.Matrix.BilinearForm.Invariant
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose

/-!
# Parameters of unitary groups and conjugate self-dual representations

Let `E/F` be a separable quadratic extension of local fields and `N = r + 1`. The dual group of
the quasi-split unitary group `U_{E/F}(N)` is `GL_N(ℂ)`, and the nontrivial element of `Gal(E/F)`
acts on it by `θ(g) = Q (g⁻¹)ᵀ Q⁻¹`, where `Q` is the antidiagonal matrix with entries
`1, -1, 1, …`. Let `L` be the Weil group of `F`, possibly times copies of `SL₂(ℂ)`, let
`χ : L → {±1}` be the character of `E/F`, and let `L_E` be its kernel. The parameters of the unitary
group are the homomorphisms `L → GL_N(ℂ) ⋊ {±1}` that lift `χ`, or in other words the crossed
cocycles of `L` with values in `GL_N(ℂ)`, up to conjugation by `GL_N(ℂ)`.

This file describes them by restriction to `L_E`. Restriction is a bijection from the conjugacy
classes of parameters to the equivalence classes of `N`-dimensional representations of `L_E` that
are conjugate self-dual of sign `(-1)^(N-1)`, and the centralizer of a parameter in `GL_N(ℂ)` is the
group of automorphisms of its restriction that preserve a conjugate-dual form. The group `L` and the
character `χ` are arbitrary here, and no semisimplicity is needed.

The proof is explicit. Fix `s ∈ L` with `χ(s) = -1`. A crossed cocycle `c` has the bilinear form
`Φ(u, v) = uᵀ (c(s) Q)⁻¹ v`. The two identities that a crossed cocycle satisfies at `s`,

* `c(s g s⁻¹) c(s) = c(s) θ(c(g))` for `g ∈ L_E`, and
* `c(s²) = c(s) θ(c(s))`,

say that `Φ` is invariant and that `Φ(v, u) = (-1)^r Φ(u, c(s²) v)`. The sign comes from
`Qᵀ = (-1)^r Q`. Conversely `c(s)` can be recovered from `Φ`. That the class of `c` depends only on
the representation, and not on `Φ`, is the uniqueness of conjugate-dual forms, which needs an
algebraically closed field of characteristic different from two.

## Main definitions

* `TauCeti.Langlands.unitaryDualAction`: the action of `{±1}` on `GL_{r+1}(A)`.
* `TauCeti.Langlands.UnitaryCocycle`: the crossed cocycles for this action and the character `χ`.
* `TauCeti.Langlands.UnitaryCocycle.form`: the bilinear form `uᵀ (c(s) Q)⁻¹ v`.
* `TauCeti.Langlands.UnitaryCocycle.stabilizerEquivFormAut`: the centralizer of a parameter as the
  group of automorphisms that preserve the form.

## Main results

* `Representation.isConjugateDualForm_toBilin'_inv_iff`: the conditions on a conjugate-dual form in
  terms of matrices.
* `TauCeti.Langlands.UnitaryCocycle.existsUnique_kerHom_eq_and_form_eq`: a homomorphism to
  `GL_{r+1}(K)` with a conjugate-dual form of sign `(-1)^r` comes from a unique crossed cocycle.
* `TauCeti.Langlands.UnitaryCocycle.exists_kerHom_eq_iff` and
  `TauCeti.Langlands.UnitaryCocycle.exists_continuous_and_kerHom_eq_iff`: which homomorphisms are
  restrictions of crossed cocycles, and of continuous ones.
* `TauCeti.Langlands.UnitaryCocycle.exists_equiv_ofGL_kerHom` and
  `TauCeti.Langlands.UnitaryCocycle.mem_orbit_iff_nonempty_equiv`: restriction is surjective and
  injective on classes.
* `TauCeti.Langlands.UnitaryCocycle.nonempty_stabilizer_mulEquiv_formAut`: the centralizer in terms
  of any representation in the class and any form on it.

## References

* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values, and
  restriction problems*, Astérisque 346 (2012), Theorem 8.1.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*,
  Mem. Amer. Math. Soc. 235 (2015), §2.2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

open LinearMap (BilinForm)

namespace Representation

variable {A L n : Type*} [CommRing A] [Group L] [Fintype n] [DecidableEq n] {χ : L →* ℤˣ} {s : L}
  {b : ℤˣ}

/-- **Conjugate-dual forms in matrices.** The form `uᵀ C⁻¹ v` is conjugate-dual of sign `b` for a
homomorphism `ρ` to `GL_n(A)` if and only if `ρ(s g s⁻¹) C = C (ρ(g)⁻¹)ᵀ` for all `g` and
`C (C⁻¹)ᵀ = b ρ(s²)`. -/
theorem isConjugateDualForm_toBilin'_inv_iff {ρ : χ.ker →* GL n A} {C : GL n A} :
    (ofGL ρ).IsConjugateDualForm s b (Matrix.toBilin' (↑C⁻¹ : Matrix n n A)) ↔
      (∀ g, ρ (MulAut.conjNormal s g) * C = C * inverseTranspose (ρ g)) ∧
        (↑(C * inverseTranspose C) : Matrix n n A) = b • (ρ (χ.kerMulSelf s) : Matrix n n A) := by
  have hnd : (Matrix.toBilin' (↑C⁻¹ : Matrix n n A)).Nondegenerate :=
    (Matrix.Nondegenerate.of_det_mem_nonZeroDivisors
      ((Matrix.isUnit_iff_isUnit_det _).mp C⁻¹.isUnit).mem_nonZeroDivisors).toBilin'
  rw [isConjugateDualForm_iff, and_iff_right hnd]
  refine and_congr (forall_congr' fun g ↦ ?_) ?_
  · have h₁ := LinearMap.BilinForm.transpose_mul_toMatrix'_mul_eq_smul_iff
      (Matrix.toBilin' (↑C⁻¹ : Matrix n n A)) (ρ g) (ρ (MulAut.conjNormal s g)) 1
    have h₂ := transpose_mul_mul_eq_smul_iff (ρ g) C⁻¹ (ρ (MulAut.conjNormal s g)) 1
    rw [LinearMap.BilinForm.toMatrix'_toBilin', h₂] at h₁
    simpa [← Units.val_inj] using h₁.symm
  · have h (u v : n → A) : (Matrix.toBilin' (↑C⁻¹ : Matrix n n A) v u =
          b • Matrix.toBilin' (↑C⁻¹ : Matrix n n A) u (ofGL ρ (χ.kerMulSelf s) v)) ↔
        Matrix.toBilin' (↑(inverseTranspose C) : Matrix n n A) u v =
          Matrix.toBilin' (b • (↑(C⁻¹ * ρ (χ.kerMulSelf s)) : Matrix n n A)) u v := by
      refine Eq.congr ?_ ?_
      · rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', coe_inverseTranspose,
          Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
      · rcases Int.units_eq_one_or b with rfl | rfl <;>
          simp [Matrix.toBilin'_apply', Matrix.mulVec_mulVec]
    simp only [h]
    rw [← LinearMap.ext_iff₂, Matrix.toBilin'.injective.eq_iff]
    rw [Units.val_mul, Units.val_mul, ← C.isUnit.mul_right_inj (b := (inverseTranspose C).val),
      mul_smul_comm, Units.mul_inv_cancel_left]

end Representation

namespace TauCeti.Langlands

open Representation

variable {A L : Type*} [CommRing A] [Group L] {χ : L →* ℤˣ} {r : ℕ} {s : L}

/-- The action of `{±1}` on `GL_{r+1}(A)` in which `-1` acts by `g ↦ Q (g⁻¹)ᵀ Q⁻¹`, where `Q` is
the antidiagonal matrix with entries `1, -1, 1, …`. This is the action of the Galois group of a
quadratic extension `E/F` on the dual group of the quasi-split unitary group in `r + 1`
variables. -/
def unitaryDualAction (r : ℕ) (A : Type*) [CommRing A] : ℤˣ →* MulAut (GL (Fin (r + 1)) A) :=
  intUnitsHomOfMulSelfEqOne (typeAGraphAutomorphism r A) (typeAGraphAutomorphism_mul_self r)

@[simp]
theorem unitaryDualAction_neg_one : unitaryDualAction r A (-1) = typeAGraphAutomorphism r A :=
  intUnitsHomOfMulSelfEqOne_neg_one ..

/-- The crossed cocycles of `L` with values in `GL_{r+1}(A)` for the action
`TauCeti.Langlands.unitaryDualAction` and the quadratic character `χ`. By
`TauCeti.CrossedCocycle.semidirectHomEquiv` they are the homomorphisms from `L` to
`GL_{r+1}(A) ⋊ {±1}` that lift `χ`. -/
abbrev UnitaryCocycle (r : ℕ) (A : Type*) [CommRing A] (χ : L →* ℤˣ) : Type _ :=
  CrossedCocycle ((unitaryDualAction r A).comp χ)

private theorem exists_eq_neg_one (hχ : χ ≠ 1) : ∃ s, χ s = -1 :=
  (DFunLike.ne_iff.mp hχ).imp fun _ ↦ Int.units_ne_iff_eq_neg.mp

namespace UnitaryCocycle

/-- The bilinear form `uᵀ (c(s) Q)⁻¹ v` attached to a crossed cocycle `c` and an element `s`. -/
def form (c : UnitaryCocycle r A χ) (s : L) : BilinForm A (Fin (r + 1) → A) :=
  Matrix.toBilin' (↑(c s * typeAGraphConjugator r A)⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) A)

theorem form_apply (c : UnitaryCocycle r A χ) (s : L) (u v : Fin (r + 1) → A) :
    c.form s u v = u ⬝ᵥ
      ((↑(c s * typeAGraphConjugator r A)⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) A) *ᵥ v) :=
  Matrix.toBilin'_apply' ..

private theorem mul_eq_mul_iff (x y h : GL (Fin (r + 1)) A) :
    x * (h * typeAGraphConjugator r A) = h * typeAGraphConjugator r A * inverseTranspose y ↔
      x * h = h * unitaryDualAction r A (-1) y := by
  rw [unitaryDualAction_neg_one, typeAGraphAutomorphism_apply, ← mul_assoc,
    ← eq_mul_inv_iff_mul_eq]
  simp only [mul_assoc]

private theorem coe_eq_smul_iff (x h : GL (Fin (r + 1)) A) :
    (↑(h * typeAGraphConjugator r A * inverseTranspose (h * typeAGraphConjugator r A)) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) A) = (-1 : ℤˣ) ^ r • (x : Matrix _ _ A) ↔
      x = h * unitaryDualAction r A (-1) h := by
  have key : h * typeAGraphConjugator r A * inverseTranspose (h * typeAGraphConjugator r A) =
      h * unitaryDualAction r A (-1) h * scalar (Fin (r + 1)) ((-1 : Aˣ) ^ r) := by
    rw [unitaryDualAction_neg_one, typeAGraphAutomorphism_apply, map_mul,
      inverseTranspose_typeAGraphConjugator, ← typeAGraphConjugator_mul_self]
    group
  have hsmul (y : GL (Fin (r + 1)) A) :
      (-1 : ℤˣ) ^ r • (y : Matrix (Fin (r + 1)) (Fin (r + 1)) A) =
        ↑(y * scalar (Fin (r + 1)) ((-1 : Aˣ) ^ r)) := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul A, Units.val_mul, coe_scalar,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one]
    simp
  rw [key, hsmul, Units.val_inj, mul_left_inj, eq_comm]

/-- **The form of a crossed cocycle is conjugate-dual** of sign `(-1)^r` for the restriction of the
crossed cocycle to the kernel of `χ`. -/
theorem isConjugateDualForm_form (hs : χ s = -1) (c : UnitaryCocycle r A χ) :
    (ofGL c.kerHom).IsConjugateDualForm s ((-1) ^ r) (c.form s) :=
  isConjugateDualForm_toBilin'_inv_iff.mpr
    ⟨fun g ↦ (mul_eq_mul_iff _ _ _).mpr (c.kerHom_conjNormal_mul hs g),
      (coe_eq_smul_iff _ _).mpr (by simpa using c.apply_mul_self hs)⟩

/-- The restriction of a crossed cocycle to the kernel of `χ` is conjugate self-dual of sign
`(-1)^r`. -/
theorem isConjugateSelfDual_ofGL_kerHom (hs : χ s = -1) (c : UnitaryCocycle r A χ) :
    (ofGL c.kerHom).IsConjugateSelfDual ((-1) ^ r) :=
  (isConjugateSelfDual_iff_exists hs).mpr ⟨_, c.isConjugateDualForm_form hs⟩

/-- The restriction to the kernel of `χ` and the form determine a crossed cocycle. -/
theorem ext_of_form_eq (hs : χ s = -1) {c c' : UnitaryCocycle r A χ} (hker : c.kerHom = c'.kerHom)
    (h : c.form s = c'.form s) : c = c' :=
  CrossedCocycle.ext_of_kerHom_eq hs hker <| mul_right_cancel <| inv_injective <|
    Units.ext <| Matrix.toBilin'.injective h

/-- Gauge by `h` transports the form along `h`. -/
@[simp]
theorem form_smul_mulVec (h : GL (Fin (r + 1)) A) (hs : χ s = -1) (c : UnitaryCocycle r A χ)
    (u v : Fin (r + 1) → A) :
    form (h • c) s ((h : Matrix _ _ A) *ᵥ u) ((h : Matrix _ _ A) *ᵥ v) = c.form s u v := by
  have hC : (h • c) s * typeAGraphConjugator r A =
      h * (c s * typeAGraphConjugator r A) * (inverseTranspose h)⁻¹ := by
    rw [CrossedCocycle.smul_apply, MonoidHom.comp_apply, hs, unitaryDualAction_neg_one,
      typeAGraphAutomorphism_apply]
    group
  rw [form, hC, form, ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply,
    ← LinearMap.BilinForm.comp_apply, Matrix.toBilin'_comp, ← coe_inv_inverseTranspose,
    ← Units.val_mul, ← Units.val_mul]
  congr 4
  group

/-- Gauge by `h` conjugates the restriction to the kernel of `χ`, and so `v ↦ h v` is an equivalence
from the representation of `c` to the representation of `h • c`. -/
def equivSMul (h : GL (Fin (r + 1)) A) (c : UnitaryCocycle r A χ) :
    (ofGL c.kerHom).Equiv (ofGL (CrossedCocycle.kerHom (h • c))) :=
  ofGLEquivOfConj h (c.kerHom_smul_apply h)

@[simp]
theorem equivSMul_apply (h : GL (Fin (r + 1)) A) (c : UnitaryCocycle r A χ)
    (v : Fin (r + 1) → A) : c.equivSMul h v = (h : Matrix _ _ A) *ᵥ v :=
  ofGLEquivOfConj_apply ..

/-- A matrix `h` fixes the crossed cocycle `c` under gauge exactly when it commutes with the
restriction of `c` to the kernel of `χ` and preserves the form of `c`. -/
theorem smul_eq_self_iff (hs : χ s = -1) (c : UnitaryCocycle r A χ) (h : GL (Fin (r + 1)) A) :
    h • c = c ↔ (∀ g, h * c.kerHom g = c.kerHom g * h) ∧
      ∀ u v, c.form s ((h : Matrix _ _ A) *ᵥ u) ((h : Matrix _ _ A) *ᵥ v) = c.form s u v := by
  constructor
  · intro hc
    refine ⟨fun g ↦ ?_, fun u v ↦ ?_⟩
    · have := c.kerHom_smul_apply h g
      rwa [hc, eq_mul_inv_iff_mul_eq, eq_comm] at this
    · simpa only [hc] using form_smul_mulVec h hs c u v
  · rintro ⟨h₁, h₂⟩
    refine ext_of_form_eq hs (MonoidHom.ext fun g ↦ ?_) (LinearMap.ext₂ fun u v ↦ ?_)
    · rw [CrossedCocycle.kerHom_smul_apply, h₁, mul_inv_cancel_right]
    · have hh (w : Fin (r + 1) → A) :
          (h : Matrix _ _ A) *ᵥ ((↑h⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) A) *ᵥ w) = w := by
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      rw [← hh u, ← hh v, form_smul_mulVec h hs, h₂]

/-- **The centralizer of a unitary parameter.** The stabilizer of a crossed cocycle under gauge is
the group of automorphisms of its restriction to the kernel of `χ` that preserve the form. By
`TauCeti.CrossedCocycle.stabilizer_eq_comap_centralizer_range` the stabilizer is the centralizer in
`GL_{r+1}(A)` of the parameter. -/
def stabilizerEquivFormAut (hs : χ s = -1) (c : UnitaryCocycle r A χ) :
    MulAction.stabilizer (GL (Fin (r + 1)) A) c ≃* (ofGL c.kerHom).formAut (c.form s) :=
  TauCeti.Subgroup.congrOfMapEq
    (toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv A (Fin (r + 1) → A))) <| by
    set e := toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv A (Fin (r + 1) → A))
    have he (h : GL (Fin (r + 1)) A) (v : Fin (r + 1) → A) : e h v = (h : Matrix _ _ A) *ᵥ v :=
      (rfl)
    have hmem (h : GL (Fin (r + 1)) A) :
        h ∈ MulAction.stabilizer (GL (Fin (r + 1)) A) c ↔
          e h ∈ (ofGL c.kerHom).formAut (c.form s) := by
      rw [MulAction.mem_stabilizer_iff, c.smul_eq_self_iff hs, mem_formAut_iff]
      refine and_congr_left' (forall_congr' fun g ↦ ?_)
      rw [← Units.val_inj, ← Matrix.mulVecLin_injective.eq_iff, LinearMap.ext_iff]
      simp [he, Matrix.mulVec_mulVec]
    ext x
    obtain ⟨h, rfl⟩ := e.surjective x
    rw [← hmem]
    exact Subgroup.mem_map_equiv.trans (by rw [e.symm_apply_apply])

@[simp]
theorem coe_stabilizerEquivFormAut_apply (hs : χ s = -1) (c : UnitaryCocycle r A χ)
    (h : MulAction.stabilizer (GL (Fin (r + 1)) A) c) (v : Fin (r + 1) → A) :
    (c.stabilizerEquivFormAut hs h : (Fin (r + 1) → A) ≃ₗ[A] (Fin (r + 1) → A)) v =
      ((h : GL (Fin (r + 1)) A) : Matrix _ _ A) *ᵥ v := by
  rw [stabilizerEquivFormAut, TauCeti.Subgroup.coe_congrOfMapEq_apply]
  exact Matrix.mulVecLin_apply _ v

section Field

variable {K : Type*} [Field K]

/-- **Reconstruction of a crossed cocycle.** Let `ρ` be a homomorphism from the kernel of `χ` to
`GL_{r+1}(K)`. A conjugate-dual form of sign `(-1)^r` for `ρ` is the form of a unique crossed
cocycle with restriction `ρ`. -/
theorem existsUnique_kerHom_eq_and_form_eq (hs : χ s = -1) {ρ : χ.ker →* GL (Fin (r + 1)) K}
    {Φ : BilinForm K (Fin (r + 1) → K)} (h : (ofGL ρ).IsConjugateDualForm s ((-1) ^ r) Φ) :
    ∃! c : UnitaryCocycle r K χ, c.kerHom = ρ ∧ c.form s = Φ := by
  -- Write the form as `uᵀ C⁻¹ v`.
  obtain ⟨C, rfl⟩ : ∃ C : GL (Fin (r + 1)) K,
      Matrix.toBilin' (↑C⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) K) = Φ := by
    have hdet : (LinearMap.BilinForm.toMatrix' Φ).det ≠ 0 := by
      rw [← LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero, Matrix.toBilin'_toMatrix']
      exact h.nondegenerate
    exact ⟨(mkOfDetNeZero _ hdet)⁻¹, by rw [inv_inv]; exact Matrix.toBilin'_toMatrix' Φ⟩
  obtain ⟨a, rfl⟩ : ∃ a, C = a * typeAGraphConjugator r K := ⟨_, (inv_mul_cancel_right C _).symm⟩
  obtain ⟨h₁, h₂⟩ := isConjugateDualForm_toBilin'_inv_iff.mp h
  let c : UnitaryCocycle r K χ := CrossedCocycle.ofKerHom hs ρ a
    (fun g ↦ (mul_eq_mul_iff _ _ _).mp (h₁ g)) fun g hg ↦ (coe_eq_smul_iff _ _).mp <| by
      rwa [Subtype.ext (hg.trans (χ.coe_kerMulSelf s).symm)]
  have hc : c.kerHom = ρ := CrossedCocycle.kerHom_ofKerHom ..
  have hc' : c.form s = Matrix.toBilin' (↑(a * typeAGraphConjugator r K)⁻¹ : Matrix _ _ K) := by
    rw [form, CrossedCocycle.ofKerHom_apply_self]
  exact ⟨c, ⟨hc, hc'⟩, fun c' hc'' ↦
    ext_of_form_eq hs (hc''.1.trans hc.symm) (hc''.2.trans hc'.symm)⟩

/-- **Restrictions of unitary parameters.** A homomorphism from the kernel of `χ` to `GL_{r+1}(K)`
is the restriction of a crossed cocycle exactly when it is conjugate self-dual of sign `(-1)^r`. -/
theorem exists_kerHom_eq_iff (hχ : χ ≠ 1) {ρ : χ.ker →* GL (Fin (r + 1)) K} :
    (∃ c : UnitaryCocycle r K χ, c.kerHom = ρ) ↔ (ofGL ρ).IsConjugateSelfDual ((-1) ^ r) := by
  obtain ⟨s, hs⟩ := exists_eq_neg_one hχ
  refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ c.isConjugateSelfDual_ofGL_kerHom hs, fun h ↦ ?_⟩
  obtain ⟨Φ, hΦ⟩ := (isConjugateSelfDual_iff_exists hs).mp h
  obtain ⟨c, hc, -⟩ := existsUnique_kerHom_eq_and_form_eq hs hΦ
  exact ⟨c, hc.1⟩

/-- **Continuous parameters.** If the kernel of `χ` is open, a homomorphism from it to `GL_{r+1}(K)`
is the restriction of a continuous crossed cocycle exactly when it is continuous and conjugate
self-dual of sign `(-1)^r`. -/
theorem exists_continuous_and_kerHom_eq_iff [TopologicalSpace K] [IsTopologicalRing K]
    [TopologicalSpace L] [SeparatelyContinuousMul L] (hχ : χ ≠ 1)
    (hopen : IsOpen (χ.ker : Set L)) {ρ : χ.ker →* GL (Fin (r + 1)) K} :
    (∃ c : UnitaryCocycle r K χ, Continuous c ∧ c.kerHom = ρ) ↔
      Continuous ρ ∧ (ofGL ρ).IsConjugateSelfDual ((-1) ^ r) := by
  rw [← exists_kerHom_eq_iff hχ]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(CrossedCocycle.continuous_kerHom_iff hopen).mpr hc, c, rfl⟩
  · rintro ⟨hρ, c, rfl⟩
    exact ⟨c, (CrossedCocycle.continuous_kerHom_iff hopen).mp hρ, rfl⟩

/-- Every conjugate self-dual representation of dimension `r + 1` and sign `(-1)^r` is equivalent to
the restriction of a crossed cocycle. -/
theorem exists_equiv_ofGL_kerHom (hχ : χ ≠ 1) {V : Type*} [AddCommGroup V] [Module K V]
    (hV : Module.finrank K V = r + 1) {σ : Representation K χ.ker V}
    (hσ : σ.IsConjugateSelfDual ((-1) ^ r)) :
    ∃ c : UnitaryCocycle r K χ, Nonempty (σ.Equiv (ofGL c.kerHom)) := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  obtain ⟨ρ, ⟨e⟩⟩ := exists_equiv_ofGL (Module.finBasisOfFinrankEq K V hV) σ
  obtain ⟨c, rfl⟩ := (exists_kerHom_eq_iff hχ).mpr (hσ.congr e)
  exact ⟨c, ⟨e⟩⟩

variable [IsAlgClosed K]

/-- **Unitary parameters are determined by their restrictions.** Over an algebraically closed field
of characteristic different from two, two crossed cocycles are gauge equivalent exactly when their
restrictions to the kernel of `χ` are equivalent representations. -/
theorem mem_orbit_iff_nonempty_equiv (hχ : χ ≠ 1) (h2 : (2 : K) ≠ 0)
    {c c' : UnitaryCocycle r K χ} :
    c' ∈ MulAction.orbit (GL (Fin (r + 1)) K) c ↔
      Nonempty ((ofGL c.kerHom).Equiv (ofGL c'.kerHom)) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨c.equivSMul h⟩
  rintro ⟨e⟩
  obtain ⟨s, hs⟩ := exists_eq_neg_one hχ
  -- After gauge by the matrix of `e` the restrictions are equal.
  obtain ⟨P, hP, -⟩ := e.exists_mulVec_eq
  have hker : CrossedCocycle.kerHom (P • c) = c'.kerHom :=
    MonoidHom.ext fun g ↦ (c.kerHom_smul_apply P g).trans (hP g).symm
  -- The two forms on this representation differ by an automorphism `Q`.
  obtain ⟨e', he'⟩ := (hker ▸ isConjugateDualForm_form hs (P • c)).exists_equiv_forall_apply_eq h2
    (c'.isConjugateDualForm_form hs)
  obtain ⟨Q, hQ, hQ'⟩ := e'.exists_mulVec_eq
  suffices h : Q⁻¹ • P • c = c' from ⟨Q⁻¹ * P, (mul_smul ..).trans h⟩
  refine ext_of_form_eq hs (MonoidHom.ext fun g ↦ ?_) (LinearMap.ext₂ fun u v ↦ ?_)
  · rw [CrossedCocycle.kerHom_smul_apply, hker, inv_inv, mul_assoc,
      eq_mul_inv_iff_mul_eq.mp (hQ g), inv_mul_cancel_left]
  · have hh (w : Fin (r + 1) → K) :
        (↑Q⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) K) *ᵥ ((Q : Matrix _ _ K) *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [he', hQ', hQ', ← form_smul_mulVec Q⁻¹ hs (P • c), hh, hh]

/-- **The centralizer in terms of the representation.** Let `σ` be a representation of the kernel of
`χ` equivalent to the restriction of a crossed cocycle `c`, and let `Φ` be any conjugate-dual form
of sign `(-1)^r` on `σ`. Then the stabilizer of `c` under gauge is isomorphic to the group of
automorphisms of `σ` that preserve `Φ`. -/
theorem nonempty_stabilizer_mulEquiv_formAut (hs : χ s = -1) (h2 : (2 : K) ≠ 0)
    (c : UnitaryCocycle r K χ) {V : Type*} [AddCommGroup V] [Module K V]
    {σ : Representation K χ.ker V} (e : σ.Equiv (ofGL c.kerHom)) {Φ : BilinForm K V}
    (hΦ : σ.IsConjugateDualForm s ((-1) ^ r) Φ) :
    Nonempty (MulAction.stabilizer (GL (Fin (r + 1)) K) c ≃* σ.formAut Φ) := by
  obtain ⟨f⟩ := (hΦ.congr e).nonempty_formAut_mulEquiv h2 (c.isConjugateDualForm_form hs)
  exact ⟨((c.stabilizerEquivFormAut hs).trans f).trans
    (formAutCongr e fun u v ↦ by
      simp only [LinearMap.BilinForm.congr_apply, Equiv.coe_symm,
        Representation.Equiv.symm_apply_apply]).symm⟩

end Field

end UnitaryCocycle

end TauCeti.Langlands
