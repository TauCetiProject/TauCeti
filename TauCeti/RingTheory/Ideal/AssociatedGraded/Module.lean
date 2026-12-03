/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.GradedModule
public import TauCeti.RingTheory.Ideal.AssociatedGraded

/-!
# The associated graded module of an ideal-adic filtration

For an ideal `I` of a commutative ring `R` and an `R`-module `M`, this file constructs the
associated graded module `gr_I(M) = ⨁ n, I ^ n M ⧸ I ^ (n + 1) M` on its native direct-sum carrier,
using `↥(I ^ n • ⊤) ⧸ (I • ⊤)` for the degree-`n` piece so that it agrees definitionally with the
quotient pieces appearing in `Ideal.adicGradedLengthSeries`.

The action of the class of `r ∈ I ^ m` in `gr_I(R)` on the class of `x ∈ I ^ n M` in `gr_I(M)` is
the class of `r • x` in degree `m + n`. This makes `gr_I(M)` a graded module over the associated
graded ring `gr_I(R)`, compatibly with the scalar action of `R`. Moreover, `gr_I(M)` is generated
as a `gr_I(R)`-module by its degree-zero piece `M ⧸ I M`; in particular, whenever `M ⧸ I M` is a
finite `R`-module (for instance when `M` is finite over `R` or when `M ⧸ I M` has finite length),
`gr_I(M)` is finitely generated over `gr_I(R)`.

## Main definitions

* `Ideal.GradedModulePiece I M n`: the degree-`n` piece `I ^ n M ⧸ I (I ^ n M)`.
* `Ideal.filteredSMul I M i j`: the bilinear scalar multiplication
  `I ^ i × I ^ j M → I ^ (i + j) M` on the unquotiented filtration steps.
* `Ideal.AssociatedGradedModule I M`: the direct sum `⨁ n, I.GradedModulePiece M n`, equipped
  with its `I.AssociatedGraded`-module structure.
* `Ideal.AssociatedGradedModule.mk I M n`: the `R`-linear map sending `x ∈ I ^ n M` to its class in
  degree `n`.
* `Ideal.AssociatedGradedModule.pieceZeroEquiv` and `Ideal.AssociatedGradedModule.pieceEquiv`:
  canonical equivalences identifying degree `0` with `M ⧸ I M` and degree `n` with
  `I ^ n M ⧸ I ^ (n + 1) M`.

## Main results

* `Ideal.gradedModulePiece_mk_eq_zero_iff`: the class of `x ∈ I ^ n M` vanishes iff
  `x ∈ I ^ (n + 1) M`.
* `Ideal.AssociatedGradedModule.mk_smul_mk`: the action rule `[r]_m • [x]_n = [r • x]_(m + n)`.
* `Ideal.AssociatedGradedModule.span_image_of_eq_top`: a degree-zero spanning family generates
  `gr_I(M)` over `gr_I(R)`.
* `Ideal.AssociatedGradedModule.moduleFinite_of_finite_quotient`: if `M ⧸ I M` is a finite
  `R`-module, then `gr_I(M)` is finitely generated over `gr_I(R)`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 10.
* The Stacks Project, [Tag 00K1](https://stacks.math.columbia.edu/tag/00K1).

## Implementation notes

The graded scalar action and module axioms closely follow
`TauCeti.RingTheory.Ideal.AssociatedGraded`, adapting the construction of `Ideal.gradedMul` and its
quotient (`gradedPreMul_ker_left`, `gradedPreMul_ker_right`) and coherence (`gradedOne_mul`,
`gradedMul_assoc`, `gradedAlgebraMap₀_mul`) proofs to modules.
-/

public section

open scoped DirectSum

universe u v

namespace Ideal

variable {R : Type u} [CommRing R] (I : Ideal R)
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- The degree-`n` piece `I ^ n M ⧸ I (I ^ n M)` (isomorphic to `I ^ n M ⧸ I ^ (n + 1) M`) of the
associated graded module of `M` with respect to `I`. -/
abbrev GradedModulePiece (n : ℕ) : Type v :=
  ↥(I ^ n • (⊤ : Submodule R M)) ⧸
    (I • (⊤ : Submodule R ↥(I ^ n • (⊤ : Submodule R M))))

/-- The associated graded module `⨁ n, I ^ n M ⧸ I (I ^ n M)` of `M` with respect to `I`. -/
abbrev AssociatedGradedModule : Type v :=
  ⨁ n : ℕ, I.GradedModulePiece M n

variable {I M}

/-- The class of `x ∈ I ^ n • ⊤` in the degree-`n` piece vanishes iff `x ∈ I ^ (n + 1) • ⊤`. -/
theorem gradedModulePiece_mk_eq_zero_iff {n : ℕ} (x : ↥(I ^ n • (⊤ : Submodule R M))) :
    (Submodule.Quotient.mk x : I.GradedModulePiece M n) = 0 ↔
      (x : M) ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff, pow_succ', Submodule.mul_smul]

variable (I M) in
/-- The bilinear scalar multiplication `I ^ i × I ^ j M → I ^ (i + j) M` induced by the
`R`-action on `M`. -/
noncomputable def filteredSMul (i j : ℕ) :
    ↥(I ^ i) →ₗ[R] ↥(I ^ j • (⊤ : Submodule R M)) →ₗ[R]
      ↥(I ^ (i + j) • (⊤ : Submodule R M)) :=
  ((LinearMap.lsmul R M).domRestrict₁₂ (I ^ i)
      (I ^ j • (⊤ : Submodule R M))).codRestrict₂
    (I ^ (i + j) • (⊤ : Submodule R M)).subtype (Submodule.injective_subtype _)
    fun r x ↦ by
      rw [Submodule.range_subtype, LinearMap.domRestrict₁₂_apply, LinearMap.lsmul_apply,
        pow_add, Submodule.mul_smul]
      exact Submodule.smul_mem_smul r.property x.property

/-- On elements, `filteredSMul` is the `R`-scalar action on `M`. -/
@[simp]
theorem filteredSMul_apply (i j : ℕ) (r : ↥(I ^ i)) (x : ↥(I ^ j • (⊤ : Submodule R M))) :
    ((filteredSMul I M i j r x : ↥(I ^ (i + j) • (⊤ : Submodule R M))) : M) =
      (r : R) • (x : M) := by
  rw [← Submodule.subtype_apply, filteredSMul, LinearMap.codRestrict₂_apply]
  rfl

private noncomputable def gradedPreSMul (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    (i j : ℕ) :
    ↥(I ^ i) →ₗ[R] ↥(I ^ j • (⊤ : Submodule R M)) →ₗ[R] I.GradedModulePiece M (i + j) :=
  (filteredSMul I M i j).compr₂ (Submodule.mkQ _)

private theorem gradedPreSMul_apply (i j : ℕ) (r : ↥(I ^ i))
    (x : ↥(I ^ j • (⊤ : Submodule R M))) :
    gradedPreSMul I M i j r x =
      Submodule.Quotient.mk (⟨(r : R) • (x : M), by
        rw [pow_add, Submodule.mul_smul]
        exact Submodule.smul_mem_smul r.property x.property⟩ :
          ↥(I ^ (i + j) • (⊤ : Submodule R M))) :=
  congrArg Submodule.Quotient.mk (Subtype.ext (filteredSMul_apply i j r x))

private theorem gradedPreSMul_ker_left (i j : ℕ) :
    Submodule.comap (I ^ i).subtype (I ^ (i + 1)) ≤ (gradedPreSMul I M i j).ker := by
  intro r hr
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hr
  rw [LinearMap.mem_ker]
  ext x
  rw [gradedPreSMul_apply, LinearMap.zero_apply, gradedModulePiece_mk_eq_zero_iff]
  have h := Submodule.smul_mem_smul hr x.property
  rwa [← Submodule.mul_smul, ← pow_add, Nat.add_right_comm] at h

private theorem gradedPreSMul_ker_right (i j : ℕ) :
    (I • (⊤ : Submodule R ↥(I ^ j • (⊤ : Submodule R M)))) ≤
      (gradedPreSMul I M i j).flip.ker := by
  intro x hx
  rw [Submodule.mem_smul_top_iff, ← Submodule.mul_smul, ← pow_succ'] at hx
  rw [LinearMap.mem_ker]
  ext r
  rw [LinearMap.flip_apply, gradedPreSMul_apply, LinearMap.zero_apply,
    gradedModulePiece_mk_eq_zero_iff]
  have h := Submodule.smul_mem_smul r.property hx
  rwa [← Submodule.mul_smul, ← pow_add, ← Nat.add_assoc] at h

variable (I M) in
/-- The homogeneous scalar action
`(I ^ i ⧸ I ^ (i + 1)) × (I ^ j M ⧸ I ^ (j + 1) M) → I ^ (i + j) M ⧸ I ^ (i + j + 1) M`
induced by the `R`-module structure on `M`. -/
noncomputable def gradedSMul (i j : ℕ) :
    I.GradedPiece i →ₗ[R] I.GradedModulePiece M j →ₗ[R] I.GradedModulePiece M (i + j) :=
  (gradedPreSMul I M i j).liftQ₂ _ _ (gradedPreSMul_ker_left i j) (gradedPreSMul_ker_right i j)

/-- On representatives, the homogeneous scalar action is induced by the `R`-action on `M`. -/
@[simp]
theorem gradedSMul_mk (i j : ℕ) (r : ↥(I ^ i)) (x : ↥(I ^ j • (⊤ : Submodule R M))) :
    gradedSMul I M i j (Submodule.Quotient.mk r) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨(r : R) • (x : M), by
        rw [pow_add, Submodule.mul_smul]
        exact Submodule.smul_mem_smul r.property x.property⟩ :
          ↥(I ^ (i + j) • (⊤ : Submodule R M))) := by
  rw [gradedSMul, LinearMap.liftQ₂_mk, gradedPreSMul_apply]

private theorem gradedModulePiece_cast_mk {i j : ℕ} (h : i = j)
    (x : ↥(I ^ i • (⊤ : Submodule R M))) :
    cast (congrArg (I.GradedModulePiece M) h) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨(x : M), h ▸ x.property⟩ : ↥(I ^ j • (⊤ : Submodule R M))) := by
  subst j
  rfl

private theorem gradedSMul_mk_eq_cast {i j k : ℕ} (h : i + j = k) (r : ↥(I ^ i))
    (x : ↥(I ^ j • (⊤ : Submodule R M))) (z : ↥(I ^ k • (⊤ : Submodule R M)))
    (hz : (r : R) • (x : M) = z) :
    cast (congrArg (I.GradedModulePiece M) h)
        (gradedSMul I M i j (Submodule.Quotient.mk r) (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk z := by
  rw [gradedSMul_mk, gradedModulePiece_cast_mk h]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hz)

private theorem gradedSMul_mk_eq_cast_rev {i j k : ℕ} (h : k = i + j) (r : ↥(I ^ i))
    (x : ↥(I ^ j • (⊤ : Submodule R M))) (z : ↥(I ^ k • (⊤ : Submodule R M)))
    (hz : (r : R) • (x : M) = z) :
    gradedSMul I M i j (Submodule.Quotient.mk r) (Submodule.Quotient.mk x) =
      cast (congrArg (I.GradedModulePiece M) h) (Submodule.Quotient.mk z) := by
  subst k
  exact gradedSMul_mk_eq_cast rfl r x z hz

private theorem gradedOne_smul (k : ℕ) (x : I.GradedModulePiece M k) :
    gradedSMul I M 0 k (gradedOne I) x =
      cast (congrArg (I.GradedModulePiece M) (Nat.zero_add k).symm) x := by
  rw [← gradedAlgebraMap₀_one, gradedAlgebraMap₀_apply]
  induction x using Submodule.Quotient.induction_on with | _ x =>
  exact gradedSMul_mk_eq_cast_rev (Nat.zero_add k).symm ⟨1, I.mem_pow_zero 1⟩ x x
    (one_smul R (x : M))

private theorem gradedMul_smul (i j k : ℕ) (r : I.GradedPiece i) (s : I.GradedPiece j)
    (x : I.GradedModulePiece M k) :
    cast (congrArg (I.GradedModulePiece M) (Nat.add_assoc i j k))
        (gradedSMul I M (i + j) k (gradedMul I i j r s) x) =
      gradedSMul I M i (j + k) r (gradedSMul I M j k s x) := by
  induction r using Submodule.Quotient.induction_on with | _ r =>
  induction s using Submodule.Quotient.induction_on with | _ s =>
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [gradedMul_mk, gradedSMul_mk j k s x]
  conv_rhs => rw [gradedSMul_mk]
  exact gradedSMul_mk_eq_cast (Nat.add_assoc i j k) _ x _ (mul_smul (r : R) (s : R) (x : M))

private theorem gradedAlgebraMap₀_smul (r : R) (k : ℕ) (x : I.GradedModulePiece M k) :
    cast (congrArg (I.GradedModulePiece M) (Nat.zero_add k))
        (gradedSMul I M 0 k (gradedAlgebraMap₀ I r) x) = r • x := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [gradedAlgebraMap₀_apply, ← Submodule.Quotient.mk_smul]
  exact gradedSMul_mk_eq_cast (Nat.zero_add k) _ x _ rfl

/-- Homogeneous scalar multiplication supplies the `GSMul` structure on the pieces. -/
noncomputable instance gradedGSMul : GradedMonoid.GSMul I.GradedPiece (I.GradedModulePiece M) where
  smul {i j} r x := gradedSMul I M i j r x

/-- The graded scalar action is `gradedSMul`. -/
@[simp]
theorem gradedGSMul_smul {i j : ℕ} (r : I.GradedPiece i) (x : I.GradedModulePiece M j) :
    GradedMonoid.GSMul.smul r x = gradedSMul I M i j r x :=
  rfl

/-- The homogeneous scalar multiplication makes `I.GradedModulePiece M` a graded module over
`I.GradedPiece`. -/
noncomputable instance gradedGmodule :
    DirectSum.Gmodule I.GradedPiece (I.GradedModulePiece M) where
  one_smul := fun ⟨k, x⟩ ↦ by
    apply Sigma.ext (Nat.zero_add k)
    apply heq_of_cast_eq (congrArg (I.GradedModulePiece M) (Nat.zero_add k))
    -- Expose the `GOne` and `GSMul` fields as the named homogeneous operations.
    change cast _ (gradedSMul I M 0 k (gradedOne I) x) = x
    rw [gradedOne_smul, cast_cast, cast_eq]
  mul_smul := fun ⟨i, r⟩ ⟨j, s⟩ ⟨k, x⟩ ↦ by
    apply Sigma.ext (Nat.add_assoc i j k)
    apply heq_of_cast_eq (congrArg (I.GradedModulePiece M) (Nat.add_assoc i j k))
    exact gradedMul_smul i j k r s x
  smul_add := fun r x y ↦ (gradedSMul I M _ _ r).map_add x y
  smul_zero := fun r ↦ (gradedSMul I M _ _ r).map_zero
  add_smul := fun r s x ↦ LinearMap.map_add₂ (gradedSMul I M _ _) r s x
  zero_smul := fun x ↦ LinearMap.map_zero₂ (gradedSMul I M _ _) x

/-- The `R`-module structure on `gr_I(M)` is compatible with the `gr_I(R)`-module structure. -/
noncomputable instance instIsScalarTowerAssociatedGraded :
    IsScalarTower R I.AssociatedGraded (I.AssociatedGradedModule M) where
  smul_assoc r a m := by
    suffices h : ∀ y : I.AssociatedGradedModule M,
        algebraMap R I.AssociatedGraded r • y = r • y by
      rw [Algebra.smul_def, mul_smul, h]
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp
    | of k x =>
      rw [DirectSum.algebraMap_apply, DirectSum.Gmodule.of_smul_of, gradedGAlgebra_toFun,
        gradedGSMul_smul]
      conv_rhs => rw [← DirectSum.lof_eq_of R, ← LinearMap.map_smul, DirectSum.lof_eq_of R]
      refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (Nat.zero_add k) ?_)
      refine heq_of_cast_eq (congrArg (I.GradedModulePiece M) (Nat.zero_add k)) ?_
      exact gradedAlgebraMap₀_smul r k x
    | add x y hx hy => simp [smul_add, hx, hy]

namespace AssociatedGradedModule

variable (I M) in
/-- The class in degree `n` of an element of `I ^ n M`. -/
noncomputable def mk (n : ℕ) : ↥(I ^ n • (⊤ : Submodule R M)) →ₗ[R] I.AssociatedGradedModule M :=
  DirectSum.lof R ℕ (I.GradedModulePiece M) n ∘ₗ Submodule.mkQ _

/-- The class in degree `n` is the summand inclusion of the quotient class. -/
theorem mk_apply (n : ℕ) (x : ↥(I ^ n • (⊤ : Submodule R M))) :
    mk I M n x = DirectSum.of (I.GradedModulePiece M) n (Submodule.Quotient.mk x) := by
  rw [mk, LinearMap.comp_apply, Submodule.mkQ_apply, DirectSum.lof_eq_of]

/-- The class of `x ∈ I ^ n • ⊤` in degree `n` vanishes iff `x ∈ I ^ (n + 1) • ⊤`. -/
@[simp]
theorem mk_eq_zero_iff {n : ℕ} (x : ↥(I ^ n • (⊤ : Submodule R M))) :
    mk I M n x = 0 ↔ (x : M) ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
  rw [mk_apply, map_eq_zero_iff _ (DirectSum.of_injective n), gradedModulePiece_mk_eq_zero_iff]

/-- Two elements of `I ^ n • ⊤` have the same class in degree `n` iff they agree modulo
`I ^ (n + 1) • ⊤`. -/
theorem mk_eq_mk_iff {n : ℕ} (x y : ↥(I ^ n • (⊤ : Submodule R M))) :
    mk I M n x = mk I M n y ↔ (x : M) - y ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
  rw [← Submodule.coe_sub, ← mk_eq_zero_iff, map_sub, sub_eq_zero]

/-- The class of an element does not depend on how its degree is written. -/
theorem mk_congr {m n : ℕ} (h : m = n) (x : ↥(I ^ m • (⊤ : Submodule R M))) :
    mk I M m x = mk I M n ⟨(x : M), h ▸ x.property⟩ := by
  subst n
  rfl

/-- **Scalar action rule.** The action of the class of `r ∈ I ^ m` on the class of `x ∈ I ^ n M`
is the class of `r • x` in degree `m + n`. -/
theorem mk_smul_mk {m n : ℕ} (r : ↥(I ^ m)) (x : ↥(I ^ n • (⊤ : Submodule R M))) :
    AssociatedGraded.mk I m r • mk I M n x =
      mk I M (m + n) ⟨(r : R) • (x : M), by
        rw [pow_add, Submodule.mul_smul]
        exact Submodule.smul_mem_smul r.property x.property⟩ := by
  rw [AssociatedGraded.mk_apply, mk_apply, DirectSum.Gmodule.of_smul_of, gradedGSMul_smul,
    gradedSMul_mk, mk_apply]
  rfl

/-- Degree-zero pieces of `gr_I(M)` are canonically `R`-linearly equivalent to `M ⧸ I • ⊤`. -/
noncomputable def pieceZeroEquiv : I.GradedModulePiece M 0 ≃ₗ[R] M ⧸ (I • (⊤ : Submodule R M)) :=
  Submodule.Quotient.equiv _ _
    ((LinearEquiv.ofEq _ _ (by rw [pow_zero, one_smul])).trans Submodule.topEquiv)
    (by
      ext x
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        Submodule.topEquiv_apply, Submodule.mem_smul_top_iff]
      refine ⟨?_, fun hx ↦ ⟨⟨x, by rw [pow_zero, one_smul]; exact Submodule.mem_top⟩,
        by simpa [pow_zero, one_smul] using hx, rfl⟩⟩
      rintro ⟨y, hy, rfl⟩
      simpa [pow_zero, one_smul] using hy)

/-- On quotient representatives, `pieceZeroEquiv` sends the class of `x ∈ I ^ 0 M` to the class
of `(x : M)`. -/
@[simp]
theorem pieceZeroEquiv_mk (x : ↥(I ^ 0 • (⊤ : Submodule R M))) :
    pieceZeroEquiv (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x : M) := by
  simp [pieceZeroEquiv]

/-- The inverse of `pieceZeroEquiv` sends the class of `x : M` to the class of `x` in degree
zero. -/
@[simp]
theorem pieceZeroEquiv_symm_mk (x : M) :
    (pieceZeroEquiv (I := I) (M := M)).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x, by rw [pow_zero, one_smul]; exact Submodule.mem_top⟩ := by
  rw [LinearEquiv.symm_apply_eq, pieceZeroEquiv_mk]

/-- In arbitrary degree `n`, `I.GradedModulePiece M n` is canonically `R`-linearly equivalent to
`I ^ n M ⧸ I ^ (n + 1) M`. -/
noncomputable def pieceEquiv (n : ℕ) :
    I.GradedModulePiece M n ≃ₗ[R]
      ↥(I ^ n • (⊤ : Submodule R M)) ⧸
        (I ^ (n + 1) • (⊤ : Submodule R M)).comap (I ^ n • (⊤ : Submodule R M)).subtype :=
  Submodule.quotEquivOfEq _ _ (by rw [pow_succ', Submodule.mul_smul, Submodule.comap_subtype_smul])

/-- On quotient representatives, `pieceEquiv` preserves the representative. -/
@[simp]
theorem pieceEquiv_mk {n : ℕ} (x : ↥(I ^ n • (⊤ : Submodule R M))) :
    pieceEquiv (I := I) (M := M) n (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
  simp [pieceEquiv]

/-- The inverse of `pieceEquiv` preserves the representative. -/
@[simp]
theorem pieceEquiv_symm_mk {n : ℕ} (x : ↥(I ^ n • (⊤ : Submodule R M))) :
    (pieceEquiv (I := I) (M := M) n).symm (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, pieceEquiv_mk]

private theorem mk_zero_mem_span (s₀ : Set (I.GradedModulePiece M 0))
    (hs₀ : Submodule.span R s₀ = ⊤) (z : M) :
    mk I M 0 ⟨z, by rw [pow_zero, one_smul]; exact Submodule.mem_top⟩ ∈
      Submodule.span I.AssociatedGraded ((DirectSum.of (I.GradedModulePiece M) 0) '' s₀) := by
  rw [mk_apply, ← DirectSum.lof_eq_of R]
  have hz : Submodule.Quotient.mk ⟨z, by rw [pow_zero, one_smul]; exact Submodule.mem_top⟩ ∈
      Submodule.span R s₀ := hs₀ ▸ Submodule.mem_top
  have hfun : (DirectSum.lof R ℕ (I.GradedModulePiece M) 0 :
      I.GradedModulePiece M 0 → I.AssociatedGradedModule M) = DirectSum.of _ 0 :=
    funext fun x ↦ by rw [DirectSum.lof_eq_of R]
  refine Submodule.span_le_restrictScalars R I.AssociatedGraded _ ?_
  rw [← hfun]
  exact Submodule.apply_mem_span_image_of_mem_span _ hz

private theorem mk_mem_span (s₀ : Set (I.GradedModulePiece M 0))
    (hs₀ : Submodule.span R s₀ = ⊤) (n : ℕ) (x : ↥(I ^ n • (⊤ : Submodule R M))) :
    mk I M n x ∈
      Submodule.span I.AssociatedGraded ((DirectSum.of (I.GradedModulePiece M) 0) '' s₀) := by
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.smul_induction_on' with
  | smul r hr z _ =>
    have hsm : AssociatedGraded.mk I n ⟨r, hr⟩ •
        mk I M 0 ⟨z, by rw [pow_zero, one_smul]; exact Submodule.mem_top⟩ =
        mk I M n ⟨r • z, Submodule.smul_mem_smul hr Submodule.mem_top⟩ := by
      rw [mk_smul_mk, mk_congr (Nat.add_zero n)]
    exact hsm ▸ Submodule.smul_mem _ _ (mk_zero_mem_span s₀ hs₀ z)
  | add u hu v hv ihu ihv =>
    have hadd : mk I M n ⟨u + v, add_mem hu hv⟩ =
        mk I M n ⟨u, hu⟩ + mk I M n ⟨v, hv⟩ :=
      (congrArg (mk I M n) (Subtype.ext (Submodule.coe_add ⟨u, hu⟩ ⟨v, hv⟩))).trans
        (map_add (mk I M n) ⟨u, hu⟩ ⟨v, hv⟩)
    exact hadd ▸ add_mem ihu ihv

/-- If `s₀` spans the degree-zero piece `I.GradedModulePiece M 0` over `R`, then its image in
`gr_I(M)` spans `gr_I(M)` over `gr_I(R)`. -/
theorem span_image_of_eq_top (s₀ : Set (I.GradedModulePiece M 0))
    (hs₀ : Submodule.span R s₀ = ⊤) :
    Submodule.span I.AssociatedGraded ((DirectSum.of (I.GradedModulePiece M) 0) '' s₀) = ⊤ := by
  rw [eq_top_iff]
  rintro g -
  induction g using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of n q =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← mk_apply]
    exact mk_mem_span s₀ hs₀ n x
  | add g₁ g₂ ih₁ ih₂ => exact add_mem ih₁ ih₂

/-- If `M ⧸ I • ⊤` is a finite `R`-module, then `gr_I(M)` is finitely generated as a module over
`gr_I(R)` (generated in degree zero). -/
theorem moduleFinite_of_finite_quotient [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] :
    Module.Finite I.AssociatedGraded (I.AssociatedGradedModule M) := by
  classical
  have hfg₀ : (⊤ : Submodule R (I.GradedModulePiece M 0)).FG :=
    (Module.Finite.equiv (pieceZeroEquiv (I := I) (M := M)).symm).fg_top
  obtain ⟨s₀, hs₀⟩ := hfg₀
  refine Module.finite_def.mpr ⟨s₀.image (DirectSum.of (I.GradedModulePiece M) 0), ?_⟩
  rw [Finset.coe_image]
  exact span_image_of_eq_top (I := I) (M := M) (s₀ : Set _) hs₀

end AssociatedGradedModule

end Ideal
