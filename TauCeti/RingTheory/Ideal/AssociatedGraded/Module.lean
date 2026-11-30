/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.Ideal.Operations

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
* `Ideal.AssociatedGradedModule I M`: the direct sum `⨁ n, I.GradedModulePiece M n`, equipped
  with its `I.AssociatedGraded`-module structure.
* `Ideal.AssociatedGradedModule.mk I M n`: the `R`-linear map sending `x ∈ I ^ n M` to its class in
  degree `n`.

## Main results

* `Ideal.gradedModulePiece_mk_eq_zero_iff`: the class of `x ∈ I ^ n M` vanishes iff
  `x ∈ I ^ (n + 1) M`.
* `Ideal.AssociatedGradedModule.mk_smul_mk`: the action rule `[r]_m • [x]_n = [r • x]_(m + n)`.
* `Ideal.AssociatedGradedModule.moduleFinite_of_quotient`: if `M ⧸ I M` is a finite `R`-module,
  then `gr_I(M)` is finitely generated over `gr_I(R)`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 10.
* The Stacks Project, [Tag 00K1](https://stacks.math.columbia.edu/tag/00K1).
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

private noncomputable def filteredSMul (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]
    (i j : ℕ) :
    ↥(I ^ i) →ₗ[R] ↥(I ^ j • (⊤ : Submodule R M)) →ₗ[R]
      ↥(I ^ (i + j) • (⊤ : Submodule R M)) :=
  LinearMap.mk₂ R
    (fun r x ↦ ⟨(r : R) • (x : M), by
      rw [pow_add, Submodule.mul_smul]
      exact Submodule.smul_mem_smul r.property x.property⟩)
    (fun _ _ _ ↦ Subtype.ext (add_smul _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_comm _ _ _))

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
  rfl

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
  rw [gradedMul_mk, gradedSMul_mk, gradedSMul_mk j k s x]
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
    gradedSMul_mk]
  change DirectSum.of (I.GradedModulePiece M) (m + n) _ = _
  rw [mk_apply]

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

private theorem mk_zero_mem_span (s₀ : Set (I.GradedModulePiece M 0))
    (hs₀ : Submodule.span R s₀ = ⊤) (z : M) :
    mk I M 0 ⟨z, by rw [pow_zero, one_smul]; exact Submodule.mem_top⟩ ∈
      Submodule.span I.AssociatedGraded ((DirectSum.of (I.GradedModulePiece M) 0) '' s₀) := by
  have hof (q₀ : I.GradedModulePiece M 0) : DirectSum.of (I.GradedModulePiece M) 0 q₀ ∈
      Submodule.span I.AssociatedGraded ((DirectSum.of (I.GradedModulePiece M) 0) '' s₀) := by
    have hq₀ : q₀ ∈ Submodule.span R s₀ := by rw [hs₀]; exact Submodule.mem_top
    induction hq₀ using Submodule.span_induction with
    | mem u hu => exact Submodule.subset_span (Set.mem_image_of_mem _ hu)
    | zero => simp
    | add u v _ _ hu hv => simpa only [map_add] using add_mem hu hv
    | smul c u _ hu =>
      have hsm := Submodule.smul_mem
        (Submodule.span I.AssociatedGraded ((DirectSum.of (I.GradedModulePiece M) 0) '' s₀))
        (algebraMap R I.AssociatedGraded c) hu
      rwa [algebraMap_smul, ← DirectSum.lof_eq_of R, ← map_smul, DirectSum.lof_eq_of R] at hsm
  rw [mk_apply]
  exact hof _

private theorem mk_mem_span (s₀ : Set (I.GradedModulePiece M 0))
    (hs₀ : Submodule.span R s₀ = ⊤) (n : ℕ) (x : ↥(I ^ n • (⊤ : Submodule R M))) :
    mk I M n x ∈
      Submodule.span I.AssociatedGraded ((DirectSum.of (I.GradedModulePiece M) 0) '' s₀) := by
  obtain ⟨x, hx⟩ := x
  rw [Ideal.pow_smul_eq_span_prod_smul] at hx
  induction hx using Submodule.span_induction with
  | mem _ hgen =>
    obtain ⟨a, ha, z, -, rfl⟩ := hgen
    have hprod : ∏ i : Fin n, a i ∈ I ^ n := by
      simpa using Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ ↦ I) fun i _ ↦ ha i
    have hsm : AssociatedGraded.mk I n ⟨∏ i, a i, hprod⟩ •
        mk I M 0 ⟨z, by rw [pow_zero, one_smul]; exact Submodule.mem_top⟩ =
        mk I M n ⟨(∏ i, a i) • z, Submodule.smul_mem_smul hprod Submodule.mem_top⟩ := by
      rw [mk_smul_mk, mk_congr (Nat.add_zero n)]
    exact hsm ▸ Submodule.smul_mem _ _ (mk_zero_mem_span s₀ hs₀ z)
  | zero =>
    rw [show (⟨0, Submodule.zero_mem _⟩ : ↥(I ^ n • (⊤ : Submodule R M))) = 0 from rfl, map_zero]
    exact Submodule.zero_mem _
  | add u v hu hv ihu ihv =>
    have hu' : u ∈ I ^ n • (⊤ : Submodule R M) := by rwa [Ideal.pow_smul_eq_span_prod_smul]
    have hv' : v ∈ I ^ n • (⊤ : Submodule R M) := by rwa [Ideal.pow_smul_eq_span_prod_smul]
    have had : (⟨u + v, add_mem hu' hv'⟩ : ↥(I ^ n • (⊤ : Submodule R M))) =
        ⟨u, hu'⟩ + ⟨v, hv'⟩ := rfl
    rw [had, map_add]
    exact add_mem (ihu hu') (ihv hv')
  | smul c u hu ihu =>
    have hu' : u ∈ I ^ n • (⊤ : Submodule R M) := by rwa [Ideal.pow_smul_eq_span_prod_smul]
    have hsm : (⟨c • u, Submodule.smul_mem _ c hu'⟩ : ↥(I ^ n • (⊤ : Submodule R M))) =
        c • ⟨u, hu'⟩ := rfl
    rw [hsm, map_smul, ← algebraMap_smul I.AssociatedGraded c]
    exact Submodule.smul_mem _ _ (ihu hu')

/-- If `M ⧸ I • ⊤` is a finite `R`-module, then `gr_I(M)` is finitely generated as a module over
`gr_I(R)` (generated in degree zero). -/
theorem moduleFinite_of_quotient [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] :
    Module.Finite I.AssociatedGraded (I.AssociatedGradedModule M) := by
  classical
  have hfg₀ : (⊤ : Submodule R (I.GradedModulePiece M 0)).FG :=
    (Module.Finite.equiv (pieceZeroEquiv (I := I) (M := M)).symm).fg_top
  obtain ⟨s₀, hs₀⟩ := hfg₀
  let s : Finset (I.AssociatedGradedModule M) :=
    s₀.image (DirectSum.of (I.GradedModulePiece M) 0)
  refine Module.finite_def.mpr ⟨s, eq_top_iff.mpr fun g hg ↦ ?_⟩
  clear hg
  rw [Finset.coe_image]
  induction g using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of n q =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← mk_apply]
    exact mk_mem_span (s₀ : Set _) hs₀ n x
  | add g₁ g₂ ih₁ ih₂ => exact add_mem ih₁ ih₂

end AssociatedGradedModule

end Ideal
