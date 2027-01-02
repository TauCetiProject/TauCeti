/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.LinearAlgebra.TensorProduct.Basic
public import TauCeti.RingTheory.Ideal.IsAugmentation
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Module-valued linear maps on an ideal

A linear map from an ideal of a commutative semiring to a module `N` is determined by its
value at any `N`-regular element of the ideal, even if that element does not generate the ideal.
A linear map on an ideal `I` sends `I * J` into `J • N`, for every ideal `J`
(`Ideal.apply_mem_smul_top_of_mem_mul`). If `I` is projective, the linear functionals on `I` detect
membership in `I * J` (`Ideal.forall_dual_apply_mem_iff_mem_mul`), and a bound on the torsion of
`R ⧸ I` gives one for every `R ⧸ I ^ n` (`Ideal.pow_mul_mem_pow_of_forall_mul_mem`).

For a module `M`, functionals on `I` act on `M ⊗ I` by contraction. If `I` is projective and
`M ⊗ I → M` is injective, which holds if `M` has no `I`-torsion
(`Ideal.lTensor_subtype_injective_of_forall_smul_eq_zero`, with a converse for `I` invertible in
`Ideal.lTensor_subtype_injective_iff_forall_smul_eq_zero`), a bound on the torsion of `M ⧸ I M`
gives one for every `M ⧸ I ^ n M` (`Ideal.pow_smul_mem_pow_smul_top_of_forall_smul_mem`).
-/

public section

open scoped TensorProduct

namespace Ideal

variable {R : Type*} [CommSemiring R] (I : Ideal R) {x : R}

/-- Multiplication by a scalar, regarded as a linear form on the ideal. -/
def dualMul : R →ₗ[R] Module.Dual R I :=
  LinearMap.toSpanSingleton R _ I.subtype

theorem dualMul_eq (r : R) : I.dualMul r = r • I.subtype :=
  LinearMap.toSpanSingleton_apply _ _ _ _

@[simp]
theorem dualMul_apply (r : R) (j : I) : I.dualMul r j = r * (j : R) := by
  simp [dualMul_eq]

@[simp]
theorem dualMul_one : I.dualMul 1 = I.subtype := by
  simp [dualMul_eq]

/-- Multiplication on an ideal containing a regular element detects scalars. -/
theorem dualMul_injective_of_isRegular (hx : x ∈ I) (hr : IsRegular x) :
    Function.Injective I.dualMul := by
  intro r z h
  apply hr.right
  simpa only [dualMul_apply] using LinearMap.congr_fun h ⟨x, hx⟩

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- For a linear map on an ideal, scaling its value at `j` by `x` gives the same result
as scaling its value at `x` by `j`. -/
theorem smul_linearMap_apply (h : I →ₗ[R] N) (hx : x ∈ I) (j : I) :
    x • h j = (j : R) • h ⟨x, hx⟩ := by
  rw [← map_smul, ← map_smul]
  apply congrArg h
  apply Subtype.ext
  simpa only [Submodule.coe_smul, smul_eq_mul] using mul_comm x (j : R)

/-- Scaling a form by an element of the ideal gives multiplication by its value there. -/
theorem smul_eq_dualMul (h : Module.Dual R I) (hx : x ∈ I) :
    x • h = I.dualMul (h ⟨x, hx⟩) := by
  refine LinearMap.ext fun j ↦ ?_
  rw [LinearMap.smul_apply, I.smul_linearMap_apply h hx, smul_eq_mul, dualMul_apply, mul_comm]

/-- Two linear maps from an ideal to `N` agree if they agree at one `N`-regular element. -/
theorem linearMap_ext_of_isSMulRegular (hx : x ∈ I) (hr : IsSMulRegular N x)
    {h k : I →ₗ[R] N} (e : h ⟨x, hx⟩ = k ⟨x, hx⟩) : h = k := by
  refine LinearMap.ext fun j ↦ hr ?_
  simp only [I.smul_linearMap_apply _ hx, e]

/-- A linear map `f` on an ideal `I` sends `I * J` into `J • N`, for every ideal `J`: an element of
`I * J` lies in `J • I`. -/
theorem apply_mem_smul_top_of_mem_mul (f : I →ₗ[R] N) {J : Ideal R} {y : I}
    (hy : (y : R) ∈ I * J) : f y ∈ J • (⊤ : Submodule R N) :=
  Submodule.smul_top_le_comap_smul_top J f <|
    (Submodule.mem_smul_top_iff J I y).mpr (by rwa [smul_eq_mul, mul_comm])

/-- A linear functional `f` on an ideal `I` sends `I * J` into `J`. -/
theorem apply_mem_of_mem_mul (f : I →ₗ[R] R) {J : Ideal R} {y : I} (hy : (y : R) ∈ I * J) :
    f y ∈ J := by
  simpa using I.apply_mem_smul_top_of_mem_mul f hy

/-- For a projective ideal `I`, an element `y` of `I` lies in `I * J` exactly when every linear
functional on `I` takes a value in `J` at `y`. -/
theorem forall_dual_apply_mem_iff_mem_mul [Module.Projective R I] {J : Ideal R} {y : I} :
    (∀ φ : Module.Dual R I, φ y ∈ J) ↔ (y : R) ∈ I * J := by
  rw [Module.forall_dual_apply_mem_iff, Submodule.mem_smul_top_iff, smul_eq_mul, mul_comm]

section TensorProduct

/-! ### Functionals on an ideal and tensor products with a module

A functional `φ` on `I` induces the contraction `LinearMap.tensorComponent φ : M ⊗ I → M`,
`x ⊗ a ↦ φ a • x`. For `φ = I.subtype` this is the multiplication map `x ⊗ a ↦ a • x`. -/

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {I : Ideal R}

/-- The contraction `x ⊗ a ↦ φ a • x` and the multiplication `x ⊗ a ↦ a • x` from `M ⊗ I` to `M`
are related by `b • (φ a • x) = φ b • (a • x)` for `b ∈ I`. -/
theorem smul_tensorComponent (φ : Module.Dual R I) (b : I) (t : M ⊗[R] I) :
    (b : R) • LinearMap.tensorComponent φ t = φ b • LinearMap.tensorComponent I.subtype t := by
  induction t with
  | add s t hs ht => simp only [map_add, smul_add, hs, ht]
  | tmul x a =>
    have h := I.smul_linearMap_apply φ b.property a
    simp only [smul_eq_mul, Subtype.coe_eta] at h
    simp only [LinearMap.tensorComponent_tmul, Submodule.subtype_apply, smul_smul, h, mul_comm]

/-- An element of `I • N` is the image under multiplication of a tensor in `M ⊗ I` all of whose
contractions lie in `N`. -/
theorem exists_tensorComponent_subtype_eq_of_mem_smul {N : Submodule R M} {x : M}
    (hx : x ∈ I • N) :
    ∃ t : M ⊗[R] I, LinearMap.tensorComponent I.subtype t = x ∧
      ∀ φ : Module.Dual R I, LinearMap.tensorComponent φ t ∈ N := by
  induction hx using Submodule.smul_induction_on' with
  | smul a ha n hn => exact ⟨n ⊗ₜ ⟨a, ha⟩, by simp, fun φ ↦ by simpa using N.smul_mem _ hn⟩
  | add x _ y _ hx hy =>
    obtain ⟨s, rfl, hs⟩ := hx
    obtain ⟨t, rfl, ht⟩ := hy
    exact ⟨s + t, by simp, fun φ ↦ by simpa using N.add_mem (hs φ) (ht φ)⟩

/-- For a projective ideal `I`, multiplication sends a tensor in `M ⊗ I` all of whose contractions
lie in `N` into `I • N`. -/
theorem tensorComponent_subtype_mem_smul [Module.Projective R I] {N : Submodule R M}
    {t : M ⊗[R] I} (h : ∀ φ : Module.Dual R I, LinearMap.tensorComponent φ t ∈ N) :
    LinearMap.tensorComponent I.subtype t ∈ I • N := by
  obtain ⟨s, rfl⟩ := (N.tensor_mem_range_iff_forall_tensorComponent_mem t).2 h
  clear h
  induction s with
  | add s t hs ht => simpa only [map_add] using add_mem hs ht
  | tmul n a => simpa using Submodule.smul_mem_smul a.property n.property

/-- The multiplication map `M ⊗ I → M` is injective exactly when tensoring the inclusion `I → R`
with `M` is. -/
theorem tensorComponent_subtype_injective_iff :
    Function.Injective (LinearMap.tensorComponent (M := M) I.subtype) ↔
      Function.Injective (I.subtype.lTensor M) := by
  rw [LinearMap.tensorComponent_def, LinearMap.coe_comp]
  exact (TensorProduct.rid R M).injective.of_comp_iff _

/-- Let `I` be a projective ideal and `M` a module with `M ⊗ I → M ⊗ R` injective, such that
`a • x ∈ I M` implies `c • x ∈ I M`. Then `a • x ∈ Iⁿ M` implies `cⁿ • x ∈ Iⁿ M`. For `a` a large
power of an element `r` and `c` a fixed one, this bounds the `r`-power torsion of `M ⧸ Iⁿ M` in
terms of that of `M ⧸ I M`. For `M = R` see `Ideal.pow_mul_mem_pow_of_forall_mul_mem`. -/
theorem pow_smul_mem_pow_smul_top_of_forall_smul_mem [Module.Projective R I]
    (hI : Function.Injective (I.subtype.lTensor M)) {a c : R}
    (h : ∀ x : M, a • x ∈ I • (⊤ : Submodule R M) → c • x ∈ I • (⊤ : Submodule R M)) (n : ℕ)
    {x : M} (hx : a • x ∈ I ^ n • (⊤ : Submodule R M)) :
    c ^ n • x ∈ I ^ n • (⊤ : Submodule R M) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, ht, -⟩ := exists_tensorComponent_subtype_eq_of_mem_smul
      (h x (Submodule.smul_mono_left (Ideal.pow_le_self n.succ_ne_zero) hx))
    obtain ⟨s, hs, hsn⟩ := exists_tensorComponent_subtype_eq_of_mem_smul (I := I)
      (N := I ^ n • (⊤ : Submodule R M)) (x := c • a • x) (by
        rw [← Submodule.mul_smul, ← pow_succ']
        exact Submodule.smul_mem _ c hx)
    -- `a • t` and `s` have the same image `(a c) • x` in `M`.
    obtain rfl : a • t = s := tensorComponent_subtype_injective_iff.2 hI <| by
      rw [hs, map_smul, ht, smul_comm]
    rw [pow_succ c, mul_smul, ← ht, ← map_smul, pow_succ' I, Submodule.mul_smul]
    refine tensorComponent_subtype_mem_smul fun φ ↦ ?_
    rw [map_smul]
    exact ih (by simpa only [map_smul] using hsn φ)

/-- If no nonzero element of `M` is killed by the projective ideal `I`, then `M ⊗ I → M ⊗ R` is
injective. -/
theorem lTensor_subtype_injective_of_forall_smul_eq_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {I : Ideal R} [Module.Projective R I]
    (h : ∀ x : M, (∀ a ∈ I, a • x = 0) → x = 0) : Function.Injective (I.subtype.lTensor M) := by
  refine tensorComponent_subtype_injective_iff.1 <| (injective_iff_map_eq_zero _).2 fun t ht ↦
    TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_
  rw [map_zero]
  exact h _ fun a ha ↦ by rw [smul_tensorComponent φ ⟨a, ha⟩, ht, smul_zero]

/-- For an invertible ideal `I`, the map `M ⊗ I → M ⊗ R` is injective exactly when no nonzero
element of `M` is killed by `I`. -/
theorem lTensor_subtype_injective_iff_forall_smul_eq_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {I : Ideal R} [Module.Invertible R I] :
    Function.Injective (I.subtype.lTensor M) ↔ ∀ x : M, (∀ a ∈ I, a • x = 0) → x = 0 := by
  refine ⟨fun h x hx ↦ ?_, lTensor_subtype_injective_of_forall_smul_eq_zero⟩
  -- The tensors `x ⊗ a` vanish, hence so do their contractions `φ a • x`, and the values `φ a`
  -- generate the unit ideal.
  have h0 (a : I) : x ⊗ₜ[R] a = 0 := tensorComponent_subtype_injective_iff.2 h <| by
    simpa using hx a a.property
  have h1 (t : Module.Dual R I ⊗[R] I) : contractLeft R I t • x = 0 := by
    induction t with
    | add s t hs ht => rw [map_add, add_smul, hs, ht, add_zero]
    | tmul φ a =>
      rw [contractLeft_apply, ← LinearMap.tensorComponent_tmul, h0, map_zero]
  obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := R) (M := I)).2 1
  simpa [ht] using h1 t

end TensorProduct

/-- Let `I` be a projective ideal such that `a * x ∈ I` implies `c * x ∈ I`. Then `a * x ∈ I ^ n`
implies `c ^ n * x ∈ I ^ n`. For `a` a large power of an element `r` and `c` a fixed one, this
bounds the `r`-power torsion of `R ⧸ I ^ n` in terms of that of `R ⧸ I`. This is
`Ideal.pow_smul_mem_pow_smul_top_of_forall_smul_mem` for `M = R`. -/
theorem pow_mul_mem_pow_of_forall_mul_mem [Module.Projective R I] {a c : R}
    (h : ∀ x, a * x ∈ I → c * x ∈ I) (n : ℕ) (hx : a * x ∈ I ^ n) : c ^ n * x ∈ I ^ n := by
  simpa using pow_smul_mem_pow_smul_top_of_forall_smul_mem (M := R)
    (Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype) (by simpa using h) n
    (by simpa using hx)

end Ideal

/-- On the dual of an augmentation ideal, a scalar acts by its augmentation plus
multiplication by the value of the form on its projection to the kernel. -/
theorem AlgHom.smul_dual_ker {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    (ε : A →ₐ[R] R) (z : A) (h : Module.Dual A (RingHom.ker (ε : A →+* R))) :
    z • h = (RingHom.ker (ε : A →+* R)).dualMul (h (ε.augmentationProjection z)) + ε z • h := by
  rw [← Ideal.smul_eq_dualMul _ h (ε.augmentationProjection z).property,
    AlgHom.coe_augmentationProjection]
  ext j
  simp [Algebra.smul_def, sub_mul]
