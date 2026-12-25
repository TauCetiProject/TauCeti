/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.LinearAlgebra.TensorPower.Basic
public import TauCeti.RingTheory.PicardGroup.Contraction
import TauCeti.LinearAlgebra.Multilinear.Span
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Indexed tensor products and tensor powers of invertible modules

The tensor product `⨂[R] i, L i` of a finite family of invertible modules is invertible
(`Module.Invertible.piTensorProduct`). In particular the tensor powers `⨂[R]^n M` of an invertible
module `M` are invertible, and their class in the Picard group is the `n`-th power of the
class of `M` (`CommRing.Pic.mk_tensorPower`). Pure tensors of an invertible module are controlled
by diagonal tensors: if `ξ y` is the value of a functional on a vector, then
`ξ y ^ n • (x₁ ⊗ ⋯ ⊗ xₙ) = (∏ ξ xᵢ) • (y ⊗ ⋯ ⊗ y)`
(`Module.Invertible.apply_pow_card_smul_tprod`).

## Main declarations

* `Module.Invertible.apply_pow_card_smul_tprod`: `ξ y ^ n • ⨂ xᵢ = (∏ ξ xᵢ) • ⨂ y` in an
  invertible module.
* `Module.Invertible.piTensorProduct`: a finite tensor product of invertible modules is invertible;
  tensor powers are the case of a constant family.
* `Module.Invertible.span_image_tprod_eq_top_iff`: pure tensors of vectors from sets `s i` generate
  a finite tensor product of invertible modules exactly when every `s i` generates its factor.
* `CommRing.Pic.mk_tensorPower`: the class of `⨂[R]^n L` is the `n`-th power of the class of `L`.
-/

public section

noncomputable section

open Module TensorProduct PiTensorProduct

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

namespace Module.Invertible

/-- The tensor product of a finite family of invertible modules is invertible. -/
instance piTensorProduct {ι : Type*} [Finite ι] {L : ι → Type*} [∀ i, AddCommMonoid (L i)]
    [∀ i, Module R (L i)] [∀ i, Module.Invertible R (L i)] : Module.Invertible R (⨂[R] i, L i) :=
  PiTensorProduct.module_induction (motive := fun N _ _ ↦ Module.Invertible R N)
    (fun e _ ↦ .congr e) (.congr ULift.moduleEquiv.symm) (fun _ _ ↦ inferInstance)
    fun _ ↦ .congr ULift.moduleEquiv.symm

variable [Module.Invertible R M]

/-- In an invertible module, scaling a pure tensor `x₁ ⊗ ⋯ ⊗ xₙ` by `ξ y ^ n` gives a multiple of
the diagonal tensor `y ⊗ ⋯ ⊗ y`, with coefficient `∏ ξ xᵢ`. -/
theorem apply_pow_card_smul_tprod {ι : Type*} [Fintype ι] (ξ : Dual R M) (y : M) (x : ι → M) :
    ξ y ^ Fintype.card ι • tprod R x = (∏ i, ξ (x i)) • tprod R fun _ : ι ↦ y := by
  calc ξ y ^ Fintype.card ι • tprod R x = tprod R fun i ↦ ξ y • x i := by
        simp [MultilinearMap.map_smul_univ]
    _ = tprod R fun i ↦ ξ (x i) • y := by simp_rw [apply_smul_comm ξ y]
    _ = (∏ i, ξ (x i)) • tprod R fun _ : ι ↦ y := by simp [MultilinearMap.map_smul_univ]

end Module.Invertible

namespace Module.Invertible

variable {R : Type*} [CommRing R]

/-- For a proper ideal `m`, some linear form on an invertible module has a value outside `m`. -/
theorem exists_dual_notMem (L : Type*) [AddCommGroup L] [Module R L] [Module.Invertible R L]
    {m : Ideal R} (hm : m ≠ ⊤) : ∃ (φ : Dual R L) (x : L), φ x ∉ m := by
  by_contra! h
  refine hm (top_le_iff.1 fun r _ ↦ ?_)
  obtain ⟨t, rfl⟩ := (Module.Invertible.bijective (R := R) (M := L)).2 r
  induction t using TensorProduct.inductionOn with
  | tmul a x => simpa using h a x
  | add x y hx hy => simpa using add_mem (hx trivial) (hy trivial)

/-- **Pure tensors that generate a product of lines.** For a finite family of invertible modules
`L i` and sets `s i ⊆ L i`, the pure tensors of vectors from the sets `s i` span `⨂ i, L i` exactly
when every `s i` spans `L i`. -/
theorem span_image_tprod_eq_top_iff {ι : Type*} [Finite ι] {L : ι → Type*}
    [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)] [∀ i, Module.Invertible R (L i)]
    {s : ∀ i, Set (L i)} :
    Submodule.span R (PiTensorProduct.tprod R '' Set.univ.pi s) = ⊤ ↔
      ∀ i, Submodule.span R (s i) = ⊤ := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · by_contra hi
    -- A maximal submodule containing `span (s i)` is the kernel of a map onto a residue field.
    obtain ⟨N, hN, hle⟩ := (eq_top_or_exists_le_coatom (Submodule.span R (s i))).resolve_left hi
    have := isSimpleModule_iff_isCoatom.2 hN
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 this
    have hψ (j : ι) : ∃ ψ : L j →ₗ[R] R ⧸ m, (∃ y, ψ y ≠ 0) ∧ (j = i → ∀ y ∈ s j, ψ y = 0) := by
      obtain rfl | hj := eq_or_ne j i
      · obtain ⟨y, hy⟩ := SetLike.exists_notMem_of_ne_top N hN.1
        exact ⟨e.toLinearMap ∘ₗ N.mkQ, ⟨y, by simpa using hy⟩, fun _ y hy ↦ by
          simpa using hle (Submodule.subset_span hy)⟩
      · obtain ⟨φ, y, hy⟩ := exists_dual_notMem (L j) hm.ne_top
        exact ⟨(Ideal.Quotient.mkₐ R m).toLinearMap ∘ₗ φ,
          ⟨y, by simpa [Ideal.Quotient.eq_zero_iff_mem] using hy⟩, fun h ↦ (hj h).elim⟩
    choose ψ hψ hψi using hψ
    choose y hy using hψ
    let f := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R ι (R ⧸ m)).compLinearMap ψ)
    have hf : f = 0 := LinearMap.ext_on h <| by
      rintro _ ⟨v, hv, rfl⟩
      simpa [f] using Finset.prod_eq_zero (Finset.mem_univ i) (hψi i rfl _ (hv i trivial))
    have := LinearMap.congr_fun hf (PiTensorProduct.tprod R y)
    simp [f, Finset.prod_eq_zero_iff, hy] at this
  · rw [← top_le_iff, ← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact (PiTensorProduct.tprod R).map_mem_span_image_pi s fun i ↦ h i ▸ Submodule.mem_top

end Module.Invertible

namespace CommRing.Pic

variable [Module.Invertible R M]

/-- The class of the `n`-th tensor power `⨂[R]^n M` in the Picard group is the `n`-th power of
the class of `M`. -/
theorem mk_tensorPower (n : ℕ) : Pic.mk R (⨂[R]^n M) = Pic.mk R M ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, mk_eq_one_iff]
    exact ⟨isEmptyEquiv (Fin 0)⟩
  | succ n ih =>
    rw [pow_succ, ← ih, ← mk_tensor, mk_eq_mk_iff]
    exact ⟨(TauCeti.TensorPower.succEquiv R M n).symm⟩

end CommRing.Pic
