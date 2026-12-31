/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import TauCeti.RingTheory.Ideal.Cotangent.LocalRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.LocalRing.Retraction

/-!
# The derivative of a homomorphism to the dual numbers

Let `A` be a local algebra over a field `k` and `φ : A → k[ε]` a homomorphism of `k`-algebras. It
takes the maximal ideal `𝔪` of `A` into the ideal of `ε`, so the `ε`-part of `φ` is a `k`-linear
functional on `𝔪 ⧸ 𝔪 ^ 2`, the derivative of `φ`. It determines `φ`, and it vanishes exactly when
`φ` has no `ε`-part. If the residue field of `A` is `k`, every functional on `𝔪 ⧸ 𝔪 ^ 2` is such a
derivative.

## Main declarations

* `AlgHom.dualNumberDerivative`: the derivative of a homomorphism `A → k[ε]`.
* `AlgHom.dualNumberDerivative_comp`: the chain rule.
* `AlgHom.dualNumberDerivative_eq_zero_iff`: the derivative vanishes exactly when all `ε`-parts do.
* `AlgHom.dualNumberDerivative_injective`: a homomorphism is determined by its derivative.
* `AlgHom.exists_dualNumberDerivative_eq`: if `A` has residue field `k`, every functional on
  `𝔪 ⧸ 𝔪 ^ 2` is a derivative.
* `AlgHom.mem_ker_sq_iff_forall_dualNumber`: for a rational point `q` of an algebra which need not
  be local, the elements of `(ker q) ^ 2` are those that every lift of `q` to `k[ε]` kills.
-/

public section

open IsLocalRing

open scoped DualNumber

namespace AlgHom

variable {k A B : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [CommRing B] [IsLocalRing B] [Algebra k B]

/-- A homomorphism to the dual numbers takes the maximal ideal to multiples of `ε`. -/
theorem fst_apply_eq_zero_of_mem_maximalIdeal (φ : A →ₐ[k] k[ε]) {a : A}
    (ha : a ∈ maximalIdeal A) : (φ a).fst = 0 := by
  simpa using ((TrivSqZeroExt.fstHom k k k).comp φ).mem_maximalIdeal_iff_apply_eq_zero.1 ha

/-- An element of `A` differs from the scalar part of its value at `φ` by an element of the maximal
ideal. -/
private theorem sub_algebraMap_fst_mem_maximalIdeal (φ : A →ₐ[k] k[ε]) (a : A) :
    a - algebraMap k A (φ a).fst ∈ maximalIdeal A := by
  rw [((TrivSqZeroExt.fstHom k k k).comp φ).mem_maximalIdeal_iff_apply_eq_zero]
  simp [TrivSqZeroExt.algebraMap_eq_inl]

/-- The derivative of a homomorphism `φ : A → k[ε]` of `k`-algebras, for a local ring `A` with
maximal ideal `𝔪`: the functional on `𝔪 ⧸ 𝔪 ^ 2` taking the class of `a` to the `ε`-part of
`φ a`. -/
noncomputable def dualNumberDerivative (φ : A →ₐ[k] k[ε]) : Module.Dual k (CotangentSpace A) :=
  Ideal.Cotangent.lift
    ((TrivSqZeroExt.sndHom k k ∘ₗ φ.toLinearMap) ∘ₗ
      ((maximalIdeal A).subtype.restrictScalars k)) fun a b ↦ by
        simp [φ.fst_apply_eq_zero_of_mem_maximalIdeal a.property,
          φ.fst_apply_eq_zero_of_mem_maximalIdeal b.property]

/-- The derivative of `φ` takes the class of `a` to the `ε`-part of `φ a`. -/
@[simp]
theorem dualNumberDerivative_toCotangent (φ : A →ₐ[k] k[ε]) (a : maximalIdeal A) :
    φ.dualNumberDerivative ((maximalIdeal A).toCotangent a) = (φ a).snd := by
  simp [dualNumberDerivative]

/-- **Chain rule.** The derivative of `φ ∘ ψ` is the derivative of `φ` composed with the map
induced by `ψ` on cotangent spaces. -/
theorem dualNumberDerivative_comp (φ : A →ₐ[k] k[ε]) (ψ : B →ₐ[k] A) [IsLocalHom ψ] :
    (φ.comp ψ).dualNumberDerivative = ψ.cotangentSpaceMap.dualMap φ.dualNumberDerivative := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨b, rfl⟩ := (maximalIdeal B).toCotangent_surjective v
  simp

/-- The derivative of `φ` vanishes exactly when every value of `φ` has `ε`-part zero: an element
of `A` differs from a scalar by an element of the maximal ideal. -/
theorem dualNumberDerivative_eq_zero_iff {φ : A →ₐ[k] k[ε]} :
    φ.dualNumberDerivative = 0 ↔ ∀ a, (φ a).snd = 0 := by
  refine ⟨fun h a ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  · simpa [TrivSqZeroExt.algebraMap_eq_inl] using
      (φ.dualNumberDerivative_toCotangent ⟨_, φ.sub_algebraMap_fst_mem_maximalIdeal a⟩).symm.trans
        (congr($h _))
  · obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective v
    rw [dualNumberDerivative_toCotangent, h, LinearMap.zero_apply]

/-- **A homomorphism `A → k[ε]` is determined by its derivative.** -/
theorem dualNumberDerivative_injective :
    Function.Injective (dualNumberDerivative : (A →ₐ[k] k[ε]) → Module.Dual k (CotangentSpace A)) :=
  fun φ ψ h ↦ AlgHom.ext fun a ↦ by
    have ha := φ.sub_algebraMap_fst_mem_maximalIdeal a
    have hfst : (ψ a).fst = (φ a).fst := by
      simpa [TrivSqZeroExt.algebraMap_eq_inl, sub_eq_zero] using
        ψ.fst_apply_eq_zero_of_mem_maximalIdeal ha
    have hsnd := congr($h ((maximalIdeal A).toCotangent ⟨_, ha⟩))
    rw [dualNumberDerivative_toCotangent, dualNumberDerivative_toCotangent] at hsnd
    exact TrivSqZeroExt.ext hfst.symm (by simpa [TrivSqZeroExt.algebraMap_eq_inl] using hsnd)

/-- **Every functional is a derivative.** If the local `k`-algebra `A` has residue field `k`, every
functional on `𝔪 ⧸ 𝔪 ^ 2` is the derivative of a homomorphism `A → k[ε]`, which is unique by
`dualNumberDerivative_injective`. -/
theorem exists_dualNumberDerivative_eq (hk : Function.Surjective (algebraMap k (ResidueField A)))
    (v : Module.Dual k (CotangentSpace A)) : ∃ φ : A →ₐ[k] k[ε], φ.dualNumberDerivative = v := by
  obtain ⟨φ, hφ⟩ := exists_algHom_dualNumber_eq_inr hk v
  refine ⟨φ, LinearMap.ext fun w ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective w
  rw [dualNumberDerivative_toCotangent, hφ, TrivSqZeroExt.snd_inr]

/-- **The square of the ideal of a rational point is detected by tangent vectors.** Let `A` be an
algebra over a field `k`, not necessarily local, and let `q : A → k` be a point. An element of `A`
lies in `(ker q) ^ 2` if and only if every homomorphism `A → k[ε]` that lifts `q` takes it to
zero. -/
theorem mem_ker_sq_iff_forall_dualNumber {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (q : A →ₐ[k] k) {a : A} :
    a ∈ RingHom.ker (q : A →+* k) ^ 2 ↔
      ∀ φ : A →ₐ[k] k[ε], (TrivSqZeroExt.fstHom k k k).comp φ = q → φ a = 0 := by
  let m := RingHom.ker (q : A →+* k)
  refine ⟨fun ha φ hφ ↦ ?_, fun h ↦ ?_⟩
  · have hm : ∀ b ∈ m, (φ b).fst = 0 := fun b hb ↦ (DFunLike.congr_fun hφ b).trans hb
    rw [sq] at ha
    refine Submodule.mul_induction_on ha (fun b hb c hc ↦ ?_) fun b c hb hc ↦ by
      rw [map_add, hb, hc, add_zero]
    rw [map_mul]
    ext <;> simp [hm b hb, hm c hc]
  · have ho : (Algebra.ofId k k).comp q = q := by ext; simp
    -- A functional on `𝔪 ⧸ 𝔪 ^ 2` gives a homomorphism to `k[ε]` over `q`.
    have hsnd (l : Module.Dual k m.Cotangent) (b : m) : l (m.toCotangent b) =
        (TauCeti.tangentDualLift ho
          { toFun := fun c ↦ l (m.toCotangent c)
            map_add' := by simp
            map_smul' := fun r c ↦ by
              have : m.toCotangent (r • c) = q r • m.toCotangent c := by
                rw [← sub_eq_zero, map_smul, ← algebraMap_smul A (q r), ← sub_smul, ← map_smul,
                  Ideal.toCotangent_eq_zero, sq]
                exact Ideal.mul_mem_mul (by simp [m, RingHom.mem_ker]) c.property
              simp [this] } b).snd := by
      rw [TauCeti.tangentDualLift_snd_of_mem_ker _ _ b.property]
      -- The semilinear map is by definition `c ↦ l (m.toCotangent c)`.
      rfl
    have ham : a ∈ m := by
      have := congrArg TrivSqZeroExt.fst (h ((TrivSqZeroExt.inlAlgHom k k k).comp q) (by ext; simp))
      simpa [m, RingHom.mem_ker] using this
    rw [← Ideal.toCotangent_eq_zero _ ⟨a, ham⟩, ← Module.forall_dual_apply_eq_zero_iff k]
    intro l
    rw [hsnd, h _ (by ext; simp), TrivSqZeroExt.snd_zero]

end AlgHom
