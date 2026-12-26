/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Specialization of semilinear coefficient maps after principal completion

A semilinear map to a module over a principal quotient extends through the
first stage of the completion. Surjectivity and the description of the kernel
as multiples of the parameter pass to this extension.
-/

public section

noncomputable section

namespace AdicCompletion

variable {R : Type*} [CommRing R] {f : R} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module (R ⧸ Ideal.span {f}) N]
  (u : M →ₛₗ[Ideal.Quotient.mk (Ideal.span {f})] N)

/-- Specialize a completed element using its reduction at the first stage. -/
def specialize :
    AdicCompletion (Ideal.span {f}) M →ₛₗ[Ideal.Quotient.mk (Ideal.span {f})] N :=
  ((Ideal.span {f} ^ 1 • (⊤ : Submodule R M)).liftQ u (by
    rw [pow_one, Submodule.smul_le]
    intro r hr x _
    rw [LinearMap.mem_ker, map_smulₛₗ, Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_smul])).comp
      (eval (Ideal.span {f}) M 1)

@[simp]
lemma specialize_of (x : M) :
    specialize u (of (Ideal.span {f}) M x) = u x := by
  rw [specialize, LinearMap.comp_apply, eval_of]
  rfl

lemma specialize_surjective (hs : Function.Surjective u) : Function.Surjective (specialize u) := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨_, specialize_of u x⟩

lemma exists_smul_of_specialize_eq_zero (hk : ∀ x, u x = 0 → ∃ y, f • y = x)
    (x : AdicCompletion (Ideal.span {f}) M) (hx : specialize u x = 0) :
    ∃ y, f • y = x := by
  have he : eval (Ideal.span {f}) M 1 x = 0 := by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (eval (Ideal.span {f}) M 1 x)
    rw [specialize, LinearMap.comp_apply, ← hy, Submodule.liftQ_apply] at hx
    obtain ⟨z, hz⟩ := hk y hx
    rw [← hy, Submodule.Quotient.mk_eq_zero, pow_one, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨z, trivial, hz⟩
  rw [← LinearMap.mem_ker, ← pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton f),
    pow_one, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at he
  simpa using he

lemma specialize_intertwine (a : Module.End R M) (b : Module.End (R ⧸ Ideal.span {f}) N)
    (hab : ∀ x, b (u x) = u (a x)) (x : AdicCompletion (Ideal.span {f}) M) :
    b (specialize u x) = specialize u (map (Ideal.span {f}) a x) := by
  simp only [specialize, LinearMap.comp_apply, eval_apply, map_val_apply]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val 1)
  rw [← hy, Submodule.liftQ_apply, LinearMap.reduceModIdeal_apply, Submodule.liftQ_apply, hab]

end AdicCompletion
