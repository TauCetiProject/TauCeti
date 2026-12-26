/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Finsupp
public import TauCeti.RingTheory.AdicCompletion.Shift

/-!
# The kernel of the completed backward shift minus a scalar

For `x ∈ I`, the geometric sequences `(xⁿ a)ₙ` belong to the completed direct
sum and are exactly the kernel of the completed endomorphism. Evaluation at
zero identifies this kernel linearly with the completed base ring.
-/

public section

noncomputable section

open Finsupp

namespace AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R) (x : R)

lemma coordinates_map_shiftSub (a : AdicCompletion I (ℕ →₀ R)) (i : ℕ) :
    coordinates I (map I (shiftSub x) a) i =
      coordinates I a (i + 1) - x • coordinates I a i := by
  let e := FunLike.evalLinearMap R (ℕ →₀ R)
  have he : e i ∘ₗ shiftSub x = e (i + 1) - x • e i :=
    LinearMap.ext fun b ↦ shiftSub_apply x b i
  rw [coordinates_apply, map_comp_apply]
  change map I (e i ∘ₗ shiftSub x) a = _
  rw [he, map_sub, LinearMap.sub_apply]
  rw [coordinates_apply, coordinates_apply]
  congr 1
  ext n
  rw [map_val_apply, val_smul, Pi.smul_apply, map_val_apply]
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (a.val n)
  rw [← hb, LinearMap.reduceModIdeal_apply, LinearMap.reduceModIdeal_apply]
  rfl

lemma map_shiftSub_eq_zero_iff (a : AdicCompletion I (ℕ →₀ R)) :
    map I (shiftSub x) a = 0 ↔ ∀ i : ℕ, coordinates I a i = x ^ i • coordinates I a 0 := by
  constructor
  · intro h i
    induction i with
    | zero => simp
    | succ n ih =>
      have he := coordinates_map_shiftSub I x a n
      rw [h, _root_.map_zero, Pi.zero_apply, eq_comm, sub_eq_zero] at he
      rw [he, ih, pow_succ', mul_smul]
  · intro h
    apply coordinates_injective I
    funext i
    rw [coordinates_map_shiftSub, h (i + 1), h i, pow_succ', mul_smul, sub_self,
      _root_.map_zero, Pi.zero_apply]

variable {I x}

lemma geometric_mem_range_coordinates (hx : x ∈ I) (a : AdicCompletion I R) :
    (fun i : ℕ ↦ x ^ i • a) ∈ LinearMap.range (coordinates I) := by
  rw [mem_range_coordinates_iff]
  intro n
  refine (Finset.range n).finite_toSet.subset fun i hi ↦ Finset.mem_range.mpr ?_
  by_contra! hn
  exact hi (pow_smul_top_le_ker_eval I n
    (Submodule.smul_mem_smul (Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hx i))
      (Submodule.mem_top : a ∈ (⊤ : Submodule R (AdicCompletion I R)))))

/-- The constant coefficient parametrizes the kernel over the completed ring. -/
def shiftSubKernelEquiv (hx : x ∈ I) :
    LinearMap.ker (map I (shiftSub x)) ≃ₗ[AdicCompletion I R] AdicCompletion I R := by
  let e := (LinearMap.proj 0 ∘ₗ coordinates I).comp (LinearMap.ker (map I (shiftSub x))).subtype
  refine LinearEquiv.ofBijective e ⟨fun a b h ↦ ?_, fun y ↦ ?_⟩
  · change coordinates I a.val 0 = coordinates I b.val 0 at h
    refine Subtype.ext (coordinates_injective I (funext fun i ↦ ?_))
    rw [(map_shiftSub_eq_zero_iff I x a.val).mp a.property i,
      (map_shiftSub_eq_zero_iff I x b.val).mp b.property i, h]
  · obtain ⟨a, ha⟩ := geometric_mem_range_coordinates hx y
    have h0 : coordinates I a 0 = y := by simp [ha]
    refine ⟨⟨a, (map_shiftSub_eq_zero_iff I x a).mpr fun i ↦ ?_⟩, h0⟩
    rw [h0, ha]

lemma not_injective_map_shiftSub (hx : x ∈ I) (hI : I ≠ ⊤) :
    ¬ Function.Injective (map I (shiftSub x)) := by
  intro h
  have he : of I R 1 = 0 := by
    apply (shiftSubKernelEquiv hx).symm.injective
    exact Subtype.ext (h ((LinearMap.mem_ker.mp ((shiftSubKernelEquiv hx).symm _).property).trans
      (LinearMap.mem_ker.mp ((shiftSubKernelEquiv hx).symm _).property).symm))
  have hz := congrArg (eval I R 1) he
  rw [eval_of, _root_.map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    pow_one, show (⊤ : Submodule R R) = (1 : Ideal R) from Ideal.one_eq_top.symm, smul_eq_mul,
    mul_one] at hz
  exact hI ((Ideal.eq_top_iff_one I).mpr hz)

end AdicCompletion
