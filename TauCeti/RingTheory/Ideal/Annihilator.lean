/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.LinearMap
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Ideals together with their annihilators

In a reduced Noetherian ring, an ideal `J` and its annihilator together contain a nonzerodivisor.
An element killing `J.annihilator ⊔ J` lies in `J.annihilator` and kills itself, so it is
nilpotent, hence zero; Mathlib's `IsSMulRegular.subsingleton_linearMap_iff` turns this into a
regular element of `J.annihilator ⊔ J`.

This is the input that splits an idempotent off the total ring of fractions of a reduced
Noetherian ring with two minimal primes, as in `IsLocalRing.isDomain_of_isIntegrallyClosed`.

A nilpotent ideal of a nontrivial ring, at the other extreme, kills a nonzero element: its last
nonzero power does. By contrast, if no nonzero element kills an ideal, then none kills a power of
it; this applies to invertible ideals. The top ideal is faithful, a product of faithful ideals is
faithful, and a generator of a faithful principal ideal is a nonzerodivisor. For a submodule and
its quotient, the product of their annihilators annihilates the ambient module.

## Main results

* `Ideal.exists_mem_annihilator_sup_isSMulRegular`: in a reduced Noetherian ring, every ideal
  together with its annihilator contains a nonzerodivisor.
* `Ideal.exists_ne_zero_forall_mul_eq_zero_of_isNilpotent`: a nilpotent ideal of a nontrivial
  ring kills a nonzero element.
* `Ideal.faithfulSMul_mul`: a product of faithful ideals is faithful.
* `Ideal.annihilator_pow_eq_bot`: the powers of a faithful ideal have zero annihilator.
* `Ideal.isSMulRegular_of_faithfulSMul_of_eq_span_singleton`: a generator of a faithful principal
  ideal is a nonzerodivisor.
* `Submodule.annihilator_mul_annihilator_quotient_le`: the product of annihilators in an extension.
-/

public section

/-- In a reduced Noetherian ring, every ideal `J` together with its annihilator contains a
nonzerodivisor: some element of `J.annihilator ⊔ J` is regular on `R`. -/
theorem Ideal.exists_mem_annihilator_sup_isSMulRegular {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsReduced R] (J : Ideal R) :
    ∃ b ∈ J.annihilator ⊔ J, IsSMulRegular R b := by
  -- an element killing `J.annihilator ⊔ J` lies in and kills `J.annihilator`, so its square is zero
  have hann (m : R) (hm : ∀ k ∈ J.annihilator ⊔ J, k * m = 0) : m = 0 := by
    have hmI : m ∈ J.annihilator := Submodule.mem_annihilator.2 fun j hj ↦ by
      rw [smul_eq_mul, mul_comm]
      exact hm j (Ideal.mem_sup_right hj)
    exact IsReduced.eq_zero m ⟨2, by rw [pow_two]; exact hm m (Ideal.mem_sup_left hmI)⟩
  -- so every linear map `R ⧸ (J.annihilator ⊔ J) → R` vanishes
  rw [← Ideal.annihilator_quotient (I := J.annihilator ⊔ J)]
  refine IsSMulRegular.subsingleton_linearMap_iff.1 (subsingleton_of_forall_eq 0 fun f ↦ ?_)
  have hmk (r : R) : Ideal.Quotient.mk (J.annihilator ⊔ J) r = r • Ideal.Quotient.mk _ 1 := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one]
  have h0 : f (Ideal.Quotient.mk _ 1) = 0 := hann _ fun k hk ↦ by
    rw [← smul_eq_mul, ← map_smul, ← hmk, Ideal.Quotient.eq_zero_iff_mem.2 hk, map_zero]
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [hmk, map_smul, h0, smul_zero, LinearMap.zero_apply]

/-- A nilpotent ideal `I` of a nontrivial commutative ring kills a nonzero element: every nonzero
element of the last nonzero power of `I` will do. -/
theorem Ideal.exists_ne_zero_forall_mul_eq_zero_of_isNilpotent {R : Type*} [CommSemiring R]
    [Nontrivial R] {I : Ideal R} (hI : IsNilpotent I) : ∃ s ≠ 0, ∀ x ∈ I, x * s = 0 := by
  obtain ⟨s, hsmem, hs⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (pow_pred_nilpotencyClass hI)
  refine ⟨s, hs, fun x hx ↦ ?_⟩
  have hmem := Ideal.mul_mem_mul hx hsmem
  rwa [← pow_succ', Nat.sub_add_cancel (pos_nilpotencyClass_iff.mpr hI), pow_nilpotencyClass hI,
    Ideal.zero_eq_bot, Ideal.mem_bot] at hmem

/-- The top ideal of a semiring `R` is a faithful `R`-module. -/
instance Ideal.faithfulSMul_top {R : Type*} [Semiring R] : FaithfulSMul R (⊤ : Ideal R) :=
  ⟨fun h ↦ by simpa using congrArg Subtype.val (h ⟨1, Submodule.mem_top⟩)⟩

/-- A product of two faithful ideals is faithful. -/
theorem Ideal.faithfulSMul_mul {R : Type*} [CommSemiring R] (I J : Ideal R) [FaithfulSMul R I]
    [FaithfulSMul R J] : FaithfulSMul R ↥(I * J) := by
  refine ⟨fun {z₁ z₂} h ↦ FaithfulSMul.eq_of_smul_eq_smul (α := I) fun a ↦ Subtype.ext ?_⟩
  have ha : z₁ * a = z₂ * a := FaithfulSMul.eq_of_smul_eq_smul (α := J) fun b ↦ Subtype.ext <| by
    have h := congrArg Subtype.val (h ⟨a * b, Ideal.mul_mem_mul a.property b.property⟩)
    simpa only [Submodule.coe_smul, smul_eq_mul, mul_assoc] using h
  simpa only [Submodule.coe_smul, smul_eq_mul] using ha

/-- If an ideal `I` is a faithful module, for instance if it is invertible, then only `0` kills
`I ^ n`. For the ideal of a prism `(R, I)`, this says that `R` has no `I ^ n`-torsion (Bhatt and
Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), Lemma 3.7(2) for `M = R`). -/
theorem Ideal.annihilator_pow_eq_bot {R : Type*} [CommSemiring R] (I : Ideal R) [FaithfulSMul R I]
    (n : ℕ) : (I ^ n).annihilator = ⊥ := by
  -- `I ^ n` is faithful, as a product of copies of `I`
  have : FaithfulSMul R ↥(I ^ n) := by
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top]; infer_instance
    | succ n ih => rw [pow_succ']; exact Ideal.faithfulSMul_mul _ _
  refine (Submodule.eq_bot_iff _).2 fun b hb ↦
    FaithfulSMul.eq_of_smul_eq_smul (α := ↥(I ^ n)) fun a ↦ Subtype.ext ?_
  rw [Submodule.coe_smul, zero_smul, Submodule.coe_zero]
  exact Submodule.mem_annihilator.1 hb _ a.property

/-- A generator `x` of a faithful principal ideal `J = (x)` is a nonzerodivisor. -/
theorem Ideal.isSMulRegular_of_faithfulSMul_of_eq_span_singleton {R : Type*} [CommSemiring R]
    {J : Ideal R} [FaithfulSMul R J] {x : R} (h : J = Ideal.span {x}) : IsSMulRegular R x :=
  fun a b (hab : x * a = x * b) ↦ FaithfulSMul.eq_of_smul_eq_smul (α := J) fun w ↦ Subtype.ext <| by
    have hw : (w : R) ∈ Ideal.span {x} := h ▸ w.property
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hw
    simp only [Submodule.coe_smul, smul_eq_mul, ← hc]
    calc a * (c * x) = c * (x * a) := by ac_rfl
      _ = c * (x * b) := by rw [hab]
      _ = b * (c * x) := by ac_rfl

/-- The product of the annihilators of a submodule and its quotient annihilates the
ambient module. -/
theorem Submodule.annihilator_mul_annihilator_quotient_le {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (S : Submodule R M) :
    S.annihilator * Module.annihilator R (M ⧸ S) ≤ Module.annihilator R M := by
  rw [Submodule.annihilator_quotient]
  refine Ideal.mul_le.mpr fun a ha b hb ↦ Module.mem_annihilator.mpr fun x ↦ ?_
  rw [mul_smul]
  exact Submodule.mem_annihilator.mp ha _ (Submodule.mem_colon.mp hb _ (Set.mem_univ x))
