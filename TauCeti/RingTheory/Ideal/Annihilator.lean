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
faithful. For a submodule and its quotient, the product of their annihilators annihilates the
ambient module. The annihilator of an `R`-module `M` vanishes in every `R`-algebra `A` acting
faithfully on the linear maps `M → A`.

Two proper ideals, each the annihilator of the other, are determined in a ring in which two primes
intersect in zero: they are these two primes. For instance, on a reduced curve with two irreducible
components the only such pair consists of the ideals of the components.

In a reduced ring the annihilator of an ideal consists of the functions on the spectrum that vanish
outside the zeros of the ideal.

## Main results

* `Ideal.exists_mem_annihilator_sup_isSMulRegular`: in a reduced Noetherian ring, every ideal
  together with its annihilator contains a nonzerodivisor.
* `Ideal.exists_ne_zero_forall_mul_eq_zero_of_isNilpotent`: a nilpotent ideal of a nontrivial
  ring kills a nonzero element.
* `Ideal.vanishingIdeal_compl_zeroLocus`: in a reduced ring, the vanishing ideal of the
  complement of the zero locus of an ideal is the annihilator of the ideal.
* `Ideal.faithfulSMul_mul`: a product of faithful ideals is faithful.
* `Ideal.annihilator_pow_eq_bot`: the powers of a faithful ideal have zero annihilator.
* `Module.annihilator_le_ker_algebraMap`: if an `R`-algebra `A` acts faithfully on the `R`-linear
  maps `M → A`, the annihilator of `M` vanishes in `A`;
  `LinearEquiv.annihilator_le_ker_algebraMap` is the variant for a faithful `A`-module
  isomorphic to these linear maps.
* `Submodule.annihilator_mul_annihilator_quotient_le`: the product of annihilators in an extension.
* `Ideal.eq_or_eq_of_annihilator_eq`: in a semiring in which two prime left ideals intersect in
  zero, two proper left ideals, each the annihilator of the other, are these two primes.
* `LinearMap.annihilator_smul_top_le_ker`: the target annihilator times the source lies in the
  kernel.
-/

public section

/-- Every linear map kills the multiples of its source by the annihilator of its target. -/
theorem LinearMap.annihilator_smul_top_le_ker {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    Module.annihilator R N • ⊤ ≤ f.ker := by
  have hzero : Module.annihilator R N • (⊤ : Submodule R N) = ⊥ := by
    rw [← Submodule.annihilator_top, Submodule.annihilator_smul]
  simpa only [hzero, LinearMap.ker] using
    Submodule.smul_top_le_comap_smul_top (Module.annihilator R N) f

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
theorem Ideal.faithfulSMul_mul {R : Type*} [Semiring R] (I J : Ideal R) [FaithfulSMul R I]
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

/-- If an `R`-algebra `A`, not necessarily commutative, acts faithfully on the module of `R`-linear
maps `M → A`, then the annihilator of `M` vanishes in `A`. -/
theorem Module.annihilator_le_ker_algebraMap {R A M : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [FaithfulSMul A (M →ₗ[R] A)] :
    annihilator R M ≤ RingHom.ker (algebraMap R A) := by
  refine fun r hr ↦ RingHom.mem_ker.2 (FaithfulSMul.eq_of_smul_eq_smul (α := M →ₗ[R] A) fun φ ↦ ?_)
  ext x
  rw [LinearMap.smul_apply, algebraMap_smul, ← φ.map_smul, mem_annihilator.1 hr, φ.map_zero,
    zero_smul, LinearMap.zero_apply]

/-- If an `R`-algebra `A` acts faithfully on a module isomorphic to that of the `R`-linear maps
`M → A`, then the annihilator of `M` vanishes in `A`. -/
theorem LinearEquiv.annihilator_le_ker_algebraMap {R A M N : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module A N]
    [FaithfulSMul A N] (e : (M →ₗ[R] A) ≃ₗ[A] N) :
    Module.annihilator R M ≤ RingHom.ker (algebraMap R A) :=
  have : FaithfulSMul A (M →ₗ[R] A) := .of_injective e.symm e.symm.injective
  Module.annihilator_le_ker_algebraMap

/-- The product of the annihilators of a submodule and its quotient annihilates the
ambient module. -/
theorem Submodule.annihilator_mul_annihilator_quotient_le {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (S : Submodule R M) :
    S.annihilator * Module.annihilator R (M ⧸ S) ≤ Module.annihilator R M := by
  rw [Submodule.annihilator_quotient]
  refine Ideal.mul_le.mpr fun a ha b hb ↦ Module.mem_annihilator.mpr fun x ↦ ?_
  rw [mul_smul]
  exact Submodule.mem_annihilator.mp ha _ (Submodule.mem_colon.mp hb _ (Set.mem_univ x))

namespace Ideal

/-- **Residual pairs in a ring with two branches.** Let `P` and `Q` be prime left ideals of a
semiring with `P ⊓ Q = 0`; here a left ideal is prime if it is proper and contains a product only if
it contains one of the two factors. Let `I` and `J` be proper left ideals each of which is the
annihilator of the other. Then `I` and `J` are `P` and `Q`, in one of the two orders. The primes `P`
and `Q` may be equal; then `0` is a prime ideal, and there are no such ideals `I` and `J`. -/
theorem eq_or_eq_of_annihilator_eq {R : Type*} [Semiring R] {P Q I J : Ideal R}
    [hP : P.IsPrime] [hQ : Q.IsPrime] (hPQ : P ⊓ Q = ⊥)
    (hI : I.annihilator = J) (hJ : J.annihilator = I) (hI' : I ≠ ⊤) (hJ' : J ≠ ⊤) :
    I = P ∧ J = Q ∨ I = Q ∧ J = P := by
  have hIJ : I * J = ⊥ := by rw [← hJ, Submodule.annihilator_mul]
  have : I.IsTwoSided := hJ ▸ inferInstance
  have : J.IsTwoSided := hI ▸ inferInstance
  have hle {K : Ideal R} (hK : K.IsPrime) : I ≤ K ∨ J ≤ K := or_iff_not_imp_left.mpr fun h y hy ↦ by
    obtain ⟨x, hx, hxK⟩ := not_le_iff_exists_mem_notMem.mp h
    exact (hK.mem_or_mem (hIJ.le.trans bot_le (mul_mem_mul hx hy))).resolve_left hxK
  -- For `a ∈ A` and `k ∈ K` the product `k * a` lies in `A ⊓ B`, so it is zero, and `a * k` has
  -- square zero. Hence `a * k` lies in the prime `A`, and it lies in `K ≤ B`.
  have hmul {A B K : Ideal R} (hA : A.IsPrime) (hAB : A ⊓ B ≤ ⊥) [K.IsTwoSided] (hK : K ≤ B) :
      A ≤ K.annihilator := by
    refine Submodule.le_annihilator_iff.mpr ?_
    rw [smul_eq_mul]
    refine le_bot_iff.mp (mul_le.mpr fun a ha k hk ↦ hAB ⟨?_, hK (K.mul_mem_left a hk)⟩)
    have hka : k * a = 0 := mem_bot.mp (hAB ⟨A.mul_mem_left k ha, hK (K.mul_mem_right a hk)⟩)
    refine or_self_iff.mp (hA.mem_or_mem_of_mul_eq_zero ?_)
    rw [mul_assoc, ← mul_assoc k, hka, zero_mul, mul_zero]
  have hQP : Q ⊓ P ≤ ⊥ := (inf_comm Q P).trans_le hPQ.le
  -- `I` and `J` are nonzero, as their annihilators are proper, so neither is contained in `P ⊓ Q`.
  have hne {K L : Ideal R} (hK : K.annihilator = L) (hL : L ≠ ⊤) : ¬ (K ≤ P ∧ K ≤ Q) := fun h ↦
    hL <| by rw [← hK, le_bot_iff.mp ((le_inf h.1 h.2).trans hPQ.le), Submodule.annihilator_bot]
  rcases hle hP with h₁ | h₁ <;> rcases hle hQ with h₂ | h₂
  · exact absurd ⟨h₁, h₂⟩ (hne hI hJ')
  · exact .inl ⟨le_antisymm h₁ ((hmul hP hPQ.le h₂).trans hJ.le),
      le_antisymm h₂ ((hmul hQ hQP h₁).trans hI.le)⟩
  · exact .inr ⟨le_antisymm h₂ ((hmul hQ hQP h₁).trans hJ.le),
      le_antisymm h₁ ((hmul hP hPQ.le h₂).trans hI.le)⟩
  · exact absurd ⟨h₁, h₂⟩ (hne hJ hI')

/-- In a reduced ring, the vanishing ideal of the complement of the zero locus of an ideal `I` is
the annihilator of `I`. -/
@[simp]
theorem vanishingIdeal_compl_zeroLocus {R : Type*} [CommSemiring R] [IsReduced R] (I : Ideal R) :
    PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus (I : Set R))ᶜ = I.annihilator := by
  have h (K : Ideal R) : PrimeSpectrum.zeroLocus (K : Set R) = Set.univ ↔ K = ⊥ := by
    simp [PrimeSpectrum.zeroLocus_eq_univ_iff, nilradical_eq_zero, Submodule.eq_bot_iff]
  refine eq_of_forall_le_iff fun K ↦ ?_
  calc K ≤ PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus (I : Set R))ᶜ
      ↔ (PrimeSpectrum.zeroLocus (I : Set R))ᶜ ⊆ PrimeSpectrum.zeroLocus K :=
        (PrimeSpectrum.subset_zeroLocus_iff_le_vanishingIdeal _ _).symm
    _ ↔ PrimeSpectrum.zeroLocus ((K * I : Ideal R) : Set R) = Set.univ := by
        simp [PrimeSpectrum.zeroLocus_mul, Set.compl_subset_iff_union, Set.union_comm]
    _ ↔ K ≤ I.annihilator := by rw [h, Submodule.le_annihilator_iff, smul_eq_mul]

end Ideal
