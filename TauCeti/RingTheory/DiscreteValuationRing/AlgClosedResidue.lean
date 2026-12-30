/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.FieldTheory.IsAlgClosed.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Invariant
import TauCeti.RingTheory.DiscreteValuationRing.Norm
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.IntegralClosure.IsIntegralClosure.Units
import TauCeti.RingTheory.IntegralOrder.DivisionAlgebra
import TauCeti.RingTheory.Invariant.Finite
import TauCeti.RingTheory.LocalRing.Frobenius.Lift
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.LocalRing.ResidueField.Instances
import TauCeti.RingTheory.Norm.Henselian
import TauCeti.RingTheory.Norm.NonZeroDivisors
import TauCeti.RingTheory.Norm.PrimeDegree
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import TauCeti.RingTheory.Trace.Quotient

/-!
# The norm over a henselian discrete valuation ring with algebraically closed residue field

Let `A` be a henselian discrete valuation ring with algebraically closed residue field, and let `B`
be a discrete valuation ring with a finite Galois group `G` over `A`. Then `B` is finite and free
over `A`, and the norm `B → A` is surjective: every element of `A` is a norm. Typical examples of
`A` are the ring of Witt vectors of an algebraically closed field of characteristic `p`, and the
valuation rings of the maximal unramified extension of a local field and of its completion. No
hypothesis is made on the residue characteristic.

The extension is totally ramified, so the norm of a uniformizer `ϖ` of `B` is a uniformizer `π` of
`A`, and it is enough to reach the units of `A`.

*Prime degree.* Let `G` have prime order `ℓ`. A unit is a norm modulo `𝔪`, because the residue field
contains `ℓ`th roots. For `n ≥ 1` we look for `z ∈ 𝔪_B ^ n` such that

`N(1 + u z) ≡ 1 + (α u + β u ^ ℓ) π ^ n  mod 𝔪_A ^ (n + 1)`  for all `u ∈ A`,

with `α` or `β` a unit. The equation `α u + β u ^ ℓ = c` can then be solved in the residue field for
every `c`, so that every element of `1 + 𝔪_A ^ n` is a norm from `1 + 𝔪_B ^ n` modulo
`1 + 𝔪_A ^ (n + 1)`. Therefore every unit of `A` is a norm modulo every power of `𝔪_A`. The trace of
`B` over `A` is not identically zero, so that such a unit is a norm by Newton's lemma
(`TauCeti.Algebra.exists_norm_eq_of_forall_exists_norm_sub_mem`). By the expansion
`N(1 + x) = 1 + Tr(x) + Tr(y) + N(x)` of `IsGaloisGroup.exists_norm_one_add_eq`, with `y` twice as
deep as `x`, one may take `z = ϖ ^ n` if `Tr(𝔪_B ^ n) ⊆ 𝔪_A ^ (n + 1)`, and otherwise an element of
`𝔪_B ^ m` whose trace is not in `𝔪_A ^ (n + 1)`, for the largest `m` for which there is one. Working
with the largest such `m` avoids the ramification groups, whose jump decides between the two cases
in Serre's treatment.

*General case.* A nilpotent group has a normal subgroup of prime order, so the case of a nilpotent
Galois group follows by induction. In general, let `S` be a Sylow subgroup of `G`. A unit `a` of `A`
is a norm from `B` to the ring `B ^ S` of invariants, so `a ^ [G : S]` is a norm from `B` to `A`.
The indices of the Sylow subgroups have no common divisor.

*Fields.* Let `K` be the fraction field of `A`. The integral closure of `A` in a finite extension of
`K` is again a henselian discrete valuation ring with algebraically closed residue field. So the
norm of every finite separable extension `L/K` is surjective, and so is that of every finite
separable extension of a finite extension of `K`.

## Main results

* `TauCeti.IsDiscreteValuationRing.irreducible_norm_of_isAlgClosed_residueField`: the norm of a
  uniformizer is a uniformizer.
* `TauCeti.IsDiscreteValuationRing.norm_surjective_of_isAlgClosed_residueField`: **the norm is
  surjective**.
* `TauCeti.norm_surjective_of_isAlgClosed_residueField`: the norm of a finite separable extension of
  the fraction field `K` is surjective.
* `TauCeti.norm_surjective_of_isAlgClosed_residueField_of_tower`: the same over a finite
  extension of `K`.
* `TauCeti.exists_units_div_map_eq_of_norm_eq`: Lang's theorem for the units of a finite extension
  of `K`, for a lift of a power of the Frobenius of the residue field. Here the residue field need
  only be separably closed.

## References

* J.-P. Serre, *Local Fields*, Chapter V, §3 (the norm in prime degree) and §4, Proposition 7 (its
  surjectivity when the residue field is algebraically closed).
-/

public section

open IsLocalRing Module

namespace TauCeti.IsDiscreteValuationRing

variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAlgClosed (ResidueField A)] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] [Module.Finite A B] [Module.Free A B]

variable (A) in
/-- In a finite free extension of a discrete valuation ring with algebraically closed residue field,
the norm of a uniformizer is a uniformizer. -/
theorem irreducible_norm_of_isAlgClosed_residueField {ϖ : B} (hϖ : Irreducible ϖ) :
    Irreducible (Algebra.norm A ϖ) := by
  rw [irreducible_norm_iff hϖ, IsLocalRing.inertiaDeg_maximalIdeal]
  exact finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- For a uniformizer `ϖ` of `B` with norm `π`, and every `n`, there is an element `z` in some power
`𝔪_B ^ m` with `m ≥ n`, whose trace `α π ^ n` and norm `β π ^ n` are divisible by `π ^ n` and not
both by `π ^ (n + 1)`, while the trace of `𝔪_B ^ (m + 1)` is divisible by `π ^ (n + 1)`. -/
private theorem exists_trace_eq_and_norm_eq {ϖ : B} (hϖ : Irreducible ϖ) (n : ℕ) :
    ∃ m, n ≤ m ∧
      (∀ x ∈ maximalIdeal B ^ (m + 1), Algebra.trace A B x ∈ maximalIdeal A ^ (n + 1)) ∧
      ∃ z ∈ maximalIdeal B ^ m, ∃ α β : A, (IsUnit α ∨ IsUnit β) ∧
        Algebra.trace A B z = α * Algebra.norm A ϖ ^ n ∧
        Algebra.norm A z = β * Algebra.norm A ϖ ^ n := by
  have hπ := irreducible_norm_of_isAlgClosed_residueField A hϖ
  set π := Algebra.norm A ϖ
  simp only [IsLocalRing.mem_maximalIdeal_pow_iff_dvd hπ.maximalIdeal_eq,
    IsLocalRing.mem_maximalIdeal_pow_iff_dvd hϖ.maximalIdeal_eq]
  by_cases hP : ∀ x, ϖ ^ n ∣ x → π ^ (n + 1) ∣ Algebra.trace A B x
  · -- The trace is negligible in this degree, and the norm of `ϖ ^ n` is `π ^ n`.
    obtain ⟨s, hs⟩ := hP _ dvd_rfl
    exact ⟨n, le_rfl, fun x hx ↦ hP x ((pow_dvd_pow ϖ n.le_succ).trans hx), ϖ ^ n, dvd_rfl,
      π * s, 1, .inr isUnit_one, by rw [hs]; ring, by rw [map_pow, one_mul]⟩
  · -- Take the largest `m` for which the trace is not negligible on `𝔪_B ^ m`.
    classical
    have hex : ∃ m, ∀ x, ϖ ^ m ∣ x → π ^ (n + 1) ∣ Algebra.trace A B x := by
      simpa only [IsLocalRing.mem_maximalIdeal_pow_iff_dvd hπ.maximalIdeal_eq,
        IsLocalRing.mem_maximalIdeal_pow_iff_dvd hϖ.maximalIdeal_eq] using
        Algebra.exists_forall_trace_mem_maximalIdeal_pow (R := A) (S := B) (n + 1)
    have hlt : n < Nat.find hex := by
      refine (Nat.lt_find_iff _ _).2 fun k hk h ↦ hP fun x hx ↦ h x ((pow_dvd_pow ϖ hk).trans hx)
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have hm₁ := Nat.find_spec hex
    have hm₀ := Nat.find_min hex (m := m) (by omega)
    rw [hm] at hm₁
    push Not at hm₀
    obtain ⟨z, hz, hzt⟩ := hm₀
    -- `π z` lies in `𝔪_B ^ (m + 1)`, so `Tr z` is divisible by `π ^ n`, but by no higher power.
    have hϖπ : ϖ ∣ algebraMap A B π :=
      (IsLocalRing.mem_maximalIdeal_iff_dvd hϖ.maximalIdeal_eq).1 (map_nonunit _ _ hπ.not_isUnit)
    obtain ⟨α, hα⟩ : π ^ n ∣ Algebra.trace A B z := by
      have := hm₁ (π • z) (by rw [Algebra.smul_def, pow_succ']; exact mul_dvd_mul hϖπ hz)
      rw [map_smul, smul_eq_mul, pow_succ'] at this
      exact (mul_dvd_mul_iff_left hπ.ne_zero).1 this
    obtain ⟨w, rfl⟩ := hz
    refine ⟨m, by omega, hm₁, ϖ ^ m * w, dvd_mul_right _ _, α, π ^ (m - n) * Algebra.norm A w,
      .inl ?_, by rw [hα, mul_comm], ?_⟩
    · refine (IsLocalRing.isUnit_iff_not_dvd hπ.maximalIdeal_eq).2 ?_
      rintro ⟨s, rfl⟩
      exact hzt ⟨s, by rw [hα]; ring⟩
    · rw [map_mul, map_pow, ← Nat.sub_add_cancel (by omega : n ≤ m), pow_add,
        Nat.add_sub_cancel]
      ring

variable (G : Type*) [Group G] [MulSemiringAction G B] [IsGaloisGroup G A B]

/-- **The correction step.** If the Galois group has prime order, then every element of
`1 + 𝔪_A ^ n` is, modulo `𝔪_A ^ (n + 1)`, the norm of an element of `1 + 𝔪_B ^ n`. -/
private theorem exists_norm_one_add_sub_mem (hG : (Nat.card G).Prime) {n : ℕ} {c : A}
    (hc : c ∈ maximalIdeal A ^ n) :
    ∃ x ∈ maximalIdeal B ^ n, Algebra.norm A (1 + x) - (1 + c) ∈ maximalIdeal A ^ (n + 1) := by
  have : Finite G := Nat.finite_of_card_ne_zero hG.ne_zero
  have hcard : Nat.card G = finrank A B := IsGaloisGroup.card_eq_finrank' G A B
  rcases eq_or_ne n 0 with rfl | hn
  · -- The residue field contains `ℓ`-th roots.
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (residue A (1 + c)) (hcard ▸ hG.pos)
    obtain ⟨u, rfl⟩ := residue_surjective v
    refine ⟨algebraMap A B u - 1, by simp, ?_⟩
    rw [add_sub_cancel, Algebra.norm_algebraMap, zero_add, pow_one, ← residue_eq_zero_iff,
      map_sub, map_pow, hv, sub_self]
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible B
  have hπ := irreducible_norm_of_isAlgClosed_residueField A hϖ
  obtain ⟨m, hnm, hm, z, hz, α, β, hαβ, hα, hβ⟩ :=
    exists_trace_eq_and_norm_eq (A := A) hϖ n
  rw [IsLocalRing.mem_maximalIdeal_pow_iff_dvd hπ.maximalIdeal_eq] at hc
  obtain ⟨c, rfl⟩ := hc
  -- Solve `β u ^ ℓ + α u = c` in the residue field.
  obtain ⟨u, hu⟩ : ∃ u : A, α * u + β * u ^ finrank A B - c ∈ maximalIdeal A := by
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_mul_add_mul_pow_eq (hcard ▸ hG.two_le)
      (hαβ.imp (residue_ne_zero_iff_isUnit _).2 (residue_ne_zero_iff_isUnit _).2) (residue A c)
    obtain ⟨u, rfl⟩ := residue_surjective v
    exact ⟨u, (residue_eq_zero_iff _).1 (by simp [hv])⟩
  refine ⟨u • z, Ideal.pow_le_pow_right hnm (Submodule.smul_of_tower_mem _ u hz), ?_⟩
  obtain ⟨y, hy, h⟩ :=
    IsGaloisGroup.exists_norm_one_add_eq A G hG (Submodule.smul_of_tower_mem _ u hz)
  have hy := hm y (Ideal.pow_le_pow_right (by omega) hy)
  have key := add_mem hy ((pow_succ' (maximalIdeal A) n).ge (Ideal.mul_mem_mul hu
    (Ideal.pow_mem_pow ((mem_maximalIdeal _).2 hπ.not_isUnit) n)))
  rw [h, map_smul, Algebra.smul_def u z, map_mul, Algebra.norm_algebraMap, hα, hβ, smul_eq_mul]
  convert key using 1
  ring

/-- The norm hits every element of `A` if it hits the units, since the norm of a uniformizer is a
uniformizer. -/
private theorem norm_surjective_of_forall_isUnit
    (H : ∀ a : A, IsUnit a → ∃ b : B, Algebra.norm A b = a) :
    Function.Surjective (Algebra.norm A : B → A) := by
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible B
  intro a
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, Algebra.norm_zero⟩
  obtain ⟨n, u, rfl⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha
    (irreducible_norm_of_isAlgClosed_residueField A hϖ)
  obtain ⟨b, hb⟩ := H u u.isUnit
  exact ⟨b * ϖ ^ n, by rw [map_mul, map_pow, hb]⟩

/-- **Approximation by norms.** If the Galois group has prime order, then every unit of `A` is a
norm modulo every power of the maximal ideal. -/
private theorem exists_norm_sub_mem (hG : (Nat.card G).Prime) {a : A} (ha : IsUnit a) (n : ℕ) :
    ∃ b : B, Algebra.norm A b - a ∈ maximalIdeal A ^ n := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    -- Write `a = N(b) (1 + c)`, and multiply `b` by some `1 + x` whose norm is close to `1 + c`.
    obtain ⟨b, hb⟩ := ih
    rcases n.eq_zero_or_pos with rfl | hn
    · obtain ⟨x, -, hx⟩ := exists_norm_one_add_sub_mem (A := A) (B := B) G hG (n := 0) (c := a - 1)
        (by simp)
      exact ⟨1 + x, by simpa using hx⟩
    obtain ⟨v, hv⟩ : IsUnit (Algebra.norm A b) := by
      rw [← residue_ne_zero_iff_isUnit] at ha ⊢
      rwa [sub_eq_zero.1 ((map_sub _ _ _).symm.trans
        ((residue_eq_zero_iff _).2 (Ideal.pow_le_self hn.ne' hb)))]
    obtain ⟨x, -, h⟩ := exists_norm_one_add_sub_mem (A := A) (B := B) G hG (n := n)
      (c := ↑v⁻¹ * (a - Algebra.norm A b))
      (Ideal.mul_mem_left _ _ (by rw [← neg_sub]; exact neg_mem hb))
    refine ⟨b * (1 + x), ?_⟩
    convert Ideal.mul_mem_left _ (Algebra.norm A b) h using 1
    rw [map_mul, ← hv]
    linear_combination (a - v) * v.mul_inv

variable [HenselianLocalRing A]

/-- The norm is surjective if the Galois group has prime order. -/
private theorem norm_surjective_of_prime_card (hG : (Nat.card G).Prime) :
    Function.Surjective (Algebra.norm A : B → A) :=
  have : Finite G := Nat.finite_of_card_ne_zero hG.ne_zero
  norm_surjective_of_forall_isUnit fun _ ha ↦
    Algebra.exists_norm_eq_of_forall_exists_norm_sub_mem (IsGaloisGroup.trace_ne_zero G A B)
      (exists_norm_sub_mem G hG ha)

variable (A B) in
omit [Module.Free A B] [IsGaloisGroup G A B] in
/-- The hypotheses on `A` pass to the ring of invariants of a subgroup of the Galois group. -/
private theorem fixedPoints_subalgebra_aux [SMulCommClass G A B] [Finite G] (H : Subgroup G) :
    Module.Finite A (FixedPoints.subalgebra A B H) ∧
      Module.Finite (FixedPoints.subalgebra A B H) B ∧
      IsAlgClosed (ResidueField (FixedPoints.subalgebra A B H)) ∧
      HenselianLocalRing (FixedPoints.subalgebra A B H) :=
  have : Module.Finite A (FixedPoints.subalgebra A B H) :=
    .of_injective (FixedPoints.subalgebra A B H).val.toLinearMap Subtype.val_injective
  ⟨this, .of_restrictScalars_finite A _ B, IsLocalRing.isAlgClosed_residueField_of_isIntegral A _,
    TauCeti.HenselianLocalRing.of_isIntegral A _⟩

/-- The norm is surjective if the Galois group is nilpotent. -/
private theorem norm_surjective_of_isNilpotent [Finite G] [Group.IsNilpotent G] :
    Function.Surjective (Algebra.norm A : B → A) := by
  induction hN : Nat.card G using Nat.strong_induction_on generalizing B G with | _ N ih =>
  subst hN
  rcases subsingleton_or_nontrivial G with h | h
  · intro a
    refine ⟨algebraMap A B a, ?_⟩
    rw [Algebra.norm_algebraMap, ← IsGaloisGroup.card_eq_finrank' G A B, Nat.card_unique, pow_one]
  -- A normal subgroup `H` of prime order, and the ring `C` of its invariants.
  obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := G)).ne'
  obtain ⟨H, hH, hHn⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hpG
  let C := FixedPoints.subalgebra A B H
  obtain ⟨_, _, _, _⟩ := fixedPoints_subalgebra_aux A B G H
  let := IsGaloisGroup.mulSemiringActionOfNormal G C B H
  let := IsGaloisGroup.mulSemiringActionQuotient G C B H
  have := IsGaloisGroup.smulCommClassQuotient G A C B H
  have := IsGaloisGroup.quotient G A C B H
  have hCB : Function.Surjective (Algebra.norm C : B → C) :=
    norm_surjective_of_prime_card H (hH ▸ hp)
  have hAC : Function.Surjective (Algebra.norm A : C → A) :=
    ih _ (by
      rw [← Subgroup.index, ← H.card_mul_index, hH]
      exact lt_mul_left (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) hp.one_lt) (G ⧸ H) rfl
  intro a
  obtain ⟨c, rfl⟩ := hAC a
  obtain ⟨b, rfl⟩ := hCB c
  exact ⟨b, (Algebra.norm_norm (S := C)).symm⟩

omit [Module.Finite A B] [Module.Free A B] in
include G in
/-- **Surjectivity of the norm.** Let `A` be a henselian discrete valuation ring with algebraically
closed residue field, and `B` a discrete valuation ring with a finite Galois group over `A`. Then
every element of `A` is the norm of an element of `B`. -/
theorem norm_surjective_of_isAlgClosed_residueField [Finite G] :
    Function.Surjective (Algebra.norm A : B → A) := by
  have : Module.Finite A B := Algebra.IsInvariant.moduleFinite A B G
  -- If `A → B` were not injective, `B` would be integral over the residue field of `A`.
  have : FaithfulSMul A B := by
    rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot]
    by_contra h
    have := (RingHom.ker_isPrime (algebraMap A B)).isMaximal h
    exact _root_.IsDiscreteValuationRing.not_isField B (Ring.isField_iff_maximal_bot.2
      (Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A) ⊥ this))
  have : Module.IsTorsionFree A B := Module.isTorsionFree_iff_faithfulSMul.2 this
  -- For a Sylow subgroup `S`, the power `a ^ [G : S]` is a norm, since `a` is a norm from `B` to
  -- the ring of `S`-invariants.
  have key (a : A) (p : ℕ) (hp : p.Prime) :
      ∃ (k : ℕ) (b : B), ¬ p ∣ k ∧ Algebra.norm A b = a ^ k := by
    have : Fact p.Prime := ⟨hp⟩
    let S : Sylow p G := default
    let C := FixedPoints.subalgebra A B S
    obtain ⟨_, _, _, _⟩ := fixedPoints_subalgebra_aux A B G S
    have : Group.IsNilpotent S := S.isPGroup.isNilpotent
    obtain ⟨b, hb⟩ := norm_surjective_of_isNilpotent (A := C) (B := B) S (algebraMap A C a)
    refine ⟨finrank A C, b, ?_, by
      rw [← Algebra.norm_norm (S := C), hb, Algebra.norm_algebraMap]⟩
    have h := (finrank_mul_finrank A C B).trans (IsGaloisGroup.card_eq_finrank' G A B).symm
    rw [← IsGaloisGroup.card_eq_finrank' S C B, ← S.card_mul_index, mul_comm] at h
    rw [Nat.eq_of_mul_eq_mul_left Nat.card_pos h]
    exact S.not_dvd_index
  -- Hence the class of a unit modulo norms has order prime to every `p`, and is trivial.
  refine norm_surjective_of_forall_isUnit ?_
  rintro _ ⟨a, rfl⟩
  suffices a ∈ (Units.map (Algebra.norm A : B →* A)).range by
    obtain ⟨b, rfl⟩ := this
    exact ⟨b, rfl⟩
  rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff, Nat.eq_one_iff_not_exists_prime_dvd]
  intro p hp hdvd
  obtain ⟨k, b, hk, hb⟩ := key a p hp
  refine hk (hdvd.trans (orderOf_dvd_of_pow_eq_one ?_))
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  have hb' : IsUnit b := Algebra.isUnit_norm_iff.1 (hb ▸ a.isUnit.pow k)
  exact ⟨hb'.unit, Units.ext hb⟩

end TauCeti.IsDiscreteValuationRing

/-! ### The norm on the fraction field -/

namespace TauCeti

variable (R K L : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [FiniteDimensional K L]

section IsAlgClosed

variable [HenselianLocalRing R] [IsAlgClosed (ResidueField R)]

/-- The hypotheses on `R` pass to its integral closure in a finite extension of `K`. -/
private theorem integralClosure_aux [Algebra R L] [IsScalarTower R K L] :
    ∃ _ : IsDiscreteValuationRing (integralClosure R L),
      IsFractionRing (integralClosure R L) L ∧
      IsAlgClosed (ResidueField (integralClosure R L)) :=
  have := integralClosure.isDiscreteValuationRing R K L
  ⟨‹_›, integralClosure.isFractionRing_of_finite_extension K L,
    IsLocalRing.isAlgClosed_residueField_of_isIntegral R _⟩

include R in
/-- The norm of a finite Galois extension is surjective. -/
private theorem norm_surjective_of_isGalois [IsGalois K L] :
    Function.Surjective (Algebra.norm K : L → K) := by
  let : Algebra R L := .compHom L (algebraMap R K)
  have : IsScalarTower R K L := .of_algebraMap_eq' rfl
  obtain ⟨_, _, _⟩ := integralClosure_aux R K L
  have : Module.IsTorsionFree R L := .trans_faithfulSMul R K L
  have := IsIntegralClosure.finite R K L (integralClosure R L)
  have := IsIntegralClosure.module_free R K L (integralClosure R L)
  have : IsGaloisGroup Gal(L/K) R (integralClosure R L) := .of_isFractionRing _ R _ K L
  have hR := IsDiscreteValuationRing.norm_surjective_of_isAlgClosed_residueField
    (A := R) (B := integralClosure R L) Gal(L/K)
  intro x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
  obtain ⟨a, rfl⟩ := hR a
  obtain ⟨b, rfl⟩ := hR b
  have hb₀ : algebraMap (integralClosure R L) L b ≠ 0 := by
    rintro h
    rw [(FaithfulSMul.algebraMap_injective _ L).eq_iff' (map_zero _)] at h
    exact nonZeroDivisors.ne_zero hb (h ▸ Algebra.norm_zero)
  refine ⟨algebraMap _ L a / algebraMap _ L b, ?_⟩
  rw [eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb),
    ← Algebra.norm_localization R (nonZeroDivisors R) (Sₘ := L) b, ← map_mul,
    div_mul_cancel₀ _ hb₀, Algebra.norm_localization R (nonZeroDivisors R)]

include R in
/-- **Every element is a norm from every finite separable extension**, for the fraction field `K` of
a henselian discrete valuation ring with algebraically closed residue field. -/
theorem norm_surjective_of_isAlgClosed_residueField [Algebra.IsSeparable K L] :
    Function.Surjective (Algebra.norm K : L → K) := by
  -- It is enough to treat the normal closure of `L`.
  let N := IntermediateField.normalClosure K L (AlgebraicClosure L)
  intro x
  obtain ⟨y, rfl⟩ := norm_surjective_of_isGalois R K N x
  exact ⟨Algebra.norm L y, Algebra.norm_norm⟩

include R K in
/-- **Every element of a finite extension `L/K` is a norm from every finite separable extension
`M/L`.** The field `L` is again the fraction field of a henselian discrete valuation ring with
algebraically closed residue field, the integral closure of `R`. The extension `L/K` need not be
separable. -/
theorem norm_surjective_of_isAlgClosed_residueField_of_tower (M : Type*) [Field M]
    [Algebra L M] [FiniteDimensional L M] [Algebra.IsSeparable L M] :
    Function.Surjective (Algebra.norm L : M → L) := by
  let : Algebra R L := .compHom L (algebraMap R K)
  have : IsScalarTower R K L := .of_algebraMap_eq' rfl
  obtain ⟨_, _, _⟩ := integralClosure_aux R K L
  exact norm_surjective_of_isAlgClosed_residueField (integralClosure R L) L M

end IsAlgClosed

/-! ### Lang's theorem for the units of a finite extension -/

section Lang

variable {R K L} [IsAdicComplete (maximalIdeal R) R] [IsSepClosed (ResidueField R)] [Algebra R L]
  [IsScalarTower R K L]

/-- **Lang's theorem for the units of a finite extension.** Let `R` be a complete discrete valuation
ring with separably closed residue field of characteristic `p`, with an endomorphism `σ` which
lifts the `p ^ f`-power Frobenius of the residue field, where `f ≠ 0`. Let `L` be a finite extension
of the fraction field `K` of `R`, and `φ` an endomorphism of `L` which extends `σ`. Then every `x`
in `L` whose norm to `K` is a unit of `R` has the form `z / φ z`. The elements of `L` whose norm to
`K` is a unit of `R` are precisely the units of the integral closure of `R` in `L`. -/
theorem exists_units_div_map_eq_of_norm_eq {p f : ℕ} [CharP (ResidueField R) p]
    (hf : f ≠ 0) {σ : R →+* R} (hσ : ∀ r, residue R (σ r) = residue R r ^ p ^ f) {φ : L →+* L}
    (hφ : ∀ r, φ (algebraMap R L r) = algebraMap R L (σ r)) {x : L}
    (hx : ∃ u : Rˣ, Algebra.norm K x = algebraMap R K u) : ∃ z : Lˣ, z / φ z = x := by
  -- The integral closure of `R` in `L` is a finite `R`-algebra and again a complete discrete
  -- valuation ring.
  have := integralClosure.isDiscreteValuationRing R K L
  have := IsIntegralClosure.finite_of_isAdicComplete R K L (integralClosure R L)
  have := integralClosure.isFractionRing_of_finite_extension (A := R) K L
  have : IsAdicComplete (maximalIdeal (integralClosure R L)) (integralClosure R L) :=
    .of_finite_of_isLocalRing R _
  have : FaithfulSMul R L := .trans R K L
  have : IsSepClosed (ResidueField (integralClosure R L)) :=
    Algebra.IsAlgebraic.isSepClosed (F := ResidueField R)
  -- `x` and `x⁻¹` are integral, so `x` is a unit `y` of the integral closure.
  have hx₀ : x ≠ 0 := by
    obtain ⟨u, hu⟩ := hx
    exact Algebra.norm_ne_zero_iff.1 (hu ▸ (u.isUnit.map (algebraMap R K)).ne_zero)
  obtain ⟨y, hy⟩ := (IsIntegralClosure.mem_range_unitsMap_algebraMap_iff R
    (A := integralClosure R L) (x := Units.mk0 x hx₀)).2
      ((IntegralOrder.isIntegral_and_isIntegral_inv_iff_exists_norm_eq K).2 hx)
  obtain rfl : algebraMap (integralClosure R L) L y = x := congrArg Units.val hy
  have hint (s) (hs : s ∈ integralClosure R L) : φ s ∈ integralClosure R L :=
    hs.map_of_comp_eq σ φ (RingHom.ext hφ).symm
  let φ' := φ.restrict _ _ hint
  have hφ' (s) : algebraMap _ L (φ' s) = φ (algebraMap _ L s) := φ.coe_restrict_apply _ _ hint s
  have : CharP (ResidueField (integralClosure R L)) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField R) _).injective p
  obtain ⟨z, hz⟩ := IsLocalRing.exists_units_map_eq_mul (IsNoetherian.noetherian _) hf
    (IsLocalRing.residue_eq_pow_of_algebraMap hσ (φ' := φ') fun r ↦
      FaithfulSMul.algebraMap_injective (integralClosure R L) L <| by
        rw [hφ', ← IsScalarTower.algebraMap_apply, hφ, ← IsScalarTower.algebraMap_apply]) y⁻¹
  refine ⟨Units.map (algebraMap (integralClosure R L) L : _ →* L) z, ?_⟩
  have hz' : φ (algebraMap _ L z.val) = algebraMap _ L (y⁻¹).val * algebraMap _ L z.val := by
    rw [← hφ', hz, map_mul]
  have hy : algebraMap _ L y.val * algebraMap _ L (y⁻¹).val = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  refine (div_eq_iff ((_root_.map_ne_zero φ).2 (z.isUnit.map (algebraMap _ L)).ne_zero)).2 ?_
  rw [Units.coe_map, MonoidHom.coe_ofClass, hz', ← mul_assoc, hy, one_mul]

end Lang

end TauCeti
