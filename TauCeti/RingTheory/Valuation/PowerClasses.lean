/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.Valuation.PrincipalMaximalIdeal
import TauCeti.RingTheory.Valuation.UnitGroup

/-!
# Valuations on fields with finitely many classes of `p`-th powers

Let `A` be a valuation subring of a field `K` whose residue field has characteristic `p`, and
suppose that `Kˣ` has finitely many classes modulo `p`-th powers. This is the case, for instance,
for finite extensions of `ℚ_p`, and, by Kummer theory, for fields of characteristic different from
`p` whose absolute Galois group has finitely many open subgroups of each index. Pop's lemma says
that this finiteness constrains the valuation severely:

* the residue field is perfect
  (`ValuationSubring.perfectField_residueField_of_finite_quotient_range_powMonoidHom`);
* if the value group is archimedean, the maximal ideal of `A` is principal, or every value is a
  `p`-th power
  (`ValuationSubring.isPrincipal_maximalIdeal_or_forall_exists_valuation_eq_pow`);
* if the maximal ideal of `A` is principal and `A ≠ ⊤`, the residue field is finite
  (`ValuationSubring.finite_residueField_of_finite_quotient_range_powMonoidHom`).

None of them needs `K` to have characteristic `0`. A principal maximal ideal means that the
value group has a largest element below `1`; this does not force the value group to be
archimedean.

The first statement holds because a unit of `A` that is an `n`-th power in `K` is the `n`-th power
of a unit of `A`, so that the residue field inherits finitely many classes of `p`-th powers
(`ValuationSubring.finite_quotient_range_powMonoidHom_residueField`), and a field of
characteristic `p` with this property is perfect
(`TauCeti.perfectField_of_finite_quotient_range_powMonoidHom`).
The other two compare `y ^ p - 1` with `(y - 1) ^ p`: they differ by a multiple of `p (y - 1)`
(`ValuationSubring.valuation_pow_sub_one_sub_pow_le`), so a principal unit that is a `p`-th power
is either very close to `1` or has a `p`-th power as its distance to `1`. For a generator `π` of
the maximal ideal, the units `1 + c π`, with `c` running through representatives of the residue
field, therefore lie in pairwise distinct classes. For the archimedean dichotomy, a finite set of
representatives of the classes meeting `1 + 𝔪` bounds the values below `1` that can fail to be
`p`-th powers.

## Main results

* `ValuationSubring.finite_quotient_range_powMonoidHom_residueField`: finitely many classes of
  `n`-th powers in `Kˣ` give finitely many in the units of the residue field.
* `ValuationSubring.valuation_sub_one_lt_one_of_valuation_pow_sub_one_lt_one`: if `y ^ p` is a
  principal unit, so is `y`.
* `ValuationSubring.valuation_pow_sub_one_sub_pow_le`: `|y ^ p - 1 - (y - 1) ^ p| ≤ |p| |y - 1|`
  for a prime `p` and `|y - 1| ≤ 1`.
* `ValuationSubring.perfectField_residueField_of_finite_quotient_range_powMonoidHom`,
  `ValuationSubring.isPrincipal_maximalIdeal_or_forall_exists_valuation_eq_pow`,
  `ValuationSubring.finite_residueField_of_finite_quotient_range_powMonoidHom`: Pop's lemma.

## References

* L. Gitin, J. Koenigsmann, B. Stock, *The Galois characterisation of p-adically closed fields —
  a modern perspective*, arXiv:2602.08095, Lemma 3.20.
* F. Pop, *Galoissche Kennzeichnung p-adisch abgeschlossener Körper*, J. reine angew. Math. 392
  (1988), 145–175, Korollar 2.7.
-/

public section

open IsLocalRing

namespace ValuationSubring

variable {K : Type*} [Field K] (A : ValuationSubring K) {p : ℕ}

/-- **Power classes of the residue field.** If `Kˣ` has finitely many classes modulo `n`-th
powers, so does the unit group of the residue field of any valuation subring: a unit of `A` that
is an `n`-th power in `K` is the `n`-th power of a unit of `A`. -/
theorem finite_quotient_range_powMonoidHom_residueField (n : ℕ)
    (h : Finite (Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)) :
    Finite ((ResidueField A)ˣ ⧸ (powMonoidHom n : (ResidueField A)ˣ →* _).range) := by
  set φ := (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).comp A.unitGroup.subtype
  set ψ := (QuotientGroup.mk' (powMonoidHom n : (ResidueField A)ˣ →* _).range).comp
    A.unitGroupToResidueFieldUnits
  -- A unit of `A` that is an `n`-th power in `K` is the `n`-th power of a unit of `A`.
  have hker : φ.ker ≤ ψ.ker := by
    intro u hu
    obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff _).1 (MonoidHom.mem_ker.1 hu)
    simp only [powMonoidHom_apply, Subgroup.coe_subtype] at hy
    rcases eq_or_ne n 0 with rfl | hn
    · have : u = 1 := Subtype.ext (by simpa using hy.symm)
      simp [this]
    · have hyA : y ∈ A.unitGroup := (A.pow_mem_unitGroup_iff hn).1 (hy ▸ u.property)
      have : u = ⟨y, hyA⟩ ^ n := Subtype.ext (by simpa using hy.symm)
      rw [MonoidHom.mem_ker, this, map_pow]
      exact (QuotientGroup.eq_one_iff _).2 ⟨A.unitGroupToResidueFieldUnits ⟨y, hyA⟩, rfl⟩
  have hψ : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective _).comp A.surjective_unitGroupToResidueFieldUnits
  have : Finite (A.unitGroup ⧸ φ.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
  refine Finite.of_surjective (QuotientGroup.lift φ.ker ψ hker) fun b ↦ ?_
  obtain ⟨u, rfl⟩ := hψ b
  exact ⟨u, rfl⟩

variable (p) in
/-- If the residue field has characteristic `p`, then `p` has value less than `1`. -/
theorem valuation_natCast_lt_one [CharP (ResidueField A) p] : A.valuation (p : K) < 1 := by
  have : (p : A) ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  simpa using (A.valuation_lt_one_iff _).1 this

/-- If the residue field has exponential characteristic `p` and `y ^ p` is a principal unit, then
so is `y`: its residue is a `p`-th root of `1`. -/
theorem valuation_sub_one_lt_one_of_valuation_pow_sub_one_lt_one [ExpChar (ResidueField A) p]
    {y : K} (hy : A.valuation (y ^ p - 1) < 1) : A.valuation (y - 1) < 1 := by
  have hp := expChar_ne_zero (ResidueField A) p
  have h1 : A.valuation y = 1 := by
    have := A.valuation.map_eq_of_sub_lt (x := 1) (y := y ^ p) (by simpa using hy)
    rwa [map_pow, map_one, pow_eq_one_iff_left hp] at this
  set ya : A := ⟨y, (A.valuation_le_one_iff y).1 h1.le⟩
  have hm : ya ^ p - 1 ∈ maximalIdeal A := (A.valuation_lt_one_iff _).2 (by simpa [ya] using hy)
  have : ya - 1 ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff] at hm ⊢
    rw [map_sub, map_one] at hm ⊢
    rw [← pow_eq_zero_iff hp, sub_pow_expChar, one_pow, ← map_pow]
    exact hm
  simpa [ya] using (A.valuation_lt_one_iff _).1 this

/-- For a prime `p` and `|y - 1| ≤ 1`, the binomial coefficients `p.choose i`, `0 < i < p`, are
multiples of `p`, so `y ^ p - 1` and `(y - 1) ^ p` differ by at most `|p| |y - 1|`. -/
theorem valuation_pow_sub_one_sub_pow_le (hp : p.Prime) {y : K} (hy : A.valuation (y - 1) ≤ 1) :
    A.valuation (y ^ p - 1 - (y - 1) ^ p) ≤ A.valuation (p : K) * A.valuation (y - 1) := by
  set w : A := ⟨y - 1, (A.valuation_le_one_iff _).1 hy⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (1 : A) w
  have hr' : y ^ p - 1 - (y - 1) ^ p = p * (y - 1) * r := by
    have := congrArg ((↑) : A → K) hr
    simp only [w, one_pow, mul_one] at this
    push_cast at this
    rw [show y = 1 + (y - 1) by ring, this]
    ring
  rw [hr', map_mul, map_mul]
  exact mul_le_of_le_one_right' ((A.valuation_le_one_iff _).2 r.property)

/-- If the residue field has characteristic `p` and `Kˣ` has finitely many classes modulo `p`-th
powers, then `p` is prime: for `p = 0` the field `K`, and with it the residue field, would be
finite. -/
private theorem prime_of_finite_quotient_range_powMonoidHom [CharP (ResidueField A) p]
    (hfin : Finite (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range)) : p.Prime := by
  refine (CharP.char_is_prime_or_zero (ResidueField A) p).resolve_right fun hp ↦ ?_
  subst hp
  have hbot : (powMonoidHom 0 : Kˣ →* Kˣ).range = ⊥ := by
    ext
    simp [eq_comm]
  have : Finite Kˣ := by
    rw [hbot] at hfin
    exact Finite.of_equiv _ QuotientGroup.quotientBot.toEquiv
  have : Finite K := Set.finite_univ_iff.1 <| ((Set.finite_range ((↑) : Kˣ → K)).insert 0).subset
    fun x _ ↦ (eq_or_ne x 0).imp id fun hx ↦ ⟨Units.mk0 x hx, rfl⟩
  have : Finite A := Finite.of_injective _ Subtype.val_injective
  have : Finite (ResidueField A) := Finite.of_surjective _ residue_surjective
  exact CharP.char_ne_zero_of_finite (ResidueField A) 0 rfl

/-- **Pop's lemma**, perfectness: if `Kˣ` has finitely many classes modulo `p`-th powers and the
residue field of `A` has exponential characteristic `p`, then the residue field is perfect. -/
theorem perfectField_residueField_of_finite_quotient_range_powMonoidHom
    [ExpChar (ResidueField A) p] (hfin : Finite (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range)) :
    PerfectField (ResidueField A) :=
  TauCeti.perfectField_of_finite_quotient_range_powMonoidHom p
    (A.finite_quotient_range_powMonoidHom_residueField p hfin)

/-- If `Kˣ` has finitely many classes modulo `p`-th powers for a prime `p` equal to the residue
characteristic, then the values strictly between some `θ < 1` and `1` are `p`-th powers. Choose a
principal unit in each class meeting the principal units, and let `θ` bound `|p|` and their
distances to `1`. A value `|z|` above `θ` then has `1 + z = a y ^ p` for a chosen `a`, so
`|y ^ p - 1| = |z|`, while `y ^ p - 1` is closer than that to `(y - 1) ^ p`. -/
private theorem exists_lt_one_forall_exists_valuation_eq_pow [CharP (ResidueField A) p]
    (hp : p.Prime) (hfin : Finite (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range)) :
    ∃ θ < 1, ∀ z : K, θ < A.valuation z → A.valuation z < 1 →
      ∃ w : K, A.valuation z = A.valuation w ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  let g : Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range → A.ValueGroup := fun q ↦
    if h : ∃ u : Kˣ, (u : Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) = q ∧
      A.valuation ((u : K) - 1) < 1 then A.valuation ((h.choose : K) - 1) else 0
  have hg (q) : g q < 1 := by
    simp only [g]
    split_ifs with h
    exacts [h.choose_spec.2, zero_lt_one]
  obtain ⟨q₀, hq₀⟩ := Finite.exists_max g
  refine ⟨max (A.valuation (p : K)) (g q₀), max_lt (A.valuation_natCast_lt_one p) (hg q₀),
    fun z hθz hz1 ↦ ?_⟩
  have hu : 1 + z ≠ 0 := fun h ↦ by simpa [h] using A.valuation.map_one_add_of_lt hz1
  have h : ∃ u : Kˣ, (u : Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) = Units.mk0 _ hu ∧
      A.valuation ((u : K) - 1) < 1 := ⟨Units.mk0 _ hu, rfl, by simpa using hz1⟩
  set a := h.choose
  have ha1 : A.valuation ((a : K) - 1) < A.valuation z := by
    have : g (Units.mk0 _ hu) = A.valuation ((a : K) - 1) := by
      simp only [g, h, ↓reduceDIte, a]
    exact (this ▸ hq₀ _).trans_lt ((le_max_right _ _).trans_lt hθz)
  have hva : A.valuation (a : K) = 1 := by
    simpa using A.valuation.map_one_add_of_lt (x := (a : K) - 1) h.choose_spec.2
  obtain ⟨y, hy⟩ := QuotientGroup.eq.1 h.choose_spec.1
  have hy' : (y : K) ^ p - 1 = (z - ((a : K) - 1)) / a := by
    have := congrArg Units.val hy
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0] at this
    rw [this]
    field_simp
    ring
  have hval : A.valuation ((y : K) ^ p - 1) = A.valuation z := by
    rw [hy', map_div₀, hva, div_one, A.valuation.map_sub_eq_of_lt_left ha1]
  have hy1 := A.valuation_sub_one_lt_one_of_valuation_pow_sub_one_lt_one (hval ▸ hz1)
  refine ⟨y - 1, ?_⟩
  rw [← hval, ← map_pow]
  refine (A.valuation.map_eq_of_sub_lt ?_).symm
  rw [Valuation.map_sub_swap]
  calc _ ≤ A.valuation (p : K) * A.valuation ((y : K) - 1) :=
        A.valuation_pow_sub_one_sub_pow_le hp hy1.le
    _ ≤ A.valuation (p : K) := mul_le_of_le_one_right' hy1.le
    _ ≤ _ := le_max_left _ _
    _ < A.valuation ((y : K) ^ p - 1) := hval ▸ hθz

/-- In an archimedean value group, if `|e| < 1` is a `p`-th power and so is every value in
`(|e|, 1)`, then every value is a `p`-th power: it is `|e| ^ k` times a value in `(|e|, 1]`. -/
private theorem forall_exists_valuation_eq_pow_of_lt [MulArchimedean A.ValueGroupˣ] (hp : p ≠ 0)
    {e : K} (he0 : e ≠ 0) (he1 : A.valuation e < 1)
    (h : ∀ z : K, A.valuation e ≤ A.valuation z → A.valuation z < 1 →
      ∃ w : K, A.valuation z = A.valuation w ^ p) (x : K) :
    ∃ y : K, A.valuation x = A.valuation y ^ p := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp [hp]⟩
  obtain ⟨we, hwe⟩ := h e le_rfl he1
  set ε := Units.mk0 (A.valuation e) (A.valuation.ne_zero_iff.2 he0)
  set γ := Units.mk0 (A.valuation x) (A.valuation.ne_zero_iff.2 hx)
  have hε : 1 < ε⁻¹ := one_lt_inv.2 (Units.val_lt_val.1 (by simpa [ε] using he1))
  obtain ⟨k, hk1, hk2⟩ := (existsUnique_zpow_near_of_one_lt hε γ⁻¹).exists
  have hr1 : γ * ε⁻¹ ^ k ≤ 1 := by
    calc γ * ε⁻¹ ^ k ≤ γ * γ⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel γ
  have hr2 : ε < γ * ε⁻¹ ^ k := by
    calc ε = γ * γ⁻¹ * ε := by group
      _ < γ * ε⁻¹ ^ (k + 1) * ε := by gcongr
      _ = γ * ε⁻¹ ^ k := by group
  set r := x * e ^ (-k)
  have hr : A.valuation r = ((γ * ε⁻¹ ^ k : A.ValueGroupˣ) : A.ValueGroup) := by
    simp [r, γ, ε, map_zpow₀, zpow_neg]
  obtain ⟨wr, hwr⟩ : ∃ wr : K, A.valuation r = A.valuation wr ^ p := by
    rcases (Units.val_le_val.2 hr1).lt_or_eq with hlt | heq
    · exact h r (hr ▸ (Units.val_lt_val.2 hr2).le) (hr ▸ hlt)
    · exact ⟨1, by rw [hr, heq]; simp⟩
  refine ⟨wr * we ^ k, ?_⟩
  have hx' : A.valuation x = A.valuation r * A.valuation e ^ k := by
    simp [r, map_zpow₀, zpow_neg, he0]
  rw [hx', hwr, hwe, map_mul, map_zpow₀, mul_pow]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

/-- **Pop's lemma**, archimedean value groups: if `Kˣ` has finitely many classes modulo `p`-th
powers, the residue field of `A` has characteristic `p` and the value group of `A` is
archimedean, then either the maximal ideal of `A` is principal, so that the value group is
discrete, or every value of `A` is a `p`-th power. -/
theorem isPrincipal_maximalIdeal_or_forall_exists_valuation_eq_pow [CharP (ResidueField A) p]
    [MulArchimedean A.ValueGroupˣ] (hfin : Finite (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range)) :
    (maximalIdeal A).IsPrincipal ∨ ∀ x : K, ∃ y : K, A.valuation x = A.valuation y ^ p := by
  have hp := A.prime_of_finite_quotient_range_powMonoidHom hfin
  refine or_iff_not_imp_left.2 fun hprin ↦ ?_
  obtain ⟨θ, hθ, key⟩ := A.exists_lt_one_forall_exists_valuation_eq_pow hp hfin
  -- As the maximal ideal is not principal, some value `|e|` lies strictly between `θ` and `1`.
  obtain ⟨t, ht⟩ := A.valuation_surjective θ
  have ht1 : A.valuation t < 1 := ht ▸ hθ
  obtain ⟨e, he1, hte⟩ : ∃ e : K, A.valuation e < 1 ∧ θ < A.valuation e := by
    by_contra! H
    exact hprin ⟨⟨⟨t, (A.valuation_le_one_iff t).1 ht1.le⟩,
      (span_eq_maximalIdeal_of_valuation_le ht1 fun y hy ↦ ht ▸ H y hy).symm⟩⟩
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at hte
  exact A.forall_exists_valuation_eq_pow_of_lt hp.ne_zero he0 he1 fun z hz hz1 ↦
    key z (hte.trans_le hz) hz1

/-- If `π ≠ 0` generates the maximal ideal and the residue characteristic is a prime `p`, then a
`p`-th power that is a principal unit is closer to `1` than `π`: `y - 1` is a multiple of `π`,
so `|y ^ p - 1| ≤ max (|p| |π|) (|π| ^ p)`. -/
private theorem valuation_pow_sub_one_lt_of_span_eq_maximalIdeal [CharP (ResidueField A) p]
    (hp : p.Prime) {π : A} (hπ : Ideal.span {π} = maximalIdeal A) (hπ0 : A.valuation (π : K) ≠ 0)
    {y : K} (hy : A.valuation (y ^ p - 1) < 1) : A.valuation (y ^ p - 1) < A.valuation (π : K) := by
  have : Fact p.Prime := ⟨hp⟩
  have hy1 := A.valuation_sub_one_lt_one_of_valuation_pow_sub_one_lt_one hy
  have hyπ := valuation_le_of_span_eq_maximalIdeal hπ hy1
  have h1 : A.valuation (y ^ p - 1 - (y - 1) ^ p) < A.valuation (π : K) :=
    (A.valuation_pow_sub_one_sub_pow_le hp hy1.le).trans_lt
      ((mul_le_mul_right hyπ _).trans_lt
        (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 hπ0) (A.valuation_natCast_lt_one p)))
  have h2 : A.valuation ((y - 1) ^ p) < A.valuation (π : K) := by
    rw [map_pow]
    calc A.valuation (y - 1) ^ p ≤ A.valuation (π : K) ^ p := pow_le_pow_left₀ zero_le hyπ p
      _ < A.valuation (π : K) := pow_lt_self_of_lt_one₀ (pos_iff_ne_zero.2 hπ0)
          (valuation_lt_one_of_span_eq_maximalIdeal hπ) hp.one_lt
  simpa using A.valuation.map_add_lt h1 h2

/-- **Pop's lemma**, discrete value groups: if `Kˣ` has finitely many classes modulo `p`-th
powers, the residue field of `A` has characteristic `p`, and `A ≠ ⊤` has a principal maximal
ideal, then the residue field is finite. -/
theorem finite_residueField_of_finite_quotient_range_powMonoidHom [CharP (ResidueField A) p]
    (hfin : Finite (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range))
    (hprin : (maximalIdeal A).IsPrincipal) (hA : A ≠ ⊤) : Finite (ResidueField A) := by
  have hp := A.prime_of_finite_quotient_range_powMonoidHom hfin
  set π := hprin.generator
  have hπ : Ideal.span {π} = maximalIdeal A := hprin.span_singleton_generator
  have hπ1 : A.valuation (π : K) < 1 := valuation_lt_one_of_span_eq_maximalIdeal hπ
  -- `π ≠ 0`, as the nontrivial valuation has a nonzero value below `1`.
  have hπ0 : A.valuation (π : K) ≠ 0 := by
    have := (not_congr A.eq_top_iff).1 hA
    rw [not_not] at this
    obtain ⟨x, hx0, hx1⟩ := Valuation.IsNontrivial.exists_lt_one (v := A.valuation)
    exact fun h ↦ (A.valuation.ne_zero_iff.2 hx0) (le_antisymm
      (h ▸ valuation_le_of_span_eq_maximalIdeal hπ hx1) zero_le)
  -- The units `1 + c π`, for lifts `c` of the residues, lie in pairwise distinct classes.
  choose c hc using (residue_surjective : Function.Surjective (residue A))
  have hunit (a : ResidueField A) : A.valuation (1 + (c a : K) * π) = 1 := by
    refine Valuation.map_one_add_of_lt _ ?_
    rw [map_mul]
    exact mul_lt_of_le_one_of_lt ((A.valuation_le_one_iff _).2 (c a).property) hπ1
  have hne (a : ResidueField A) : 1 + (c a : K) * π ≠ 0 := by
    intro h
    simpa [h] using hunit a
  refine Finite.of_injective (fun a ↦ (Units.mk0 _ (hne a) :
    Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range)) fun a b hab ↦ ?_
  by_contra hab'
  obtain ⟨y, hy⟩ := QuotientGroup.eq.1 hab
  have hy' : (y : K) ^ p - 1 = ((c b : K) - c a) * π / (1 + (c a : K) * π) := by
    have := congrArg Units.val hy
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0] at this
    rw [this]
    field_simp [hne a]
    ring
  -- The two lifts differ by a unit, so `y ^ p - 1` has the value of `π`, which is too large.
  have hcb : A.valuation ((c b : K) - c a) = 1 := by
    have : c b - c a ∉ maximalIdeal A := by
      rw [← residue_eq_zero_iff, map_sub, hc, hc, sub_eq_zero]
      exact Ne.symm hab'
    have := (A.valuation_lt_one_iff _).not.1 this
    exact le_antisymm ((A.valuation_le_one_iff _).2 (c b - c a).property)
      (not_lt.1 (by simpa using this))
  have hval : A.valuation ((y : K) ^ p - 1) = A.valuation (π : K) := by
    rw [hy', map_div₀, map_mul, hcb, hunit, one_mul, div_one]
  exact (A.valuation_pow_sub_one_lt_of_span_eq_maximalIdeal hp hπ hπ0 (hval ▸ hπ1)).ne hval

end ValuationSubring
