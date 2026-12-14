/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import Mathlib.Data.Fintype.Prod
public import Mathlib.RingTheory.Filtration

/-!
# Uniform levels of products of `p`-adic integers

This file studies the group `Multiplicative (ι → ℤ_[p])`, the product of `ι` copies of the
additive group of the `p`-adic integers, for an arbitrary index type `ι`. The **uniform level**
`p ^ n` is the range of the coordinatewise `p ^ n`-power map. Its quotient is the product
`ι → ZMod (p ^ n)` of the truncations. The level is a closed characteristic subgroup whose
intersection over all `n` is trivial. For finite `ι` it is open of index `p ^ (n * #ι)`; for
infinite `ι` it is not open as soon as `n` is positive.

The product topology has a neighbourhood basis of **congruence subgroups**, which constrain the
coordinates in a finite set `s` modulo `p ^ n` and leave the other coordinates free. Consequently
every continuous homomorphism from `Multiplicative (ι → ℤ_[p])` to a discrete group factors
through such a congruence subgroup and hence through a uniform level, and its range is a
`p`-group; in particular every finite continuous quotient is a finite `p`-group. These are
the group-theoretic inputs for the uniform layers of a multivariate `ℤ_p`-extension.

## Main results

* `TauCeti.padicIntPiToZModPow`: coordinatewise reduction modulo `p ^ n`, as a continuous
  homomorphism to `Multiplicative (ι → ZMod (p ^ n))`.
* `TauCeti.padicIntPiPowSubgroup`: the uniform level, the kernel of that reduction, equivalently
  the range of the coordinatewise `p ^ n`-power map. It is closed
  (`isClosed_padicIntPiPowSubgroup`) and characteristic (`characteristic_padicIntPiPowSubgroup`),
  the levels are antitone (`padicIntPiPowSubgroup_antitone`), and their intersection is trivial
  (`iInf_padicIntPiPowSubgroup_eq_bot`).
* `TauCeti.padicIntPiPowEquiv`: the coordinatewise `p ^ n`-power map, as a topological
  isomorphism onto the uniform level.
* `TauCeti.padicIntPiQuotientEquiv`: the quotient by the uniform level, topologically isomorphic
  to `Multiplicative (ι → ZMod (p ^ n))`.
* `TauCeti.padicIntPiLevel`: for finite `ι`, the uniform level as an open normal subgroup, of
  index `p ^ (n * Nat.card ι)` (`index_padicIntPiLevel`). For infinite `ι` and positive `n` it is
  not open (`not_isOpen_padicIntPiPowSubgroup_of_infinite`).
* `TauCeti.padicIntPiCongruenceSubgroup`: the congruence subgroup imposing reductions modulo
  `p ^ n` at the coordinates in a finite set. Every open subgroup contains one
  (`exists_padicIntPiCongruenceSubgroup_le`).
* `TauCeti.exists_padicIntPiCongruenceSubgroup_le_ker`: a continuous homomorphism to a discrete
  group kills a congruence subgroup, hence a uniform level
  (`exists_padicIntPiPowSubgroup_le_ker`), and factors through the corresponding quotient
  (`exists_padicIntPiPowSubgroup_lift`). Its range is a `p`-group
  (`isPGroup_range_of_continuous_discrete`).

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.2.
-/

public section

namespace TauCeti

open Multiplicative

universe u

variable (p : ℕ) [Fact p.Prime] (ι : Type u) (n : ℕ)

/-! ## Coordinatewise reduction -/

/-- Coordinatewise reduction modulo `p ^ n` on the additive product `ι → ℤ_[p]`. -/
private noncomputable def padicIntPiToZModPowAdd :
    (ι → ℤ_[p]) →+ (ι → ZMod (p ^ n)) where
  toFun x i := PadicInt.toZModPow n (x i)
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp [map_add]

/-- Coordinatewise reduction modulo `p ^ n` on `ℤ_[p] ^ ι`, written multiplicatively. -/
noncomputable def padicIntPiToZModPow :
    Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative (ι → ZMod (p ^ n)) where
  toFun x := ofAdd (padicIntPiToZModPowAdd p ι n x.toAdd)
  map_one' := by
    apply Multiplicative.toAdd.injective
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp [map_add]
  continuous_toFun := by
    have h : Continuous (padicIntPiToZModPowAdd p ι n) := by
      refine continuous_pi fun i => ?_
      exact (PadicInt.continuous_toZModPow (p := p) n).comp (continuous_apply i)
    exact continuous_ofAdd.comp (h.comp continuous_toAdd)

/-- Coordinatewise reduction modulo `p ^ n` evaluates as the truncation in each coordinate. -/
@[simp]
theorem padicIntPiToZModPow_apply (x : Multiplicative (ι → ℤ_[p])) (i : ι) :
    (padicIntPiToZModPow p ι n x).toAdd i = PadicInt.toZModPow n (x.toAdd i) :=
  (rfl)

/-- Coordinatewise reduction modulo `p ^ n` is surjective, because each coordinate truncation is
surjective. -/
theorem surjective_padicIntPiToZModPow :
    Function.Surjective (padicIntPiToZModPow p ι n) := by
  intro y
  choose x hx using fun i =>
    ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n) (y.toAdd i)
  refine ⟨ofAdd x, ?_⟩
  apply Multiplicative.toAdd.injective
  ext i
  simpa using hx i

/-! ## The uniform level -/

/-- **The uniform level `p ^ n` of `ℤ_[p] ^ ι`.** The subgroup of vectors all of whose
coordinates are divisible by `p ^ n`, equivalently the kernel of the coordinatewise reduction
modulo `p ^ n`.
It is the range of the coordinatewise `p ^ n`-power map
(`padicIntPiPowSubgroup_eq_range`). -/
noncomputable def padicIntPiPowSubgroup : Subgroup (Multiplicative (ι → ℤ_[p])) :=
  (padicIntPiToZModPow p ι n).toMonoidHom.ker

/-- The uniform level `p ^ n` consists of the vectors whose coordinates are divisible by
`p ^ n`. -/
@[simp]
theorem mem_padicIntPiPowSubgroup_iff {x : Multiplicative (ι → ℤ_[p])} :
    x ∈ padicIntPiPowSubgroup p ι n ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ x.toAdd i := by
  rw [padicIntPiPowSubgroup, MonoidHom.mem_ker]
  constructor
  · intro h i
    have h' := congrArg (fun y : Multiplicative (ι → ZMod (p ^ n)) => y.toAdd i) h
    simpa [PadicInt.toZModPow_eq_zero_iff_dvd] using h'
  · intro h
    apply Multiplicative.toAdd.injective
    ext i
    simpa [PadicInt.toZModPow_eq_zero_iff_dvd] using h i

/-- The uniform level `p ^ n` is the range of the coordinatewise `p ^ n`-power map. -/
theorem padicIntPiPowSubgroup_eq_range :
    padicIntPiPowSubgroup p ι n =
      (powMonoidHom (p ^ n) : Multiplicative (ι → ℤ_[p]) →* _).range := by
  ext x
  rw [mem_padicIntPiPowSubgroup_iff, MonoidHom.mem_range]
  constructor
  · intro h
    choose y hy using h
    refine ⟨ofAdd y, ?_⟩
    apply Multiplicative.toAdd.injective
    ext i
    simp [toAdd_pow, nsmul_eq_mul, Nat.cast_pow, hy i]
  · rintro ⟨y, rfl⟩ i
    simp [toAdd_pow, nsmul_eq_mul, Nat.cast_pow]

/-- The coordinatewise `p ^ n`-power map is injective. -/
theorem padicIntPiPow_injective :
    Function.Injective (fun x : Multiplicative (ι → ℤ_[p]) => x ^ p ^ n) := by
  intro x y hxy
  have hp : (p : ℤ_[p]) ^ n ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  apply Multiplicative.toAdd.injective
  funext i
  have h := congrArg (fun z : Multiplicative (ι → ℤ_[p]) => z.toAdd i) hxy
  simp only [toAdd_pow, nsmul_eq_mul, Nat.cast_pow] at h
  exact mul_left_cancel₀ hp h

/-- **The coordinatewise `p ^ n`-power map identifies `ℤ_[p] ^ ι` with the uniform level
`p ^ n`**, as topological groups. It is injective because `ℤ_[p]` has no zero divisors, and its
inverse is continuous because `ℤ_[p] ^ ι` is compact. -/
noncomputable def padicIntPiPowEquiv :
    Multiplicative (ι → ℤ_[p]) ≃ₜ* padicIntPiPowSubgroup p ι n :=
  ContinuousMulEquiv.ofBijectiveOfCompact
    ((powMonoidHom (p ^ n)).codRestrict (padicIntPiPowSubgroup p ι n) fun x =>
      (mem_padicIntPiPowSubgroup_iff p ι n).mpr fun i =>
        ⟨x.toAdd i, by simp [toAdd_pow, nsmul_eq_mul, Nat.cast_pow]⟩)
    ((continuous_pow (p ^ n)).subtype_mk _) <| by
    refine ⟨fun x y hxy => padicIntPiPow_injective p ι n ?_, fun y => ?_⟩
    · have h := congrArg (fun z : padicIntPiPowSubgroup p ι n =>
        (z : Multiplicative (ι → ℤ_[p]))) hxy
      simpa only [MonoidHom.codRestrict_apply, powMonoidHom_apply] using h
    · have hy : (y : Multiplicative (ι → ℤ_[p])) ∈
          (powMonoidHom (p ^ n) : Multiplicative (ι → ℤ_[p]) →* _).range :=
        (padicIntPiPowSubgroup_eq_range p ι n).le y.property
      obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp hy
      exact ⟨x, Subtype.ext hx⟩

/-- The identification `ℤ_[p] ^ ι ≃ p ^ n ℤ_[p] ^ ι` is coordinatewise `t ↦ t ^ p ^ n`. -/
@[simp]
theorem coe_padicIntPiPowEquiv_apply (x : Multiplicative (ι → ℤ_[p])) :
    (padicIntPiPowEquiv p ι n x : Multiplicative (ι → ℤ_[p])) = x ^ p ^ n :=
  -- `simp` cannot use `coe_ofBijectiveOfCompact` here: the codomain of the restricted power map
  -- is the subtype of the subgroup, which matches `padicIntPiPowSubgroup p ι n` only up to
  -- unfolding instances.
  congrArg Subtype.val (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) x)

/-- The uniform level `p ^ n` is closed. -/
theorem isClosed_padicIntPiPowSubgroup :
    IsClosed (padicIntPiPowSubgroup p ι n : Set (Multiplicative (ι → ℤ_[p]))) := by
  have h : (padicIntPiPowSubgroup p ι n : Set (Multiplicative (ι → ℤ_[p]))) =
      (padicIntPiToZModPow p ι n) ⁻¹' {1} := by
    ext x
    simp [padicIntPiPowSubgroup, MonoidHom.mem_ker]
  rw [h]
  exact isClosed_singleton.preimage (padicIntPiToZModPow p ι n).continuous

/-- The uniform level `p ^ n` is characteristic: it is the range of the coordinatewise
`p ^ n`-power map, which every automorphism preserves. -/
theorem characteristic_padicIntPiPowSubgroup :
    (padicIntPiPowSubgroup p ι n).Characteristic := by
  rw [padicIntPiPowSubgroup_eq_range]
  refine Subgroup.characteristic_iff_map_eq.mpr fun φ => ?_
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp hy
    refine MonoidHom.mem_range.mpr ⟨φ z, ?_⟩
    simp [map_pow]
  · intro x hx
    obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp hx
    refine Subgroup.mem_map.mpr ⟨φ.symm z ^ (p ^ n), ?_, ?_⟩
    · exact MonoidHom.mem_range.mpr ⟨φ.symm z, rfl⟩
    · simp [map_pow]

omit n in
/-- The uniform levels are antitone: `p ^ m ℤ_[p] ^ ι ⊆ p ^ n ℤ_[p] ^ ι` for `n ≤ m`. -/
theorem padicIntPiPowSubgroup_antitone : Antitone (padicIntPiPowSubgroup p ι) := by
  intro m n hmn x hx
  rw [mem_padicIntPiPowSubgroup_iff] at hx ⊢
  exact fun i => (pow_dvd_pow (p : ℤ_[p]) hmn).trans (hx i)

omit n in
/-- **The intersection of the uniform levels is trivial.** A `p`-adic integer divisible by every
power of `p` is zero, since the powers of the maximal ideal of `ℤ_[p]` have trivial
intersection. -/
theorem iInf_padicIntPiPowSubgroup_eq_bot :
    (⨅ n, padicIntPiPowSubgroup p ι n) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  rw [Subgroup.mem_bot]
  apply Multiplicative.toAdd.injective
  ext i
  have hdiv : ∀ n, (p : ℤ_[p]) ^ n ∣ x.toAdd i := fun n =>
    (mem_padicIntPiPowSubgroup_iff p ι n).mp (Subgroup.mem_iInf.mp hx n) i
  have hmem : ∀ n, x.toAdd i ∈ IsLocalRing.maximalIdeal ℤ_[p] ^ n := by
    intro n
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hdiv n
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal ℤ_[p])
    (Ideal.IsPrime.ne_top inferInstance)
  have hzero : x.toAdd i = 0 := by
    have hmem' := Ideal.mem_iInf.mpr hmem
    rwa [hbot, Ideal.mem_bot] at hmem'
  rw [hzero]
  simp

/-! ## The quotient by a uniform level -/

/-- **The quotient by the uniform level `p ^ n`** is the product of the truncations
`ι → ZMod (p ^ n)`, as a topological group. -/
noncomputable def padicIntPiQuotientEquiv :
    Multiplicative (ι → ℤ_[p]) ⧸ padicIntPiPowSubgroup p ι n ≃ₜ*
      Multiplicative (ι → ZMod (p ^ n)) :=
  ContinuousMonoidHom.quotientKerEquivOfSurjective (padicIntPiToZModPow p ι n)
    (surjective_padicIntPiToZModPow p ι n)

/-- The quotient isomorphism sends the class of `x` to the coordinatewise reduction of `x`. -/
@[simp]
theorem padicIntPiQuotientEquiv_mk (x : Multiplicative (ι → ℤ_[p])) :
    padicIntPiQuotientEquiv p ι n (QuotientGroup.mk x) = padicIntPiToZModPow p ι n x :=
  ContinuousMonoidHom.quotientKerEquivOfSurjective_apply_mk _ _ x

/-- On each coordinate the quotient isomorphism is the truncation modulo `p ^ n`. -/
theorem padicIntPiQuotientEquiv_mk_apply (x : Multiplicative (ι → ℤ_[p])) (i : ι) :
    (padicIntPiQuotientEquiv p ι n (QuotientGroup.mk x)).toAdd i =
      PadicInt.toZModPow n (x.toAdd i) := by
  rw [padicIntPiQuotientEquiv_mk, padicIntPiToZModPow_apply]

/-! ## The finite-rank levels -/

/-- For finite `ι`, the uniform level `p ^ n` is an open normal subgroup: it is the kernel of a
continuous homomorphism to the finite discrete group `ι → ZMod (p ^ n)`. -/
noncomputable def padicIntPiLevel [Finite ι] :
    OpenNormalSubgroup (Multiplicative (ι → ℤ_[p])) :=
  (⊥ : OpenNormalSubgroup (Multiplicative (ι → ZMod (p ^ n)))).comap
    (padicIntPiToZModPow p ι n).toMonoidHom (padicIntPiToZModPow p ι n).continuous

/-- The underlying subgroup of the finite-rank uniform level is `padicIntPiPowSubgroup`. -/
@[simp]
theorem padicIntPiLevel_toSubgroup [Finite ι] :
    (padicIntPiLevel p ι n).toSubgroup = padicIntPiPowSubgroup p ι n := by
  rw [padicIntPiLevel, OpenNormalSubgroup.toSubgroup_comap, OpenNormalSubgroup.toSubgroup_bot,
    MonoidHom.comap_bot, padicIntPiPowSubgroup]

omit [Fact p.Prime] in
/-- The cardinality of `ι → ZMod (p ^ n)` is `p ^ (n * #ι)`. -/
private theorem natCard_pi_zmod [Finite ι] :
    Nat.card (ι → ZMod (p ^ n)) = p ^ (n * Nat.card ι) := by
  rw [@Nat.card_pi ι (fun _ => ZMod (p ^ n)) (Fintype.ofFinite ι)]
  simp only [Nat.card_zmod]
  rw [Finset.prod_const, @Finset.card_univ ι (Fintype.ofFinite ι),
    ← @Nat.card_eq_fintype_card ι (Fintype.ofFinite ι), ← pow_mul]

/-- **The finite-rank uniform level has index `p ^ (n * #ι)`.** -/
theorem index_padicIntPiLevel [Finite ι] :
    (padicIntPiLevel p ι n).toSubgroup.index = p ^ (n * Nat.card ι) := by
  rw [padicIntPiLevel_toSubgroup, padicIntPiPowSubgroup, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (surjective_padicIntPiToZModPow p ι n),
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd]
  exact natCard_pi_zmod p ι n

/-- **A positive uniform level of an infinite product is not open.** If `ι` is infinite and
`n ≠ 0`, then `ι → ZMod (p ^ n)` is infinite, so the uniform level has infinite index and
cannot be open in the compact group `ℤ_[p] ^ ι`. -/
theorem not_isOpen_padicIntPiPowSubgroup_of_infinite [Infinite ι] (hn : n ≠ 0) :
    ¬ IsOpen (padicIntPiPowSubgroup p ι n : Set (Multiplicative (ι → ℤ_[p]))) := by
  intro hopen
  have hfinite : Finite (Multiplicative (ι → ℤ_[p]) ⧸ padicIntPiPowSubgroup p ι n) :=
    Subgroup.quotient_finite_of_isOpen _ hopen
  have hnt : Nontrivial (ZMod (p ^ n)) :=
    ZMod.nontrivial_iff.mpr (Nat.one_lt_pow hn (Fact.out : p.Prime).one_lt).ne'
  have hinf : Infinite (ι → ZMod (p ^ n)) := Function.infinite_of_left
  exact hinf.not_finite (Finite.of_equiv _ (padicIntPiQuotientEquiv p ι n).toEquiv)

/-! ## Congruence subgroups -/

/-- The homomorphism that reduces the coordinates in a finite set `s` modulo `p ^ n` and forgets
the other coordinates. -/
noncomputable def padicIntPiCongruenceHom (s : Finset ι) :
    Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative (s → ZMod (p ^ n)) where
  toFun x := ofAdd fun i : s => PadicInt.toZModPow n (x.toAdd (i : ι))
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext i
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext i
    simp [map_add]
  continuous_toFun := by
    refine continuous_ofAdd.comp (continuous_pi fun i => ?_)
    exact (PadicInt.continuous_toZModPow (p := p) n).comp <|
      (continuous_apply (i : ι)).comp continuous_toAdd

/-- The congruence homomorphism evaluates as the truncation in each retained coordinate. -/
@[simp]
theorem padicIntPiCongruenceHom_apply (s : Finset ι) (x : Multiplicative (ι → ℤ_[p]))
    (i : s) :
    (padicIntPiCongruenceHom p ι n s x).toAdd i = PadicInt.toZModPow n (x.toAdd (i : ι)) :=
  (rfl)

/-- **The congruence subgroup of a finite set of coordinates.** It consists of the vectors whose
coordinates in `s` are divisible by `p ^ n`; the other coordinates are unconstrained. -/
noncomputable def padicIntPiCongruenceSubgroup (s : Finset ι) :
    OpenNormalSubgroup (Multiplicative (ι → ℤ_[p])) :=
  (⊥ : OpenNormalSubgroup (Multiplicative (s → ZMod (p ^ n)))).comap
    (padicIntPiCongruenceHom p ι n s).toMonoidHom (padicIntPiCongruenceHom p ι n s).continuous

/-- The congruence subgroup consists of the vectors whose coordinates in `s` are divisible by
`p ^ n`. -/
theorem mem_padicIntPiCongruenceSubgroup_iff {s : Finset ι}
    {x : Multiplicative (ι → ℤ_[p])} :
    x ∈ (padicIntPiCongruenceSubgroup p ι n s).toSubgroup ↔
      ∀ i : s, (p : ℤ_[p]) ^ n ∣ x.toAdd (i : ι) := by
  rw [padicIntPiCongruenceSubgroup, OpenNormalSubgroup.toSubgroup_comap,
    OpenNormalSubgroup.toSubgroup_bot, MonoidHom.comap_bot, MonoidHom.mem_ker]
  constructor
  · intro h i
    have h' := congrArg (fun y : Multiplicative (s → ZMod (p ^ n)) => y.toAdd i) h
    simpa [PadicInt.toZModPow_eq_zero_iff_dvd] using h'
  · intro h
    apply Multiplicative.toAdd.injective
    ext i
    simpa [PadicInt.toZModPow_eq_zero_iff_dvd] using h i

/-- A uniform level is contained in every congruence subgroup with the same `n`. -/
theorem padicIntPiPowSubgroup_le_congruenceSubgroup (s : Finset ι) :
    padicIntPiPowSubgroup p ι n ≤ (padicIntPiCongruenceSubgroup p ι n s).toSubgroup := by
  intro x hx
  rw [mem_padicIntPiCongruenceSubgroup_iff]
  intro i
  exact (mem_padicIntPiPowSubgroup_iff p ι n).mp hx (i : ι)

omit n in
/-- **The congruence subgroups form a neighbourhood basis of `1`.** Every open subgroup of
`ℤ_[p] ^ ι` contains the congruence subgroup of some finite set of coordinates and some `n`. -/
theorem exists_padicIntPiCongruenceSubgroup_le
    (U : OpenSubgroup (Multiplicative (ι → ℤ_[p]))) :
    ∃ (s : Finset ι) (n : ℕ),
      (padicIntPiCongruenceSubgroup p ι n s).toSubgroup ≤ U.toSubgroup := by
  classical
  let U' : Set (ι → ℤ_[p]) := {x | ofAdd x ∈ U.toSubgroup}
  have hU'open : IsOpen U' := U.isOpen.preimage continuous_ofAdd
  have h0 : (0 : ι → ℤ_[p]) ∈ U' := by
    simp [U']
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.mp hU'open 0 h0
  -- Each constrained coordinate has a congruence `p ^ m ℤ_p` inside its prescribed
  -- neighbourhood of `0`.
  have hex : ∀ i : I, ∃ m : ℕ, ∀ x : ℤ_[p], (p : ℤ_[p]) ^ m ∣ x → x ∈ u i := by
    intro i
    exact exists_pow_dvd_subset_of_mem_nhds p ((hu i i.property).1.mem_nhds (hu i i.property).2)
  choose m hm using hex
  let N : ℕ := (Finset.univ : Finset I).sup m
  refine ⟨I, N, fun x hx => ?_⟩
  have hxpi : x.toAdd ∈ (I : Set ι).pi u := by
    intro i hi
    have hdiv : (p : ℤ_[p]) ^ N ∣ x.toAdd i :=
      (mem_padicIntPiCongruenceSubgroup_iff p ι N (s := I)).mp hx ⟨i, hi⟩
    exact hm ⟨i, hi⟩ (x.toAdd i)
      ((pow_dvd_pow (p : ℤ_[p])
        (Finset.le_sup (Finset.mem_univ (α := I) ⟨i, hi⟩))).trans hdiv)
  simpa [U'] using hIU hxpi

omit n in
/-- A continuous homomorphism from `ℤ_[p] ^ ι` to a discrete group kills a congruence
subgroup. -/
theorem exists_padicIntPiCongruenceSubgroup_le_ker {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : Multiplicative (ι → ℤ_[p]) →ₜ* Q) :
    ∃ (s : Finset ι) (n : ℕ),
      (padicIntPiCongruenceSubgroup p ι n s).toSubgroup ≤ f.toMonoidHom.ker := by
  have hker : IsOpen ((f.toMonoidHom.ker :
      Subgroup (Multiplicative (ι → ℤ_[p]))) : Set (Multiplicative (ι → ℤ_[p]))) := by
    rw [MonoidHom.coe_ker]
    exact (isOpen_discrete ({1} : Set Q)).preimage f.continuous
  exact exists_padicIntPiCongruenceSubgroup_le p ι ⟨f.toMonoidHom.ker, hker⟩

omit n in
/-- A continuous homomorphism from `ℤ_[p] ^ ι` to a discrete group kills a uniform
level. -/
theorem exists_padicIntPiPowSubgroup_le_ker {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : Multiplicative (ι → ℤ_[p]) →ₜ* Q) :
    ∃ n : ℕ, padicIntPiPowSubgroup p ι n ≤ f.toMonoidHom.ker := by
  obtain ⟨s, n, hn⟩ := exists_padicIntPiCongruenceSubgroup_le_ker p ι f
  exact ⟨n, (padicIntPiPowSubgroup_le_congruenceSubgroup p ι n s).trans hn⟩

omit n in
/-- A continuous homomorphism to a discrete group factors through the quotient by a uniform
level. -/
theorem exists_padicIntPiPowSubgroup_lift {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : Multiplicative (ι → ℤ_[p]) →ₜ* Q) :
    ∃ (n : ℕ) (g : Multiplicative (ι → ℤ_[p]) ⧸ padicIntPiPowSubgroup p ι n →* Q),
      g.comp (QuotientGroup.mk' (padicIntPiPowSubgroup p ι n)) = f.toMonoidHom := by
  obtain ⟨n, hn⟩ := exists_padicIntPiPowSubgroup_le_ker p ι f
  refine ⟨n, QuotientGroup.lift _ f.toMonoidHom hn, ?_⟩
  ext x
  simp

omit n in
/-- **The range of a continuous homomorphism to a discrete group is a `p`-group.** -/
theorem isPGroup_range_of_continuous_discrete {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : Multiplicative (ι → ℤ_[p]) →ₜ* Q) :
    IsPGroup p f.toMonoidHom.range := by
  have hker : IsOpen ((f.toMonoidHom.ker :
      Subgroup (Multiplicative (ι → ℤ_[p]))) : Set (Multiplicative (ι → ℤ_[p]))) := by
    rw [MonoidHom.coe_ker]
    exact (isOpen_discrete ({1} : Set Q)).preimage f.continuous
  exact (isProP_multiplicative_pi_padicInt p ι).isPGroup_range f.toMonoidHom hker

omit n in
/-- **Every continuous quotient of `ℤ_[p] ^ ι` by a discrete group is a `p`-group.** In
particular, every finite continuous quotient is a finite `p`-group. -/
theorem isPGroup_of_surjective_continuous_discrete {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : Multiplicative (ι → ℤ_[p]) →ₜ* Q)
    (hf : Function.Surjective f) : IsPGroup p Q := by
  have h := isPGroup_range_of_continuous_discrete p ι f
  rw [MonoidHom.range_eq_top.mpr hf] at h
  exact h.of_equiv Subgroup.topEquiv

end TauCeti
