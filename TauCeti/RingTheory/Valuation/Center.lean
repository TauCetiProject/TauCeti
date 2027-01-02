/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Centres of valuations on subrings

A valuation of a ring `K` that is bounded by `1` on the image of a commutative `R`-algebra map
`R → K` determines a prime ideal of `R`: the elements whose images have value strictly below `1`.
When `K` is the fraction field of `R` and the valuation is nontrivial, this centre is nonzero. The
value group may be any linearly ordered commutative group with zero.

For a valuation subring `A` of a field `L` containing the image of `B`, the centre is the ideal of
the elements of `B` that are nonunits of `A`; write `A.IsCenteredAt P` when `A` contains `B` with
centre `P`. For a group acting compatibly on `B` and `L`, the centre of `g • A` is `g • P`; for a
ring automorphism `c` of `L` restricting to an automorphism `τ` of `B`, which need not fix `B`, the
centre of `c • A` is `τ(P)`.

## Main definitions and results

* `Valuation.centerIdeal`: the prime centre of a valuation bounded by `1` on `R`.
* `Valuation.mem_centerIdeal`: membership is equivalent to valuation strictly below `1`.
* `Valuation.notMem_centerIdeal_iff`: off the centre, the valuation takes the value `1`.
* `Valuation.leIdealOfLeOne`: for a valuation bounded by `1` on `R`, the ideal of the elements of
  value at most `γ`, with `Valuation.mem_leIdealOfLeOne`, `Valuation.leIdealOfLeOne_mono` and
  `Valuation.leIdealOfLeOne_pow_le`.
* `Valuation.centerIdeal_ne_bot`: a nontrivial valuation of the fraction field has nonzero centre.
* `Valuation.heightOneSpectrum`: the nonzero prime centre bundled as `HeightOneSpectrum R`.
  This structure records a nonzero prime ideal; it is a height one prime when `R` is Dedekind.
* `Valuation.asIdeal_heightOneSpectrum`: the underlying ideal is the centre ideal.
* `ValuationSubring.IsCenteredAt A P`: `A` contains `B` and `P` is its centre on `B`; it is
  `Valuation.centerIdeal` of the valuation of `A` (`ValuationSubring.IsCenteredAt.eq_centerIdeal`).
* `ValuationSubring.IsCenteredAt.apply_algebraMap_lt_one_iff`,
  `ValuationSubring.IsCenteredAt.apply_algebraMap_eq_one_iff`: the values on `B` of a valuation
  whose valuation subring has centre `P`.
* `Ideal.exists_valuationSubring_isCenteredAt`: every prime of `B` containing the kernel of
  `B → L` is the centre of a valuation subring of `L`.
* `ValuationSubring.isCenteredAt_top_iff`: the centre of `L` itself is the kernel of `B → L`.
* `ValuationSubring.IsCenteredAt.ne_top_of_ne_bot`: a valuation subring with nonzero centre on a
  subring is proper.
* `ValuationSubring.IsCenteredAt.comap`: pulling back a valuation subring along a field map in a
  scalar tower preserves its centre.
* `ValuationSubring.IsCenteredAt.liesOver_maximalIdeal`: the centre of `A` on an algebra over
  `O = A ∩ K` lies over the maximal ideal of `O`.
* `ValuationSubring.IsCenteredAt.le_of_le`,
  `ValuationSubring.IsCenteredAt.exists_isCenteredAt_of_le`: a coarsening `A ≤ A'` contains `B`
  as well, with a smaller centre.
* `ValuationSubring.IsCenteredAt.map_of_isLocalization`: `A` is centred at the extension of `P`
  on a localization of `B` at a submonoid disjoint from `P`.
* `ValuationSubring.IsCenteredAt.residueFieldMap`: the embedding `κ(P) → κ(A)` of the residue field
  at the centre into the residue field of `A`.
* `RingHom.exists_valuationSubring_comp_algebraMap_residueField_eq`: a ring map `B → L` to a field
  specializes along a valuation subring of `L` to `B → κ(P)`, for every prime `P` containing its
  kernel, up to an extension of `κ(P)`.
* `ValuationSubring.IsCenteredAt.smul`: the centre of `g • A` is `g • P`.
* `ValuationSubring.IsCenteredAt.ringEquiv_smul`: for a ring automorphism `c` of `L` restricting
  to `τ` on `B`, the centre of `c • A` is `τ(P)`.

The comparison of a valuation subring with the localization at its centre is in
`TauCeti/RingTheory/Valuation/LocalizationAtCenter.lean`.

## Provenance

`ValuationSubring.IsCenteredAt.smul_sub_pow_mem_of_forall`, which restricts a `q`-power
congruence from a valuation subring to its centre, is adapted from the restriction argument of
the `riemann-hypothesis` formalisation (https://github.com/leanprover-community/riemann-hypothesis,
branch `tc-galois-5-frobenius`, commit `c62bdab14fd`,
`src/Lib/ClassField/Places/FrobeniusComparison.lean`, declaration `New.IsFrob.isArithFrobAt`).
**Adapted, not copied**: it is stated here for any ring `B`, any group acting compatibly on `B`
and `L`, and any exponent `q`, in terms of `ValuationSubring.IsCenteredAt`.
-/

public section

open scoped Pointwise

open IsDedekindDomain

namespace Valuation

variable {R : Type*} [CommRing R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

section CenterIdeal

variable {K : Type*} [Ring K] [Algebra R K] {w : _root_.Valuation K Γ₀}

variable (R) in
/-- The **centre** on `R` of a valuation `w` of `K` that is bounded by `1` on the image of `R`:
the ideal of elements of `R` whose images have valuation strictly below `1`. It is prime
(`Valuation.isPrime_centerIdeal`), and it is nonzero as soon as `w` is nontrivial and `K` is the
fraction field of `R` (`Valuation.centerIdeal_ne_bot`). -/
def centerIdeal (w : _root_.Valuation K Γ₀) (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    Ideal R where
  carrier := {r | w (algebraMap R K r) < 1}
  add_mem' {a b} ha hb := by
    simpa only [Set.mem_ofPred_eq, map_add] using (w.map_add _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c r hr := by
    simpa only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] using
      (mul_le_of_le_one_left' (hR c)).trans_lt hr

/-- An element belongs to the centre ideal exactly when its valuation is strictly below `1`. -/
@[simp]
theorem mem_centerIdeal {r : R} {hR : ∀ r : R, w (algebraMap R K r) ≤ 1} :
    r ∈ centerIdeal R w hR ↔ w (algebraMap R K r) < 1 :=
  Iff.rfl

/-- Off its centre, and only there, a valuation bounded by `1` on `R` takes the value `1`. -/
theorem notMem_centerIdeal_iff {r : R} {hR : ∀ r : R, w (algebraMap R K r) ≤ 1} :
    r ∉ centerIdeal R w hR ↔ w (algebraMap R K r) = 1 := by
  rw [mem_centerIdeal, not_lt, le_antisymm_iff, and_iff_right (hR r)]

/-- The centre of a valuation bounded by `1` on `R` is a prime ideal of `R`. -/
theorem isPrime_centerIdeal (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    (centerIdeal R w hR).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨fun h ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · simpa using (Ideal.eq_top_iff_one _).mp h
  · by_contra! h
    rw [mem_centerIdeal, map_mul, map_mul, notMem_centerIdeal_iff.mp h.1,
      notMem_centerIdeal_iff.mp h.2, mul_one] at hxy
    exact hxy.false

end CenterIdeal

section LeIdealOfLeOne

variable (v : _root_.Valuation R Γ₀)

/-- For a valuation `v` of `R` bounded by `1`, the ideal of the elements of `R` of value at most
`γ`; additively, the elements of value at least `γ`. Since `v` is bounded by `1`, its ring of
integers `v.integer` is all of `R`, and this is the pullback to `R` of Mathlib's ideal
`Valuation.leIdeal` of `v.integer`. For a valuation `w` of a ring `K` bounded by `1` on the image of
`R`, apply it to `w.comap (algebraMap R K)`. -/
def leIdealOfLeOne (hv : ∀ r, v r ≤ 1) (γ : Γ₀) : Ideal R :=
  (v.leIdeal γ).comap ((RingHom.id R).codRestrict v.integer hv)

variable {v}

/-- An element belongs to `v.leIdealOfLeOne hv γ` exactly when its value is at most `γ`. -/
@[simp]
theorem mem_leIdealOfLeOne {hv : ∀ r, v r ≤ 1} {γ : Γ₀} {r : R} :
    r ∈ v.leIdealOfLeOne hv γ ↔ v r ≤ γ :=
  Iff.rfl

/-- The ideals `v.leIdealOfLeOne hv γ` grow with `γ`. -/
theorem leIdealOfLeOne_mono (hv : ∀ r, v r ≤ 1) : Monotone (v.leIdealOfLeOne hv) :=
  fun _ _ h ↦ Ideal.comap_mono (v.leIdeal_mono h)

/-- The `n`-th power of the ideal of elements of value at most `γ` consists of elements of value at
most `γ ^ n`. -/
theorem leIdealOfLeOne_pow_le (hv : ∀ r, v r ≤ 1) (γ : Γ₀) (n : ℕ) :
    v.leIdealOfLeOne hv γ ^ n ≤ v.leIdealOfLeOne hv (γ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact fun r _ ↦ mem_leIdealOfLeOne.mpr (hv r)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
    rw [mem_leIdealOfLeOne, map_mul]
    exact mul_le_mul' (ih ha) hb

end LeIdealOfLeOne

variable {K : Type*} [Field K] [Algebra R K] {w : _root_.Valuation K Γ₀}

/-- The centre of a nontrivial valuation of the fraction field `K` of `R` is a nonzero ideal of
`R`: an element of `K` of value below `1` is a fraction `a / b` whose numerator `a` is a nonzero
element of the centre. -/
theorem centerIdeal_ne_bot [IsFractionRing R K] [w.IsNontrivial]
    (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) : centerIdeal R w hR ≠ ⊥ := by
  obtain ⟨y, hy0, hy1⟩ := IsNontrivial.exists_lt_one (v := w)
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) y
  refine (Submodule.ne_bot_iff _).mpr ⟨a, ?_, ?_⟩
  · rw [mem_centerIdeal, ← hab, map_mul]
    exact (mul_le_of_le_one_right' (hR b)).trans_lt hy1
  · rintro rfl
    exact hy0 ((IsLocalization.map_units K b).mul_left_eq_zero.mp (hab.trans (map_zero _)))

variable [IsFractionRing R K]

variable (R) in
/-- The nonzero prime centre of a nontrivial valuation of `K` bounded by `1` on `R`, bundled
as a `HeightOneSpectrum R`. This is a height one prime when `R` is a Dedekind domain. -/
def heightOneSpectrum (w : _root_.Valuation K Γ₀) [w.IsNontrivial]
    (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) : HeightOneSpectrum R where
  asIdeal := centerIdeal R w hR
  isPrime := isPrime_centerIdeal hR
  ne_bot := centerIdeal_ne_bot hR

-- Parenthesize `rfl` to avoid inferred `@[defeq]`, which would require exposing the definition.
/-- The underlying ideal of `heightOneSpectrum` is the centre ideal. -/
@[simp]
theorem asIdeal_heightOneSpectrum [w.IsNontrivial]
    (hR : ∀ r : R, w (algebraMap R K r) ≤ 1) :
    (heightOneSpectrum R w hR).asIdeal = centerIdeal R w hR := (rfl)

end Valuation

/-! ### Valuation subrings centred at an ideal -/

namespace ValuationSubring

variable {B L : Type*} [CommRing B] [Field L] [Algebra B L]

/-- **A valuation subring centred at a prime.** The valuation subring `A` of `L` contains the
image of `B`, and the elements of `B` that are nonunits of `A` form the ideal `P`. Then `P` is
prime (`ValuationSubring.IsCenteredAt.isPrime`); it is Tau Ceti's `Valuation.centerIdeal` of the
valuation of `A` (`ValuationSubring.IsCenteredAt.eq_centerIdeal`). -/
structure IsCenteredAt (A : ValuationSubring L) (P : Ideal B) : Prop where
  /-- The valuation subring contains the image of `B`. -/
  algebraMap_mem (b : B) : algebraMap B L b ∈ A
  /-- An element of `B` lies in `P` exactly when its image is a nonunit of `A`. -/
  algebraMap_mem_nonunits_iff (b : B) : algebraMap B L b ∈ A.nonunits ↔ b ∈ P

/-- A valuation subring containing the image of `B` is centred at the centre ideal of its
valuation. -/
theorem isCenteredAt_centerIdeal (A : ValuationSubring L)
    (hA : ∀ b : B, A.valuation (algebraMap B L b) ≤ 1) :
    A.IsCenteredAt (A.valuation.centerIdeal B hA) where
  algebraMap_mem b := (A.valuation_le_one_iff _).mp (hA b)
  algebraMap_mem_nonunits_iff b := by rw [mem_nonunits_iff, Valuation.mem_centerIdeal]

/-- **Existence of a valuation subring with a given centre**: every prime ideal `P` of `B` that
contains the kernel of `B → L` is the centre on `B` of some valuation subring of `L`. -/
theorem _root_.Ideal.exists_valuationSubring_isCenteredAt (P : Ideal B) [P.IsPrime]
    (hP : RingHom.ker (algebraMap B L) ≤ P) : ∃ A : ValuationSubring L, A.IsCenteredAt P :=
  have ⟨A, hmem, hnon⟩ := (algebraMap B L).exists_valuationSubring_mem_and_mem_nonunits_iff P hP
  ⟨A, hmem, hnon⟩

/-- The field `L`, as a valuation subring of itself, is centred on `B` exactly at the kernel of
`B → L`. In particular it is centred at `⊥` when `B` embeds in `L`. -/
@[simp]
theorem isCenteredAt_top_iff {P : Ideal B} :
    (⊤ : ValuationSubring L).IsCenteredAt P ↔ P = RingHom.ker (algebraMap B L) := by
  have hker (b : B) :
      algebraMap B L b ∈ (⊤ : ValuationSubring L).nonunits ↔ b ∈ RingHom.ker (algebraMap B L) := by
    simp [mem_nonunits_iff_or]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun _ ↦ mem_top _, fun b ↦ by rw [hker, h]⟩⟩
  ext b
  rw [← h.algebraMap_mem_nonunits_iff, hker]

namespace IsCenteredAt

variable {A : ValuationSubring L} {P Q : Ideal B}

/-- The valuation of `A` is at most `1` on the image of `B`. -/
theorem valuation_algebraMap_le_one (h : A.IsCenteredAt P) (b : B) :
    A.valuation (algebraMap B L b) ≤ 1 :=
  (A.valuation_le_one_iff _).mpr (h.algebraMap_mem b)

/-- The valuation of `A` is below `1` exactly on the image of `P`. -/
theorem valuation_algebraMap_lt_one_iff (h : A.IsCenteredAt P) (b : B) :
    A.valuation (algebraMap B L b) < 1 ↔ b ∈ P := by
  rw [← mem_nonunits_iff, h.algebraMap_mem_nonunits_iff]

/-- The valuation of `A` is `1` exactly on the image of the complement of `P`. -/
theorem valuation_algebraMap_eq_one_iff (h : A.IsCenteredAt P) (b : B) :
    A.valuation (algebraMap B L b) = 1 ↔ b ∉ P := by
  rw [← h.valuation_algebraMap_lt_one_iff, not_lt, le_antisymm_iff,
    and_iff_right (h.valuation_algebraMap_le_one b)]

/-- The image of a natural number has valuation `1` exactly when it is outside the centre. -/
theorem valuation_natCast_eq_one_iff (h : A.IsCenteredAt P) (n : ℕ) :
    A.valuation (n : L) = 1 ↔ (n : B) ∉ P := by
  rw [← map_natCast (algebraMap B L) n, h.valuation_algebraMap_eq_one_iff]

section Valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- A valuation centred at `P` is at most `1` on `B`. -/
theorem apply_algebraMap_le_one (h : v.valuationSubring.IsCenteredAt P) (b : B) :
    v (algebraMap B L b) ≤ 1 :=
  h.algebraMap_mem b

/-- A valuation centred at `P` is less than `1` exactly at the elements of `P`. -/
theorem apply_algebraMap_lt_one_iff (h : v.valuationSubring.IsCenteredAt P) {b : B} :
    v (algebraMap B L b) < 1 ↔ b ∈ P := by
  rw [v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one, h.valuation_algebraMap_lt_one_iff]

/-- A valuation centred at `P` is `1` exactly at the elements outside `P`. -/
theorem apply_algebraMap_eq_one_iff (h : v.valuationSubring.IsCenteredAt P) {b : B} :
    v (algebraMap B L b) = 1 ↔ b ∉ P := by
  rw [← h.apply_algebraMap_lt_one_iff, not_lt]
  exact ⟨ge_of_eq, (h.apply_algebraMap_le_one b).antisymm⟩

end Valuation

/-- The centre is Tau Ceti's `Valuation.centerIdeal` of the valuation of `A`. -/
theorem eq_centerIdeal (h : A.IsCenteredAt P) :
    P = A.valuation.centerIdeal B h.valuation_algebraMap_le_one := by
  ext b
  rw [Valuation.mem_centerIdeal, h.valuation_algebraMap_lt_one_iff]

/-- The centre of a valuation subring is a prime ideal. -/
theorem isPrime (h : A.IsCenteredAt P) : P.IsPrime :=
  h.eq_centerIdeal ▸ Valuation.isPrime_centerIdeal _

/-- A valuation subring has only one centre. -/
theorem unique (h : A.IsCenteredAt P) (h' : A.IsCenteredAt Q) : P = Q := by
  ext b
  rw [← h.algebraMap_mem_nonunits_iff, h'.algebraMap_mem_nonunits_iff]

/-- A valuation subring centred at a nonzero ideal of a ring embedded in `L` is not `L`: a nonzero
element of the centre is a nonzero nonunit. -/
theorem ne_top_of_ne_bot (h : A.IsCenteredAt P) (hB : Function.Injective (algebraMap B L))
    (hP : P ≠ ⊥) : A ≠ ⊤ := by
  rintro rfl
  obtain ⟨b, hbP, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have hb := (h.algebraMap_mem_nonunits_iff b).mpr hbP
  rw [mem_nonunits_iff_or, or_iff_left (not_not.mpr (mem_top _)), map_eq_zero_iff _ hB] at hb
  exact hb0 hb

/-- **The centre along a semilinear ring automorphism**: if `A` is centred at `P` and a ring
automorphism `c` of `L` restricts on `B` to a ring automorphism `τ`, then the translate `c • A` is
centred at the image `τ(P)`. Here `c` need not fix `B`. -/
theorem ringEquiv_smul (h : A.IsCenteredAt P) {c : L ≃+* L} {τ : B ≃+* B}
    (hc : ∀ b, c (algebraMap B L b) = algebraMap B L (τ b)) :
    (c • A).IsCenteredAt (P.map (τ : B →+* B)) where
  algebraMap_mem b := by
    rw [← τ.apply_symm_apply b, ← hc, ← RingAut.smul_def, smul_mem_pointwise_smul_iff]
    exact h.algebraMap_mem _
  algebraMap_mem_nonunits_iff b := by
    rw [← τ.apply_symm_apply b, ← hc, ← RingAut.smul_def, smul_mem_nonunits_pointwise_smul_iff,
      h.algebraMap_mem_nonunits_iff, Ideal.apply_mem_of_equiv_iff]

/-- Pulling back a valuation subring along a field map in a scalar tower preserves its centre. -/
theorem comap {K : Type*} [Field K] [Algebra B K] [Algebra K L] [IsScalarTower B K L]
    (h : A.IsCenteredAt P) : (A.comap (algebraMap K L)).IsCenteredAt P where
  algebraMap_mem b := by
    rw [mem_comap, ← IsScalarTower.algebraMap_apply B K L]
    exact h.algebraMap_mem b
  algebraMap_mem_nonunits_iff b := by
    rw [mem_nonunits_comap, ← IsScalarTower.algebraMap_apply B K L]
    exact h.algebraMap_mem_nonunits_iff b

/-- If a valuation subring `A` of `L` with `A ∩ K = O` is centred at an ideal `P` of an
`O`-algebra `B`, then `P` lies over the maximal ideal of `O`. -/
theorem liesOver_maximalIdeal {K : Type*} [Field K] [Algebra K L] {O : ValuationSubring K}
    [Algebra O B] [IsScalarTower O B L] (h : A.IsCenteredAt P)
    (hA : A.comap (algebraMap K L) = O) : P.LiesOver (IsLocalRing.maximalIdeal O) := by
  subst hA
  refine ⟨Ideal.ext fun o ↦ ?_⟩
  rw [Ideal.mem_under, ← h.algebraMap_mem_nonunits_iff, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply _ K L, ← coe_mem_nonunits_iff, mem_nonunits_comap,
    ValuationSubring.algebraMap_apply]

/-- A valuation subring centred at a prime of `C` is centred at the prime of `B` below it, for a
scalar tower `B → C → L`. -/
theorem under {C : Type*} [CommRing C] [Algebra B C] [Algebra C L] [IsScalarTower B C L]
    {Q : Ideal C} (h : A.IsCenteredAt Q) : A.IsCenteredAt (Q.under B) where
  algebraMap_mem b := by
    rw [IsScalarTower.algebraMap_apply B C L]
    exact h.algebraMap_mem _
  algebraMap_mem_nonunits_iff b := by
    rw [IsScalarTower.algebraMap_apply B C L, h.algebraMap_mem_nonunits_iff, Ideal.mem_under]

/-- A translate of a valuation subring centred at `P` by a map fixing the image of `B` is still
centred at `P`. -/
theorem smul_of_forall_smul_algebraMap {G : Type*} [Group G] [MulSemiringAction G L]
    (h : A.IsCenteredAt P) {g : G} (hg : ∀ b, g • algebraMap B L b = algebraMap B L b) :
    (g • A).IsCenteredAt P where
  algebraMap_mem b := by
    rw [← hg b, mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
    exact h.algebraMap_mem b
  algebraMap_mem_nonunits_iff b := by
    rw [← hg b, smul_mem_nonunits_pointwise_smul_iff]
    exact h.algebraMap_mem_nonunits_iff b

/-- **Centres shrink under coarsening**: if `A ≤ A'` are centred at `P` and `Q` on `B`, then
`Q ≤ P`, as the nonunits of `A'` are nonunits of `A`. -/
theorem le_of_le (h : A.IsCenteredAt P) {A' : ValuationSubring L} (h' : A'.IsCenteredAt Q)
    (hAA' : A ≤ A') : Q ≤ P := fun b hb ↦
  (h.algebraMap_mem_nonunits_iff b).mp
    (nonunits_le_nonunits.mpr hAA' ((h'.algebraMap_mem_nonunits_iff b).mpr hb))

/-- **The centre of a coarsening**: if `A` is centred at `P` on `B` and `A ≤ A'`, then `A'` also
contains `B`, and its centre on `B` is contained in `P`. -/
theorem exists_isCenteredAt_of_le (h : A.IsCenteredAt P) {A' : ValuationSubring L}
    (hAA' : A ≤ A') : ∃ Q ≤ P, A'.IsCenteredAt Q :=
  have h' := A'.isCenteredAt_centerIdeal (B := B) fun b ↦
    (A'.valuation_le_one_iff _).mpr (hAA' (h.algebraMap_mem b))
  ⟨_, h.le_of_le h' hAA', h'⟩

/-- **The centre on a localization**: if `A` is centred at `P` on `B` and `S` is the localization
of `B` at a submonoid `M` disjoint from `P`, compatibly with the maps to `L`, then `A` contains
`S` and is centred at the extension of `P` to `S`: a fraction `b / m` has the value of `b`. -/
theorem map_of_isLocalization {S : Type*} [CommRing S] [Algebra B S] [Algebra S L]
    [IsScalarTower B S L] (M : Submonoid B) [IsLocalization M S] (h : A.IsCenteredAt P)
    (hM : Disjoint (M : Set B) P) : A.IsCenteredAt (P.map (algebraMap B S)) := by
  have hval (b : B) (m : M) : A.valuation (algebraMap S L (IsLocalization.mk' S b m)) =
      A.valuation (algebraMap B L b) := by
    have hm : A.valuation (algebraMap B L m) = 1 :=
      (h.valuation_algebraMap_eq_one_iff _).mpr (Set.disjoint_left.mp hM m.property)
    rw [IsScalarTower.algebraMap_apply B S L b, ← IsLocalization.mk'_spec S b m, map_mul,
      ← IsScalarTower.algebraMap_apply, map_mul, hm, mul_one]
  have hP := h.isPrime
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;> obtain ⟨⟨b, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
  · rw [← valuation_le_one_iff, hval]
    exact h.valuation_algebraMap_le_one b
  · rw [mem_nonunits_iff, hval, h.valuation_algebraMap_lt_one_iff, IsLocalization.mk'_mem_iff,
      ← Ideal.mem_under, IsLocalization.under_map_of_isPrime_disjoint M S hP hM]

/-- **The residue field at the centre embeds in the residue field of `A`**: if `A` is centred at
`P` on `B`, the map `B → A → κ(A)` kills `P` and sends the complement of `P` to units, so it
extends to the residue field `κ(P)`. -/
noncomputable def residueFieldMap [P.IsPrime] (h : A.IsCenteredAt P) :
    P.ResidueField →+* IsLocalRing.ResidueField A :=
  Ideal.ResidueField.lift P
    ((IsLocalRing.residue A).comp ((algebraMap B L).codRestrict A h.algebraMap_mem))
    (fun b hb ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
        ← coe_mem_nonunits_iff]
      exact (h.algebraMap_mem_nonunits_iff b).mpr hb)
    (fun b hb ↦ by
      rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, isUnit_iff_ne_zero, RingHom.comp_apply,
        Ne, IsLocalRing.residue_eq_zero_iff, ← coe_mem_nonunits_iff]
      exact mt (h.algebraMap_mem_nonunits_iff b).mp hb)

/-- The embedding `κ(P) → κ(A)` extends the map `B → A → κ(A)`. -/
@[simp]
theorem residueFieldMap_algebraMap [P.IsPrime] (h : A.IsCenteredAt P) (b : B) :
    h.residueFieldMap (algebraMap B P.ResidueField b) =
      IsLocalRing.residue A ⟨algebraMap B L b, h.algebraMap_mem b⟩ :=
  Ideal.ResidueField.lift_algebraMap _ _ _ _ _

omit [Algebra B L] in
/-- **Specialization along a valuation ring**: let `j : B →+* L` be a ring map to a field and
`P` a prime of `B` containing its kernel. For some valuation subring `A` of `L`, the map `j` factors
through a map `φ : B →+* A`, and `φ` followed by reduction to the residue field `κ(A)` factors
through the residue field `κ(P)`. -/
theorem _root_.RingHom.exists_valuationSubring_comp_algebraMap_residueField_eq (j : B →+* L)
    (P : Ideal B) [P.IsPrime] (hP : RingHom.ker j ≤ P) :
    ∃ (A : ValuationSubring L) (φ : B →+* A) (ψ : P.ResidueField →+* IsLocalRing.ResidueField A),
      (algebraMap A L).comp φ = j ∧
        ψ.comp (algebraMap B P.ResidueField) = (IsLocalRing.residue A).comp φ := by
  let := j.toAlgebra
  obtain ⟨A, h⟩ := P.exists_valuationSubring_isCenteredAt (L := L) hP
  refine ⟨A, (algebraMap B L).codRestrict A h.algebraMap_mem, h.residueFieldMap,
    RingHom.ext fun b ↦ ?_, RingHom.ext h.residueFieldMap_algebraMap⟩
  rw [RingHom.comp_apply, ValuationSubring.algebraMap_apply, RingHom.codRestrict_apply,
    RingHom.algebraMap_toAlgebra]

section Action

variable {G : Type*} [Group G] [MulSemiringAction G B] [MulSemiringAction G L]
  [SMulDistribClass G B L]

/-- **Equivariance of the centre**: if `A` is centred at `P`, then `g • A` is centred at
`g • P`. -/
theorem smul (h : A.IsCenteredAt P) (g : G) : (g • A).IsCenteredAt (g • P) where
  algebraMap_mem b := by
    rw [mem_pointwise_smul_iff_inv_smul_mem, ← algebraMap.smul']
    exact h.algebraMap_mem _
  algebraMap_mem_nonunits_iff b := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← h.algebraMap_mem_nonunits_iff,
      algebraMap.smul', ← smul_mem_nonunits_pointwise_smul_iff (g := g) (x := g⁻¹ • _),
      smul_inv_smul]

/-- The stabilizer of a valuation subring stabilizes its centre. -/
theorem stabilizer_le (h : A.IsCenteredAt P) :
    MulAction.stabilizer G A ≤ MulAction.stabilizer G P := fun g hg ↦
  ((MulAction.mem_stabilizer_iff.mp hg ▸ h.smul g).unique h)

/-- If `g` raises every element of `A` to the `q`-th power modulo the nonunits of `A`, it raises
every element of `B` to the `q`-th power modulo the centre. -/
theorem smul_sub_pow_mem_of_forall (h : A.IsCenteredAt P) {g : G} {q : ℕ}
    (hg : ∀ x ∈ A, g • x - x ^ q ∈ A.nonunits) (b : B) : g • b - b ^ q ∈ P := by
  rw [← h.algebraMap_mem_nonunits_iff, map_sub, map_pow, algebraMap.smul']
  exact hg _ (h.algebraMap_mem b)

end Action

end IsCenteredAt

end ValuationSubring
