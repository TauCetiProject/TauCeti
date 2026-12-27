/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import TauCeti.RingTheory.Perfection
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Localization.Tower

/-!
# The `p`-root closure and the complete integral closure away from an element

Let `S` be an `R`-algebra and `p` a natural number. A subalgebra `A` of `S` is *`p`-root closed*
if `s ^ p ∈ A` forces `s ∈ A`, and the *`p`-root closure* `R^†_S` of `R` in `S` is the smallest
`p`-root closed subalgebra. For an element `g ∈ R`, the *complete integral closure away from `g`*
`R^*_S` consists of the `s ∈ S` with `g ^ m • s ^ n ∈ R` for one `m` and all `n`. For
`S = R[1/g]` these sit in the chain

```text
R ⊆ R^†_S ⊆ R^+_S ⊆ R^*_S ⊆ completeIntegralClosure R S,
```

where `R^+_S` is the integral closure, the second inclusion needs `p > 0` and the last needs `g`
to be a nonzerodivisor.
`R^*_S` is the set of elements whose powers lie in one finitely generated `R`-submodule of `S`,
which is André's complete integral closure; Mathlib's `completeIntegralClosure` allows any
nonzerodivisor of `R` as multiplier.

For `p > 1`, if `t = t 0 ∈ R` carries compatible `p`-power roots `t (k + 1) ^ p = t k`, the *root
saturation* of a subalgebra `A` is `t^{-1/p^∞}A = {s | t k • s ∈ A for every k}`. For a `p`-root
closed `A` the root saturation is the complete integral closure of `A` away from `t`; in general
`R^*_S ⊆ t^{-1/p^∞}R^†_S`, with equality as soon as `t ^ N` maps `R^†_S` into `R`. Neither
statement needs `t` to be a nonzerodivisor or `S` to be a localisation.

For a nonzerodivisor `ϖ ∈ R`, `R` is `p`-root closed in `R[1/ϖ]` exactly when `ϖ ^ p ∣ x ^ p`
forces `ϖ ∣ x` for every `x ∈ R`: a `p`-th root `x / ϖ ^ n` of an element of `R` is rewritten
with a smaller exponent `n` by dividing `x` by `ϖ`. When moreover `ϖ ^ p ∣ p`, this is
Česnavičius–Scholze's criterion for injectivity of the well-defined map `R ⧸ (ϖ) → R ⧸ (ϖ ^ p)`,
`x ↦ x ^ p` (see `TauCeti.frobeniusModPow_injective_iff_isPRootClosed`).

These closures are the ring-theoretic input of André's dictionary between uniform Banach algebras
and their unit balls, where `p`-root closedness, integral closedness and complete integral
closedness of the unit ball are compared, and of the root saturation `g^{-1/p^∞}B°` of the unit ball
of such an algebra.

## Main definitions

* `Subalgebra.IsPRootClosed`: a subalgebra is `p`-root closed.
* `TauCeti.pRootClosure p R S`: the `p`-root closure of `R` in `S`.
* `TauCeti.awayCompleteIntegralClosure g S`: the complete integral closure of `R` in `S` away
  from `g`.
* `Subalgebra.rootSaturation`: the root saturation of a subalgebra along compatible roots.

## Main results

* `TauCeti.pRootClosure_eq_perfectClosure`: in characteristic `p` the `p`-root closure consists of
  the `s` with `s ^ p ^ n ∈ R` for some `n`.
* `TauCeti.pRootClosure_le_integralClosure`,
  `TauCeti.integralClosure_le_awayCompleteIntegralClosure` and
  `TauCeti.awayCompleteIntegralClosure_le_completeIntegralClosure`: the chain of inclusions.
* `TauCeti.mem_awayCompleteIntegralClosure_iff_exists_fg`: over `S = R[1/g]`, membership in the
  complete integral closure away from `g` means that all powers lie in one finitely generated
  submodule.
* `TauCeti.isPRootClosed_bot_iff_of_isLocalizationAway`: for a nonzerodivisor `ϖ`, `R` is `p`-root
  closed in `R[1/ϖ]` iff `ϖ ^ p ∣ x ^ p` forces `ϖ ∣ x` for every `x ∈ R`.
* `TauCeti.map_pRootClosure_le` and `TauCeti.map_awayCompleteIntegralClosure_le`: functoriality
  along commutative squares.
* `Subalgebra.rootSaturation_rootSaturation`: root saturation is idempotent.
* `Subalgebra.isPRootClosed_rootSaturation_bot`: if `t 0` is a nonzerodivisor and `t 0 ∣ z ^ p`
  forces `t 1 ∣ t n * z` for every `n`, then the root saturation of `R` in `R[1/t 0]` is `p`-root
  closed.
* `Subalgebra.IsPRootClosed.restrictScalars_awayCompleteIntegralClosure_eq_rootSaturation`: a
  `p`-root closed subalgebra has the root saturation as its complete integral closure away from `t`.
* `TauCeti.awayCompleteIntegralClosure_le_rootSaturation_pRootClosure` and
  `TauCeti.awayCompleteIntegralClosure_eq_rootSaturation_pRootClosure`: `R^*_S ⊆ t^{-1/p^∞}R^†_S`,
  with equality when `R^†_S ⊆ t^{-N}R`.

## References

* Y. André, *Le lemme d'Abhyankar perfectoïde*, Publ. Math. IHÉS 127 (2018), §2.3.1 (p. 15),
  §2.5.5 and Remarque 2.5.6 (pp. 26–27).
* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, arXiv:1912.10932v3, §2.1.7 and
  (2.1.7.1), p. 13.
* The proof of `TauCeti.awayCompleteIntegralClosure` being a subalgebra follows Mathlib's
  `completeIntegralClosure`.
-/

public section

open scoped nonZeroDivisors

/-! ### `p`-root closed subalgebras -/

namespace Subalgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {p : ℕ}

/-- A subalgebra `A` of `S` is `p`-root closed in `S` if `s ^ p ∈ A` implies `s ∈ A`
(André, *Le lemme d'Abhyankar perfectoïde*, §2.3.1). -/
def IsPRootClosed (A : Subalgebra R S) (p : ℕ) : Prop :=
  ∀ ⦃s : S⦄, s ^ p ∈ A → s ∈ A

/-- Unfolding `IsPRootClosed`. -/
theorem isPRootClosed_iff {A : Subalgebra R S} :
    A.IsPRootClosed p ↔ ∀ s : S, s ^ p ∈ A → s ∈ A :=
  Iff.rfl

/-- A `p`-root closed subalgebra contains every `p`-th root of its elements. -/
theorem IsPRootClosed.mem_of_pow_mem {A : Subalgebra R S} (hA : A.IsPRootClosed p) {s : S}
    (hs : s ^ p ∈ A) : s ∈ A :=
  hA hs

/-- A `p`-root closed subalgebra contains every `p ^ n`-th root of its elements. -/
theorem IsPRootClosed.mem_of_pow_pow_mem {A : Subalgebra R S} (hA : A.IsPRootClosed p) {s : S}
    {n : ℕ} (hs : s ^ p ^ n ∈ A) : s ∈ A := by
  induction n generalizing s with
  | zero => simpa using hs
  | succ n ih => exact hA (ih (by rwa [← pow_mul, ← pow_succ']))

/-- The whole algebra is `p`-root closed. -/
theorem isPRootClosed_top : (⊤ : Subalgebra R S).IsPRootClosed p :=
  fun _ _ ↦ Algebra.mem_top

/-- An intersection of `p`-root closed subalgebras is `p`-root closed. -/
theorem isPRootClosed_sInf {𝒜 : Set (Subalgebra R S)} (h𝒜 : ∀ A ∈ 𝒜, A.IsPRootClosed p) :
    (sInf 𝒜).IsPRootClosed p := fun _ hs ↦
  Algebra.mem_sInf.mpr fun A hA ↦ h𝒜 A hA (Algebra.mem_sInf.mp hs A hA)

/-- An indexed intersection of `p`-root closed subalgebras is `p`-root closed. -/
theorem isPRootClosed_iInf {ι : Sort*} {A : ι → Subalgebra R S}
    (hA : ∀ i, (A i).IsPRootClosed p) : (⨅ i, A i).IsPRootClosed p := fun _ hs ↦
  Algebra.mem_iInf.mpr fun i ↦ hA i (Algebra.mem_iInf.mp hs i)

/-- The intersection of two `p`-root closed subalgebras is `p`-root closed. -/
theorem IsPRootClosed.inf {A B : Subalgebra R S} (hA : A.IsPRootClosed p)
    (hB : B.IsPRootClosed p) : (A ⊓ B).IsPRootClosed p := fun _ hs ↦
  ⟨hA hs.1, hB hs.2⟩

/-- The preimage of a `p`-root closed subalgebra is `p`-root closed. -/
theorem IsPRootClosed.comap {T : Type*} [CommRing T] [Algebra R T] {A : Subalgebra R S}
    (hA : A.IsPRootClosed p) (f : T →ₐ[R] S) : (A.comap f).IsPRootClosed p := fun s hs ↦ by
  rw [mem_comap, map_pow] at hs
  exact hA hs

/-- Restricting scalars does not change `p`-root closedness. -/
@[simp]
theorem isPRootClosed_restrictScalars {R' : Type*} [CommRing R'] [Algebra R R'] [Algebra R' S]
    [IsScalarTower R R' S] {A : Subalgebra R' S} :
    (A.restrictScalars R).IsPRootClosed p ↔ A.IsPRootClosed p :=
  Iff.rfl

/-- For `p > 0` the integral closure is `p`-root closed. -/
theorem isPRootClosed_integralClosure (hp : 0 < p) : (integralClosure R S).IsPRootClosed p :=
  fun _ hs ↦ IsIntegral.of_pow hp hs

end Subalgebra

/-! ### The `p`-root closure -/

namespace TauCeti

open Subalgebra

section PRootClosure

variable (p : ℕ) (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The `p`-root closure `R^†_S` of `R` in `S`: the smallest `p`-root closed subalgebra of `S`
(André, *Le lemme d'Abhyankar perfectoïde*, §2.3.1). -/
def pRootClosure : Subalgebra R S :=
  sInf {A | A.IsPRootClosed p}

variable {p R S}

/-- The `p`-root closure is `p`-root closed. -/
theorem isPRootClosed_pRootClosure : (pRootClosure p R S).IsPRootClosed p :=
  isPRootClosed_sInf fun _ hA ↦ hA

/-- The `p`-root closure lies in every `p`-root closed subalgebra. -/
theorem pRootClosure_le {A : Subalgebra R S} (hA : A.IsPRootClosed p) : pRootClosure p R S ≤ A :=
  sInf_le hA

/-- `R` is `p`-root closed in `S` iff it equals its `p`-root closure. -/
theorem pRootClosure_eq_bot_iff :
    pRootClosure p R S = ⊥ ↔ (⊥ : Subalgebra R S).IsPRootClosed p :=
  ⟨fun h ↦ h ▸ isPRootClosed_pRootClosure, fun h ↦ le_bot_iff.mp (pRootClosure_le h)⟩

/-- A `p`-radicial element, one with `s ^ p ^ n ∈ R` for some `n`, lies in the `p`-root
closure. -/
theorem mem_pRootClosure_of_pow_pow_mem {s : S} {n : ℕ}
    (hs : s ^ p ^ n ∈ (algebraMap R S).range) : s ∈ pRootClosure p R S := by
  obtain ⟨r, hr⟩ := hs
  exact isPRootClosed_pRootClosure.mem_of_pow_pow_mem (hr ▸ algebraMap_mem _ r)

/-- In characteristic `p`, the `p`-radicial elements form a `p`-root closed subalgebra, so they
are the `p`-root closure. -/
theorem pRootClosure_eq_perfectClosure [ExpChar S p] :
    pRootClosure p R S = Subalgebra.perfectClosure R S p := by
  refine le_antisymm (pRootClosure_le fun s hs ↦ ?_) fun s hs ↦ ?_
  · obtain ⟨n, hn⟩ := (Subalgebra.mem_perfectClosure_iff).mp hs
    exact (Subalgebra.mem_perfectClosure_iff).mpr ⟨n + 1, by rwa [pow_succ', pow_mul]⟩
  · obtain ⟨n, r, hr⟩ := (Subalgebra.mem_perfectClosure_iff).mp hs
    exact mem_pRootClosure_of_pow_pow_mem ⟨r, hr⟩

/-- In characteristic `p`, `s` lies in the `p`-root closure iff `s ^ p ^ n ∈ R` for some `n`. -/
theorem mem_pRootClosure_iff_of_expChar [ExpChar S p] {s : S} :
    s ∈ pRootClosure p R S ↔ ∃ n : ℕ, s ^ p ^ n ∈ (algebraMap R S).range := by
  rw [pRootClosure_eq_perfectClosure]
  exact Subalgebra.mem_perfectClosure_iff

/-- For `p > 0` the `p`-root closure lies in the integral closure. -/
theorem pRootClosure_le_integralClosure (hp : 0 < p) : pRootClosure p R S ≤ integralClosure R S :=
  pRootClosure_le (isPRootClosed_integralClosure hp)

/-- A commutative square of rings `R → R'`, `S → S'` maps the `p`-root closure of `R` in `S` into
that of `R'` in `S'`. -/
theorem map_pRootClosure_le {R' S' : Type*} [CommRing R'] [CommRing S'] [Algebra R R']
    [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] (f : S →ₐ[R] S') :
    (pRootClosure p R S).map f ≤ (pRootClosure p R' S').restrictScalars R :=
  Subalgebra.map_le.mpr <| pRootClosure_le <|
    (isPRootClosed_restrictScalars.mpr isPRootClosed_pRootClosure).comap f

end PRootClosure

/-! ### `p`-root closedness in a localization away from a nonzerodivisor -/

section Away

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ϖ : R}
  [IsLocalization.Away ϖ S]

/-- If `ϖ ^ p ∣ x ^ p` forces `ϖ ∣ x` for every `x ∈ R`, and `ϖ` is a nonzerodivisor, then `R` is
`p`-root closed in `S = R[1/ϖ]`. -/
theorem isPRootClosed_bot_of_isLocalizationAway (hϖ : ϖ ∈ R⁰)
    (hroot : ∀ x : R, ϖ ^ p ∣ x ^ p → ϖ ∣ x) : (⊥ : Subalgebra R S).IsPRootClosed p := by
  -- Write the root as `s = x / ϖ ^ n` and induct on `n`.
  intro s hs
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hs
  have hinj := IsLocalization.injective S (Submonoid.powers_le.mpr hϖ)
  have key (n : ℕ) :
      ∀ x : R, s * algebraMap R S ϖ ^ n = algebraMap R S x → s ∈ (⊥ : Subalgebra R S) := by
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero, mul_one] at hx
      exact hx ▸ Subalgebra.algebraMap_mem _ x
    | succ n ih =>
      intro x hx
      -- `x ^ p = ϖ ^ ((n + 1) p) a`, so `ϖ ∣ x`; dividing by `ϖ` lowers the exponent.
      have hxp : x ^ p = ϖ ^ p * (a * ϖ ^ (n * p)) := hinj <| by
        rw [map_pow, ← hx, map_mul, map_mul, map_pow, map_pow, ha]
        ring
      obtain ⟨y, rfl⟩ := hroot x ⟨_, hxp⟩
      refine ih y ((IsLocalization.Away.algebraMap_isUnit (S := S) ϖ).mul_left_cancel ?_)
      rw [map_mul] at hx
      linear_combination hx
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj ϖ s
  exact key n x hx

/-- If `R` is `p`-root closed in `S = R[1/ϖ]` for a nonzerodivisor `ϖ`, then `ϖ ^ p ∣ x ^ p`
forces `ϖ ∣ x`. -/
theorem dvd_of_pow_dvd_pow_of_isPRootClosed_bot (hϖ : ϖ ∈ R⁰)
    (hcl : (⊥ : Subalgebra R S).IsPRootClosed p) {x : R} (hx : ϖ ^ p ∣ x ^ p) : ϖ ∣ x := by
  -- The `p`-th power of `x / ϖ` lies in `R`, so `x / ϖ` does too.
  obtain ⟨c, hc⟩ := hx
  set u := IsLocalization.Away.invSelf (S := S) ϖ
  have hinv : algebraMap R S ϖ * u = 1 := IsLocalization.Away.mul_invSelf ϖ
  have hc' := congrArg (algebraMap R S) hc
  simp only [map_mul, map_pow] at hc'
  have hinvp : (algebraMap R S ϖ * u) ^ p = 1 := by rw [hinv, one_pow]
  have hpow : algebraMap R S c = (algebraMap R S x * u) ^ p := by
    linear_combination -algebraMap R S c * hinvp - u ^ p * hc'
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (hcl (Algebra.mem_bot.mpr ⟨c, hpow⟩))
  refine ⟨a, IsLocalization.injective S (Submonoid.powers_le.mpr hϖ) ?_⟩
  rw [map_mul]
  linear_combination -algebraMap R S ϖ * ha - algebraMap R S x * hinv

/-- **`p`-root closedness in `R[1/ϖ]`** (Česnavičius–Scholze, *Purity for flat cohomology*,
§2.1.7). For a nonzerodivisor `ϖ` of `R`, the ring `R` is `p`-root closed in `S = R[1/ϖ]` if and
only if `ϖ ^ p ∣ x ^ p` forces `ϖ ∣ x` for every `x ∈ R`. No relation between `ϖ` and `p` is
needed. -/
theorem isPRootClosed_bot_iff_of_isLocalizationAway (hϖ : ϖ ∈ R⁰) :
    (⊥ : Subalgebra R S).IsPRootClosed p ↔ ∀ x : R, ϖ ^ p ∣ x ^ p → ϖ ∣ x :=
  ⟨fun hcl _ ↦ dvd_of_pow_dvd_pow_of_isPRootClosed_bot hϖ hcl,
    isPRootClosed_bot_of_isLocalizationAway hϖ⟩

end Away

/-! ### The complete integral closure away from an element -/

section AwayCompleteIntegralClosure

variable {R : Type*} [CommRing R] (g : R) (S : Type*) [CommRing S] [Algebra R S]

/-- The complete integral closure `R^*_S` of `R` in `S` away from `g`: the elements `s` with
`g ^ m • s ^ n ∈ R` for one `m` and every `n`. For `S = R[1/g]` these are the elements whose powers
lie in one finitely generated `R`-submodule (`mem_awayCompleteIntegralClosure_iff_exists_fg`),
the complete integral closure of André, *Le lemme d'Abhyankar perfectoïde*, §2.5.5. -/
def awayCompleteIntegralClosure : Subalgebra R S where
  carrier := {s | ∃ m : ℕ, ∀ n : ℕ, g ^ m • s ^ n ∈ (algebraMap R S).range}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', fun n ↦ ?_⟩
    rw [mul_pow, pow_add, mul_smul_mul_comm]
    exact mul_mem (hm n) (hm' n)
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', fun n ↦ ?_⟩
    simp only [add_pow, Finset.smul_sum, pow_add, ← smul_mul_assoc _ (_ * _),
      ← smul_mul_smul_comm _ (a ^ _)]
    exact sum_mem fun i _ ↦ mul_mem (mul_mem (hm _) (hm' _)) (by simp)
  algebraMap_mem' r := ⟨0, fun n ↦ by simp [← map_pow]⟩

variable {g S}

/-- Unfolding `awayCompleteIntegralClosure`. -/
@[simp]
theorem mem_awayCompleteIntegralClosure {s : S} :
    s ∈ awayCompleteIntegralClosure g S ↔
      ∃ m : ℕ, ∀ n : ℕ, g ^ m • s ^ n ∈ (algebraMap R S).range :=
  Iff.rfl

/-- For a nonzerodivisor `g`, the complete integral closure away from `g` lies in Mathlib's
complete integral closure, whose multipliers are all nonzerodivisors. -/
theorem awayCompleteIntegralClosure_le_completeIntegralClosure (hg : g ∈ R⁰) :
    awayCompleteIntegralClosure g S ≤ completeIntegralClosure R S :=
  fun _ ⟨m, hm⟩ ↦ ⟨g ^ m, pow_mem hg m, hm⟩

/-- Over `S = R[1/g]`, an element lies in the complete integral closure away from `g` iff its
powers lie in one finitely generated `R`-submodule of `S`. -/
theorem mem_awayCompleteIntegralClosure_iff_exists_fg [IsLocalization.Away g S] {s : S} :
    s ∈ awayCompleteIntegralClosure g S ↔ ∃ M : Submodule R S, M.FG ∧ ∀ n : ℕ, s ^ n ∈ M := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨M, hM, hsM⟩ ↦ ?_⟩
  · refine ⟨Submodule.span R {IsLocalization.Away.invSelf g ^ m},
      Submodule.fg_span_singleton _, fun n ↦ ?_⟩
    obtain ⟨r, hr⟩ := hm n
    refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
    simp [Algebra.smul_def, hr, mul_right_comm _ (s ^ n), ← mul_pow,
      IsLocalization.Away.mul_invSelf]
  · obtain ⟨a, ⟨m, rfl⟩, ha⟩ := FractionalIdeal.isFractional_of_fg (S := Submonoid.powers g) hM
    exact ⟨m, fun n ↦ ha _ (hsM n)⟩

/-- Over `S = R[1/g]`, the integral closure lies in the complete integral closure away from `g`:
the powers of an integral element lie in the finitely generated module it generates. -/
theorem integralClosure_le_awayCompleteIntegralClosure [IsLocalization.Away g S] :
    integralClosure R S ≤ awayCompleteIntegralClosure g S := fun s hs ↦
  mem_awayCompleteIntegralClosure_iff_exists_fg.mpr ⟨_, hs.fg_adjoin_singleton,
    fun n ↦ pow_mem (Algebra.self_mem_adjoin_singleton R s) n⟩

/-- Over `S = R[1/g]` and for `p > 0`, the `p`-root closure lies in the complete integral closure
away from `g`. -/
theorem pRootClosure_le_awayCompleteIntegralClosure [IsLocalization.Away g S] {p : ℕ}
    (hp : 0 < p) : pRootClosure p R S ≤ awayCompleteIntegralClosure g S :=
  (pRootClosure_le_integralClosure hp).trans integralClosure_le_awayCompleteIntegralClosure

/-- A commutative square of rings `R → R'`, `S → S'` maps the complete integral closure of `R` in
`S` away from `g` into that of `R'` in `S'` away from the image of `g`. -/
theorem map_awayCompleteIntegralClosure_le {R' S' : Type*} [CommRing R'] [CommRing S']
    [Algebra R R'] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] (f : S →ₐ[R] S') :
    (awayCompleteIntegralClosure g S).map f ≤
      (awayCompleteIntegralClosure (algebraMap R R' g) S').restrictScalars R := by
  intro x hx
  obtain ⟨s, ⟨m, hm⟩, rfl⟩ := Subalgebra.mem_map.mp hx
  refine ⟨m, fun n ↦ ?_⟩
  obtain ⟨r, hr⟩ := hm n
  refine ⟨algebraMap R R' r, ?_⟩
  rw [← IsScalarTower.algebraMap_apply, ← map_pow, algebraMap_smul, ← f.commutes, hr]
  simp

end AwayCompleteIntegralClosure

end TauCeti

/-! ### Root saturation -/

namespace Subalgebra

open TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {p : ℕ} {t : ℕ → R}

/-- If `t k * s ∈ A` for every root `t k` of `t 0`, then `t 0 * s ^ n ∈ A` for every `n`. -/
theorem algebraMap_mul_pow_mem_of_forall_algebraMap_mul_mem (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) {A : Subalgebra R S} {s : S}
    (hs : ∀ k, algebraMap R S (t k) * s ∈ A) (n : ℕ) : algebraMap R S (t 0) * s ^ n ∈ A := by
  have hle : n ≤ p ^ n := (Nat.lt_pow_self hp).le
  rw [← pow_pow_of_succ_pow_eq ht 0 n, zero_add, map_pow, ← Nat.sub_add_cancel hle, pow_add,
    mul_assoc, ← mul_pow]
  exact mul_mem (pow_mem (algebraMap_mem A _) _) (pow_mem (hs n) n)

/-- If `A` is `p`-root closed and `t 0 ^ m * s ^ n ∈ A` for every `n`, then `t k * s ∈ A` for
every root `t k` of `t 0`. -/
theorem IsPRootClosed.algebraMap_mul_mem_of_forall_pow_mul_pow_mem (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) {A : Subalgebra R S} (hA : A.IsPRootClosed p) {s : S}
    {m : ℕ} (hs : ∀ n, algebraMap R S (t 0) ^ m * s ^ n ∈ A) (k : ℕ) :
    algebraMap R S (t k) * s ∈ A := by
  -- `t (k + m) ^ m • s` has `p ^ (k + m)`-th power `t 0 ^ m • s ^ p ^ (k + m)`
  have hroot : algebraMap R S (t (k + m)) ^ m * s ∈ A := by
    refine hA.mem_of_pow_pow_mem (n := k + m) ?_
    have h0 := congrArg (algebraMap R S) (pow_pow_of_succ_pow_eq ht 0 (k + m))
    rw [zero_add, map_pow] at h0
    rw [mul_pow, ← pow_mul, mul_comm m, pow_mul, h0]
    exact hs _
  -- and `t k = t (k + m) ^ p ^ m` with `m ≤ p ^ m`
  have hle : m ≤ p ^ m := (Nat.lt_pow_self hp).le
  rw [← pow_pow_of_succ_pow_eq ht k m, map_pow, ← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact mul_mem (pow_mem (algebraMap_mem A _) _) hroot

/-- The root saturation `t^{-1/p^∞}A = {s | t k • s ∈ A for every k}` of a subalgebra `A` along
compatible `p`-power roots `t (k + 1) ^ p = t k`, where `t k • s` is `algebraMap R S (t k) * s`
(André, *Le lemme d'Abhyankar perfectoïde*, §2.5.2). It is closed under products because
`p ≥ 2`. -/
def rootSaturation (A : Subalgebra R S) (hp : 1 < p) (ht : ∀ k, t (k + 1) ^ p = t k) :
    Subalgebra R S where
  carrier := {s | ∀ k, algebraMap R S (t k) * s ∈ A}
  mul_mem' {a b} ha hb k := by
    -- `t k = t (k + 1) ^ q * t (k + 1) * t (k + 1)` where `p = q + 2`
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have h : algebraMap R S (t k) * (a * b) = algebraMap R S (t (k + 1)) ^ q *
        (algebraMap R S (t (k + 1)) * a) * (algebraMap R S (t (k + 1)) * b) := by
      rw [← ht k, map_pow]
      ring
    rw [h]
    exact mul_mem (mul_mem (pow_mem (algebraMap_mem A _) _) (ha _)) (hb _)
  add_mem' ha hb k := by
    rw [mul_add]
    exact add_mem (ha k) (hb k)
  algebraMap_mem' r k := by
    rw [← map_mul]
    exact algebraMap_mem A _

@[simp]
theorem mem_rootSaturation {A : Subalgebra R S} {hp : 1 < p} {ht : ∀ k, t (k + 1) ^ p = t k}
    {s : S} : s ∈ A.rootSaturation hp ht ↔ ∀ k, algebraMap R S (t k) * s ∈ A :=
  Iff.rfl

/-- A subalgebra lies in its root saturation. -/
theorem le_rootSaturation (A : Subalgebra R S) (hp : 1 < p) (ht : ∀ k, t (k + 1) ^ p = t k) :
    A ≤ A.rootSaturation hp ht :=
  fun _ hs _ ↦ mul_mem (algebraMap_mem A _) hs

/-- Root saturation is monotone. -/
theorem rootSaturation_mono {A B : Subalgebra R S} (hAB : A ≤ B) (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) : A.rootSaturation hp ht ≤ B.rootSaturation hp ht :=
  fun _ hs k ↦ hAB (hs k)

/-- An element lies in the root saturation of `A` if the square of every root `t (k + 1)` multiplies
it into `A`. -/
theorem mem_rootSaturation_of_forall_mul_mul_mem {A : Subalgebra R S} (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) {s : S}
    (hs : ∀ k, algebraMap R S (t (k + 1)) * (algebraMap R S (t (k + 1)) * s) ∈ A) :
    s ∈ A.rootSaturation hp ht := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ p from hp)
  refine mem_rootSaturation.mpr fun k ↦ ?_
  have h : algebraMap R S (t k) * s = algebraMap R S (t (k + 1)) ^ q *
      (algebraMap R S (t (k + 1)) * (algebraMap R S (t (k + 1)) * s)) := by
    rw [← ht k, map_pow]
    ring
  exact h ▸ mul_mem (pow_mem (algebraMap_mem A _) _) (hs k)

/-- Root saturation is idempotent. -/
@[simp]
theorem rootSaturation_rootSaturation (A : Subalgebra R S) (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) :
    (A.rootSaturation hp ht).rootSaturation hp ht = A.rootSaturation hp ht :=
  le_antisymm (fun _ hs ↦ mem_rootSaturation_of_forall_mul_mul_mem hp ht fun k ↦ hs (k + 1) (k + 1))
    (le_rootSaturation _ hp ht)

/-- Let `S` contain `R`, let `t 1` be a unit of `S`, and let `t 0 ∣ z ^ p` force `t 1 ∣ t n * z` for
every `n`. Then `t 1 ^ p ∣ y ^ p` forces `t 1 ∣ y` in the root saturation of `R` in `S`. The main
example is `S = R[1/t 0]` for a nonzerodivisor `t 0`. -/
theorem dvd_of_pow_dvd_pow_rootSaturation_bot (hinj : Function.Injective (algebraMap R S))
    (hu : IsUnit (algebraMap R S (t 1))) (hp : 1 < p) (ht : ∀ k, t (k + 1) ^ p = t k)
    (hker : ∀ z, t 0 ∣ z ^ p → ∀ n, t 1 ∣ t n * z)
    {y : (⊥ : Subalgebra R S).rootSaturation hp ht}
    (hy : algebraMap R ((⊥ : Subalgebra R S).rootSaturation hp ht) (t 1) ^ p ∣ y ^ p) :
    algebraMap R ((⊥ : Subalgebra R S).rootSaturation hp ht) (t 1) ∣ y := by
  obtain ⟨c, hc⟩ := hy
  obtain ⟨z, hz⟩ := hu.dvd (a := (y : S))
  -- it remains to show that `z = y / t 1` lies in the root saturation
  refine ⟨⟨z, mem_rootSaturation_of_forall_mul_mul_mem hp ht fun k ↦ ?_⟩, Subtype.ext hz⟩
  obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (y.property (k + 1))
  obtain ⟨b, hb⟩ := Algebra.mem_bot.mp (c.property k)
  -- `a = t (k + 1) * y` satisfies `a ^ p = t 0 * b`, so `t 1` divides `t (k + 1) * a`
  have hab : a ^ p = t 0 * b := hinj <| by
    have hc' : (y : S) ^ p = algebraMap R S (t 0) * c := by
      simpa [← map_pow, ht 0] using congrArg Subtype.val hc
    rw [map_pow, ha, mul_pow, ← map_pow, ht, hc', map_mul, hb]
    ring
  obtain ⟨d, hd⟩ := hker a ⟨b, hab⟩ (k + 1)
  refine Algebra.mem_bot.mpr ⟨d, hu.mul_left_cancel ?_⟩
  rw [← map_mul, ← hd, map_mul, ha, hz]
  ring

/-- **The root saturation is `p`-root closed.** Let `t 0` be a nonzerodivisor of `R` such that
`t 0 ∣ z ^ p` forces `t 1 ∣ t n * z` for every `n`. Then the root saturation of `R` in `R[1/t 0]` is
`p`-root closed. When `p` is prime and `t 0 ∣ p`, the hypothesis on `z` says that every `t n`
annihilates the kernel of Frobenius `R ⧸ (t 1) → R ⧸ (t 0)`; compare
`TauCeti.isPRootClosed_bot_of_isLocalizationAway`. -/
theorem isPRootClosed_rootSaturation_bot [IsLocalization.Away (t 0) S] (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) (h0 : t 0 ∈ R⁰)
    (hker : ∀ z, t 0 ∣ z ^ p → ∀ n, t 1 ∣ t n * z) :
    ((⊥ : Subalgebra R S).rootSaturation hp ht).IsPRootClosed p := by
  set B := (⊥ : Subalgebra R S).rootSaturation hp ht
  have hu : IsUnit (algebraMap R S (t 1)) :=
    IsLocalization.Away.isUnit_of_dvd (t 0) (dvd_of_compatible_roots ht zero_le_one)
  -- `S` is also the localization of `B` away from `t 1`
  have : IsLocalization.Away (algebraMap R B (t 1)) S := by
    have : IsLocalization.Away (t 1) S := IsLocalization.Away.of_dvd_pow_of_dvd_pow (x := t 0)
      (m := 1) (n := p) (by simpa using dvd_of_compatible_roots ht zero_le_one) (ht 0).symm.dvd
    have := IsLocalization.isLocalization_algebraMapSubmonoid_of_injective (B := B) (S := S)
      (.powers (t 1)) Subtype.val_injective
    rwa [Algebra.algebraMapSubmonoid_powers] at this
  have hB : (⊥ : Subalgebra B S).IsPRootClosed p :=
    isPRootClosed_bot_of_isLocalizationAway
      (mem_nonZeroDivisors_of_injective (f := algebraMap B S) Subtype.val_injective
        hu.mem_nonZeroDivisors)
      fun _ ↦ dvd_of_pow_dvd_pow_rootSaturation_bot
        (IsLocalization.injective S (Submonoid.powers_le.mpr h0)) hu hp ht hker
  intro s hs
  obtain ⟨b, rfl⟩ := Algebra.mem_bot.mp (hB (Algebra.mem_bot.mpr ⟨⟨s ^ p, hs⟩, rfl⟩))
  exact b.property

/-- The root saturation of a `p`-root closed subalgebra `A` is the complete integral closure of
`A` away from `t 0`. -/
theorem IsPRootClosed.restrictScalars_awayCompleteIntegralClosure_eq_rootSaturation (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) {A : Subalgebra R S} (hA : A.IsPRootClosed p) :
    (TauCeti.awayCompleteIntegralClosure (algebraMap R A (t 0)) S).restrictScalars R =
      A.rootSaturation hp ht := by
  ext s
  simp only [mem_restrictScalars, TauCeti.mem_awayCompleteIntegralClosure,
    range_algebraMap, mem_toSubring, smul_def, SubmonoidClass.coe_pow,
    SubalgebraClass.coe_algebraMap, smul_eq_mul, mem_rootSaturation]
  refine ⟨fun ⟨_, hm⟩ ↦ hA.algebraMap_mul_mem_of_forall_pow_mul_pow_mem hp ht hm,
    fun h ↦ ⟨1, fun n ↦ ?_⟩⟩
  rw [pow_one]
  exact algebraMap_mul_pow_mem_of_forall_algebraMap_mul_mem hp ht h n

end Subalgebra

namespace TauCeti

open Subalgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {p : ℕ} {t : ℕ → R}

/-- The complete integral closure of `R` in `S` away from `t 0` lies in the root saturation of the
`p`-root closure: `R^*_S ⊆ t^{-1/p^∞}R^†_S` (André, *Le lemme d'Abhyankar perfectoïde*,
Remarque 2.5.6). -/
theorem awayCompleteIntegralClosure_le_rootSaturation_pRootClosure (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) :
    awayCompleteIntegralClosure (t 0) S ≤ (pRootClosure p R S).rootSaturation hp ht := by
  rintro s ⟨m, hm⟩
  refine mem_rootSaturation.mpr <|
    isPRootClosed_pRootClosure.algebraMap_mul_mem_of_forall_pow_mul_pow_mem hp ht (m := m)
      fun n ↦ ?_
  obtain ⟨r, hr⟩ := hm n
  rw [← map_pow, ← Algebra.smul_def, ← hr]
  exact algebraMap_mem _ r

/-- If `t 0 ^ N` maps the `p`-root closure into `R`, the complete integral closure of `R` in `S`
away from `t 0` is the root saturation of the `p`-root closure: `R^*_S = t^{-1/p^∞}R^†_S`. -/
theorem awayCompleteIntegralClosure_eq_rootSaturation_pRootClosure (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) {N : ℕ}
    (hN : ∀ a ∈ pRootClosure p R S, t 0 ^ N • a ∈ (algebraMap R S).range) :
    awayCompleteIntegralClosure (t 0) S = (pRootClosure p R S).rootSaturation hp ht := by
  refine le_antisymm (awayCompleteIntegralClosure_le_rootSaturation_pRootClosure hp ht) fun s hs ↦
    ⟨N + 1, fun n ↦ ?_⟩
  rw [pow_succ, mul_smul, Algebra.smul_def (t 0)]
  exact hN _ (algebraMap_mul_pow_mem_of_forall_algebraMap_mul_mem hp ht hs n)

/-- If `R` is `p`-root closed in `S`, the complete integral closure of `R` in `S` away from `t 0`
is the root saturation of `R`. -/
theorem awayCompleteIntegralClosure_eq_rootSaturation_bot (hp : 1 < p)
    (ht : ∀ k, t (k + 1) ^ p = t k) (hR : (⊥ : Subalgebra R S).IsPRootClosed p) :
    awayCompleteIntegralClosure (t 0) S = (⊥ : Subalgebra R S).rootSaturation hp ht := by
  have h := pRootClosure_eq_bot_iff.mpr hR
  rw [← h]
  refine awayCompleteIntegralClosure_eq_rootSaturation_pRootClosure hp ht (N := 0) fun a ha ↦ ?_
  rw [h] at ha
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp ha
  rw [pow_zero, one_smul]
  exact ⟨r, rfl⟩

end TauCeti
