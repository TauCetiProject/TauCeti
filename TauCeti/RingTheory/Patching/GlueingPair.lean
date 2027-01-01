/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Ideal
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.Localization.Away.Quotient
public import TauCeti.RingTheory.Patching.ExactSquare
import Mathlib.Tactic.LinearCombination

/-!
# Glueing pairs

Let `R → R'` be a map of commutative rings and `f ∈ R`. Write `f'` for the image of `f` in `R'`,
`M[f^∞]` for the `f`-power torsion of a module `M`, `R_f` for a localization of `R` away from `f`
and `R'_f` for a localization of `R'` away from `f'`. The pair `(R → R', f)` is a *glueing pair*
when `R → R'` induces isomorphisms `R ⧸ fⁿ ≃ R' ⧸ f'ⁿ` for every `n` and a bijection
`R[f^∞] → R'[f^∞]`. Equivalently, the square

```
R   ⟶ R'
↓      ↓
R_f ⟶ R'_f
```

is exact in the sense of `TauCeti.ExactSquare`: the sequence `0 → R → R' × R_f → R'_f → 0` is
exact. This is the setting of the Beauville–Laszlo theorem, which identifies the *glueable*
`R`-modules (Stacks, Section 15.93) with glueing data over the square: a module over `R'`, a
module over `R_f` and an isomorphism of their base changes to `R'_f`. No flatness of `R → R'` is
required, but the theorem concerns glueable modules, not arbitrary `R`-modules. The main example
is the `f`-adic completion `R → R̂` of a ring in which `f` is a nonzerodivisor
(`IsRegular.glueingPair_adicCompletion`); no noetherian hypothesis is needed.

Given the isomorphisms modulo powers of `f`, the sequence is always exact on the right. It is
exact on the left exactly when `R[f^∞] → R'[f^∞]` is injective, since the kernel of `R → R_f` is
`R[f^∞]`, and exact in the middle exactly when `R[f^∞] → R'[f^∞]` is surjective. Conversely, an
exact square already induces the isomorphisms modulo powers of `f`.

## Main definitions

* `TauCeti.GlueingPair R' f`: the pair `(R → R', f)` is a glueing pair.

## Main results

* `TauCeti.glueingPair_iff`: `(R → R', f)` is a glueing pair if and only if the canonical maps
  `R ⧸ (fⁿ) → R' ⧸ (f'ⁿ)` and `R[f^∞] → R'[f^∞]` are bijective.
* `TauCeti.GlueingPair.quotientMap_bijective`: a glueing pair induces isomorphisms
  `R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)`.
* `TauCeti.injective_algebraMap_prod_iff_injOn_torsion'`,
  `TauCeti.surjective_sub_of_quotient_surjective`: the patching sequence is exact on the left
  exactly when `R[f^∞] → R'[f^∞]` is injective, and exact on the right as soon as `R → R'` is
  surjective modulo every power of `f`.
* `TauCeti.exactSquare_of_isLocalization`: for a submonoid `M` of nonzerodivisors on `R` and `R'`
  such that `R → R'` is an isomorphism modulo every `s ∈ M`, the square `R → R'`, `M⁻¹R → M⁻¹R'` is
  exact. `TauCeti.exists_algebraMap_add_algebraMap_eq` is a version of right exactness for ideals.
* `TauCeti.ExactSquare.bijective_quotientMap`: in an exact square `R → R'`, `R₂ → L`, the map
  `R → R'` is an isomorphism modulo every `s ∈ R` that becomes invertible in `R₂`.
* `TauCeti.GlueingPair.exactSquare`: the square `R → R'`, `R_f → R'_f` of a glueing pair is
  exact.
* `TauCeti.GlueingPair.exists_exactSquare`: for a glueing pair and a localization `R_f`, the
  localization `R'_f` completes an exact square, so statements need not choose it.
* `TauCeti.glueingPair_iff_exactSquare`: the torsion criterion. The pair is a glueing pair if
  and only if the square is exact.
* `TauCeti.GlueingPair.exists_isPrime_comap_eq`: for a glueing pair, every prime of `R` comes
  from a prime of `R'` or of `R_f`. This specializes
  `TauCeti.exists_isPrime_comap_eq_of_surjective_comp`.
* `TauCeti.glueingPair_self`: the identity `R → R` is a glueing pair for every `f`.

## References

* [The Stacks Project, Section 15.93](https://stacks.math.columbia.edu/tag/0BNI), glueing pairs:
  Lemma 15.93.3 for the primes, Lemma 15.93.6 (Tag 0BNR) for the torsion criterion and
  Remark 15.93.7 (Tag 0BNS) for the completion at a nonzerodivisor, which is
  `IsRegular.glueingPair_adicCompletion` in `TauCeti.RingTheory.AdicCompletion.Fracture`.
* A. Beauville, Y. Laszlo, *Un lemme de descente*, C. R. Acad. Sci. Paris Sér. I Math. 320
  (1995), 335–340.
-/

public section

namespace TauCeti

universe u v

variable {R : Type u} {R' : Type v} [CommRing R] [CommRing R']

section Definition

variable [Algebra R R']

variable (R') in
/-- The pair `(R → R', f)` is a *glueing pair* when `R → R'` induces isomorphisms
`R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)` for every `n`, where `f'` is the image of `f`, and a bijection between
the `f`-power torsion of `R` and the `f'`-power torsion of `R'`. Equivalently, the sequence
`0 → R → R' × R_f → R'_f → 0` is exact (`TauCeti.glueingPair_iff_exactSquare`). -/
structure GlueingPair (f : R) : Prop where
  /-- Every element of `R'` is congruent modulo `f'ⁿ` to the image of an element of `R`. -/
  quotient_surjective : ∀ (n : ℕ) (y : R'), ∃ x : R,
    y - algebraMap R R' x ∈ Ideal.span {algebraMap R R' f ^ n}
  /-- An element of `R` whose image is divisible by `f'ⁿ` is divisible by `fⁿ`. -/
  quotient_injective : ∀ n : ℕ,
    (Ideal.span {algebraMap R R' f ^ n}).comap (algebraMap R R') = Ideal.span {f ^ n}
  /-- The map `R → R'` restricts to a bijection between the power torsion submodules. -/
  torsion_bijOn : Set.BijOn (algebraMap R R')
    (Submodule.torsion' R R (Submonoid.powers f))
    (Submodule.torsion' R' R' (Submonoid.powers (algebraMap R R' f)))

/-- The canonical map `R ⧸ (s) → R' ⧸ (s')`, where `s'` is the image of `s`, is bijective if and
only if every element of `R'` is congruent modulo `s'` to the image of an element of `R` and an
element of `R` whose image is divisible by `s'` is divisible by `s`. -/
theorem bijective_quotientMap_iff {s : R} :
    Function.Bijective (Ideal.quotientMap ((Ideal.span {s}).map (algebraMap R R'))
      (algebraMap R R') Ideal.le_comap_map) ↔
      (∀ y : R', ∃ x : R, y - algebraMap R R' x ∈ Ideal.span {algebraMap R R' s}) ∧
        (Ideal.span {algebraMap R R' s}).comap (algebraMap R R') = Ideal.span {s} := by
  have hJ : (Ideal.span {s}).map (algebraMap R R') = Ideal.span {algebraMap R R' s} := by
    simp [Ideal.map_span]
  rw [← hJ, Function.Bijective, and_comm]
  refine and_congr ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩ ?_
  · obtain ⟨x, hx⟩ := h (Ideal.Quotient.mk _ y)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨x, Ideal.Quotient.eq.mp (hx.symm.trans Ideal.quotientMap_mk)⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := h y
    exact ⟨Ideal.Quotient.mk _ x, (Ideal.Quotient.eq.mpr hx).symm⟩
  · rw [Ideal.quotientMap, Ideal.injective_lift_iff, ← RingHom.comap_ker, Ideal.mk_ker]

/-- `(R → R', f)` is a glueing pair if and only if the canonical maps `R ⧸ (fⁿ) → R' ⧸ (f'ⁿ)` are
bijective for every `n` and `R → R'` restricts to a bijection `R[f^∞] → R'[f^∞]`. -/
theorem glueingPair_iff {f : R} : GlueingPair R' f ↔
    (∀ n : ℕ, Function.Bijective
      (Ideal.quotientMap ((Ideal.span {f ^ n}).map (algebraMap R R'))
      (algebraMap R R') Ideal.le_comap_map)) ∧
      Set.BijOn (algebraMap R R') (Submodule.torsion' R R (Submonoid.powers f))
        (Submodule.torsion' R' R' (Submonoid.powers (algebraMap R R' f))) :=
  ⟨fun h ↦ ⟨fun n ↦ bijective_quotientMap_iff.mpr ⟨by simpa using h.quotient_surjective n,
      by simpa using h.quotient_injective n⟩, h.torsion_bijOn⟩,
    fun h ↦ ⟨fun n ↦ by simpa using (bijective_quotientMap_iff.mp (h.1 n)).1,
      fun n ↦ by simpa using (bijective_quotientMap_iff.mp (h.1 n)).2, h.2⟩⟩

/-- A glueing pair induces isomorphisms `R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)` for every `n`. -/
theorem GlueingPair.quotientMap_bijective {f : R} (h : GlueingPair R' f) (n : ℕ) :
    Function.Bijective
      (Ideal.quotientMap ((Ideal.span {f ^ n}).map (algebraMap R R'))
      (algebraMap R R') Ideal.le_comap_map) :=
  (glueingPair_iff.mp h).1 n

end Definition

variable (R) in
/-- The identity map of a ring is a glueing pair for every element. -/
theorem glueingPair_self (f : R) : GlueingPair R f where
  quotient_surjective _ y := ⟨y, by simp⟩
  quotient_injective _ := by simp
  torsion_bijOn := by simpa using Set.bijOn_id _

section ExactSquare

variable {R₂ L : Type*} [CommRing R₂] [CommRing L] [Algebra R R'] [Algebra R R₂] [Algebra R L]
  [Algebra R' L] [Algebra R₂ L] [IsScalarTower R R' L] [IsScalarTower R R₂ L] {f : R}

omit [Algebra R L] [Algebra R' L] [Algebra R₂ L] [IsScalarTower R R' L] [IsScalarTower R R₂ L] in
variable (R' R₂) in
/-- The diagonal `R → R' × R_f` is injective exactly when `R[f^∞] → R'[f^∞]` is injective
(Stacks, Lemma 15.93.6). -/
theorem injective_algebraMap_prod_iff_injOn_torsion' [IsLocalization.Away f R₂] :
    Function.Injective (fun r : R ↦ (algebraMap R R' r, algebraMap R R₂ r)) ↔
      Set.InjOn (algebraMap R R') (Submodule.torsion' R R (Submonoid.powers f)) := by
  have hz := IsLocalization.map_eq_zero_iff (Submonoid.powers f) R₂
  refine ⟨fun hi x hx y hy hxy ↦ hi ?_, fun hi x y hxy ↦ ?_⟩
  · simp [hxy, (hz x).mpr hx, (hz y).mpr hy]
  · simp only [Prod.mk.injEq] at hxy
    rw [← sub_eq_zero]
    refine hi ((hz _).mp ?_) (zero_mem _) (by simp [hxy.1])
    simp [hxy.2]

/-- **Right exactness on ideals** for the localization of `R → R'` at a submonoid `M` of `R`. Let
`I` and `I'` be ideals of `R` and `R'` such that `I' ⊆ I + s I'` for every `s ∈ M`. Then every
element of the localization of `I'` is the sum of an element of `I'` and one of the localization
of `I`. For `I = R` and `I' = R'` this is the surjectivity in `TauCeti.ExactSquare`. -/
theorem exists_algebraMap_add_algebraMap_eq (M : Submonoid R) [IsLocalization M R₂]
    [IsLocalization (Algebra.algebraMapSubmonoid R' M) L] {I : Ideal R} {I' : Ideal R'}
    (h : ∀ s ∈ M, ∀ y ∈ I', ∃ x ∈ I, ∃ z ∈ I', algebraMap R R' x + algebraMap R R' s * z = y)
    {z : L} (hz : z ∈ I'.map (algebraMap R' L)) :
    ∃ a ∈ I', ∃ b ∈ I.map (algebraMap R R₂), algebraMap R' L a + algebraMap R₂ L b = z := by
  obtain ⟨⟨⟨y, hy⟩, ⟨_, s, hs, rfl⟩⟩, hzs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Algebra.algebraMapSubmonoid R' M) L).1 hz
  obtain ⟨x, hx, a, ha, rfl⟩ := h s hs y hy
  refine ⟨a, ha, IsLocalization.mk' R₂ x ⟨s, hs⟩,
    (IsLocalization.mem_map_algebraMap_iff M R₂).2 ⟨(⟨x, hx⟩, ⟨s, hs⟩), by simp⟩, ?_⟩
  have hb := congr(algebraMap R₂ L $(IsLocalization.mk'_spec R₂ x ⟨s, hs⟩))
  refine (IsLocalization.map_units L
    (⟨_, s, hs, rfl⟩ : Algebra.algebraMapSubmonoid R' M)).mul_left_inj.1 ?_
  simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply] at hb hzs ⊢
  linear_combination hb - hzs

/-- **The localization square at a submonoid.** Let `M` be a submonoid of `R` consisting of elements
which are nonzerodivisors on `R` and on `R'`, such that `R ⧸ (s) → R' ⧸ (s)` is bijective for all
`s ∈ M`. Then `R` is the pullback of `R'` and `M⁻¹R` over `M⁻¹R'`, and the square is exact. -/
theorem exactSquare_of_isLocalization (M : Submonoid R) [IsLocalization M R₂]
    [IsLocalization (Algebra.algebraMapSubmonoid R' M) L]
    (hM : ∀ s ∈ M, IsLeftRegular s) (hM' : ∀ s ∈ M, IsLeftRegular (algebraMap R R' s))
    (hs : ∀ s ∈ M, ∀ y, ∃ x z, algebraMap R R' x + algebraMap R R' s * z = y)
    (hi : ∀ s ∈ M, ∀ x, algebraMap R R' s ∣ algebraMap R R' x → s ∣ x) :
    ExactSquare R R' R₂ L where
  injective x y hxy := IsLocalization.injective R₂
    (fun s hs ↦ mem_nonZeroDivisors_iff_left.2 fun z hz ↦ (hM s hs).mul_left_eq_zero_iff.1 hz)
    congr($hxy.2)
  exact := fun ⟨y, b⟩ ↦ by
    simp only [sub_eq_zero, Set.mem_range, Prod.mk.injEq]
    refine ⟨fun hyb ↦ ?_, ?_⟩
    · obtain ⟨x, ⟨s, hsM⟩, rfl⟩ := IsLocalization.exists_mk'_eq M b
      have hL := congr($hyb * algebraMap R₂ L (algebraMap R R₂ s))
      rw [← map_mul, IsLocalization.mk'_spec R₂ x ⟨s, hsM⟩] at hL
      simp only [← IsScalarTower.algebraMap_apply] at hL
      simp only [IsScalarTower.algebraMap_apply R R' L, ← map_mul] at hL
      replace hL : y * algebraMap R R' s = algebraMap R R' x := IsLocalization.injective L
        (M := Algebra.algebraMapSubmonoid R' M) (by
          rintro _ ⟨t, ht, rfl⟩
          exact mem_nonZeroDivisors_iff_left.2 fun z hz ↦ (hM' t ht).mul_left_eq_zero_iff.1 hz) hL
      obtain ⟨r, rfl⟩ := hi s hsM x ⟨y, by rw [← hL, mul_comm]⟩
      refine ⟨r, hM' s hsM ?_, ?_⟩
      · simpa [mul_comm] using hL.symm
      · rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_comm]
    · rintro ⟨r, rfl, rfl⟩
      simp [← IsScalarTower.algebraMap_apply]
  surjective z := by
    obtain ⟨a, -, b, -, h⟩ := exists_algebraMap_add_algebraMap_eq (R₂ := R₂) M (I := ⊤) (I' := ⊤)
      (by simpa using hs) (z := z) (by simp [Ideal.map_top])
    exact ⟨(a, -b), by simpa using h⟩

/-- If every element of `R'` is congruent modulo every power of `f'` to the image of an element
of `R`, then the difference map `R' × R_f → R'_f` is surjective: the patching sequence is exact on
the right (Stacks, Lemma 15.93.6). -/
theorem surjective_sub_of_quotient_surjective [IsLocalization.Away f R₂]
    [IsLocalization.Away (algebraMap R R' f) L]
    (hs : ∀ (n : ℕ) (y : R'), ∃ x : R, y - algebraMap R R' x ∈ Ideal.span {algebraMap R R' f ^ n}) :
    Function.Surjective fun x : R' × R₂ ↦ algebraMap R' L x.1 - algebraMap R₂ L x.2 := by
  intro z
  have : IsLocalization (Algebra.algebraMapSubmonoid R' (.powers f)) L := by
    rwa [Algebra.algebraMapSubmonoid_powers]
  obtain ⟨a, -, b, -, h⟩ := exists_algebraMap_add_algebraMap_eq (R₂ := R₂) (.powers f) (I := ⊤)
    (I' := ⊤) (by
      rintro _ ⟨n, rfl⟩ y -
      obtain ⟨x, hx⟩ := hs n y
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hx
      exact ⟨x, trivial, c, trivial, by simp [← hc]⟩) (z := z) (by simp [Ideal.map_top])
  exact ⟨(a, -b), by simpa using h⟩

/-- If every element of `R` whose image is divisible by `f'ⁿ` is divisible by `fⁿ` and
`R[f^∞] → R'[f^∞]` is surjective, then a pair `(r', s) ∈ R' × R_f` with the same image in `R'_f`
comes from `R`. Writing `s = a / fⁿ`, the element `a` is corrected by a torsion element to become
divisible by `fⁿ`, and the quotient is then corrected by a second torsion element. -/
private theorem exists_algebraMap_eq_of_surjOn_torsion' [IsLocalization.Away f R₂]
    [IsLocalization.Away (algebraMap R R' f) L]
    (hi : ∀ n : ℕ,
      (Ideal.span {algebraMap R R' f ^ n}).comap (algebraMap R R') ≤ Ideal.span {f ^ n})
    (hsurj : Set.SurjOn (algebraMap R R') (Submodule.torsion' R R (Submonoid.powers f))
      (Submodule.torsion' R' R' (Submonoid.powers (algebraMap R R' f))))
    {r' : R'} {s : R₂} (hrs : algebraMap R' L r' = algebraMap R₂ L s) :
    ∃ r : R, algebraMap R R' r = r' ∧ algebraMap R R₂ r = s := by
  -- Write `s = a / fⁿ`; then `f'ⁿ r' - a` is torsion in `R'`.
  obtain ⟨n, a, hs⟩ := IsLocalization.Away.surj f s
  have hsL : algebraMap R₂ L s * algebraMap R L f ^ n = algebraMap R L a := by
    simpa [← IsScalarTower.algebraMap_apply] using congr(algebraMap R₂ L $hs)
  have ht : algebraMap R R' f ^ n * r' - algebraMap R R' a ∈
      Submodule.torsion' R' R' (Submonoid.powers (algebraMap R R' f)) := by
    refine (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap R R' f)) L _).mp ?_
    simp only [map_sub, map_mul, map_pow, hrs, ← IsScalarTower.algebraMap_apply]
    linear_combination hsL
  -- Correct `a` by a torsion element `t` to make it divisible by `fⁿ`: `a + t = fⁿ c`.
  obtain ⟨t, ht, htr⟩ := hsurj ht
  have hat : a + t ∈ (Ideal.span {algebraMap R R' f ^ n}).comap (algebraMap R R') :=
    Ideal.mem_comap.mpr <| Ideal.mem_span_singleton'.mpr ⟨r', by rw [map_add, htr]; ring⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hi n hat)
  -- Then `r' - c` is torsion in `R'`; lift it to a torsion element `u` of `R`.
  have hcR' : algebraMap R R' c * algebraMap R R' f ^ n = algebraMap R R' f ^ n * r' := by
    simpa [htr] using congr(algebraMap R R' $hc)
  have hv : r' - algebraMap R R' c ∈
      Submodule.torsion' R' R' (Submonoid.powers (algebraMap R R' f)) :=
    ⟨⟨_, pow_mem (Submonoid.mem_powers _) n⟩, by
      rw [Submonoid.smul_def, smul_eq_mul]
      linear_combination -hcR'⟩
  obtain ⟨u, hu, hur⟩ := hsurj hv
  -- The numerators of `c + u` and `s` differ by the torsion element `t + fⁿ u`.
  have h0 : algebraMap R R₂ (t + f ^ n * u) = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers f) R₂ _).mpr
      (add_mem ht (Submodule.smul_mem _ (f ^ n) hu))
  have hcR₂ := congr(algebraMap R R₂ $hc)
  refine ⟨c + u, by rw [map_add, hur, add_sub_cancel], ?_⟩
  refine ((IsLocalization.Away.algebraMap_isUnit f).pow n).mul_left_inj.mp ?_
  simp only [map_add, map_mul, map_pow] at h0 hcR₂ ⊢
  linear_combination hcR₂ + h0 - hs

omit [Algebra R L] [IsScalarTower R R' L] [IsScalarTower R R₂ L] in
/-- If the patching sequence `R → R' × R_f → R'_f` is exact in the middle, then
`R[f^∞] → R'[f^∞]` is surjective (Stacks, Lemma 15.93.6): a torsion element `t` of `R'` gives the
compatible pair `(t, 0)`. -/
private theorem surjOn_torsion'_of_exact [IsLocalization.Away f R₂]
    [IsLocalization.Away (algebraMap R R' f) L]
    (he : Function.Exact (fun r : R ↦ (algebraMap R R' r, algebraMap R R₂ r))
      (fun x : R' × R₂ ↦ algebraMap R' L x.1 - algebraMap R₂ L x.2)) :
    Set.SurjOn (algebraMap R R') (Submodule.torsion' R R (Submonoid.powers f))
      (Submodule.torsion' R' R' (Submonoid.powers (algebraMap R R' f))) := by
  intro t ht
  obtain ⟨r, hr⟩ := (he (t, 0)).mp
    (by simp [(IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap R R' f)) L t).mpr ht])
  simp only [Prod.mk.injEq] at hr
  exact ⟨r, (IsLocalization.map_eq_zero_iff (Submonoid.powers f) R₂ r).mp hr.2, hr.1⟩

/-- If every element of `R` whose image is divisible by `f'ⁿ` is divisible by `fⁿ` and
`R[f^∞] → R'[f^∞]` is surjective, then the patching sequence `R → R' × R_f → R'_f` is exact in
the middle (Stacks, Lemma 15.93.6). -/
private theorem exact_of_surjOn_torsion' [IsLocalization.Away f R₂]
    [IsLocalization.Away (algebraMap R R' f) L]
    (hi : ∀ n : ℕ,
      (Ideal.span {algebraMap R R' f ^ n}).comap (algebraMap R R') ≤ Ideal.span {f ^ n})
    (hsurj : Set.SurjOn (algebraMap R R') (Submodule.torsion' R R (Submonoid.powers f))
      (Submodule.torsion' R' R' (Submonoid.powers (algebraMap R R' f)))) :
    Function.Exact (fun r : R ↦ (algebraMap R R' r, algebraMap R R₂ r))
      (fun x : R' × R₂ ↦ algebraMap R' L x.1 - algebraMap R₂ L x.2) := by
  refine fun x ↦ ⟨fun hrs ↦ ?_, ?_⟩
  · obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_surjOn_torsion' hi hsurj (sub_eq_zero.mp hrs)
    exact ⟨r, Prod.ext hr.1 hr.2⟩
  · rintro ⟨r, rfl⟩
    simp [← IsScalarTower.algebraMap_apply]

variable (R₂ L) in
/-- The square `R → R'`, `R_f → R'_f` of a glueing pair is exact: the sequence
`0 → R → R' × R_f → R'_f → 0` is exact (Stacks, Lemma 15.93.6). -/
theorem GlueingPair.exactSquare (h : GlueingPair R' f) [IsLocalization.Away f R₂]
    [IsLocalization.Away (algebraMap R R' f) L] : ExactSquare R R' R₂ L where
  injective := (injective_algebraMap_prod_iff_injOn_torsion' R' R₂).mpr h.torsion_bijOn.injOn
  exact := exact_of_surjOn_torsion' (fun n ↦ (h.quotient_injective n).le) h.torsion_bijOn.surjOn
  surjective := surjective_sub_of_quotient_surjective h.quotient_surjective

variable (R₂) in
/-- For a glueing pair `(R → R', f)` and a localization `R₂` of `R` away from `f`, the
localization of `R'` away from the image of `f` completes an exact square `R → R'`, `R₂ → R'_f`.
This lets statements about glueing pairs avoid choosing the overlap. -/
theorem GlueingPair.exists_exactSquare [IsLocalization.Away f R₂] (h : GlueingPair R' f) :
    ∃ (L : Type v) (_ : CommRing L) (_ : Algebra R L) (_ : Algebra R' L) (_ : Algebra R₂ L)
      (_ : IsScalarTower R R' L) (_ : IsScalarTower R R₂ L)
      (_ : IsLocalization.Away (algebraMap R R' f) L), ExactSquare R R' R₂ L := by
  let : Algebra R₂ (Localization.Away (algebraMap R R' f)) :=
    (IsLocalization.Away.map R₂ (Localization.Away (algebraMap R R' f))
      (algebraMap R R') f).toAlgebra
  have : IsScalarTower R R₂ (Localization.Away (algebraMap R R' f)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq,
        IsScalarTower.algebraMap_apply R R' (Localization.Away (algebraMap R R' f))]
  exact ⟨Localization.Away (algebraMap R R' f), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, h.exactSquare _ _⟩

omit [Algebra R L] [IsScalarTower R R' L] [IsScalarTower R R₂ L] in
/-- In an exact square `R → R'`, `R₂ → L`, if `s ∈ R` becomes invertible in `R₂`, then every element
of `R'` is congruent modulo the image of `s` to the image of an element of `R`. -/
theorem ExactSquare.exists_sub_algebraMap_mem_span (h : ExactSquare R R' R₂ L) {s : R}
    (hs : IsUnit (algebraMap R R₂ s)) (y : R') :
    ∃ x : R, y - algebraMap R R' x ∈ Ideal.span {algebraMap R R' s} := by
  obtain ⟨t, ht⟩ := hs.exists_right_inv
  -- write `y / s = a - b` in `L`; then the pair `(y - s a, -s b)` is compatible
  obtain ⟨⟨a, b⟩, hab⟩ := h.surjective (algebraMap R₂ L t * algebraMap R' L y)
  obtain ⟨x, hx, -⟩ := (h.exists_algebraMap_eq_iff (y - algebraMap R R' s * a)
    (-(algebraMap R R₂ s * b))).mpr (by
      have htL := congr(algebraMap R₂ L $ht)
      simp only [map_sub, map_mul, map_neg, map_one, h.algebraMap_eq] at hab htL ⊢
      linear_combination -algebraMap R₂ L (algebraMap R R₂ s) * hab - algebraMap R' L y * htL)
  exact ⟨x, Ideal.mem_span_singleton'.mpr ⟨a, by rw [hx]; ring⟩⟩

omit [Algebra R L] [IsScalarTower R R' L] [IsScalarTower R R₂ L] in
/-- In an exact square `R → R'`, `R₂ → L`, if `s ∈ R` becomes invertible in `R₂`, then an element of
`R` whose image in `R'` is divisible by the image of `s` is divisible by `s`. -/
theorem ExactSquare.comap_span_singleton_algebraMap (h : ExactSquare R R' R₂ L) {s : R}
    (hs : IsUnit (algebraMap R R₂ s)) :
    (Ideal.span {algebraMap R R' s}).comap (algebraMap R R') = Ideal.span {s} := by
  refine le_antisymm (fun x hx ↦ ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton_self _))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hx)
  obtain ⟨t, ht⟩ := hs.exists_right_inv
  -- the pair `(y, x / s)` is compatible
  obtain ⟨z, hz, hz'⟩ := (h.exists_algebraMap_eq_iff y (t * algebraMap R R₂ x)).mpr (by
    have htL := congr(algebraMap R₂ L $ht)
    have hyL := congr(algebraMap R' L $hy)
    simp only [map_mul, map_one, h.algebraMap_eq] at htL hyL ⊢
    linear_combination algebraMap R₂ L t * hyL - algebraMap R' L y * htL)
  refine Ideal.mem_span_singleton'.mpr ⟨z, h.injective (Prod.ext ?_ ?_)⟩
  · simp only [map_mul, hz, hy]
  · simp only [map_mul, hz']
    linear_combination algebraMap R R₂ x * ht

omit [Algebra R L] [IsScalarTower R R' L] [IsScalarTower R R₂ L] in
/-- In an exact square `R → R'`, `R₂ → L`, if `s ∈ R` becomes invertible in `R₂`, then `R → R'` is
an isomorphism modulo `s`. -/
theorem ExactSquare.bijective_quotientMap (h : ExactSquare R R' R₂ L) {s : R}
    (hs : IsUnit (algebraMap R R₂ s)) :
    Function.Bijective (Ideal.quotientMap ((Ideal.span {s}).map (algebraMap R R'))
      (algebraMap R R') Ideal.le_comap_map) :=
  bijective_quotientMap_iff.mpr
    ⟨h.exists_sub_algebraMap_mem_span hs, h.comap_span_singleton_algebraMap hs⟩

/-- The torsion criterion for glueing pairs (Stacks, Lemma 15.93.6). The pair `(R → R', f)` is a
glueing pair if and only if the square `R → R'`, `R_f → R'_f` is exact. Exactness of the square
already forces the isomorphisms `R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)`, so no hypothesis on the quotients is
needed. -/
theorem glueingPair_iff_exactSquare [IsLocalization.Away f R₂]
    [IsLocalization.Away (algebraMap R R' f) L] :
    GlueingPair R' f ↔ ExactSquare R R' R₂ L :=
  ⟨fun h ↦ h.exactSquare R₂ L, fun h ↦
    have hu (n : ℕ) : IsUnit (algebraMap R R₂ (f ^ n)) := by
      simpa using (IsLocalization.Away.algebraMap_isUnit f).pow n
    { quotient_surjective := fun n ↦ by simpa using h.exists_sub_algebraMap_mem_span (hu n)
      quotient_injective := fun n ↦ by simpa using h.comap_span_singleton_algebraMap (hu n)
      torsion_bijOn := ⟨(algebraMap R R').mapsTo_torsion'_powers f,
        (injective_algebraMap_prod_iff_injOn_torsion' R' R₂).mp h.injective,
        surjOn_torsion'_of_exact h.exact⟩ }⟩

end ExactSquare

/-- Every prime ideal of `R` is the contraction of a prime ideal of `R'` or of `R_f` for a glueing
pair `(R → R', f)` (Stacks, Lemma 15.93.3). -/
theorem GlueingPair.exists_isPrime_comap_eq {R₂ : Type*} [CommSemiring R₂] [Algebra R R']
    [Algebra R R₂] {f : R} (h : GlueingPair R' f) [IsLocalization.Away f R₂]
    (p : Ideal R) [p.IsPrime] :
    (∃ P : Ideal R', P.IsPrime ∧ P.comap (algebraMap R R') = p) ∨
      ∃ P : Ideal R₂, P.IsPrime ∧ P.comap (algebraMap R R₂) = p := by
  have hsurj : Function.Surjective
      ((Ideal.Quotient.mk ((Ideal.span {f ^ 1}).map (algebraMap R R'))).comp
        (algebraMap R R')) := by
    rw [← Ideal.quotientMap_comp_mk (H := Ideal.le_comap_map)]
    exact (h.quotientMap_bijective 1).2.comp Ideal.Quotient.mk_surjective
  refine exists_isPrime_comap_eq_of_surjective_comp f hsurj ?_ p
  rw [← RingHom.comap_ker, Ideal.mk_ker]
  simpa [Ideal.map_span] using (h.quotient_injective 1).le.trans Ideal.le_radical

end TauCeti
