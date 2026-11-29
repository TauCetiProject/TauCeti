/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import Mathlib.RingTheory.Flat.Localization
import TauCeti.RingTheory.DividedPowers.Exp
public import TauCeti.RingTheory.DividedPowers.Basic
public import TauCeti.RingTheory.DividedPowers.Generators
public import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.RingHom.Flat

/-!
# Extension of divided powers along principal ideals, flat maps, and localizations

Given a divided power structure `hI` on an ideal `I` of a commutative semiring `A` and a ring
homomorphism `f : A →+* B`, an extension of `hI` to `I.map f` is a divided power structure `hB` on
`I.map f` making `f` a divided power morphism. By `DividedPowers.ext_of_isDPMorphism_map`, such an
extension is always unique if it exists, without any flatness or injectivity assumption on `f`.

This file constructs the extension in the two main cases of Stacks Project, Lemma 23.4.2 (tag
07H1), together with the localization specialization needed for quasi-coherent PD ideals on schemes:

1. **Principal ideals** (`DividedPowers.mapOfSpanSingleton`): when `I = Ideal.span {x}`, `hI`
   extends uniquely to `I.map f` along *any* homomorphism `f : A →+* B` of commutative semirings,
   with `(hI.mapOfSpanSingleton f hIx).dpow n (b * f x) = b ^ n * f (hI.dpow n x)`.
2. **Flat homomorphisms and flat algebras** (`DividedPowers.mapOfFlatRingHom` and
   `DividedPowers.mapOfFlat`): when `f : A →+* B` is a flat homomorphism of commutative rings (not
   necessarily an `algebraMap`, e.g., a flat endomorphism such as Frobenius), `hI` extends uniquely
   to `I.map f`. The candidate value on `∑ i ∈ s, b i * f (x i)` is
   `DividedPowers.extensionCoeff`, identified via `PowerSeries.coeff_prod_eq_sum_sym` with the
   `n`-th coefficient of `∏ i ∈ s, PowerSeries.rescale (b i) (PowerSeries.map f (hI.exp (x i)))`.
   Bimultiplicativity of `PowerSeries.rescale` and `DividedPowers.exp` yields invariance under
   finite scalar substitutions (`DividedPowers.extensionCoeff_subst`), and the two-sided equational
   criterion of flatness (`RingHom.Flat.exists_eq_sum_mul_of_sum_mul_eq`) yields presentation
   independence (`DividedPowers.extensionCoeff_eq_of_sum_eq_of_flat`). Upgrading the resulting
   `TauCeti.PD.AdditivePowers` candidate via `TauCeti.PD.AdditivePowers.toDividedPowers` produces
   `mapOfFlatRingHom`, and specializing to `algebraMap A B` yields `mapOfFlat` and
   `flatAdditivePowers`. By `DividedPowers.dpow_sum_mul_map_eq_extensionCoeff`, the divided power
   of any finite sum `∑ i ∈ s, b i * f (x i)` is `extensionCoeff`.
3. **Localizations** (`DividedPowers.mapOfIsLocalization`): for any localization `B` of a
   commutative semiring `A` at a submonoid `S`, direct evaluation on fractions gives the unique
   extension to `I.map (algebraMap A B)`, satisfying
   `dpow n (IsLocalization.mk' B x s) = IsLocalization.mk' B (hI.dpow n x) (s ^ n)`, and agreeing
   with `mapOfSpanSingleton` on principal ideals and with `mapOfFlat` / `mapOfFlatRingHom` over
   commutative rings.

## Main declarations

* `DividedPowers.ext_of_isDPMorphism_map` and `DividedPowers.eq_of_isDPMorphism_map`: uniqueness
  of an extension to `I.map f`.
* `DividedPowers.isDPMorphism_comp_iff_of_map`: universal property of any extension to `I.map f`.
* `DividedPowers.mapOfSpanSingleton`: extension of divided powers on a principal ideal along any
  semiring homomorphism.
* `DividedPowers.extensionCoeff`: the multiset-indexed scalar-extension coefficient formula, with
  `extensionCoeff_zero`, `extensionCoeff_one`, `extensionCoeff_cons`, `extensionCoeff_disjUnion`,
  `extensionCoeff_pair_two`, `extensionCoeff_null`, and `extensionCoeff_smul`.
* `DividedPowers.extensionCoeff_subst`: invariance of `extensionCoeff` under finite scalar
  substitutions.
* `DividedPowers.extensionCoeff_eq_of_sum_eq_of_flat` and
  `DividedPowers.extensionCoeff_eq_of_sum_eq`: presentation independence of `extensionCoeff` over a
  flat ring homomorphism or flat algebra.
* `DividedPowers.mapOfFlatRingHom`: extension of divided powers along any flat ring homomorphism,
  with transitivity (`mapOfFlatRingHom_comp`, `mapOfFlatRingHom_comp_dpow`), identity
  (`mapOfFlatRingHom_id`, `mapOfFlatRingHom_id_dpow`), and comparison with `ofRingEquiv` and
  `mapOfSpanSingleton`.
* `DividedPowers.flatAdditivePowers` and `DividedPowers.mapOfFlat`: extension of divided powers
  along a flat algebra map, linked pointwise to `flatAdditivePowers`
  (`mapOfFlat_dpow_eq_flatAdditivePowers`), with transitivity and comparison lemmas.
* `DividedPowers.mapOfIsLocalization`: extension of divided powers along a localization of any
  commutative semiring, with the fraction formula `mapOfIsLocalization_dpow_mk'` and comparison
  lemmas.

## References

* [Stacks Project, Divided Power Algebra, Lemma 23.4.2 (Tag 07H1)](https://stacks.math.columbia.edu/tag/07H1)
-/

public section

open Finset

namespace DividedPowers

section Uniqueness

variable {A B C : Type*} [CommSemiring A] [CommSemiring B] [CommSemiring C]
  {I : Ideal A} {K : Ideal C}

/-- **Uniqueness of extension** (Stacks 23.4.2, tag 07H1): at most one divided power structure on
`I.map f` makes `f : A →+* B` a divided power morphism out of `(I, hI)`. -/
theorem ext_of_isDPMorphism_map (hI : DividedPowers I) (f : A →+* B)
    {hB hB' : DividedPowers (I.map f)}
    (h1 : IsDPMorphism hI hB f) (h2 : IsDPMorphism hI hB' f) :
    hB = hB' := by
  ext n b hb
  exact ((mem_dpEqualizer_iff hB hB').mp
    (le_equalizer_of_isDPMorphism hI f le_rfl hB hB' h1 h2 hb)).right n

/-- Variant of `DividedPowers.ext_of_isDPMorphism_map` equating two `DividedPowers` structures
after transport along `hJ : J = I.map f`. -/
theorem eq_of_isDPMorphism_map (hI : DividedPowers I) (f : A →+* B)
    {J : Ideal B} (hJ : J = I.map f) {hB : DividedPowers J} {hB' : DividedPowers (I.map f)}
    (h1 : IsDPMorphism hI hB f) (h2 : IsDPMorphism hI hB' f) :
    hJ ▸ hB = hB' := by
  subst hJ
  exact ext_of_isDPMorphism_map hI f h1 h2

/-- Variant of `DividedPowers.ext_of_isDPMorphism_map` equating the `.dpow` functions when the
target ideal `J` is propositionally equal to `I.map f`. -/
theorem dpow_eq_of_isDPMorphism_map (hI : DividedPowers I) (f : A →+* B)
    {J : Ideal B} (hJ : J = I.map f) {hB : DividedPowers J} {hB' : DividedPowers (I.map f)}
    (h1 : IsDPMorphism hI hB f) (h2 : IsDPMorphism hI hB' f) :
    hB.dpow = hB'.dpow := by
  subst hJ
  exact congrArg DividedPowers.dpow (ext_of_isDPMorphism_map hI f h1 h2)

/-- Universal property of an extension of divided powers to `I.map f`: a ring homomorphism
`g : B →+* C` is a divided power morphism out of `(I.map f, hB)` if and only if `g.comp f` is a
divided power morphism out of `(I, hI)`. -/
theorem isDPMorphism_comp_iff_of_map (hI : DividedPowers I) {f : A →+* B}
    {hB : DividedPowers (I.map f)} (hf : IsDPMorphism hI hB f)
    (hK : DividedPowers K) (g : B →+* C) :
    IsDPMorphism hB hK g ↔ IsDPMorphism hI hK (g.comp f) :=
  ⟨fun hg ↦ hg.comp hK hf, fun hgf ↦ IsDPMorphism.of_comp hI hB hK f g rfl hf hgf⟩

end Uniqueness

section Principal

variable {A B : Type*} [CommSemiring A] [CommSemiring B] {I : Ideal A}

private theorem exists_mul_map_of_mem_map {x : A} (hIx : I = Ideal.span {x}) {f : A →+* B}
    {z : B} (hz : z ∈ I.map f) : ∃ b : B, z = b * f x :=
  (Ideal.mem_map_span_singleton f).mp (hIx ▸ hz)

/-- **Well-definedness of the principal extension formula** (Stacks 23.4.2, tag 07H1): if
`I = Ideal.span {x}`, then `b * f x = c * f x` implies
`b ^ n * f (hI.dpow n x) = c ^ n * f (hI.dpow n x)` for all `n : ℕ`. -/
theorem pow_mul_map_dpow_eq_of_mul_eq (hI : DividedPowers I) (f : A →+* B)
    {x : A} (hIx : I = Ideal.span {x}) {b c : B} (hbc : b * f x = c * f x) (n : ℕ) :
    b ^ n * f (hI.dpow n x) = c ^ n * f (hI.dpow n x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · obtain ⟨a, ha⟩ := exists_dpow_eq_mul hI hIx hn
    have hs : SemiconjBy (f x) b c := by simpa only [SemiconjBy, mul_comm] using hbc
    have hpow : b ^ n * f x = c ^ n * f x := by simpa only [mul_comm] using (hs.pow_right n).eq
    rw [ha, map_mul, ← mul_assoc, hpow, mul_assoc]

private noncomputable def principalDpow (hI : DividedPowers I) (f : A →+* B)
    {x : A} (hIx : I = Ideal.span {x}) (n : ℕ) (z : B) : B :=
  open scoped Classical in
  if hz : z ∈ I.map f then
    (exists_mul_map_of_mem_map hIx hz).choose ^ n * f (hI.dpow n x)
  else 0

private theorem principalDpow_mul (hI : DividedPowers I) (f : A →+* B)
    {x : A} (hIx : I = Ideal.span {x}) (b : B) (n : ℕ) :
    principalDpow hI f hIx n (b * f x) = b ^ n * f (hI.dpow n x) := by
  classical
  have hz : b * f x ∈ I.map f :=
    (I.map f).mul_mem_left b (Ideal.mem_map_of_mem f (hIx ▸ Ideal.mem_span_singleton_self x))
  simp only [principalDpow, dite_eq_left hz]
  have hspec := (exists_mul_map_of_mem_map hIx hz).choose_spec
  exact pow_mul_map_dpow_eq_of_mul_eq hI f hIx hspec.symm n

private theorem principalDpow_mul_dpow (hI : DividedPowers I) (f : A →+* B)
    {x : A} (hIx : I = Ideal.span {x}) {m n : ℕ} {z : B} (hz : z ∈ I.map f) :
    principalDpow hI f hIx m z * principalDpow hI f hIx n z =
      ((m + n).choose m : B) * principalDpow hI f hIx (m + n) z := by
  obtain ⟨b, rfl⟩ := exists_mul_map_of_mem_map hIx hz
  simp only [principalDpow_mul]
  calc (b ^ m * f (hI.dpow m x)) * (b ^ n * f (hI.dpow n x))
      = b ^ m * b ^ n * (f (hI.dpow m x) * f (hI.dpow n x)) := by ring
    _ = b ^ m * b ^ n * (((m + n).choose m : B) * f (hI.dpow (m + n) x)) := by
        rw [map_mul_dpow hI f (hIx ▸ Ideal.mem_span_singleton_self x) m n]
    _ = ((m + n).choose m : B) * (b ^ (m + n) * f (hI.dpow (m + n) x)) := by
        rw [pow_add]
        ring

private theorem principalDpow_dpow_comp (hI : DividedPowers I) (f : A →+* B)
    {x : A} (hIx : I = Ideal.span {x}) {m n : ℕ} {z : B} (hn : n ≠ 0) (hz : z ∈ I.map f) :
    principalDpow hI f hIx m (principalDpow hI f hIx n z) =
      (Nat.uniformBell m n : B) * principalDpow hI f hIx (m * n) z := by
  obtain ⟨b, rfl⟩ := exists_mul_map_of_mem_map hIx hz
  obtain ⟨a, ha⟩ := exists_dpow_eq_mul hI hIx hn
  have hinner : principalDpow hI f hIx n (b * f x) = (b ^ n * f a) * f x := by
    rw [principalDpow_mul, ha, map_mul]
    ring
  calc
    principalDpow hI f hIx m (principalDpow hI f hIx n (b * f x))
      = principalDpow hI f hIx m ((b ^ n * f a) * f x) := by rw [hinner]
    _ = (b ^ n * f a) ^ m * f (hI.dpow m x) :=
        principalDpow_mul hI f hIx (b ^ n * f a) m
    _ = b ^ (m * n) * f (a ^ m * hI.dpow m x) := by
        simp only [map_mul, map_pow]
        ring
    _ = b ^ (m * n) * f (hI.dpow m (hI.dpow n x)) := by
        rw [← hI.dpow_mul (hIx ▸ Ideal.mem_span_singleton_self x), mul_comm a x, ← ha]
    _ = (Nat.uniformBell m n : B) * (b ^ (m * n) * f (hI.dpow (m * n) x)) := by
        rw [hI.dpow_comp hn (hIx ▸ Ideal.mem_span_singleton_self x)]
        simp only [map_mul, map_natCast]
        ring
    _ = (Nat.uniformBell m n : B) * principalDpow hI f hIx (m * n) (b * f x) := by
        rw [principalDpow_mul]

/-- **Extension of divided powers on a principal ideal** (Stacks 23.4.2, tag 07H1, condition (2)):
if `I = Ideal.span {x}`, then `hI` extends uniquely along any semiring homomorphism `f : A →+* B`
to a divided power structure on `I.map f`, sending `b * f x` to `b ^ n * f (hI.dpow n x)`. -/
noncomputable def mapOfSpanSingleton (hI : DividedPowers I) (f : A →+* B)
    {x : A} (hIx : I = Ideal.span {x}) : DividedPowers (I.map f) where
  dpow := principalDpow hI f hIx
  dpow_null {n z} hz := by
    classical
    simp [principalDpow, hz]
  dpow_zero {z} hz := by
    obtain ⟨b, rfl⟩ := exists_mul_map_of_mem_map hIx hz
    rw [principalDpow_mul, pow_zero, one_mul,
      hI.dpow_zero (hIx ▸ Ideal.mem_span_singleton_self x), map_one]
  dpow_one {z} hz := by
    obtain ⟨b, rfl⟩ := exists_mul_map_of_mem_map hIx hz
    rw [principalDpow_mul, pow_one, hI.dpow_one (hIx ▸ Ideal.mem_span_singleton_self x)]
  dpow_mem {n z} hn hz := by
    obtain ⟨b, rfl⟩ := exists_mul_map_of_mem_map hIx hz
    rw [principalDpow_mul]
    exact (I.map f).mul_mem_left _
      (Ideal.mem_map_of_mem f (hI.dpow_mem hn (hIx ▸ Ideal.mem_span_singleton_self x)))
  dpow_add {n z₁ z₂} hz₁ hz₂ := by
    obtain ⟨b₁, rfl⟩ := exists_mul_map_of_mem_map hIx hz₁
    obtain ⟨b₂, rfl⟩ := exists_mul_map_of_mem_map hIx hz₂
    rw [← add_mul, principalDpow_mul, ← coeff_rescale_map_exp hI f (b₁ + b₂) n x,
      rescale_map_exp_add hI f b₁ b₂ (hIx ▸ Ideal.mem_span_singleton_self x), PowerSeries.coeff_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [coeff_rescale_map_exp, coeff_rescale_map_exp, principalDpow_mul, principalDpow_mul]
  dpow_mul {n a z} hz := by
    obtain ⟨b, rfl⟩ := exists_mul_map_of_mem_map hIx hz
    rw [← mul_assoc, principalDpow_mul, principalDpow_mul, mul_pow, mul_assoc]
  mul_dpow {m n z} hz := principalDpow_mul_dpow hI f hIx hz
  dpow_comp {m n z} hn hz := principalDpow_dpow_comp hI f hIx hn hz

private theorem mapOfSpanSingleton_dpow (hI : DividedPowers I) (f : A →+* B)
    {x : A} (hIx : I = Ideal.span {x}) :
    (hI.mapOfSpanSingleton f hIx).dpow = principalDpow hI f hIx :=
  rfl

/-- The formula for `DividedPowers.mapOfSpanSingleton` on a multiple `b * f x` of the generator. -/
@[simp]
theorem mapOfSpanSingleton_dpow_mul (hI : DividedPowers I) (f : A →+* B)
    {x : A} (hIx : I = Ideal.span {x}) (b : B) (n : ℕ) :
    (hI.mapOfSpanSingleton f hIx).dpow n (b * f x) = b ^ n * f (hI.dpow n x) := by
  rw [mapOfSpanSingleton_dpow, principalDpow_mul]

/-- `f` is a divided power morphism from `(I, hI)` to `(I.map f, hI.mapOfSpanSingleton f hIx)`. -/
theorem isDPMorphism_mapOfSpanSingleton (hI : DividedPowers I) (f : A →+* B)
    {x : A} (hIx : I = Ideal.span {x}) :
    IsDPMorphism hI (hI.mapOfSpanSingleton f hIx) f where
  ideal_comp := le_rfl
  dpow_comp {n} a ha := by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp (hIx ▸ ha)
    rw [mul_comm x r, map_mul, mapOfSpanSingleton_dpow_mul,
      hI.dpow_mul (hIx ▸ Ideal.mem_span_singleton_self x), map_mul, map_pow]

/-- On `f a` with `a ∈ I`, `mapOfSpanSingleton` agrees with `hI`. -/
theorem mapOfSpanSingleton_dpow_map (hI : DividedPowers I) (f : A →+* B)
    {x : A} (hIx : I = Ideal.span {x}) (n : ℕ) {a : A} (ha : a ∈ I) :
    (hI.mapOfSpanSingleton f hIx).dpow n (f a) = f (hI.dpow n a) :=
  (isDPMorphism_mapOfSpanSingleton hI f hIx).dpow_comp a ha

/-- `DividedPowers.mapOfSpanSingleton` is independent of the choice of generator of `I`. -/
theorem mapOfSpanSingleton_eq_of_span_eq (hI : DividedPowers I) (f : A →+* B)
    {x y : A} (hIx : I = Ideal.span {x}) (hIy : I = Ideal.span {y}) :
    hI.mapOfSpanSingleton f hIx = hI.mapOfSpanSingleton f hIy :=
  ext_of_isDPMorphism_map hI f (isDPMorphism_mapOfSpanSingleton hI f hIx)
    (isDPMorphism_mapOfSpanSingleton hI f hIy)

/-- A divided power structure on `I.map f` equals `hI.mapOfSpanSingleton f hIx` if and only if
`f` is a divided power morphism into it. -/
theorem eq_mapOfSpanSingleton_iff (hI : DividedPowers I) (f : A →+* B)
    {x : A} (hIx : I = Ideal.span {x}) (hB : DividedPowers (I.map f)) :
    hB = hI.mapOfSpanSingleton f hIx ↔ IsDPMorphism hI hB f :=
  ⟨fun h ↦ h ▸ isDPMorphism_mapOfSpanSingleton hI f hIx,
    fun hf ↦ ext_of_isDPMorphism_map hI f hf (isDPMorphism_mapOfSpanSingleton hI f hIx)⟩

/-- Universal property of `DividedPowers.mapOfSpanSingleton` for outgoing divided power
morphisms. -/
theorem isDPMorphism_mapOfSpanSingleton_iff {C : Type*} [CommSemiring C] {K : Ideal C}
    (hI : DividedPowers I) (f : A →+* B) {x : A} (hIx : I = Ideal.span {x})
    (hK : DividedPowers K) (g : B →+* C) :
    IsDPMorphism (hI.mapOfSpanSingleton f hIx) hK g ↔ IsDPMorphism hI hK (g.comp f) :=
  isDPMorphism_comp_iff_of_map hI (isDPMorphism_mapOfSpanSingleton hI f hIx) hK g

/-- Along the identity map, `mapOfSpanSingleton` transports along `Ideal.map_id I` to `hI`. -/
theorem mapOfSpanSingleton_id (hI : DividedPowers I) {x : A} (hIx : I = Ideal.span {x}) :
    (Ideal.map_id I ▸ hI.mapOfSpanSingleton (RingHom.id A) hIx) = hI :=
  DividedPowers.ext _ _ fun _ z hz ↦ by
    rw [eqRec_dpow]
    simpa using (hI.isDPMorphism_mapOfSpanSingleton (RingHom.id A) hIx).dpow_comp z hz

/-- Along the identity map, `mapOfSpanSingleton` recovers `hI.dpow`. -/
@[simp]
theorem mapOfSpanSingleton_id_dpow (hI : DividedPowers I) {x : A} (hIx : I = Ideal.span {x})
    (n : ℕ) (z : A) :
    (hI.mapOfSpanSingleton (RingHom.id A) hIx).dpow n z = hI.dpow n z := by
  rw [← eqRec_dpow (Ideal.map_id I), hI.mapOfSpanSingleton_id hIx]

end Principal

section ExtensionCoeff

variable {A B : Type*} [CommSemiring A] [CommSemiring B] {I : Ideal A}

/-- The multiset-indexed scalar-extension coefficient formula
`∑_{k ∈ s.sym n} ∏_{i ∈ s} b i ^ (count i k) * f (hI.dpow (count i k) (x i))`. -/
def extensionCoeff {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    (n : ℕ) (s : Finset ι) (b : ι → B) (x : ι → A) : B :=
  ∑ k ∈ s.sym n, ∏ i ∈ s, b i ^ Multiset.count i k * f (hI.dpow (Multiset.count i k) (x i))

/-- The defining equation of `DividedPowers.extensionCoeff`. -/
theorem extensionCoeff_def {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    (n : ℕ) (s : Finset ι) (b : ι → B) (x : ι → A) :
    extensionCoeff hI f n s b x =
      ∑ k ∈ s.sym n, ∏ i ∈ s,
        b i ^ Multiset.count i k * f (hI.dpow (Multiset.count i k) (x i)) :=
  (rfl)

/-- `extensionCoeff` depends only on the values of `b` and `x` on `s`. -/
theorem extensionCoeff_congr {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    (n : ℕ) {s : Finset ι} {b b' : ι → B} {x x' : ι → A}
    (hb : ∀ i ∈ s, b i = b' i) (hx : ∀ i ∈ s, x i = x' i) :
    extensionCoeff hI f n s b x = extensionCoeff hI f n s b' x' := by
  rw [extensionCoeff_def, extensionCoeff_def]
  refine sum_congr rfl fun k _ ↦ prod_congr rfl fun i hi ↦ ?_
  rw [hb i hi, hx i hi]

/-- On the empty index set, `extensionCoeff` is `1` in degree `0` and `0` in positive degrees. -/
@[simp]
theorem extensionCoeff_empty {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    (n : ℕ) (b : ι → B) (x : ι → A) :
    extensionCoeff hI f n (∅ : Finset ι) b x = if n = 0 then 1 else 0 := by
  rw [extensionCoeff_def]
  cases n with
  | zero => simp
  | succ n => simp

/-- On a singleton `{i}`, `extensionCoeff` evaluates to `b i ^ n * f (hI.dpow n (x i))`. -/
@[simp]
theorem extensionCoeff_singleton {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    (n : ℕ) (i : ι) (b : ι → B) (x : ι → A) :
    extensionCoeff hI f n {i} b x = b i ^ n * f (hI.dpow n (x i)) := by
  rw [extensionCoeff_def, Finset.sym_singleton, sum_singleton, prod_singleton,
    Sym.coe_replicate, Multiset.count_replicate_self]

/-- In positive degree, `extensionCoeff` of elements in `I` lies in `I.map f`. -/
theorem extensionCoeff_mem {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    {n : ℕ} (hn : n ≠ 0) {s : Finset ι} (b : ι → B) {x : ι → A} (hx : ∀ i ∈ s, x i ∈ I) :
    extensionCoeff hI f n s b x ∈ I.map f := by
  rw [extensionCoeff_def]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hne : (k : Multiset ι) ≠ 0 := by
    intro h0
    have hcard := k.card_coe
    rw [h0, Multiset.card_zero] at hcard
    exact hn hcard.symm
  obtain ⟨i₀, hi₀⟩ := Multiset.exists_mem_of_ne_zero hne
  have hi₀s : i₀ ∈ s := (mem_sym_iff.mp hk) i₀ hi₀
  have hcnt : Multiset.count i₀ (k : Multiset ι) ≠ 0 :=
    Nat.ne_of_gt (Multiset.count_pos.mpr hi₀)
  rw [← mul_prod_erase s _ hi₀s]
  exact (I.map f).mul_mem_right _
    ((I.map f).mul_mem_left _ (Ideal.mem_map_of_mem f (hI.dpow_mem hcnt (hx i₀ hi₀s))))

/-- Any divided power structure `hJ` on an ideal `J` of `B` making `f` a divided power morphism
from `(I, hI)` evaluates on `∑ i ∈ s, b i * f (x i)` (`x i ∈ I`) via `extensionCoeff`. -/
theorem dpow_sum_mul_map_eq_extensionCoeff {ι : Type*} [DecidableEq ι] (hI : DividedPowers I)
    {J : Ideal B} {f : A →+* B} {hJ : DividedPowers J} (hf : IsDPMorphism hI hJ f)
    (n : ℕ) {s : Finset ι} (b : ι → B) {x : ι → A} (hx : ∀ i ∈ s, x i ∈ I) :
    hJ.dpow n (∑ i ∈ s, b i * f (x i)) = extensionCoeff hI f n s b x := by
  have hmem : ∀ i ∈ s, b i * f (x i) ∈ J := fun i hi ↦
    J.mul_mem_left _ (hf.ideal_comp (Ideal.mem_map_of_mem f (hx i hi)))
  rw [hJ.dpow_sum hmem, extensionCoeff_def]
  refine sum_congr rfl fun k _ ↦ prod_congr rfl fun i hi ↦ ?_
  rw [hJ.dpow_mul (hf.ideal_comp (Ideal.mem_map_of_mem f (hx i hi))), hf.dpow_comp (x i) (hx i hi)]

/-- `extensionCoeff hI f n s b x` is the `n`-th coefficient of the finite product of rescaled mapped
exponentials `∏ i ∈ s, rescale (b i) (map f (hI.exp (x i)))`. -/
theorem extensionCoeff_eq_coeff_prod {ι : Type*} [DecidableEq ι] (hI : DividedPowers I)
    (f : A →+* B) (n : ℕ) {s : Finset ι} (b : ι → B) (x : ι → A) :
    extensionCoeff hI f n s b x =
      PowerSeries.coeff n
        (∏ i ∈ s, PowerSeries.rescale (b i) (PowerSeries.map f (hI.exp (x i)))) := by
  rw [PowerSeries.coeff_prod_eq_sum_sym, extensionCoeff_def]
  refine sum_congr rfl fun k _ ↦ prod_congr rfl fun i _ ↦ ?_
  rw [coeff_rescale_map_exp]

private theorem extensionCoeff_eq_sum_antidiag_of_prod_eq
    {ι ι₁ ι₂ : Type*} [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂]
    (hI : DividedPowers I) (f : A →+* B) (n : ℕ)
    {s : Finset ι} {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    {b : ι → B} {x : ι → A} {b₁ : ι₁ → B} {x₁ : ι₁ → A} {b₂ : ι₂ → B} {x₂ : ι₂ → A}
    (hprod : ∏ i ∈ s, PowerSeries.rescale (b i) (PowerSeries.map f (hI.exp (x i))) =
      (∏ i ∈ s₁, PowerSeries.rescale (b₁ i) (PowerSeries.map f (hI.exp (x₁ i)))) *
        (∏ j ∈ s₂, PowerSeries.rescale (b₂ j) (PowerSeries.map f (hI.exp (x₂ j))))) :
    extensionCoeff hI f n s b x =
      ∑ k ∈ antidiagonal n,
        extensionCoeff hI f k.1 s₁ b₁ x₁ * extensionCoeff hI f k.2 s₂ b₂ x₂ := by
  rw [extensionCoeff_eq_coeff_prod, hprod, PowerSeries.coeff_mul]
  exact sum_congr rfl fun k _ ↦ by
    rw [extensionCoeff_eq_coeff_prod, extensionCoeff_eq_coeff_prod]

/-- Insertion law for `extensionCoeff`. -/
theorem extensionCoeff_cons {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    (n : ℕ) {a : ι} {s : Finset ι} (ha : a ∉ s) (b : ι → B) (x : ι → A) :
    extensionCoeff hI f n (cons a s ha) b x =
      ∑ k ∈ antidiagonal n,
        (b a ^ k.1 * f (hI.dpow k.1 (x a))) * extensionCoeff hI f k.2 s b x := by
  rw [extensionCoeff_eq_sum_antidiag_of_prod_eq hI f n (s₁ := {a}) (s₂ := s)
    (b₁ := b) (x₁ := x) (b₂ := b) (x₂ := x) (by rw [prod_cons, prod_singleton])]
  simp only [extensionCoeff_singleton]

/-- Disjoint union law for `extensionCoeff`: splitting a finite presentation corresponds to
antidiagonal convolution. -/
theorem extensionCoeff_disjUnion {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    (n : ℕ) {s t : Finset ι} (hst : Disjoint s t) (b : ι → B) (x : ι → A) :
    extensionCoeff hI f n (s.disjUnion t hst) b x =
      ∑ k ∈ antidiagonal n, extensionCoeff hI f k.1 s b x * extensionCoeff hI f k.2 t b x :=
  extensionCoeff_eq_sum_antidiag_of_prod_eq hI f n (prod_disjUnion hst)

/-- On elements of `I`, `extensionCoeff` in degree `0` equals `1`. -/
@[simp]
theorem extensionCoeff_zero {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    {s : Finset ι} (b : ι → B) {x : ι → A} (hx : ∀ i ∈ s, x i ∈ I) :
    extensionCoeff hI f 0 s b x = 1 := by
  rw [extensionCoeff_eq_coeff_prod, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  exact prod_eq_one fun i hi ↦ constantCoeff_rescale_map_exp hI f (b i) (hx i hi)

/-- On elements of `I`, `extensionCoeff` in degree `1` equals `∑ i ∈ s, b i * f (x i)`. -/
@[simp]
theorem extensionCoeff_one {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    {s : Finset ι} (b : ι → B) {x : ι → A} (hx : ∀ i ∈ s, x i ∈ I) :
    extensionCoeff hI f 1 s b x = ∑ i ∈ s, b i * f (x i) := by
  rw [extensionCoeff_eq_coeff_prod, PowerSeries.coeff_one_prod]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [prod_eq_one fun j hj ↦ constantCoeff_rescale_map_exp hI f (b j)
      (hx j (mem_of_mem_erase hj)),
    mul_one, coeff_rescale_map_exp, pow_one, hI.dpow_one (hx i hi)]

/-- In degree `2` on a two-element set `{i, j}` (`i ≠ j`), `extensionCoeff` expands to the
quadratic divided-power formula. -/
theorem extensionCoeff_pair_two {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    {i j : ι} (hij : i ≠ j) (b : ι → B) {x : ι → A} (hi : x i ∈ I) (hj : x j ∈ I) :
    extensionCoeff hI f 2 {i, j} b x =
      b i ^ 2 * f (hI.dpow 2 (x i)) + b i * b j * f (x i * x j) +
        b j ^ 2 * f (hI.dpow 2 (x j)) := by
  have hcons : ({i, j} : Finset ι) = cons i {j} (by simp [hij]) := by simp
  rw [hcons, extensionCoeff_cons, Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ,
    HasAntidiagonal.antidiagonal_zero, sum_singleton]
  simp only [extensionCoeff_singleton, pow_zero, hI.dpow_zero hi, hI.dpow_one hi,
    hI.dpow_zero hj, hI.dpow_one hj, map_one, map_mul]
  ring

/-- If some `x i` with `i ∈ s` lies outside `I`, then `extensionCoeff` vanishes (including in
degree `0`). -/
theorem extensionCoeff_null {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    (n : ℕ) {s : Finset ι} (b : ι → B) {x : ι → A} {i : ι} (hi : i ∈ s) (hxi : x i ∉ I) :
    extensionCoeff hI f n s b x = 0 := by
  rw [extensionCoeff_def]
  exact sum_eq_zero fun _ _ ↦ prod_eq_zero hi (by simp [hI.dpow_null hxi])

/-- Scaling every coefficient `b i` by `r` scales `extensionCoeff` by `r ^ n`. -/
theorem extensionCoeff_smul {ι : Type*} [DecidableEq ι] (hI : DividedPowers I) (f : A →+* B)
    (n : ℕ) (r : B) (s : Finset ι) (b : ι → B) (x : ι → A) :
    extensionCoeff hI f n s (fun i ↦ r * b i) x = r ^ n * extensionCoeff hI f n s b x := by
  rw [extensionCoeff_eq_coeff_prod, extensionCoeff_eq_coeff_prod]
  have hprod : ∏ i ∈ s, PowerSeries.rescale (r * b i) (PowerSeries.map f (hI.exp (x i))) =
      PowerSeries.rescale r
        (∏ i ∈ s, PowerSeries.rescale (b i) (PowerSeries.map f (hI.exp (x i)))) := by
    rw [map_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm r (b i), PowerSeries.rescale_rescale]
  rw [hprod, PowerSeries.coeff_rescale]

/-- **Invariance under finite scalar substitution** (Stacks 23.4.2, tag 07H1): replacing
`b i = ∑ j ∈ t, f (a i j) * c j` by `c j` and `x i` by `y j = ∑ i ∈ s, a i j * x i` leaves
`extensionCoeff` unchanged, without any flatness hypothesis. -/
theorem extensionCoeff_subst {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (hI : DividedPowers I) (f : A →+* B) (n : ℕ) (s : Finset ι) (t : Finset κ)
    (a : ι → κ → A) (c : κ → B) {x : ι → A} (hx : ∀ i ∈ s, x i ∈ I) :
    extensionCoeff hI f n s (fun i ↦ ∑ j ∈ t, f (a i j) * c j) x =
      extensionCoeff hI f n t c (fun j ↦ ∑ i ∈ s, a i j * x i) := by
  rw [extensionCoeff_eq_coeff_prod, extensionCoeff_eq_coeff_prod]
  congr 1
  calc
    ∏ i ∈ s, PowerSeries.rescale (∑ j ∈ t, f (a i j) * c j) (PowerSeries.map f (hI.exp (x i)))
      = ∏ i ∈ s, ∏ j ∈ t,
          PowerSeries.rescale (f (a i j) * c j) (PowerSeries.map f (hI.exp (x i))) :=
        prod_congr rfl fun i hi ↦ rescale_map_exp_sum hI f t (fun j ↦ f (a i j) * c j) (hx i hi)
    _ = ∏ j ∈ t, ∏ i ∈ s,
          PowerSeries.rescale (c j) (PowerSeries.map f (hI.exp (a i j * x i))) := by
        rw [prod_comm]
        refine prod_congr rfl fun j _ ↦ prod_congr rfl fun i hi ↦ ?_
        rw [← PowerSeries.rescale_rescale, PowerSeries.rescale_map,
          rescale_exp hI (a i j) (hx i hi)]
    _ = ∏ j ∈ t, PowerSeries.rescale (c j)
          (PowerSeries.map f (hI.exp (∑ i ∈ s, a i j * x i))) :=
        prod_congr rfl fun j _ ↦ by
          rw [exp_sum hI s fun i hi ↦ I.mul_mem_left _ (hx i hi), map_prod, map_prod]

end ExtensionCoeff

section FlatExtension

variable {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A}

private theorem extensionCoeff_eq_univ_of_sum_mul {σ : Type*} [DecidableEq σ]
    (hI : DividedPowers I) (f : A →+* B) (n : ℕ) {u : Finset σ} {b : σ → B} {x : σ → A}
    (hx : ∀ i ∈ u, x i ∈ I) {l : ℕ} (a : σ → Fin l → A) (c : Fin l → B)
    (hb : ∀ i ∈ u, b i = ∑ k : Fin l, f (a i k) * c k) :
    extensionCoeff hI f n u b x =
      extensionCoeff hI f n univ c (fun k ↦ ∑ i ∈ u, a i k * x i) := by
  rw [extensionCoeff_congr hI f n hb (fun _ _ ↦ rfl),
    extensionCoeff_subst hI f n u univ a c hx]

/-- **Independence of the presentation over a flat ring homomorphism** (Stacks 23.4.2,
tag 07H1): if `f : A →+* B` is flat and two finite `B`-linear combinations of images of elements
of `I` have the same sum in `B`, then their `extensionCoeff` values agree in every degree. -/
theorem extensionCoeff_eq_of_sum_eq_of_flat {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (hI : DividedPowers I) {f : A →+* B} (hf : f.Flat) (n : ℕ) {s : Finset ι} {t : Finset κ}
    {b : ι → B} {b' : κ → B} {x : ι → A} {x' : κ → A}
    (hx : ∀ i ∈ s, x i ∈ I) (hx' : ∀ j ∈ t, x' j ∈ I)
    (hsum : ∑ i ∈ s, b i * f (x i) = ∑ j ∈ t, b' j * f (x' j)) :
    extensionCoeff hI f n s b x = extensionCoeff hI f n t b' x' := by
  obtain ⟨k, aL, aR, c, hbL, hbR, hy_eq⟩ := hf.exists_eq_sum_mul_of_sum_mul_eq hsum
  rw [extensionCoeff_eq_univ_of_sum_mul hI f n hx aL c hbL,
    extensionCoeff_eq_univ_of_sum_mul hI f n hx' aR c hbR]
  exact extensionCoeff_congr hI f n (fun _ _ ↦ rfl) fun l _ ↦ hy_eq l

private noncomputable def flatDpow (hI : DividedPowers I) (f : A →+* B) (n : ℕ) (z : B) : B :=
  open scoped Classical in
  if hz : z ∈ I.map f then
    let h := Ideal.mem_map_iff_exists_sum_mul_map f |>.mp hz
    extensionCoeff hI f n univ h.choose_spec.right.choose Subtype.val
  else 0

private theorem flatDpow_sum {ι : Type*} [DecidableEq ι] (hI : DividedPowers I)
    {f : A →+* B} (hf : f.Flat) (n : ℕ) {s : Finset ι} (b : ι → B) {x : ι → A}
    (hx : ∀ i ∈ s, x i ∈ I) :
    flatDpow hI f n (∑ i ∈ s, b i * f (x i)) = extensionCoeff hI f n s b x := by
  classical
  have hz : ∑ i ∈ s, b i * f (x i) ∈ I.map f := Ideal.sum_mul_map_mem f b hx
  simp only [flatDpow, dite_eq_left hz]
  set h := Ideal.mem_map_iff_exists_sum_mul_map f |>.mp hz
  exact extensionCoeff_eq_of_sum_eq_of_flat hI hf n
    (fun i _ ↦ h.choose_spec.left i.property) hx h.choose_spec.right.choose_spec

private theorem flatDpow_sum_eq_coeff_prod {ι : Type*} (hI : DividedPowers I)
    {f : A →+* B} (hf : f.Flat) (n : ℕ) {s : Finset ι} (b : ι → B) {x : ι → A}
    (hx : ∀ i ∈ s, x i ∈ I) :
    flatDpow hI f n (∑ i ∈ s, b i * f (x i)) =
      PowerSeries.coeff n
        (∏ i ∈ s, PowerSeries.rescale (b i) (PowerSeries.map f (hI.exp (x i)))) := by
  classical
  exact (flatDpow_sum hI hf n b hx).trans (extensionCoeff_eq_coeff_prod hI f n b x)

private theorem flatDpow_add (hI : DividedPowers I) {f : A →+* B} (hf : f.Flat)
    {n : ℕ} {z₁ z₂ : B} (hz₁ : z₁ ∈ I.map f) (hz₂ : z₂ ∈ I.map f) :
    flatDpow hI f n (z₁ + z₂) =
      ∑ k ∈ antidiagonal n, flatDpow hI f k.1 z₁ * flatDpow hI f k.2 z₂ := by
  classical
  obtain ⟨t₁, ht₁, c₁, rfl⟩ := Ideal.mem_map_iff_exists_sum_mul_map f |>.mp hz₁
  obtain ⟨t₂, ht₂, c₂, rfl⟩ := Ideal.mem_map_iff_exists_sum_mul_map f |>.mp hz₂
  have hsum : (∑ i : t₁, c₁ i * f i) + (∑ j : t₂, c₂ j * f j) =
      ∑ u : t₁ ⊕ t₂, Sum.elim c₁ c₂ u * f (Sum.elim Subtype.val Subtype.val u) := by
    rw [Fintype.sum_sum_type]
    simp
  have hx₁₂ : ∀ u ∈ (univ : Finset (t₁ ⊕ t₂)), Sum.elim Subtype.val Subtype.val u ∈ I :=
    fun u _ ↦ by cases u with | inl i => exact ht₁ i.property | inr j => exact ht₂ j.property
  rw [hsum, flatDpow_sum_eq_coeff_prod hI hf n (Sum.elim c₁ c₂) hx₁₂, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [PowerSeries.coeff_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [flatDpow_sum_eq_coeff_prod hI hf k.1 c₁ (fun i _ ↦ ht₁ i.property),
    flatDpow_sum_eq_coeff_prod hI hf k.2 c₂ (fun j _ ↦ ht₂ j.property)]

private theorem flatDpow_mul (hI : DividedPowers I) {f : A →+* B} (hf : f.Flat)
    {n : ℕ} (a : B) {z : B} (hz : z ∈ I.map f) :
    flatDpow hI f n (a * z) = a ^ n * flatDpow hI f n z := by
  classical
  obtain ⟨t, ht, c, rfl⟩ := Ideal.mem_map_iff_exists_sum_mul_map f |>.mp hz
  have hmul : a * ∑ i : t, c i * f i = ∑ i : t, (a * c i) * f i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
  rw [hmul, flatDpow_sum hI hf n (fun i ↦ a * c i) (fun i _ ↦ ht i.property),
    flatDpow_sum hI hf n c (fun i _ ↦ ht i.property), extensionCoeff_smul]

private theorem flatDpow_map (hI : DividedPowers I) {f : A →+* B} (hf : f.Flat)
    (n : ℕ) {x : A} (hx : x ∈ I) :
    flatDpow hI f n (f x) = f (hI.dpow n x) := by
  have h := flatDpow_sum hI hf n (s := ({()} : Finset Unit)) (fun _ ↦ (1 : B))
    (x := fun _ ↦ x) (fun _ _ ↦ hx)
  simpa only [sum_singleton, one_mul, extensionCoeff_singleton, one_pow] using h

private noncomputable def flatRingHomAdditivePowers (hI : DividedPowers I)
    {f : A →+* B} (hf : f.Flat) : TauCeti.PD.AdditivePowers (I.map f) where
  dpow := flatDpow hI f
  dpow_null {n z} hz := by
    classical
    simp [flatDpow, hz]
  dpow_zero {z} hz := by
    classical
    obtain ⟨t, ht, c, rfl⟩ := Ideal.mem_map_iff_exists_sum_mul_map f |>.mp hz
    rw [flatDpow_sum hI hf 0 c (fun i _ ↦ ht i.property),
      extensionCoeff_zero hI f c (fun i _ ↦ ht i.property)]
  dpow_one {z} hz := by
    classical
    obtain ⟨t, ht, c, rfl⟩ := Ideal.mem_map_iff_exists_sum_mul_map f |>.mp hz
    rw [flatDpow_sum hI hf 1 c (fun i _ ↦ ht i.property),
      extensionCoeff_one hI f c (fun i _ ↦ ht i.property)]
  dpow_mem {n z} hn hz := by
    classical
    obtain ⟨t, ht, c, rfl⟩ := Ideal.mem_map_iff_exists_sum_mul_map f |>.mp hz
    rw [flatDpow_sum hI hf n c (fun i _ ↦ ht i.property)]
    exact extensionCoeff_mem hI f hn c (fun i _ ↦ ht i.property)
  dpow_add {n z₁ z₂} hz₁ hz₂ := flatDpow_add hI hf hz₁ hz₂
  dpow_mul {n a z} hz := flatDpow_mul hI hf a hz

private theorem flatRingHomAdditivePowers_dpow (hI : DividedPowers I) {f : A →+* B}
    (hf : f.Flat) (n : ℕ) (z : B) :
    (flatRingHomAdditivePowers hI hf).dpow n z = flatDpow hI f n z :=
  rfl

/-- **Flat extension of divided powers along a ring homomorphism** (Stacks 23.4.2, tag 07H1,
condition (3)): if `f : A →+* B` is flat, then `hI` extends uniquely to a divided power structure
on `I.map f`. Unlike `DividedPowers.mapOfFlat`, this does not require an `Algebra A B` instance
and applies to flat endomorphisms such as Frobenius. -/
noncomputable def mapOfFlatRingHom (hI : DividedPowers I) {f : A →+* B} (hf : f.Flat) :
    DividedPowers (I.map f) :=
  (flatRingHomAdditivePowers hI hf).toDividedPowers (S := f '' (I : Set A))
    (by rw [Ideal.map])
    (fun s hs m n ↦ by
      obtain ⟨x, hx, rfl⟩ := hs
      rw [flatRingHomAdditivePowers_dpow, flatRingHomAdditivePowers_dpow,
        flatRingHomAdditivePowers_dpow, flatDpow_map hI hf _ hx, flatDpow_map hI hf _ hx,
        flatDpow_map hI hf _ hx]
      exact map_mul_dpow hI f hx m n)
    (fun s hs m n hn ↦ by
      obtain ⟨x, hx, rfl⟩ := hs
      rw [flatRingHomAdditivePowers_dpow, flatRingHomAdditivePowers_dpow,
        flatRingHomAdditivePowers_dpow, flatDpow_map hI hf _ hx,
        flatDpow_map hI hf _ (hI.dpow_mem hn hx), flatDpow_map hI hf _ hx,
        hI.dpow_comp hn hx, map_mul, map_natCast])

/-- `f` is a divided power morphism from `(I, hI)` to `(I.map f, hI.mapOfFlatRingHom hf)`. -/
theorem isDPMorphism_mapOfFlatRingHom (hI : DividedPowers I) {f : A →+* B} (hf : f.Flat) :
    IsDPMorphism hI (hI.mapOfFlatRingHom hf) f where
  ideal_comp := le_rfl
  dpow_comp {n} x hx := by
    rw [mapOfFlatRingHom, TauCeti.PD.AdditivePowers.toDividedPowers_dpow,
      flatRingHomAdditivePowers_dpow]
    exact flatDpow_map hI hf n hx

/-- On an element `f x` with `x ∈ I`, `mapOfFlatRingHom` agrees with `hI`. -/
@[simp]
theorem mapOfFlatRingHom_dpow_map (hI : DividedPowers I) {f : A →+* B} (hf : f.Flat)
    (n : ℕ) {x : A} (hx : x ∈ I) :
    (hI.mapOfFlatRingHom hf).dpow n (f x) = f (hI.dpow n x) :=
  (isDPMorphism_mapOfFlatRingHom hI hf).dpow_comp x hx

/-- On a scalar multiple `b * f x` with `x ∈ I`, `mapOfFlatRingHom` evaluates to
`b ^ n * f (hI.dpow n x)`. -/
@[simp]
theorem mapOfFlatRingHom_dpow_mul (hI : DividedPowers I) {f : A →+* B} (hf : f.Flat)
    (n : ℕ) (b : B) {x : A} (hx : x ∈ I) :
    (hI.mapOfFlatRingHom hf).dpow n (b * f x) = b ^ n * f (hI.dpow n x) := by
  rw [(hI.mapOfFlatRingHom hf).dpow_mul (Ideal.mem_map_of_mem _ hx),
    mapOfFlatRingHom_dpow_map hI hf n hx]

/-- Uniqueness of `DividedPowers.mapOfFlatRingHom`: a divided power structure on `I.map f` equals
`hI.mapOfFlatRingHom hf` if and only if `f` is a divided power morphism into it. -/
theorem eq_mapOfFlatRingHom_iff (hI : DividedPowers I) {f : A →+* B} (hf : f.Flat)
    (hB : DividedPowers (I.map f)) :
    hB = hI.mapOfFlatRingHom hf ↔ IsDPMorphism hI hB f :=
  ⟨fun h ↦ h ▸ isDPMorphism_mapOfFlatRingHom hI hf,
    fun hfm ↦ ext_of_isDPMorphism_map hI f hfm (isDPMorphism_mapOfFlatRingHom hI hf)⟩

/-- Universal property of `DividedPowers.mapOfFlatRingHom`: a ring homomorphism `g : B →+* C` is a
divided power morphism out of `(I.map f, hI.mapOfFlatRingHom hf)` if and only if `g.comp f` is a
divided power morphism out of `(I, hI)`. -/
theorem isDPMorphism_mapOfFlatRingHom_iff (hI : DividedPowers I) {f : A →+* B} (hf : f.Flat)
    {C : Type*} [CommSemiring C] {K : Ideal C} (hK : DividedPowers K) (g : B →+* C) :
    IsDPMorphism (hI.mapOfFlatRingHom hf) hK g ↔ IsDPMorphism hI hK (g.comp f) :=
  isDPMorphism_comp_iff_of_map hI (isDPMorphism_mapOfFlatRingHom hI hf) hK g

/-- Functoriality of `mapOfFlatRingHom` under composition of flat ring homomorphisms. -/
theorem mapOfFlatRingHom_comp (hI : DividedPowers I) {C : Type*} [CommRing C]
    {f : A →+* B} {g : B →+* C} (hf : f.Flat) (hg : g.Flat) :
    (Ideal.map_map f g ▸ (hI.mapOfFlatRingHom hf).mapOfFlatRingHom hg) =
      hI.mapOfFlatRingHom (hf.comp hg) := by
  have hcomp : IsDPMorphism hI ((hI.mapOfFlatRingHom hf).mapOfFlatRingHom hg) (g.comp f) :=
    (isDPMorphism_mapOfFlatRingHom (hI.mapOfFlatRingHom hf) hg).comp _
      (isDPMorphism_mapOfFlatRingHom hI hf)
  exact eq_of_isDPMorphism_map hI (g.comp f) (Ideal.map_map f g)
    hcomp (isDPMorphism_mapOfFlatRingHom hI (hf.comp hg))

/-- Functoriality of `mapOfFlatRingHom` on underlying divided power operations. -/
@[simp]
theorem mapOfFlatRingHom_comp_dpow (hI : DividedPowers I) {C : Type*} [CommRing C]
    {f : A →+* B} {g : B →+* C} (hf : f.Flat) (hg : g.Flat) (n : ℕ) (c : C) :
    ((hI.mapOfFlatRingHom hf).mapOfFlatRingHom hg).dpow n c =
      (hI.mapOfFlatRingHom (hf.comp hg)).dpow n c := by
  rw [← eqRec_dpow (Ideal.map_map f g) ((hI.mapOfFlatRingHom hf).mapOfFlatRingHom hg),
    mapOfFlatRingHom_comp]

/-- Along the identity map, `mapOfFlatRingHom` transports along `Ideal.map_id I` to `hI`. -/
theorem mapOfFlatRingHom_id (hI : DividedPowers I) :
    (Ideal.map_id I ▸ hI.mapOfFlatRingHom (RingHom.Flat.id A)) = hI :=
  DividedPowers.ext _ _ fun n x hx ↦ by
    rw [eqRec_dpow]
    simpa using hI.mapOfFlatRingHom_dpow_map (RingHom.Flat.id A) n hx

/-- Along the identity map, `mapOfFlatRingHom` recovers `hI.dpow`. -/
@[simp]
theorem mapOfFlatRingHom_id_dpow (hI : DividedPowers I) (n : ℕ) (x : A) :
    (hI.mapOfFlatRingHom (RingHom.Flat.id A)).dpow n x = hI.dpow n x := by
  rw [← eqRec_dpow (Ideal.map_id I), hI.mapOfFlatRingHom_id]

/-- Along a ring equivalence `e : A ≃+* B`, `mapOfFlatRingHom` coincides with Mathlib's
`DividedPowers.ofRingEquiv`. -/
theorem mapOfFlatRingHom_eq_ofRingEquiv (hI : DividedPowers I) (e : A ≃+* B) :
    hI.mapOfFlatRingHom (f := (e : A →+* B)) (RingHom.Flat.of_bijective e.bijective) =
      hI.ofRingEquiv (e := e) (by rw [Ideal.map_coe]) := by
  symm
  rw [eq_mapOfFlatRingHom_iff]
  refine ⟨le_rfl, fun {n} a _ ↦ ?_⟩
  simp

/-- When `I = Ideal.span {x}` is principal, `mapOfFlatRingHom` coincides with
`mapOfSpanSingleton`. -/
theorem mapOfFlatRingHom_eq_mapOfSpanSingleton (hI : DividedPowers I) {f : A →+* B} (hf : f.Flat)
    {x : A} (hIx : I = Ideal.span {x}) :
    hI.mapOfFlatRingHom hf = hI.mapOfSpanSingleton f hIx :=
  ext_of_isDPMorphism_map hI f (isDPMorphism_mapOfFlatRingHom hI hf)
    (isDPMorphism_mapOfSpanSingleton hI f hIx)

section Algebra

variable [Algebra A B]

/-- **Independence of the presentation over a flat algebra** (Stacks 23.4.2, tag 07H1): if `B` is
flat over `A` and two finite `B`-linear combinations of elements of `I` have the same sum in `B`,
then their `extensionCoeff` values agree in every degree. -/
theorem extensionCoeff_eq_of_sum_eq [Module.Flat A B] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (hI : DividedPowers I) (n : ℕ) {s : Finset ι} {t : Finset κ}
    {b : ι → B} {b' : κ → B} {x : ι → A} {x' : κ → A}
    (hx : ∀ i ∈ s, x i ∈ I) (hx' : ∀ j ∈ t, x' j ∈ I)
    (hsum : ∑ i ∈ s, b i * algebraMap A B (x i) = ∑ j ∈ t, b' j * algebraMap A B (x' j)) :
    extensionCoeff hI (algebraMap A B) n s b x = extensionCoeff hI (algebraMap A B) n t b' x' :=
  extensionCoeff_eq_of_sum_eq_of_flat hI (RingHom.flat_algebraMap_iff.mpr inferInstance)
    n hx hx' hsum

/-- The additive divided-power candidate on `I.map (algebraMap A B)` over a flat `A`-algebra `B`,
evaluating on `∑ i ∈ s, b i * algebraMap A B (x i)` via `DividedPowers.extensionCoeff`. -/
noncomputable def flatAdditivePowers (hI : DividedPowers I) (B : Type*) [CommRing B]
    [Algebra A B] [Module.Flat A B] :
    TauCeti.PD.AdditivePowers (I.map (algebraMap A B)) :=
  flatRingHomAdditivePowers hI (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- On any finite `B`-linear combination `∑ i ∈ s, b i * algebraMap A B (x i)` with `x i ∈ I`,
`flatAdditivePowers` evaluates via `extensionCoeff`. -/
theorem flatAdditivePowers_dpow_sum [Module.Flat A B] {ι : Type*} [DecidableEq ι]
    (hI : DividedPowers I) (n : ℕ) {s : Finset ι} (b : ι → B) {x : ι → A}
    (hx : ∀ i ∈ s, x i ∈ I) :
    (hI.flatAdditivePowers B).dpow n (∑ i ∈ s, b i * algebraMap A B (x i)) =
      extensionCoeff hI (algebraMap A B) n s b x :=
  flatDpow_sum hI (RingHom.flat_algebraMap_iff.mpr inferInstance) n b hx

/-- On an element `algebraMap A B x` with `x ∈ I`, `flatAdditivePowers` agrees with `hI`. -/
@[simp]
theorem flatAdditivePowers_dpow_algebraMap [Module.Flat A B] (hI : DividedPowers I)
    (n : ℕ) {x : A} (hx : x ∈ I) :
    (hI.flatAdditivePowers B).dpow n (algebraMap A B x) = algebraMap A B (hI.dpow n x) :=
  flatDpow_map hI (RingHom.flat_algebraMap_iff.mpr inferInstance) n hx

/-- **Flat extension of divided powers** (Stacks 23.4.2, tag 07H1, condition (3)): if `B` is a flat
`A`-algebra, then `hI` extends uniquely to a divided power structure on `I.map (algebraMap A B)`. -/
noncomputable def mapOfFlat (hI : DividedPowers I) (B : Type*) [CommRing B] [Algebra A B]
    [Module.Flat A B] :
    DividedPowers (I.map (algebraMap A B)) :=
  hI.mapOfFlatRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- Pointwise, the divided power operation of `DividedPowers.mapOfFlat` agrees with that of
`DividedPowers.flatAdditivePowers`. -/
theorem mapOfFlat_dpow_eq_flatAdditivePowers [Module.Flat A B] (hI : DividedPowers I)
    (n : ℕ) (z : B) :
    (hI.mapOfFlat B).dpow n z = (hI.flatAdditivePowers B).dpow n z := by
  rw [mapOfFlat, mapOfFlatRingHom, TauCeti.PD.AdditivePowers.toDividedPowers_dpow,
    flatAdditivePowers]

/-- On any finite `B`-linear combination `∑ i ∈ s, b i * algebraMap A B (x i)` with `x i ∈ I`,
`mapOfFlat` evaluates via `extensionCoeff`. -/
theorem mapOfFlat_dpow_sum [Module.Flat A B] {ι : Type*} [DecidableEq ι] (hI : DividedPowers I)
    (n : ℕ) {s : Finset ι} (b : ι → B) {x : ι → A} (hx : ∀ i ∈ s, x i ∈ I) :
    (hI.mapOfFlat B).dpow n (∑ i ∈ s, b i * algebraMap A B (x i)) =
      extensionCoeff hI (algebraMap A B) n s b x := by
  rw [mapOfFlat_dpow_eq_flatAdditivePowers, flatAdditivePowers_dpow_sum hI n b hx]

/-- `algebraMap A B` is a divided power morphism from `(I, hI)` to
`(I.map (algebraMap A B), hI.mapOfFlat B)`. -/
theorem isDPMorphism_mapOfFlat [Module.Flat A B] (hI : DividedPowers I) :
    IsDPMorphism hI (hI.mapOfFlat B) (algebraMap A B) :=
  isDPMorphism_mapOfFlatRingHom hI (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- On an element `algebraMap A B x` with `x ∈ I`, `mapOfFlat` agrees with `hI`. -/
@[simp]
theorem mapOfFlat_dpow_algebraMap [Module.Flat A B] (hI : DividedPowers I)
    (n : ℕ) {x : A} (hx : x ∈ I) :
    (hI.mapOfFlat B).dpow n (algebraMap A B x) = algebraMap A B (hI.dpow n x) :=
  (isDPMorphism_mapOfFlat hI).dpow_comp x hx

/-- On a scalar multiple `b * algebraMap A B x` with `x ∈ I`, `mapOfFlat` evaluates to
`b ^ n * algebraMap A B (hI.dpow n x)`. -/
@[simp]
theorem mapOfFlat_dpow_mul [Module.Flat A B] (hI : DividedPowers I)
    (n : ℕ) (b : B) {x : A} (hx : x ∈ I) :
    (hI.mapOfFlat B).dpow n (b * algebraMap A B x) = b ^ n * algebraMap A B (hI.dpow n x) :=
  mapOfFlatRingHom_dpow_mul hI (RingHom.flat_algebraMap_iff.mpr inferInstance) n b hx

/-- Uniqueness of `DividedPowers.mapOfFlat`: a divided power structure on `I.map (algebraMap A B)`
equals `hI.mapOfFlat B` if and only if `algebraMap A B` is a divided power morphism into it. -/
theorem eq_mapOfFlat_iff [Module.Flat A B] (hI : DividedPowers I)
    (hB : DividedPowers (I.map (algebraMap A B))) :
    hB = hI.mapOfFlat B ↔ IsDPMorphism hI hB (algebraMap A B) :=
  eq_mapOfFlatRingHom_iff hI (RingHom.flat_algebraMap_iff.mpr inferInstance) hB

/-- Universal property of `DividedPowers.mapOfFlat`: a ring homomorphism `g : B →+* C` is a divided
power morphism out of `(I.map (algebraMap A B), hI.mapOfFlat B)` if and only if
`g.comp (algebraMap A B)` is a divided power morphism out of `(I, hI)`. -/
theorem isDPMorphism_mapOfFlat_iff [Module.Flat A B] {C : Type*} [CommSemiring C] {K : Ideal C}
    (hI : DividedPowers I) (hK : DividedPowers K) (g : B →+* C) :
    IsDPMorphism (hI.mapOfFlat B) hK g ↔ IsDPMorphism hI hK (g.comp (algebraMap A B)) :=
  isDPMorphism_comp_iff_of_map hI (isDPMorphism_mapOfFlat hI) hK g

/-- Transitivity of flat extension for a tower of flat algebras `A → B → C`, equating the two
`DividedPowers` structures after transport along `Ideal.map_algebraMap_map_algebraMap`. -/
theorem mapOfFlat_comp {C : Type*} [CommRing C] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] [Module.Flat A B] [Module.Flat B C] (hI : DividedPowers I) :
    (Ideal.map_algebraMap_map_algebraMap (R := A) (A := B) (B := C) I) ▸
      ((hI.mapOfFlat B).mapOfFlat C) =
      (have : Module.Flat A C := Module.Flat.trans A B C; hI.mapOfFlat C) := by
  have : Module.Flat A C := Module.Flat.trans A B C
  have hcomp : IsDPMorphism hI ((hI.mapOfFlat B).mapOfFlat C) (algebraMap A C) := by
    rw [IsScalarTower.algebraMap_eq A B C]
    exact (isDPMorphism_mapOfFlat (hI.mapOfFlat B)).comp _ (isDPMorphism_mapOfFlat hI)
  exact eq_of_isDPMorphism_map hI (algebraMap A C) (Ideal.map_algebraMap_map_algebraMap I)
    hcomp (isDPMorphism_mapOfFlat hI)

/-- Transitivity of flat extension for a tower of flat algebras `A → B → C`. -/
theorem mapOfFlat_comp_dpow {C : Type*} [CommRing C] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] [Module.Flat A B] [Module.Flat B C]
    (hI : DividedPowers I) (n : ℕ) (c : C) :
    ((hI.mapOfFlat B).mapOfFlat C).dpow n c =
      (have : Module.Flat A C := Module.Flat.trans A B C; hI.mapOfFlat C).dpow n c := by
  rw [← eqRec_dpow (Ideal.map_algebraMap_map_algebraMap (R := A) (A := B) (B := C) I)
    ((hI.mapOfFlat B).mapOfFlat C), mapOfFlat_comp]

/-- When `algebraMap A B` comes from a ring equivalence `e : A ≃+* B`, `mapOfFlat` coincides with
Mathlib's `DividedPowers.ofRingEquiv`. -/
theorem mapOfFlat_eq_ofRingEquiv [Module.Flat A B] (hI : DividedPowers I)
    (e : A ≃+* B) (he : (e : A →+* B) = algebraMap A B) :
    hI.mapOfFlat B = hI.ofRingEquiv (e := e) (by rw [← he, Ideal.map_coe]) := by
  symm
  rw [eq_mapOfFlat_iff]
  refine ⟨le_rfl, fun {n} a _ ↦ ?_⟩
  have ha : ∀ x : A, algebraMap A B x = e x := fun x ↦ by
    rw [← he, RingEquiv.coe_toRingHom]
  rw [ha a, ha (hI.dpow n a), DividedPowers.ofRingEquiv_dpow_apply]

/-- When `I = Ideal.span {x}` is principal, `mapOfFlat` coincides with `mapOfSpanSingleton`. -/
theorem mapOfFlat_eq_mapOfSpanSingleton [Module.Flat A B] (hI : DividedPowers I)
    {x : A} (hIx : I = Ideal.span {x}) :
    hI.mapOfFlat B = hI.mapOfSpanSingleton (algebraMap A B) hIx :=
  mapOfFlatRingHom_eq_mapOfSpanSingleton hI (RingHom.flat_algebraMap_iff.mpr inferInstance) hIx

end Algebra

end FlatExtension

section Localization

variable {A : Type*} [CommSemiring A] {I : Ideal A}

private theorem mk'_dpow_eq_of_mk'_eq (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] {x y : A} (hx : x ∈ I) (hy : y ∈ I)
    {s t : S} (hxy : IsLocalization.mk' B x s = IsLocalization.mk' B y t) (n : ℕ) :
    IsLocalization.mk' B (hI.dpow n x) (s ^ n) = IsLocalization.mk' B (hI.dpow n y) (t ^ n) := by
  obtain ⟨c, hc⟩ := IsLocalization.eq.mp hxy
  have hmul : ((c : A) * t) * x = ((c : A) * s) * y := by
    rw [mul_assoc, mul_assoc, hc]
  have hdp := congrArg (hI.dpow n) hmul
  rw [hI.dpow_mul hx, hI.dpow_mul hy] at hdp
  refine IsLocalization.eq.mpr ⟨c ^ n, ?_⟩
  simp only [SubmonoidClass.coe_pow]
  calc (c : A) ^ n * ((t : A) ^ n * hI.dpow n x)
      = ((c : A) * t) ^ n * hI.dpow n x := by ring
    _ = ((c : A) * s) ^ n * hI.dpow n y := hdp
    _ = (c : A) ^ n * ((s : A) ^ n * hI.dpow n y) := by ring

private noncomputable def locDpow (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] (n : ℕ) (z : B) : B :=
  open scoped Classical in
  if hz : z ∈ I.map (algebraMap A B) then
    have h := (IsLocalization.mem_map_algebraMap_iff_exists_mk' S B).mp hz
    IsLocalization.mk' B (hI.dpow n h.choose) (h.choose_spec.2.choose ^ n)
  else 0

private theorem locDpow_mk' (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] (n : ℕ) {x : A} (hx : x ∈ I) (s : S) :
    locDpow hI S B n (IsLocalization.mk' B x s) = IsLocalization.mk' B (hI.dpow n x) (s ^ n) := by
  classical
  have hz : IsLocalization.mk' B x s ∈ I.map (algebraMap A B) :=
    (IsLocalization.mem_map_algebraMap_iff_exists_mk' S B).mpr ⟨x, hx, s, rfl⟩
  simp only [locDpow, dite_eq_left hz]
  set h := (IsLocalization.mem_map_algebraMap_iff_exists_mk' S B).mp hz
  exact mk'_dpow_eq_of_mk'_eq hI S B h.choose_spec.1 hx h.choose_spec.2.choose_spec n

private theorem locDpow_add_term (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] {x y : A} (hx : x ∈ I) (hy : y ∈ I)
    {s t : S} {i j n : ℕ} (hij : i + j = n) :
    IsLocalization.mk' B (hI.dpow i (x * (t : A)) * hI.dpow j (y * (s : A))) ((s * t) ^ n) =
      IsLocalization.mk' B (hI.dpow i x) (s ^ i) *
        IsLocalization.mk' B (hI.dpow j y) (t ^ j) := by
  have hnum : hI.dpow i (x * (t : A)) * hI.dpow j (y * (s : A)) =
      (hI.dpow i x * hI.dpow j y) * ↑(t ^ i * s ^ j) := by
    rw [mul_comm x (t : A), mul_comm y (s : A), hI.dpow_mul hx, hI.dpow_mul hy]
    push_cast
    ring
  have hden : (s * t) ^ n = (s ^ i * t ^ j) * (t ^ i * s ^ j) := by
    apply Subtype.ext
    push_cast
    rw [← hij, pow_add, mul_pow, mul_pow]
    ring
  rw [hnum, hden, IsLocalization.mk'_cancel, IsLocalization.mk'_mul]

private theorem locDpow_add (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] {n : ℕ} {z₁ z₂ : B}
    (hz₁ : z₁ ∈ I.map (algebraMap A B)) (hz₂ : z₂ ∈ I.map (algebraMap A B)) :
    locDpow hI S B n (z₁ + z₂) =
      ∑ k ∈ antidiagonal n, locDpow hI S B k.1 z₁ * locDpow hI S B k.2 z₂ := by
  obtain ⟨x, hx, s, rfl⟩ := (IsLocalization.mem_map_algebraMap_iff_exists_mk' S B).mp hz₁
  obtain ⟨y, hy, t, rfl⟩ := (IsLocalization.mem_map_algebraMap_iff_exists_mk' S B).mp hz₂
  have hxt : x * (t : A) ∈ I := I.mul_mem_right _ hx
  have hys : y * (s : A) ∈ I := I.mul_mem_right _ hy
  rw [← IsLocalization.mk'_add, locDpow_mk' hI S B n (I.add_mem hxt hys), hI.dpow_add hxt hys,
    IsLocalization.mk'_eq_mul_mk'_one, map_sum, sum_mul]
  refine sum_congr rfl fun ⟨i, j⟩ hk ↦ ?_
  rw [locDpow_mk' hI S B i hx s, locDpow_mk' hI S B j hy t, ← IsLocalization.mk'_eq_mul_mk'_one]
  exact locDpow_add_term hI S B hx hy (mem_antidiagonal.mp hk)

private theorem locDpow_mul (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] {n : ℕ} {b z : B}
    (hz : z ∈ I.map (algebraMap A B)) :
    locDpow hI S B n (b * z) = b ^ n * locDpow hI S B n z := by
  obtain ⟨x, hx, s, rfl⟩ := (IsLocalization.mem_map_algebraMap_iff_exists_mk' S B).mp hz
  obtain ⟨a, r, rfl⟩ := IsLocalization.exists_mk'_eq S b
  rw [← IsLocalization.mk'_mul, locDpow_mk' hI S B n (I.mul_mem_left a hx),
    locDpow_mk' hI S B n hx, hI.dpow_mul hx, mul_pow, IsLocalization.mk'_mul,
    IsLocalization.mk'_pow]

private noncomputable def locAdditivePowers (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] :
    TauCeti.PD.AdditivePowers (I.map (algebraMap A B)) where
  dpow := locDpow hI S B
  dpow_null {n z} hz := by
    classical
    simp [locDpow, hz]
  dpow_zero {z} hz := by
    obtain ⟨x, hx, s, rfl⟩ := (IsLocalization.mem_map_algebraMap_iff_exists_mk' S B).mp hz
    rw [locDpow_mk' hI S B 0 hx s, hI.dpow_zero hx]
    simp [IsLocalization.mk'_one]
  dpow_one {z} hz := by
    obtain ⟨x, hx, s, rfl⟩ := (IsLocalization.mem_map_algebraMap_iff_exists_mk' S B).mp hz
    rw [locDpow_mk' hI S B 1 hx s, hI.dpow_one hx]
    simp
  dpow_mem {n z} hn hz := by
    obtain ⟨x, hx, s, rfl⟩ := (IsLocalization.mem_map_algebraMap_iff_exists_mk' S B).mp hz
    rw [locDpow_mk' hI S B n hx s, IsLocalization.mk'_mem_iff]
    exact Ideal.mem_map_of_mem _ (hI.dpow_mem hn hx)
  dpow_add hz₁ hz₂ := locDpow_add hI S B hz₁ hz₂
  dpow_mul hz := locDpow_mul hI S B hz

private theorem locAdditivePowers_dpow (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] (n : ℕ) (z : B) :
    (locAdditivePowers hI S B).dpow n z = locDpow hI S B n z :=
  rfl

private theorem locDpow_algebraMap (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] (n : ℕ) {x : A} (hx : x ∈ I) :
    locDpow hI S B n (algebraMap A B x) = algebraMap A B (hI.dpow n x) := by
  have h := locDpow_mk' hI S B n hx 1
  simpa [IsLocalization.mk'_one] using h

/-- **Divided powers after localization** (Stacks 23.4.2, tag 07H1): for any submonoid `S` of a
commutative semiring `A` and localization `B` of `A` at `S`, `hI` extends uniquely to
`I.map (algebraMap A B)`. -/
noncomputable def mapOfIsLocalization (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] :
    DividedPowers (I.map (algebraMap A B)) :=
  (locAdditivePowers hI S B).toDividedPowers (S := algebraMap A B '' (I : Set A))
    (by rw [Ideal.map])
    (fun s hs m n ↦ by
      obtain ⟨x, hx, rfl⟩ := hs
      rw [locAdditivePowers_dpow, locAdditivePowers_dpow, locAdditivePowers_dpow,
        locDpow_algebraMap hI S B _ hx, locDpow_algebraMap hI S B _ hx,
        locDpow_algebraMap hI S B _ hx]
      exact map_mul_dpow hI (algebraMap A B) hx m n)
    (fun s hs m n hn ↦ by
      obtain ⟨x, hx, rfl⟩ := hs
      rw [locAdditivePowers_dpow, locAdditivePowers_dpow, locAdditivePowers_dpow,
        locDpow_algebraMap hI S B _ hx, locDpow_algebraMap hI S B _ (hI.dpow_mem hn hx),
        locDpow_algebraMap hI S B _ hx, hI.dpow_comp hn hx, map_mul, map_natCast])

/-- The localization map `algebraMap A B` is a divided power morphism from `(I, hI)` to
`(I.map (algebraMap A B), hI.mapOfIsLocalization S B)`. -/
theorem isDPMorphism_mapOfIsLocalization (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] :
    IsDPMorphism hI (hI.mapOfIsLocalization S B) (algebraMap A B) where
  ideal_comp := le_rfl
  dpow_comp {n} x hx := by
    rw [mapOfIsLocalization, TauCeti.PD.AdditivePowers.toDividedPowers_dpow,
      locAdditivePowers_dpow]
    exact locDpow_algebraMap hI S B n hx

/-- On `algebraMap A B x` with `x ∈ I`, `mapOfIsLocalization` agrees with `hI`. -/
@[simp]
theorem mapOfIsLocalization_dpow_algebraMap (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] (n : ℕ) {x : A} (hx : x ∈ I) :
    (hI.mapOfIsLocalization S B).dpow n (algebraMap A B x) = algebraMap A B (hI.dpow n x) :=
  (isDPMorphism_mapOfIsLocalization hI S B).dpow_comp x hx

/-- Uniqueness of `DividedPowers.mapOfIsLocalization`: a divided power structure on
`I.map (algebraMap A B)` equals `hI.mapOfIsLocalization S B` if and only if `algebraMap A B` is a
divided power morphism into it. -/
theorem eq_mapOfIsLocalization_iff (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B]
    (hB : DividedPowers (I.map (algebraMap A B))) :
    hB = hI.mapOfIsLocalization S B ↔ IsDPMorphism hI hB (algebraMap A B) :=
  ⟨fun h ↦ h ▸ isDPMorphism_mapOfIsLocalization hI S B,
    fun hf ↦ ext_of_isDPMorphism_map hI (algebraMap A B) hf
      (isDPMorphism_mapOfIsLocalization hI S B)⟩

/-- Universal property of `DividedPowers.mapOfIsLocalization` for outgoing divided power
morphisms. -/
theorem isDPMorphism_mapOfIsLocalization_iff {C : Type*} [CommSemiring C] {K : Ideal C}
    (hI : DividedPowers I) (S : Submonoid A) (B : Type*) [CommSemiring B] [Algebra A B]
    [IsLocalization S B] (hK : DividedPowers K) (g : B →+* C) :
    IsDPMorphism (hI.mapOfIsLocalization S B) hK g ↔
      IsDPMorphism hI hK (g.comp (algebraMap A B)) :=
  isDPMorphism_comp_iff_of_map hI (isDPMorphism_mapOfIsLocalization hI S B) hK g

/-- **Fraction formula for localized divided powers**: on `x / s` with `x ∈ I` and `s ∈ S`, the
`n`-th divided power is `hI.dpow n x / s ^ n`. -/
@[simp]
theorem mapOfIsLocalization_dpow_mk' (hI : DividedPowers I) (S : Submonoid A) (B : Type*)
    [CommSemiring B] [Algebra A B] [IsLocalization S B] (n : ℕ) {x : A} (hx : x ∈ I) (s : S) :
    (hI.mapOfIsLocalization S B).dpow n (IsLocalization.mk' B x s) =
      IsLocalization.mk' B (hI.dpow n x) (s ^ n) := by
  rw [mapOfIsLocalization, TauCeti.PD.AdditivePowers.toDividedPowers_dpow,
    locAdditivePowers_dpow]
  exact locDpow_mk' hI S B n hx s

/-- On a principal ideal of a commutative semiring, `mapOfIsLocalization` agrees with
`mapOfSpanSingleton` along `algebraMap A B`. -/
theorem mapOfIsLocalization_eq_mapOfSpanSingleton (hI : DividedPowers I) (S : Submonoid A)
    (B : Type*) [CommSemiring B] [Algebra A B] [IsLocalization S B] {x : A}
    (hIx : I = Ideal.span {x}) :
    hI.mapOfIsLocalization S B = hI.mapOfSpanSingleton (algebraMap A B) hIx :=
  ext_of_isDPMorphism_map hI (algebraMap A B) (isDPMorphism_mapOfIsLocalization hI S B)
    (isDPMorphism_mapOfSpanSingleton hI (algebraMap A B) hIx)

/-- Over commutative rings, `mapOfIsLocalization` agrees with `mapOfFlatRingHom` along
`algebraMap A B`. -/
theorem mapOfIsLocalization_eq_mapOfFlatRingHom {A : Type*} [CommRing A] {I : Ideal A}
    (hI : DividedPowers I) (S : Submonoid A) (B : Type*) [CommRing B] [Algebra A B]
    [IsLocalization S B] :
    hI.mapOfIsLocalization S B =
      hI.mapOfFlatRingHom (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S)) :=
  ext_of_isDPMorphism_map hI (algebraMap A B) (isDPMorphism_mapOfIsLocalization hI S B)
    (isDPMorphism_mapOfFlatRingHom hI _)

/-- Over commutative rings, `mapOfIsLocalization` agrees with `mapOfFlat`. -/
theorem mapOfIsLocalization_eq_mapOfFlat {A : Type*} [CommRing A] {I : Ideal A}
    (hI : DividedPowers I) (S : Submonoid A) (B : Type*) [CommRing B] [Algebra A B]
    [IsLocalization S B] [Module.Flat A B] :
    hI.mapOfIsLocalization S B = hI.mapOfFlat B :=
  ext_of_isDPMorphism_map hI (algebraMap A B) (isDPMorphism_mapOfIsLocalization hI S B)
    (isDPMorphism_mapOfFlat hI)

end Localization

end DividedPowers
