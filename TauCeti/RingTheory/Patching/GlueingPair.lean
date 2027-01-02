/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.RingTheory.Localization.Away.Quotient
public import TauCeti.RingTheory.Patching.ExactSquare
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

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
exact square already induces the isomorphisms modulo powers of `f`. The criterion for the
localization at an arbitrary submonoid of `R` is `TauCeti.exactSquare_of_isLocalization`.

## Main definitions

* `TauCeti.GlueingPair R' f`: the pair `(R → R', f)` is a glueing pair.

## Main results

* `TauCeti.glueingPair_iff`: `(R → R', f)` is a glueing pair if and only if the canonical maps
  `R ⧸ (fⁿ) → R' ⧸ (f'ⁿ)` and `R[f^∞] → R'[f^∞]` are bijective.
* `TauCeti.GlueingPair.quotientMap_bijective`: a glueing pair induces isomorphisms
  `R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)`.
* `TauCeti.surjective_sub_of_quotient_surjective`: the patching sequence is exact on the right as
  soon as `R → R'` is surjective modulo every power of `f`.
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

/-- `(R → R', f)` is a glueing pair if and only if the canonical maps `R ⧸ (fⁿ) → R' ⧸ (f'ⁿ)` are
bijective for every `n` and `R → R'` restricts to a bijection `R[f^∞] → R'[f^∞]`. -/
theorem glueingPair_iff {f : R} : GlueingPair R' f ↔
    (∀ n : ℕ, Function.Bijective
      (Ideal.quotientMap ((Ideal.span {f ^ n}).map (algebraMap R R'))
      (algebraMap R R') Ideal.le_comap_map)) ∧
      Set.BijOn (algebraMap R R') (Submodule.torsion' R R (Submonoid.powers f))
        (Submodule.torsion' R' R' (Submonoid.powers (algebraMap R R' f))) :=
  ⟨fun h ↦ ⟨fun n ↦ Ideal.quotientMap_bijective_iff.mpr
      (by simpa [Ideal.map_span] using ⟨h.quotient_surjective n, h.quotient_injective n⟩),
      h.torsion_bijOn⟩,
    fun h ↦ ⟨fun n ↦ by simpa [Ideal.map_span] using (Ideal.quotientMap_bijective_iff.mp (h.1 n)).1,
      fun n ↦ by simpa [Ideal.map_span] using (Ideal.quotientMap_bijective_iff.mp (h.1 n)).2, h.2⟩⟩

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

omit [Algebra R R₂] [Algebra R L] [Algebra R' L] [Algebra R₂ L] [IsScalarTower R R' L]
  [IsScalarTower R R₂ L] in
/-- The surjectivity of `R → R'` modulo the powers of `f`, in the form used for the localization at
the submonoid of these powers. -/
private theorem exists_algebraMap_add_mul_eq_of_mem_powers
    (hs : ∀ (n : ℕ) (y : R'), ∃ x : R, y - algebraMap R R' x ∈ Ideal.span {algebraMap R R' f ^ n}) :
    ∀ s ∈ Submonoid.powers f, ∀ y, ∃ x z, algebraMap R R' x + algebraMap R R' s * z = y := by
  rintro _ ⟨n, rfl⟩ y
  obtain ⟨x, hx⟩ := hs n y
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
  exact ⟨x, z, by simp [← hz]⟩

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
    (I' := ⊤) (by simpa using exists_algebraMap_add_mul_eq_of_mem_powers hs) (z := z)
    (by simp [Ideal.map_top])
  exact ⟨(a, -b), by simpa using h⟩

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

variable (R₂ L) in
/-- The square `R → R'`, `R_f → R'_f` of a glueing pair is exact: the sequence
`0 → R → R' × R_f → R'_f → 0` is exact (Stacks, Lemma 15.93.6). -/
theorem GlueingPair.exactSquare (h : GlueingPair R' f) [IsLocalization.Away f R₂]
    [IsLocalization.Away (algebraMap R R' f) L] : ExactSquare R R' R₂ L := by
  have : IsLocalization (Algebra.algebraMapSubmonoid R' (.powers f)) L := by
    rwa [Algebra.algebraMapSubmonoid_powers]
  refine exactSquare_of_isLocalization (.powers f)
    (exists_algebraMap_add_mul_eq_of_mem_powers h.quotient_surjective) ?_
    (by simpa using h.torsion_bijOn)
  rintro _ ⟨n, rfl⟩ x hx
  rw [← Ideal.mem_span_singleton, ← h.quotient_injective n]
  simpa [Ideal.mem_span_singleton] using hx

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
        (injective_algebraMap_prod_iff_injOn_torsion' R' R₂ (.powers f)).mp h.injective,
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
