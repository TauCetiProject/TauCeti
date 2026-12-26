/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Order.Filter.Basic
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localization of a product ring at tuples eventually equal to one

Given a filter `l` on an index type `ι` and a family `B : ι → Type*` of `MulOneClass`es, the
submonoid `Submonoid.eventuallyOne l B` of `∀ i, B i` consists of the tuples `x` such that
`∀ᶠ i in l, x i = 1`. When each `B i` is a commutative semiring, localizing `∀ i, B i` at
`Submonoid.eventuallyOne l B` produces the filtered reduced product of `B` along `l`: equality,
vanishing, and divisibility of images of tuples hold in the localization if and only if they hold
eventually along `l`, and perfectness of each factor `B i` passes directly to the localization
without requiring an exponential characteristic hypothesis.

When `l` is nontrivial (`l.NeBot`), any element of a `(∀ i, B i)`-module killed after base change
to the localization is annihilated by a tuple `s` taking the value `1` at some coordinate `i`.

## Main definitions and results

* `Submonoid.eventuallyOne`, `Submonoid.mem_eventuallyOne`: the submonoid
  `{x : ∀ i, B i | ∀ᶠ i in l, x i = 1}`.
* `IsLocalization.eventuallyOne_algebraMap_eq_iff`,
  `IsLocalization.eventuallyOne_algebraMap_eq_zero_iff`,
  `IsLocalization.eventuallyOne_algebraMap_dvd_iff`: equality, vanishing, and divisibility in a
  localization at `Submonoid.eventuallyOne l B` are equivalent to holding eventually along `l`.
* `IsLocalization.eventuallyOne_algebraMap_surjective` gives a tuple representing each element.
* `IsLocalization.eventuallyOne_isUnit_algebraMap_iff` tests units by eventual invertibility.
* `Localization.nontrivial_eventuallyOne` gives nontriviality for nontrivial factors and `l.NeBot`.
* `IsLocalization.eventuallyOne_pure` identifies the reduced product at `pure i` with `B i`.
* `Submonoid.eventuallyOne_le_comap_pi` shows that coordinatewise maps preserve the submonoid,
  giving the induced map `Localization.eventuallyOneMap` on reduced products.
* `IsLocalization.eventuallyOne_perfectRing_of_eventually`,
  `IsLocalization.eventuallyOne_perfectRing`: a localization of a product of commutative semirings
  at `Submonoid.eventuallyOne l B` is `p`-perfect whenever the factors are `p`-perfect eventually
  along `l` (in particular, when all factors are `p`-perfect).
* `IsLocalization.eventuallyOne_exists_isRoot_of_eventually`: a monic polynomial over a
  localization of a product of commutative semirings at `Submonoid.eventuallyOne l B` has a root
  if, eventually along `l`, every monic polynomial of the same degree over `B i` has a root.
* `IsLocalization.eventuallyOne_exists_eval_eq_one_of_one_tmul_eq_zero`: for `[l.NeBot]`,
  `1 ⊗ₜ m = 0` in `L ⊗[∀ i, B i] M` yields `s ∈ Submonoid.eventuallyOne l B` and `i : ι` with
  `s i = 1` and `s • m = 0`.

## References

* B. Bhatt and A. Mathew, *The arc-topology*, Construction 3.17 and Lemma 3.27.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
(`New.Variety.exists_tensorPush_ne_zero_of_isChain`).
-/

public section

open Filter TensorProduct

namespace Submonoid

variable {ι : Type*} (l : Filter ι) (B : ι → Type*) [∀ i, MulOneClass (B i)]

/-- The submonoid of `∀ i, B i` consisting of tuples that are eventually `1` along `l`. -/
def eventuallyOne : Submonoid (∀ i, B i) where
  carrier := {x | ∀ᶠ i in l, x i = 1}
  mul_mem' hx hy := hx.mp (hy.mono fun _ hy' hx' ↦ by rw [Pi.mul_apply, hx', hy', one_mul])
  one_mem' := Eventually.of_forall fun _ ↦ rfl

@[simp]
theorem mem_eventuallyOne {x : ∀ i, B i} :
    x ∈ eventuallyOne l B ↔ ∀ᶠ i in l, x i = 1 :=
  Iff.rfl

end Submonoid

namespace IsLocalization

section CommSemiring

variable {ι : Type*} {l : Filter ι} {B : ι → Type*} [∀ i, CommSemiring (B i)]
  {L : Type*} [CommSemiring L] [Algebra (∀ i, B i) L]
  [IsLocalization (Submonoid.eventuallyOne l B) L]

/-- Two tuples in `∀ i, B i` have the same image in a localization at `Submonoid.eventuallyOne l B`
if and only if they agree eventually along `l`. -/
theorem eventuallyOne_algebraMap_eq_iff {x y : ∀ i, B i} :
    algebraMap (∀ i, B i) L x = algebraMap (∀ i, B i) L y ↔ ∀ᶠ i in l, x i = y i := by
  classical
  rw [IsLocalization.eq_iff_exists (Submonoid.eventuallyOne l B) L]
  constructor
  · rintro ⟨⟨s, hs⟩, hxy⟩
    exact hs.mono fun i hi ↦ by
      have h := congr_fun hxy i
      simpa [hi] using h
  · intro hxy
    refine ⟨⟨fun i ↦ if x i = y i then 1 else 0, hxy.mono fun i hi ↦ ite_eq_left hi⟩,
      funext fun i ↦ ?_⟩
    by_cases hi : x i = y i <;> simp [hi]

/-- Every element of the reduced product has a representative in the product ring. -/
theorem eventuallyOne_algebraMap_surjective (l : Filter ι) (B : ι → Type*)
    [∀ i, CommSemiring (B i)] (L : Type*) [CommSemiring L] [Algebra (∀ i, B i) L]
    [IsLocalization (Submonoid.eventuallyOne l B) L] :
    Function.Surjective (algebraMap (∀ i, B i) L) := by
  intro z
  obtain ⟨⟨x, s⟩, h⟩ := IsLocalization.surj (Submonoid.eventuallyOne l B) z
  have hs : algebraMap (∀ i, B i) L s.val = algebraMap (∀ i, B i) L 1 :=
    (eventuallyOne_algebraMap_eq_iff (l := l)).mpr s.property
  exact ⟨x, by simpa [hs] using h.symm⟩

/-- A tuple in `∀ i, B i` maps to zero in a localization at `Submonoid.eventuallyOne l B` if and
only if it vanishes eventually along `l`. -/
theorem eventuallyOne_algebraMap_eq_zero_iff {x : ∀ i, B i} :
    algebraMap (∀ i, B i) L x = 0 ↔ ∀ᶠ i in l, x i = 0 := by
  simpa only [map_zero, Pi.zero_apply] using
    eventuallyOne_algebraMap_eq_iff (l := l) (L := L) (x := x) (y := 0)

/-- One tuple in `∀ i, B i` divides another in a localization at `Submonoid.eventuallyOne l B` if
and only if it divides it eventually coordinatewise along `l`. -/
theorem eventuallyOne_algebraMap_dvd_iff {x y : ∀ i, B i} :
    algebraMap (∀ i, B i) L x ∣ algebraMap (∀ i, B i) L y ↔ ∀ᶠ i in l, x i ∣ y i := by
  classical
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨z, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.eventuallyOne l B) q
    have hmul : algebraMap (∀ i, B i) L (s * y) = algebraMap (∀ i, B i) L (x * z) := by
      rw [map_mul, map_mul, hq, mul_left_comm, IsLocalization.mk'_spec']
    exact ((eventuallyOne_algebraMap_eq_iff (l := l) (L := L)).mp hmul).mp <|
      s.property.mono fun i hs hi ↦ ⟨z i, by simpa [hs] using hi⟩
  · intro hdvd
    let e : ∀ i, B i := fun i ↦ if x i ∣ y i then 1 else 0
    have he : e ∈ Submonoid.eventuallyOne l B := hdvd.mono fun i hi ↦ ite_eq_left hi
    let z : ∀ i, B i := fun i ↦ if h : x i ∣ y i then h.choose else 0
    have hz : e * y = x * z := funext fun i ↦ by
      by_cases hi : x i ∣ y i
      · simpa [e, z, hi] using hi.choose_spec
      · simp [e, z, hi]
    refine ⟨IsLocalization.mk' L z ⟨e, he⟩, ?_⟩
    apply (IsLocalization.map_units L ⟨e, he⟩).mul_left_cancel
    rw [← map_mul, hz, mul_left_comm, map_mul, IsLocalization.mk'_spec']

/-- A tuple represents a unit of the reduced product exactly when it is eventually a unit. -/
theorem eventuallyOne_isUnit_algebraMap_iff {x : ∀ i, B i} :
    IsUnit (algebraMap (∀ i, B i) L x) ↔ ∀ᶠ i in l, IsUnit (x i) := by
  simpa only [map_one, Pi.one_apply, ← isUnit_iff_dvd_one] using
    eventuallyOne_algebraMap_dvd_iff (l := l) (L := L) (x := x) (y := 1)

/-- If `l` is a nontrivial filter and `m` in a `(∀ i, B i)`-module `M` satisfies `1 ⊗ₜ m = 0` after
base change to a localization `L` at `Submonoid.eventuallyOne l B`, then some tuple
`s ∈ Submonoid.eventuallyOne l B` annihilates `m` and takes the value `1` at some coordinate `i`.
-/
theorem eventuallyOne_exists_eval_eq_one_of_one_tmul_eq_zero [l.NeBot]
    {M : Type*} [AddCommMonoid M] [Module (∀ i, B i) M] {m : M}
    (hm : (1 : L) ⊗ₜ[∀ i, B i] m = 0) :
    ∃ s ∈ Submonoid.eventuallyOne l B, (∃ i : ι, s i = 1) ∧ s • m = 0 := by
  obtain ⟨⟨s, hs⟩, hsm⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.eventuallyOne l B)
      (TensorProduct.mk (∀ i, B i) L M 1)).mp hm
  exact ⟨s, hs, l.nonempty_of_mem hs, hsm⟩

end CommSemiring

/-- A localization of a product of commutative semirings at `Submonoid.eventuallyOne l B` is
`p`-perfect whenever `B i` is `p`-perfect eventually along `l`. -/
theorem eventuallyOne_perfectRing_of_eventually {ι : Type*} (l : Filter ι) (B : ι → Type*)
    [∀ i, CommSemiring (B i)] (L : Type*) [CommSemiring L] [Algebra (∀ i, B i) L]
    [IsLocalization (Submonoid.eventuallyOne l B) L] (p : ℕ)
    (hperf : ∀ᶠ i in l, PerfectRing (B i) p) :
    PerfectRing L p := by
  classical
  refine ⟨⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩⟩
  · obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.eventuallyOne l B) a
    obtain ⟨y, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.eventuallyOne l B) b
    simp only [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_iff_eq] at hab
    rw [IsLocalization.mk'_eq_iff_eq, eventuallyOne_algebraMap_eq_iff (l := l) (L := L)]
    have hpow := (eventuallyOne_algebraMap_eq_iff (l := l) (L := L)).mp hab
    exact (hperf.and hpow).mono fun i ⟨hi_perf, hi⟩ ↦
      hi_perf.bijective_frobenius.injective (by simpa [mul_pow] using hi)
  · obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.eventuallyOne l B) a
    let y : ∀ i, B i := fun i ↦
      if h : PerfectRing (B i) p then (h.bijective_frobenius.surjective (x i)).choose else 0
    let t : ∀ i, B i := fun i ↦
      if h : PerfectRing (B i) p then (h.bijective_frobenius.surjective (s.val i)).choose else 1
    have ht_mem : t ∈ Submonoid.eventuallyOne l B :=
      (hperf.and s.property).mono fun i ⟨hi_perf, hi⟩ ↦ by
        simp only [t, dite_eq_left hi_perf]
        exact hi_perf.bijective_frobenius.injective <|
          (hi_perf.bijective_frobenius.surjective (s.val i)).choose_spec.trans
            (hi.trans (one_pow p).symm)
    refine ⟨IsLocalization.mk' L y ⟨t, ht_mem⟩, ?_⟩
    beta_reduce
    rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_iff_eq,
      eventuallyOne_algebraMap_eq_iff (l := l) (L := L)]
    exact hperf.mono fun i hi_perf ↦ by
      have hyi : y i ^ p = x i := by
        simpa [y, dite_eq_left hi_perf] using
          (hi_perf.bijective_frobenius.surjective (x i)).choose_spec
      have hti : t i ^ p = s.val i := by
        simpa [t, dite_eq_left hi_perf] using
          (hi_perf.bijective_frobenius.surjective (s.val i)).choose_spec
      simp [hyi, hti, mul_comm]

/-- A localization of a product of `p`-perfect commutative semirings at
`Submonoid.eventuallyOne l B` is `p`-perfect. -/
theorem eventuallyOne_perfectRing {ι : Type*} (l : Filter ι) (B : ι → Type*)
    [∀ i, CommSemiring (B i)] (L : Type*) [CommSemiring L] [Algebra (∀ i, B i) L]
    [IsLocalization (Submonoid.eventuallyOne l B) L] (p : ℕ) [∀ i, PerfectRing (B i) p] :
    PerfectRing L p :=
  eventuallyOne_perfectRing_of_eventually l B L p (Eventually.of_forall fun _ ↦ inferInstance)

open Polynomial in
/-- A monic polynomial over a localization of a product of commutative semirings at
`Submonoid.eventuallyOne l B` has a root if, eventually along `l`, every monic polynomial over
`B i` of the same degree has a root. -/
theorem eventuallyOne_exists_isRoot_of_eventually {ι : Type*} (l : Filter ι) (B : ι → Type*)
    [∀ i, CommSemiring (B i)] (L : Type*) [CommSemiring L] [Algebra (∀ i, B i) L]
    [IsLocalization (Submonoid.eventuallyOne l B) L] {g : L[X]} (hg : g.Monic)
    (h : ∀ᶠ i in l, ∀ f : (B i)[X], f.Monic → f.natDegree = g.natDegree → ∃ x, f.IsRoot x) :
    ∃ z, g.IsRoot z := by
  obtain ⟨G, rfl, hdeg, hG⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts _).mpr
      (Polynomial.map_surjective _ (eventuallyOne_algebraMap_surjective l B L) g)) hg
  rw [← hdeg] at h
  have hroot : ∀ i, ∃ y : B i,
      (∀ f : (B i)[X], f.Monic → f.natDegree = G.natDegree → ∃ x, f.IsRoot x) →
        (G.map (Pi.evalRingHom B i)).IsRoot y := by
    intro i
    by_cases hi : ∀ f : (B i)[X], f.Monic → f.natDegree = G.natDegree → ∃ x, f.IsRoot x
    · cases subsingleton_or_nontrivial (B i)
      · exact ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
      · obtain ⟨y, hy⟩ := hi _ (hG.map _) (hG.natDegree_map _)
        exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose x hx using hroot
  refine ⟨algebraMap (∀ i, B i) L x, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_map_apply,
    eventuallyOne_algebraMap_eq_zero_iff (l := l)]
  exact h.mono fun i hi ↦ (Polynomial.eval_map_apply (Pi.evalRingHom B i) x).symm.trans (hx i hi)

end IsLocalization

/-- The reduced product of nontrivial semirings along a proper filter is nontrivial. -/
instance Localization.nontrivial_eventuallyOne {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : ι → Type*} [∀ i, CommSemiring (B i)] [∀ i, Nontrivial (B i)] :
    Nontrivial (Localization (Submonoid.eventuallyOne l B)) := by
  apply (IsLocalization.toLocalizationMap (Submonoid.eventuallyOne l B) _).nontrivial
  intro h
  obtain ⟨i, hi⟩ := ((Submonoid.mem_eventuallyOne l B).mp h).exists
  exact zero_ne_one hi

section

variable {ι : Type*} {B : ι → Type*} {C : ι → Type*}
  [∀ i, CommSemiring (B i)] [∀ i, CommSemiring (C i)] (l : Filter ι) (f : ∀ i, B i →+* C i)

/-- `Submonoid.eventuallyOne l B` lies in the preimage of `Submonoid.eventuallyOne l C` under
the coordinatewise product of the maps `f i`, as required by `IsLocalization.map`. -/
theorem Submonoid.eventuallyOne_le_comap_pi :
    Submonoid.eventuallyOne l B ≤
      (Submonoid.eventuallyOne l C).comap (RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom B i)) := by
  intro x hx
  rw [Submonoid.mem_comap, Submonoid.mem_eventuallyOne]
  exact ((Submonoid.mem_eventuallyOne _ _).mp hx).mono fun i hi ↦ by simp [hi]

/-- The homomorphism of reduced products induced by a family of homomorphisms. -/
noncomputable def Localization.eventuallyOneMap :
    Localization (Submonoid.eventuallyOne l B) →+* Localization (Submonoid.eventuallyOne l C) :=
  IsLocalization.map _ _ (Submonoid.eventuallyOne_le_comap_pi l f)

/-- The induced homomorphism acts coordinatewise on representatives. -/
@[simp]
theorem Localization.eventuallyOneMap_algebraMap (x : ∀ i, B i) :
    Localization.eventuallyOneMap l f (algebraMap (∀ i, B i) _ x) =
      algebraMap (∀ i, C i) (Localization (Submonoid.eventuallyOne l C))
        ((RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom B i)) x) :=
  IsLocalization.map_eq (Submonoid.eventuallyOne_le_comap_pi l f) x

/-- Identity maps on the factors induce the identity on the reduced product. -/
@[simp]
theorem Localization.eventuallyOneMap_id :
    Localization.eventuallyOneMap l (fun i ↦ RingHom.id (B i)) = RingHom.id _ :=
  RingHom.ext fun x ↦ IsLocalization.map_id (M := Submonoid.eventuallyOne l B) x

/-- The induced map on reduced products respects coordinatewise composition. -/
theorem Localization.eventuallyOneMap_comp {D : ι → Type*} [∀ i, CommSemiring (D i)]
    (g : ∀ i, C i →+* D i) :
    Localization.eventuallyOneMap l (fun i ↦ (g i).comp (f i)) =
      (Localization.eventuallyOneMap l g).comp (Localization.eventuallyOneMap l f) :=
  (IsLocalization.map_comp_map (Q := Localization (Submonoid.eventuallyOne l C))
    (Submonoid.eventuallyOne_le_comap_pi l f) (Submonoid.eventuallyOne_le_comap_pi l g)).symm

end

/-- At the pure filter the reduced product is the selected factor, with evaluation
as its structure map. -/
theorem IsLocalization.eventuallyOne_pure {ι : Type*} {B : ι → Type*}
    [∀ i, CommSemiring (B i)] (i : ι) :
    letI := (Pi.evalRingHom B i).toAlgebra
    IsLocalization (Submonoid.eventuallyOne (pure i) B) (B i) := by
  classical
  let _ := (Pi.evalRingHom B i).toAlgebra
  rw [isLocalization_iff, RingHom.algebraMap_toAlgebra]
  refine ⟨fun s ↦ ?_, fun z ↦ ?_, fun {x y} h ↦ ?_⟩
  · have hs : s.val i = 1 := (Submonoid.mem_eventuallyOne _ _).mp s.property
    simp [hs]
  · obtain ⟨x, rfl⟩ := (Pi.evalRingHom B i).surjective z
    exact ⟨(x, 1), by simp⟩
  · refine ⟨⟨Pi.single i 1, by simp⟩, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simpa using h
    · simp [hj]
