/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.Prismatic.DeltaPair.Basic
public import TauCeti.RingTheory.Prismatic.Prism
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.DeltaRing.Distinguished
import TauCeti.RingTheory.Ideal.Dual
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Prismatic.Crystalline

/-!
# Pre-prismatic ideals

Let `(A, R)` be a `δ`-pair with structure map `f : A → R`. An invertible ideal `I` of `A` with
`f(I) = 0` is *pre-prismatic* for `(A, R)` if `Spec A` is covered by opens `D(g)` such that every
`d ∈ I` generating `I A_g` has `δ(d)` invertible in the `p`-completion of `R_g`. The `δ`-pair is
*pre-prismatic* if it has such an ideal. If `A` is derived complete along `(p, I)`, then `I` is
pre-prismatic for `(A, A ⧸ I)` exactly when `(A, I)` is a prism
(`TauCeti.isPreprismaticIdeal_mk_iff_exists_prism`); in general nothing is assumed about
completeness.

The definition below asks, on each `D(g)`, for *some* `d ∈ I` that generates `I A_g` and has `δ(d)`
invertible in the `p`-completion of `R_g`. This is the same condition: the invertibility then holds
for every `g` and every generator `d ∈ A` of `I A_g`
(`TauCeti.IsPreprismaticIdeal.isUnit_algebraMap_delta`), and every invertible ideal is principal
on some cover by opens `D(g)`. Asking for existence makes the cover trivialize `I`; otherwise the
condition would be empty on an open where `I` has no generator.

The cover and the completions can be removed: `I` is pre-prismatic exactly when it is invertible,
is killed by `f`, and `p` and the `f(δ(x))` with `x ∈ I` generate the unit ideal of `R`
(`TauCeti.isPreprismaticIdeal_iff`). The reason is the identity
`f(g)^p f(δ(x)) ≡ f(a)^p f(δ(d))` modulo `p`, for `g x = a d` with `x, d ∈ I`.

## Main definitions

* `TauCeti.IsPreprismaticIdeal p f I`: the ideal `I` is pre-prismatic for the `δ`-pair of `f`.
* `TauCeti.DeltaPairCat.isPreprismatic`: the pre-prismatic `δ`-pairs, as a property of objects.

## Main results

* `TauCeti.isPreprismaticIdeal_iff`: the criterion without covers and completions.
* `TauCeti.IsPreprismaticIdeal.map`: pre-prismatic ideals extend along maps of `δ`-pairs as soon as
  the extended ideal is invertible, and `TauCeti.IsPreprismaticIdeal.map_of_flat` is the case of
  a flat `δ`-map.
* `TauCeti.Prism.isPreprismaticIdeal`: the ideal of a prism `(A, I)` is pre-prismatic for `(A, R)`
  for every `A ⧸ I`-algebra `R`.
* `TauCeti.exists_isPreprismaticIdeal_toZModPow_iff`: `(ℤ_p, ℤ/pⁿ)` is pre-prismatic exactly
  when `n ≤ 1`.

## References

* B. Antieau, A. Krause, T. Nikolaus, *Prismatic cohomology relative to `δ`-rings*,
  [arXiv:2310.12770](https://arxiv.org/abs/2310.12770), Definition 2.2.
-/

public section

open CategoryTheory Ideal

universe u

namespace TauCeti

open DeltaRing

variable {p : ℕ} {A B R S : Type*} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B]
  [CommRing R] [CommRing S]

variable (p) in
/-- An ideal `I` of a `δ`-ring `A` is *pre-prismatic* for a ring map `f : A → R` if it is
invertible, `f` kills it, and `Spec A` is covered by opens `D(g)` on each of which `I` is generated
by some `d ∈ I` with `δ(d)` invertible in the `p`-completion of `R_g`. -/
structure IsPreprismaticIdeal (f : A →+* R) (I : Ideal A) : Prop where
  /-- The ideal is invertible. -/
  invertible : Module.Invertible A I
  /-- The structure map kills the ideal. -/
  le_ker : I ≤ RingHom.ker f
  /-- Locally on `Spec A`, the ideal has a generator `d` with `δ(d)` invertible in the
  `p`-completion of the localization of `R`. -/
  exists_cover : ∃ s : Set A, span s = ⊤ ∧ ∀ g ∈ s, ∃ d ∈ I,
    I.map (algebraMap A (Localization.Away g)) = span {algebraMap A (Localization.Away g) d} ∧
      IsUnit (algebraMap (Localization.Away (f g))
        (AdicCompletion (span {(p : Localization.Away (f g))}) (Localization.Away (f g)))
        (algebraMap R (Localization.Away (f g)) (f (delta p d))))

/-- The image of `r` is a unit in the `p`-completion of `R_h` exactly when `(p, r)` extends to the
unit ideal of `R_h`. -/
private theorem isUnit_completion_iff {h r : R} :
    IsUnit (algebraMap (Localization.Away h)
        (AdicCompletion (span {(p : Localization.Away h)}) (Localization.Away h))
        (algebraMap R (Localization.Away h) r)) ↔
      (span {(p : R), r}).map (algebraMap R (Localization.Away h)) = ⊤ := by
  rw [AdicCompletion.isUnit_algebraMap_iff,
    Ideal.Quotient.isUnit_mk_iff, map_span, Set.image_pair, map_natCast, span_insert, sup_comm]

variable {f : A →+* R} {I : Ideal A}

/-- If `f` kills `x` and `d`, and `g * x` is a multiple of `d`, then `f(g)^p f(δ(x))` lies in
`(p, f(δ(d)))`: apply `δ` to `g * x = a * d`. -/
private theorem pow_mul_map_delta_mem {g d x : A} (hd : f d = 0) (hx : f x = 0)
    (h : g * x ∈ span {d}) :
    f g ^ p * f (delta p x) ∈ span {(p : R), f (delta p d)} := by
  obtain rfl | hp := eq_or_ne p 0
  · -- `δ` vanishes for `p = 0`, by the product rule for `0 * x`
    have h₀ : delta 0 x = 0 := by simpa using (delta_mul (p := 0) 0 x).symm
    simp [h₀]
  obtain ⟨a, ha⟩ := mem_span_singleton'.mp h
  have h₁ := congr(f (delta p $ha))
  simp only [delta_mul, map_add, map_mul, map_pow, map_natCast, hd, hx,
    zero_pow hp, zero_mul, add_zero] at h₁
  refine mem_span_pair.mpr
    ⟨f (delta p a) * f (delta p d) - f (delta p g) * f (delta p x), f a ^ p, ?_⟩
  linear_combination h₁

/-- If `f` kills `I` and inverts `g`, and `d` generates `I A_g`, then `f(δ(I)) ⊆ (p, f(δ(d)))`. -/
private theorem map_delta_mem_of_map_eq_span (hI : I ≤ RingHom.ker f) {g d x : A}
    (hg : IsUnit (f g)) (hx : x ∈ I) (hgd : I.map (algebraMap A (Localization.Away g)) =
      span {algebraMap A (Localization.Away g) d}) :
    f (delta p x) ∈ span {(p : R), f (delta p d)} := by
  have hu (k : ℕ) : IsUnit (f (g ^ k)) := map_pow f g k ▸ hg.pow k
  have hd : f d = 0 := by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers g) _ _ _).mp
        (hgd ▸ mem_span_singleton_self (algebraMap A (Localization.Away g) d))
    exact (hu k).mul_right_eq_zero.mp ((map_mul f _ _).symm.trans (hI hk))
  have hxd : algebraMap A (Localization.Away g) x ∈
      (span {d}).map (algebraMap A (Localization.Away g)) := by
    rw [map_span, Set.image_singleton, ← hgd]
    exact mem_map_of_mem _ hx
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers g) _ _ _).mp hxd
  exact (unit_mul_mem_iff_mem _ ((hu k).pow p)).mp (pow_mul_map_delta_mem hd (hI hx) hk)

/-- If `p` and `f(δ(I))` generate the unit ideal of `R`, then `δ(d)` is invertible in the
`p`-completion of `R_g` for every `d` generating `I A_g`. -/
private theorem isUnit_of_map_eq_span (hI : I ≤ RingHom.ker f)
    (h : span (insert (p : R) ((fun x ↦ f (delta p x)) '' I)) = ⊤) {g d : A}
    (hgd : I.map (algebraMap A (Localization.Away g)) =
      span {algebraMap A (Localization.Away g) d}) :
    IsUnit (algebraMap (Localization.Away (f g))
      (AdicCompletion (span {(p : Localization.Away (f g))}) (Localization.Away (f g)))
      (algebraMap R (Localization.Away (f g)) (f (delta p d)))) := by
  rw [isUnit_completion_iff, eq_top_iff,
    ← Ideal.map_top (algebraMap R (Localization.Away (f g))), ← h, map_le_iff_le_comap, span_le]
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact mem_map_of_mem _ (subset_span (by simp))
  rw [SetLike.mem_coe, mem_comap, map_span, Set.image_pair, map_natCast]
  exact map_delta_mem_of_map_eq_span (f := (algebraMap R (Localization.Away (f g))).comp f)
    (hI.trans fun y hy ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hy, map_zero])
    (IsLocalization.Away.algebraMap_isUnit (f g)) hx hgd

/-- **Criterion for pre-prismatic ideals**, without covers and completions: `I` is pre-prismatic for
`f : A → R` if and only if it is invertible, `f` kills it, and `p` together with the `f(δ(x))`, for
`x ∈ I`, generates the unit ideal of `R`. -/
theorem isPreprismaticIdeal_iff : IsPreprismaticIdeal p f I ↔
    Module.Invertible A I ∧ I ≤ RingHom.ker f ∧
      span (insert (p : R) ((fun x ↦ f (delta p x)) '' I)) = ⊤ := by
  refine ⟨fun h ↦ ⟨h.invertible, h.le_ker, ?_⟩, fun ⟨hinv, hker, h⟩ ↦ ⟨hinv, hker, ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ := h.exists_cover
    set K := span (insert (p : R) ((fun x ↦ f (delta p x)) '' I))
    have hK : span s ≤ K.radical.comap f := span_le.mpr fun g hg ↦ by
      obtain ⟨d, hd, -, hu⟩ := hs' g hg
      rw [isUnit_completion_iff, eq_top_iff_one, ← map_one (algebraMap R _),
        IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (f g))] at hu
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hu
      refine ⟨n, span_mono ?_ (by simpa using hn)⟩
      exact Set.insert_subset_insert (Set.singleton_subset_iff.mpr ⟨d, hd, rfl⟩)
    rw [hs, top_le_iff, comap_eq_top_iff, radical_eq_top] at hK
    exact hK
  · obtain ⟨s, hs, hs'⟩ := I.exists_span_eq_top_forall_mul_mem_span_singleton
    refine ⟨s, hs, fun g hg ↦ ?_⟩
    obtain ⟨d, hd, hgd⟩ := hs' g hg
    have hmap : I.map (algebraMap A (Localization.Away g)) =
        span {algebraMap A (Localization.Away g) d} := by
      refine le_antisymm (map_le_iff_le_comap.mpr fun x hx ↦ ?_)
        ((span_singleton_le_iff_mem _).mpr (mem_map_of_mem _ hd))
      refine mem_comap.mpr ((unit_mul_mem_iff_mem _
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g)).mp ?_)
      rw [← map_mul, ← Set.image_singleton, ← map_span]
      exact mem_map_of_mem _ (hgd x hx)
    exact ⟨d, hd, hmap, isUnit_of_map_eq_span hker h hmap⟩

namespace IsPreprismaticIdeal

/-- If `I` is pre-prismatic for `f : A → R`, then for *every* `g : A` and every `d : A` whose image
generates `I A_g`, the image of `δ(d)` in the `p`-completion of `R_g` is a unit. -/
theorem isUnit_algebraMap_delta (h : IsPreprismaticIdeal p f I) {g d : A}
    (hgd : I.map (algebraMap A (Localization.Away g)) =
      span {algebraMap A (Localization.Away g) d}) :
    IsUnit (algebraMap (Localization.Away (f g))
      (AdicCompletion (span {(p : Localization.Away (f g))}) (Localization.Away (f g)))
      (algebraMap R (Localization.Away (f g)) (f (delta p d)))) :=
  isUnit_of_map_eq_span h.le_ker (isPreprismaticIdeal_iff.mp h).2.2 hgd

/-- **Pre-prismatic ideals extend along maps of `δ`-pairs** `(A, R) → (B, S)`, provided that the
extended ideal is invertible. -/
theorem map (h : IsPreprismaticIdeal p f I) {φ : A →+* B} (hφ : IsDeltaMap p φ) {f' : B →+* S}
    {g : R →+* S} (hg : g.comp f = f'.comp φ) (hinv : Module.Invertible B (I.map φ)) :
    IsPreprismaticIdeal p f' (I.map φ) := by
  obtain ⟨-, hker, htop⟩ := isPreprismaticIdeal_iff.mp h
  have hg' (x : A) : g (f x) = f' (φ x) := DFunLike.congr_fun hg x
  refine isPreprismaticIdeal_iff.mpr ⟨hinv, map_le_iff_le_comap.mpr fun x hx ↦ ?_, ?_⟩
  · rw [mem_comap, RingHom.mem_ker, ← hg', RingHom.mem_ker.mp (hker hx), map_zero]
  · have := congr(Ideal.map g $htop)
    rw [map_span, Set.image_insert_eq, map_natCast, Set.image_image, Ideal.map_top] at this
    refine top_le_iff.mp (this ▸ span_mono (Set.insert_subset_insert ?_))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨φ x, mem_map_of_mem φ hx, by simp only [hg', hφ.map_delta]⟩

/-- Pre-prismatic ideals extend along maps of `δ`-pairs `(A, R) → (B, S)` with `A → B` flat. -/
theorem map_of_flat (h : IsPreprismaticIdeal p f I) {φ : A →+* B} (hφ : IsDeltaMap p φ)
    (hflat : φ.Flat) {f' : B →+* S} {g : R →+* S} (hg : g.comp f = f'.comp φ) :
    IsPreprismaticIdeal p f' (I.map φ) := by
  algebraize [φ]
  have := h.invertible
  exact h.map hφ hg (.congr (.ofBijective _ (liftBaseChange_idealMap_bijective B I)))

/-- A pre-prismatic ideal for `(A, R)` is pre-prismatic for `(A, S)`, for every `R`-algebra `S`. -/
theorem comp (h : IsPreprismaticIdeal p f I) (g : R →+* S) :
    IsPreprismaticIdeal p (g.comp f) I := by
  simpa using h.map (isDeltaMap_id p A) (f' := g.comp f) (g := g) rfl
    (by rw [Ideal.map_id]; exact h.invertible)

end IsPreprismaticIdeal

/-- If the kernel of `f : A → R` is contained in `(p²)` and `p` is not a unit in `R`, then no ideal
is pre-prismatic for `f`: `δ` sends multiples of `p²` to multiples of `p`. -/
theorem not_isPreprismaticIdeal_of_ker_le (hker : RingHom.ker f ≤ span {(p : A) ^ 2})
    (hR : ¬ IsUnit (p : R)) : ¬ IsPreprismaticIdeal p f I := fun h ↦ by
  obtain ⟨-, hI, htop⟩ := isPreprismaticIdeal_iff.mp h
  refine hR (span_singleton_eq_top.mp (top_le_iff.mp (htop ▸ span_le.mpr ?_)))
  rintro _ (rfl | ⟨x, hx, rfl⟩)
  · exact mem_span_singleton_self _
  obtain ⟨y, rfl⟩ := mem_span_singleton.mp (hker (hI hx))
  have hdvd : (p : A) ∣ delta p ((p : A) ^ 2 * y) := by
    obtain rfl | hp := eq_or_ne p 0
    · simp
    rw [pow_two, mul_assoc, delta_mul]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · exact (dvd_pow_self _ hp).mul_right _
    · exact ((dvd_mul_right _ _).trans (dvd_pow_self _ hp)).mul_right _
    · exact (dvd_mul_right _ _).mul_right _
  exact mem_span_singleton.mpr (by simpa using map_dvd f hdvd)

section Prism

variable [hp : Fact p.Prime]

/-- The ideal `I` of a prism `(A, I)` is pre-prismatic for `(A, R)`, for every ring map `A → R`
that kills `I`. -/
theorem Prism.isPreprismaticIdeal (P : Prism p A) (hP : P.ideal ≤ RingHom.ker f) :
    IsPreprismaticIdeal p f P.ideal := by
  refine isPreprismaticIdeal_iff.mpr ⟨P.invertible, hP, ?_⟩
  have := congr(Ideal.map f
    $((span_delta_image_eq_top_iff P.natCast_mem_jacobson).mpr P.natCast_mem_sup))
  rw [map_span, Set.image_image, Ideal.map_top] at this
  exact top_le_iff.mp (this ▸ span_mono (Set.subset_insert _ _))

/-- **Pre-prismatic ideals and prisms**: if `A` is derived complete along `(p, I)`, then `I` is
pre-prismatic for `(A, A ⧸ I)` if and only if `(A, I)` is a prism. -/
theorem isPreprismaticIdeal_mk_iff_exists_prism
    (hc : IsDerivedComplete (span {(p : A)} ⊔ I) A) :
    IsPreprismaticIdeal p (Ideal.Quotient.mk I) I ↔ ∃ P : Prism p A, P.ideal = I := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hinv, -, htop⟩ := isPreprismaticIdeal_iff.mp h
    have hjac := hc.le_jacobson
    have hp : (p : A) ∈ Ring.jacobson A := hjac (mem_sup_left (mem_span_singleton_self _))
    refine ⟨⟨I, hinv, hc, (span_delta_image_eq_top_iff hp).mp ?_⟩, rfl⟩
    by_contra hne
    obtain ⟨m, hm, hle⟩ := exists_le_maximal _ hne
    have hKm := hjac.trans (Ring.jacobson_le_of_isMaximal m)
    -- the ideal generated by `p` and `δ(I)` in `A ⧸ I` is contained in the proper ideal `m ⧸ I`
    have hI : I ≤ m := le_sup_right.trans hKm
    refine hm.ne_top ((comap_map_mk hI).symm.trans (comap_eq_top_iff.mpr (top_le_iff.mp ?_)))
    rw [← htop, span_le]
    rintro _ (rfl | ⟨x, hx, rfl⟩)
    · exact map_natCast (Ideal.Quotient.mk I) p ▸
        mem_map_of_mem _ (hKm (mem_sup_left (mem_span_singleton_self _)))
    · exact mem_map_of_mem _ (hle (subset_span ⟨x, hx, rfl⟩))
  · rintro ⟨P, rfl⟩
    exact P.isPreprismaticIdeal mk_ker.ge

/-- The `δ`-pair `(ℤ_p, ℤ/pⁿ)` has a pre-prismatic ideal exactly when `n ≤ 1`. For `n ≤ 1` the
ideal `(p)` is one. -/
theorem exists_isPreprismaticIdeal_toZModPow_iff {n : ℕ} :
    (∃ I, IsPreprismaticIdeal p (PadicInt.toZModPow (p := p) n) I) ↔ n ≤ 1 := by
  refine ⟨fun ⟨I, hI⟩ ↦ ?_, fun hn ↦ ⟨_, Prism.padicInt.isPreprismaticIdeal ?_⟩⟩
  · by_contra! hn
    have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
    refine not_isPreprismaticIdeal_of_ker_le ?_ ?_ hI
    · rw [PadicInt.ker_toZModPow, span_singleton_le_span_singleton]
      exact pow_dvd_pow _ hn
    · exact IsNilpotent.not_isUnit ⟨n, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  · rw [Prism.padicInt_ideal, PadicInt.ker_toZModPow, span_singleton_le_span_singleton]
    simpa using pow_dvd_pow (p : ℤ_[p]) hn

end Prism

namespace DeltaPairCat

variable (p) in
/-- A `δ`-pair `(A, R)` is *pre-prismatic* if `A` has an ideal that is pre-prismatic for the
structure map `A → R`. -/
def isPreprismatic : ObjectProperty (DeltaPairCat.{u} p) := fun X ↦
  ∃ I : Ideal X.left, IsPreprismaticIdeal p X.structureMap I

/-- The defining condition of `TauCeti.DeltaPairCat.isPreprismatic`. -/
theorem isPreprismatic_iff {X : DeltaPairCat.{u} p} :
    isPreprismatic p X ↔ ∃ I : Ideal X.left, IsPreprismaticIdeal p X.structureMap I :=
  Iff.rfl

/-- The target of a map of `δ`-pairs `(A, R) → (B, S)` with `A → B` flat is pre-prismatic if the
source is. -/
theorem isPreprismatic_of_flat {X Y : DeltaPairCat.{u} p} (hX : isPreprismatic p X) (f : X ⟶ Y)
    (hf : (DeltaRingCat.Hom.hom f.left).Flat) : isPreprismatic p Y :=
  let ⟨_, hI⟩ := hX
  ⟨_, hI.map_of_flat (DeltaRingCat.Hom.isDeltaMap f.left) hf (structureMap_comp f)⟩

instance : (isPreprismatic.{u} p).IsClosedUnderIsomorphisms where
  of_iso e h := isPreprismatic_of_flat h e.hom
    (.of_bijective (ConcreteCategory.bijective_of_isIso e.hom.left))

/-- The `δ`-pair `(ℤ_p, ℤ/pⁿ)` is pre-prismatic exactly when `n ≤ 1`. -/
theorem isPreprismatic_of_toZModPow_iff [Fact p.Prime] {n : ℕ} :
    isPreprismatic p (of p (PadicInt.toZModPow (p := p) n)) ↔ n ≤ 1 :=
  exists_isPreprismaticIdeal_toZModPow_iff

end DeltaPairCat

end TauCeti
