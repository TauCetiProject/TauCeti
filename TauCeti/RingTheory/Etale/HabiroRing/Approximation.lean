/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.AdicCompletion.Coprime
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Adjugate
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.PrimeToP

/-!
# Approximation in the arithmetic Habiro ring

Let `R` be étale over `ℤ`. The gluing equations of the arithmetic Habiro ring `H_R` hold over the
`p`-adic completions `R̂_p`, one prime at a time, so an element of `H_R` is not easy to write down
from its components. This file shows that to finite precision there is no obstruction besides the
local ones. Let `P_{R,N}` be the ideal of the families `(f_m)` whose coefficients of weight
`m (k + 1) < N` vanish, where `k` is the degree in the variable `x = q - ζ_m`. A family over `R` is
congruent modulo `P_{R,N}` to an element of `H_R` exactly when, for every prime `p`, its image over
`R̂_p` is congruent modulo `P_{R̂_p,N}` to a family glued along the Frobenius `φ_p`
(`TauCeti.exists_mem_arithmeticHabiroRing_sub_mem_weightIdeal_iff`).

The proof is by successive approximation. After untwisting, the families over `R̂_p` glued along
`φ_p` are the Taylor families of the elements of the completion of `R̂_p[q]` at all cyclotomic
polynomials. The cokernel of the Taylor map at precision `N + 1` is killed by the positive integer
`δ_{N+1} = |det M_{N+1}|`, which does not depend on `p`. So to go from precision `N` to `N + 1` it
is enough to correct the finitely many coordinates of weight `N` of a family over `R` modulo
`δ_{N+1}`, and by the Chinese remainder theorem the corrections at the prime factors of `δ_{N+1}`
can be made at the same time.

## Main results

* `TauCeti.exists_mem_arithmeticHabiroRing_sub_mem_weightIdeal_iff`: a family over `R` is congruent
  to an element of `H_R` at precision `N` exactly when it is so locally at every prime.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §5.1, (317)–(319), p. 63, for the integers `δ_N`, and Proposition 5.3,
  p. 65, for the untwisted gluing equations. The approximation argument is not taken from there.
-/

public section

open Polynomial Ideal

namespace TauCeti

open CycloCompletion DeltaRing TaylorProduct

section Coordinates

/-! ### The change of variable `x = -ζ_m u`

The joint Taylor map `iota` uses the variable `u` with `q = ζ_m (1 - u)`, and the gluing equations
use `x = q - ζ_m = -ζ_m u`. -/

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The change of variable `x = -ζ_m u` in every order `m`. -/
private noncomputable def rescaleRoot : TaylorProduct A →+* TaylorProduct A :=
  RingHom.pi fun m ↦ (PowerSeries.rescale (-AdjoinRoot.root (cyclotomic (m : ℕ) A))).comp
    (Pi.evalRingHom _ m)

private theorem rescaleRoot_apply (f : TaylorProduct A) (m : ℕ+) :
    rescaleRoot f m = PowerSeries.rescale (-AdjoinRoot.root (cyclotomic (m : ℕ) A)) (f m) := by
  simp [rescaleRoot]

private theorem isUnit_neg_root (m : ℕ+) : IsUnit (-AdjoinRoot.root (cyclotomic (m : ℕ) A)) :=
  (IsUnit.of_pow_eq_one (root_adjoinRoot_cyclotomic_pow_eq_one A m) m.ne_zero).neg

private theorem rescaleRoot_bijective : Function.Bijective (rescaleRoot (A := A)) := by
  choose v hv using fun m : ℕ+ ↦ (isUnit_neg_root (A := A) m).exists_left_inv
  refine Function.bijective_iff_has_inverse.2
    ⟨fun f m ↦ PowerSeries.rescale (v m) (f m), fun f ↦ funext fun m ↦ ?_,
      fun f ↦ funext fun m ↦ ?_⟩
  · beta_reduce
    rw [rescaleRoot_apply, PowerSeries.rescale_rescale, mul_comm, hv, PowerSeries.rescale_one,
      RingHom.id_apply]
  · rw [rescaleRoot_apply, PowerSeries.rescale_rescale, hv, PowerSeries.rescale_one,
      RingHom.id_apply]

private theorem rescaleRoot_mem_weightIdeal_iff {N : ℕ} {f : TaylorProduct A} :
    rescaleRoot f ∈ weightIdeal A N ↔ f ∈ weightIdeal A N := by
  simp only [mem_weightIdeal_iff_coeff_eq_zero, rescaleRoot_apply, PowerSeries.coeff_rescale]
  exact forall₃_congr fun m k _ ↦ ((isUnit_neg_root m).pow k).mul_right_eq_zero

private theorem map_rescaleRoot (g : A →+* B) (f : TaylorProduct A) :
    TaylorProduct.map g (rescaleRoot f) = rescaleRoot (TaylorProduct.map g f) := by
  funext m
  ext k
  simp [rescaleRoot_apply, TaylorProduct.map_apply, PowerSeries.coeff_rescale]

private theorem padicTwist_rescaleRoot (p : ℕ) (φ : A →+* A) (f : TaylorProduct A) :
    padicTwist p φ (rescaleRoot f) = rescaleRoot (padicTwist p φ f) := by
  funext m
  rw [padicTwist_apply, map_rescaleRoot, rescaleRoot_apply, rescaleRoot_apply, padicTwist_apply]

/-- A family is glued along the identity exactly when it is in the image of the joint Taylor map,
after the change of variable. -/
private theorem rescaleRoot_mem_range_iota_iff {p : ℕ} [Fact p.Prime]
    [IsAdicComplete (span {(p : A)}) A] {f : TaylorProduct A} :
    rescaleRoot f ∈ Set.range (iota A) ↔ f ∈ padicHabiroRing p (RingHom.id A) := by
  have h : f ∈ padicHabiroRing p (RingHom.id A) ↔ ∃ x : CycloCompletion A {n | 0 < n},
      ∀ m : ℕ+, taylorAt m.pos _ (aeval_root_cyclotomic A A m) x = f m := by
    simp only [exists_forall_taylorAt_eq_iff_cyclotomicReexpand p, mem_padicHabiroRing_iff,
      TaylorProduct.map_id, RingHom.id_apply]
  rw [h]
  refine exists_congr fun x ↦ ?_
  have hx : iota A x =
      rescaleRoot fun m ↦ taylorAt m.pos _ (aeval_root_cyclotomic A A m) x :=
    funext fun m ↦ by rw [iota_apply, rescaleRoot_apply]
  rw [hx, rescaleRoot_bijective.injective.eq_iff, funext_iff]

end Coordinates

variable {R : Type*} [CommRing R] [Algebra.Etale ℤ R]

/-- The untwisted image over the `p`-adic completion of a family over `R`. -/
private noncomputable abbrev untwistedMap (p : ℕ) [Fact p.Prime] :
    TaylorProduct R →+* TaylorProduct (AdicCompletion (span {(p : R)}) R) :=
  (padicTwist p (isFrobeniusLift_id_int.completedEtaleFrobenius R)).comp
    (TaylorProduct.map (algebraMap R _))

/-- At every prime `p`, the untwisted image of `f` is in the image of the joint Taylor map modulo
`P_{R̂_p,N}`. -/
private def IsGluedAt (N : ℕ) (f : TaylorProduct R) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ x, untwistedMap p f - iota _ x ∈ weightIdeal _ N

/-- **The approximation step.** A family over `R` which is glued to precision `N` can be corrected
by a family in `P_{R,N}` so that it is glued to precision `N + 1`. -/
private theorem IsGluedAt.exists_succ {N : ℕ} {f : TaylorProduct R} (hf : IsGluedAt N f) :
    ∃ g, g - f ∈ weightIdeal R N ∧ IsGluedAt (N + 1) g := by
  -- The error at `p` is the twist of a family `e p` in `P_{R̂_p,N}`.
  have he (p : Nat.Primes) :
      ∃ (x : _) (e : TaylorProduct (AdicCompletion (span {((p : ℕ) : R)}) R)),
        haveI : Fact (p : ℕ).Prime := ⟨p.property⟩
        e ∈ weightIdeal _ N ∧ untwistedMap p f - iota _ x =
          padicTwist p (isFrobeniusLift_id_int.completedEtaleFrobenius R) e := by
    have : Fact (p : ℕ).Prime := ⟨p.property⟩
    have hφ := IsFrobeniusLift.completedEtaleFrobenius_bijective_of_etale_int p R
    obtain ⟨x, hx⟩ := hf p
    obtain ⟨e, he⟩ := (padicTwist_bijective (p := p) hφ).surjective (untwistedMap p f - iota _ x)
    exact ⟨x, e, (padicTwist_mem_weightIdeal_iff hφ.injective).1 (he ▸ hx), he.symm⟩
  choose x e he hx using he
  -- Approximate the coordinates of weight at most `N` of all `e p` modulo `δ_{N+1}` by elements
  -- of `R`. Those of weight less than `N` vanish.
  have hr (i : jetIndex (N + 1)) : ∃ r : R,
      ((i.val.1 : ℕ) * (i.val.2.1 + 1) < N → r = 0) ∧ ∀ p : Nat.Primes,
        ((taylorAbsDet (N + 1) : ℕ) : AdicCompletion (span {((p : ℕ) : R)}) R) ∣
          coord i.val.1 i.val.2.1 i.val.2.2 (e p) - algebraMap R _ r := by
    by_cases hi : (i.val.1 : ℕ) * (i.val.2.1 + 1) < N
    · refine ⟨0, fun _ ↦ rfl, fun p ↦ ?_⟩
      rw [mem_weightIdeal_iff_coord_eq_zero.1 (he p) _ _ _ hi (mem_jetIndex.1 i.property).2]
      simp
    · obtain ⟨r, hr⟩ := AdicCompletion.exists_forall_natCast_dvd_sub_algebraMap
        (taylorAbsDet_pos (N + 1)).ne' fun p ↦ coord i.val.1 i.val.2.1 i.val.2.2 (e p)
      exact ⟨r, fun h ↦ absurd h hi, hr⟩
  choose r hr0 hr using hr
  obtain ⟨a, rfl⟩ := jet_surjective (N + 1) r
  refine ⟨f - a, ?_, fun p hp ↦ ?_⟩
  · rw [sub_sub_cancel_left, neg_mem_iff, mem_weightIdeal_iff_coord_eq_zero]
    intro m k j hk hj
    simpa using hr0 ⟨(m, k, j), mem_jetIndex.2 ⟨hk.trans N.lt_succ_self, hj⟩⟩ hk
  -- The remaining error at `p` is `δ_{N+1} t` modulo weight `N + 1`, which is in the image.
  let P : Nat.Primes := ⟨p, hp.out⟩
  obtain ⟨t, ht⟩ := exists_sub_algebraMap_mul_mem_weightIdeal (N := N + 1)
    (r := ((taylorAbsDet (N + 1) : ℕ) : AdicCompletion (span {(p : R)}) R))
    (x := e P - TaylorProduct.map (algebraMap R _) a) fun m k j hk ↦ by
      rw [map_sub, coord_map]
      by_cases hj : j < Nat.totient m
      · simpa using hr ⟨(m, k, j), mem_jetIndex.2 ⟨hk, hj⟩⟩ P
      · simp [coord_eq_zero_of_totient_le (not_lt.1 hj)]
  obtain ⟨y, hy⟩ := exists_taylorAbsDet_mul_sub_iota_mem_weightIdeal (N + 1)
    (padicTwist p (isFrobeniusLift_id_int.completedEtaleFrobenius R) t)
  refine ⟨x P + y, ?_⟩
  have h1 := hx P
  convert add_mem (padicTwist_mem_weightIdeal (p := p)
    (isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R) ht) hy using 1
  simp only [map_sub, map_mul, map_natCast, map_add, RingHom.comp_apply] at h1 ⊢
  linear_combination h1

/-- **The limit.** A family which is glued to precision `N` agrees modulo `P_{R,N}` with a family
which is glued. -/
private theorem IsGluedAt.exists_forall {N : ℕ} {f : TaylorProduct R} (hf : IsGluedAt N f) :
    ∃ g, g - f ∈ weightIdeal R N ∧
      ∀ (p : ℕ) [Fact p.Prime], untwistedMap p g ∈ Set.range (iota _) := by
  choose! s hs hs' using fun (n : ℕ) (g : TaylorProduct R) (hg : IsGluedAt n g) ↦ hg.exists_succ
  let u : ℕ → TaylorProduct R := fun n ↦ Nat.rec f (fun n g ↦ s (n + N) g) n
  have hu (n : ℕ) : IsGluedAt (n + N) (u n) := by
    induction n with
    | zero => simpa [u] using hf
    | succ n ih =>
      rw [Nat.add_right_comm]
      exact hs' _ _ ih
  obtain ⟨g, hg⟩ := (isCompleteFiltration_weightIdeal.comp_add_right N).exists_limit u
    fun n ↦ hs _ _ (hu n)
  refine ⟨g, by simpa [u] using hg 0, fun p hp ↦ ?_⟩
  have : Module.IsTorsionFree ℤ R := inferInstance
  have := AdicCompletion.isTorsionFree_int_span_natCast (M := R) p (R := R)
  refine mem_range_iota_iff_forall_exists_sub_mem.2 fun n ↦ ?_
  obtain ⟨x, hx⟩ := hu n p
  refine ⟨x, weightIdeal_antitone (Nat.le_add_right n N) ?_⟩
  convert add_mem (padicTwist_mem_weightIdeal (p := p)
    (isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R)
    (map_mem_weightIdeal (algebraMap R _) (hg n))) hx using 1
  simp

/-- **Approximation in the arithmetic Habiro ring.** Let `R` be étale over `ℤ`. A family `f` over
`R` is congruent modulo `P_{R,N}` to an element of the arithmetic Habiro ring exactly when, for
every prime `p`, its image over the `p`-adic completion of `R` is congruent modulo `P_{R̂_p,N}` to a
family glued along the Frobenius of that completion. -/
theorem exists_mem_arithmeticHabiroRing_sub_mem_weightIdeal_iff {N : ℕ} {f : TaylorProduct R} :
    (∃ g ∈ arithmeticHabiroRing R, g - f ∈ weightIdeal R N) ↔ ∀ (p : ℕ) [Fact p.Prime],
      ∃ g ∈ padicHabiroRing p (isFrobeniusLift_id_int.completedEtaleFrobenius R),
        g - TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f ∈
          weightIdeal _ N := by
  refine ⟨fun ⟨g, hg, h⟩ p _ ↦
    ⟨_, mem_arithmeticHabiroRing_iff_map_mem_padicHabiroRing.1 hg p, ?_⟩, fun h ↦ ?_⟩
  · rw [← map_sub]
    exact map_mem_weightIdeal _ h
  have hf : IsGluedAt N (rescaleRoot f) := fun p _ ↦ by
    obtain ⟨g, hg, hgf⟩ := h p
    obtain ⟨x, hx⟩ := rescaleRoot_mem_range_iota_iff.2 (padicTwist_mem_padicHabiroRing hg)
    refine ⟨x, ?_⟩
    rw [hx, RingHom.comp_apply, map_rescaleRoot, padicTwist_rescaleRoot, ← map_sub, ← map_sub,
      rescaleRoot_mem_weightIdeal_iff, ← neg_mem_iff, ← map_neg, neg_sub]
    exact padicTwist_mem_weightIdeal _ hgf
  obtain ⟨g, hgf, hg⟩ := hf.exists_forall
  obtain ⟨g, rfl⟩ := rescaleRoot_bijective.surjective g
  refine ⟨g, mem_arithmeticHabiroRing_iff_padicTwist_mem_padicHabiroRing.2 fun p _ ↦ ?_, ?_⟩
  · rw [← rescaleRoot_mem_range_iota_iff, ← padicTwist_rescaleRoot, ← map_rescaleRoot]
    exact hg p
  · rwa [← rescaleRoot_mem_weightIdeal_iff, map_sub]

end TauCeti
