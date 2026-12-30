/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Colon ideals and quotient annihilators

For an `R`-algebra `S`, the ideal `(N : x)` of a submodule `N` of an `S`-module commutes with
restricting scalars to `R`.

For an ideal `I` and an element `f` of a commutative ring, `I ∩ (f) = f · (I : f)`. When `f` is
regular this determines `(I : f)`: generators of `I ∩ (f)`, which an intersection computation
supplies, divided by `f` generate `(I : f)`.

The colon conditions `r I ⊆ J` compose under multiplication of the scalars, and a power
`x ^ (j - i)` of an element of `I` carries `I ^ i` into `I ^ j`. These conditions say when
multiplication by a scalar induces a map between the quotients `M ⧸ I M` and `M ⧸ J M`.
Pullback along a surjective ring homomorphism commutes with colon of ideals.

## Main results

* `Submodule.le_annihilator_quotient_iff`: an ideal annihilates a quotient exactly when its
  multiples of the ambient module lie in the submodule.
* `Submodule.mem_annihilator_quotient_iff`: the same for an element.
* `Submodule.exists_pow_smul_le_of_forall_prime`: a power of a finitely generated ideal `I`
  multiplies `L` into `N` if every prime not containing `I` avoids a scalar doing so.
* `Submodule.exists_forall_mem_span_pow_smul_mem_iff`: over a commutative semiring, a power of
  a finitely generated ideal carries an element into a submodule exactly when each member
  of a given generating set has a power that does.
* `Submodule.comap_colon_singleton`: the ideal `(N : x)` of `R` is the preimage of the ideal
  `(N : x)` of `S`.
* `Ideal.comap_colon_of_surjective`: pullback along a surjective ring homomorphism commutes with
  colon of ideals.
* `Ideal.inf_span_singleton_eq_span_singleton_mul_colon`: `I ∩ (f) = f · (I : f)`.
* `Ideal.colon_singleton_eq_of_inf_span_singleton_eq`: for regular `f`, if `I ∩ (f) = f · J`
  then `(I : f) = J`.
* `Ideal.mul_mem_iff_of_isUnit_algebraMap`, `Ideal.mul_mem_sup_span_mul_iff_of_isUnit_algebraMap`
  and `Ideal.inf_sup_span_singleton_of_isUnit_algebraMap`: if `J` is contracted from an
  `A`-algebra in which `s` is a unit, then `s` can be cancelled from membership in `J` and in
  `J + (s b)`, and `J ∩ (W + (s)) = W + s J` for `W ⊆ J`.
* `Ideal.span_singleton_mul_colon_singleton`: a regular principal factor cancels from colon.
* `Ideal.exists_eq_span_pow_mul_colon_not_le`: an ideal not contained in every power of `(f)` is
  `(f ^ k) · (I : f ^ k)` with `(I : f ^ k)` not contained in `(f)`.
* `Ideal.le_colon_singleton_mul`: the conditions `r I ⊆ J` and `s J ⊆ K` give `(s r) I ⊆ K`.
* `Ideal.pow_le_colon_singleton_pow`: for `x ∈ I` and `i ≤ j`, `x ^ (j - i) I ^ i ⊆ I ^ j`.
* `Ideal.exists_pow_mul_mem_of_mem_iSup_colon_pow`: if `r` lies in the saturation of `I` by `J`,
  then some `n` satisfies `x ^ n * r ∈ I` for every `x ∈ J`.
* `Ideal.mem_iSup_colon_pow_span_range_iff_forall_exists` and
  `Ideal.mem_iSup_colon_pow_span_range_iff`: test whether `r` lies in the saturation of `I` by the
  finitely generated span of a family by checking `x ^ n * r ∈ I` for each generator
  `x`, with separate exponents or one common exponent.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 4, §4,
  computing ideal quotients from intersections.
* The three saturation proofs are adapted from Richard Eager's unpublished Lean formalization
  of Grassmannians.
-/

public section

open scoped Pointwise

/-- An ideal annihilates a quotient exactly when its multiples of the ambient module lie in
the submodule being quotiented out. -/
theorem Submodule.le_annihilator_quotient_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {I : Ideal R} {N : Submodule R M} :
    I ≤ Module.annihilator R (M ⧸ N) ↔ I • (⊤ : Submodule R M) ≤ N := by
  rw [Submodule.annihilator_quotient, Submodule.smul_le]
  simp only [IsMemLE.le_iff_mem_imp_mem, Submodule.mem_colon, Submodule.mem_top, Set.mem_univ,
    forall_true_left]

/-- An element annihilates a quotient exactly when it carries the ambient module into the
submodule being quotiented out. -/
theorem Submodule.mem_annihilator_quotient_iff {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {N : Submodule R M} {r : R} :
    r ∈ Module.annihilator R (M ⧸ N) ↔ ∀ x, r • x ∈ N := by
  simp [Submodule.annihilator_quotient, Submodule.mem_colon]

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M] [Module S M] [IsScalarTower R S M]

/-- For a submodule `N` of an `S`-module `M` and `x ∈ M`, the ideal `(N : x)` of `R` is the
preimage of the ideal `(N : x)` of `S`. -/
theorem Submodule.comap_colon_singleton (N : Submodule S M) (x : M) :
    (N.colon {x}).comap (algebraMap R S) = (N.restrictScalars R).colon {x} := by
  ext r
  simp [Submodule.mem_colon_singleton]

/-- If every prime `p` not containing the finitely generated ideal `I` admits a multiplier outside
`p` carrying `L` into `N`, then a power of `I` carries `L` into `N`. -/
theorem Submodule.exists_pow_smul_le_of_forall_prime {I : Ideal R} {L N : Submodule R M}
    (hI : I.FG)
    (h : ∀ p : Ideal R, [p.IsPrime] → ¬ I ≤ p → ∃ r ∈ p.primeCompl, ∀ x ∈ L, r • x ∈ N) :
    ∃ n : ℕ, I ^ n • L ≤ N := by
  have hle : I ≤ (N.colon (L : Set M)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun p ⟨hLp, _⟩ ↦ ?_
    by_contra hIp
    obtain ⟨r, hr, hrL⟩ := h p hIp
    exact hr (hLp (mem_colon.2 hrL))
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle hI
  exact ⟨n, smul_le.2 fun r hr ↦ mem_colon.1 (hn hr)⟩

/-- If the ideal spanned by `s` is finitely generated, some power of that ideal carries
`y` into `N` exactly when each element of `s` has a power carrying `y` into `N`. -/
theorem Submodule.exists_forall_mem_span_pow_smul_mem_iff (N : Submodule R M) (y : M)
    {s : Set R} (hs : (Ideal.span s).FG) :
    (∃ n : ℕ, ∀ r ∈ Ideal.span s ^ n, r • y ∈ N) ↔ ∀ g ∈ s, ∃ n : ℕ, g ^ n • y ∈ N := by
  constructor
  · rintro ⟨n, hn⟩ g hg
    exact ⟨n, hn _ (Ideal.pow_mem_pow (Ideal.subset_span hg) n)⟩
  · intro h
    have hle : Ideal.span s ≤ (N.colon {y}).radical := by
      refine Ideal.span_le.mpr fun g hg ↦ ?_
      obtain ⟨n, hn⟩ := h g hg
      exact Ideal.mem_radical_iff.mpr ⟨n, mem_colon_singleton.mpr hn⟩
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle hs
    exact ⟨n, fun _ hr ↦ mem_colon_singleton.mp (hn hr)⟩

namespace Ideal

/-- Pullback along a surjective ring homomorphism commutes with colon of ideals. -/
theorem comap_colon_of_surjective {R S F : Type*} [Semiring R] [Semiring S]
    [FunLike F R S] [RingHomClass F R S] {f : F} (hf : Function.Surjective f)
    (I J : Ideal S) :
    (I.colon (J : Set S)).comap (f : R →+* S) =
      (I.comap (f : R →+* S)).colon (J.comap (f : R →+* S) : Set R) := by
  ext x
  simp only [mem_comap, Submodule.mem_colon, smul_eq_mul, SetLike.mem_coe, RingHom.coe_coe]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa only [map_mul] using h (f y) hy
  · obtain ⟨z, rfl⟩ := hf y
    simpa only [map_mul] using h z hy

variable {R : Type*} [CommSemiring R] {I J : Ideal R} {f : R}

/-- An ideal is contained in a colon ideal exactly when its product with the denominator
is contained in the numerator. -/
theorem le_colon_iff {I J K : Ideal R} : I ≤ J.colon (K : Set R) ↔ I * K ≤ J := by
  constructor
  · intro h
    exact Ideal.mul_le.mpr fun a ha b hb ↦ Submodule.mem_colon.mp (h ha) b hb
  · intro h a ha
    exact Submodule.mem_colon.mpr fun b hb ↦ h (Ideal.mul_mem_mul ha hb)

/-- The intersection of an ideal `I` with the principal ideal `(f)` is `f` times the colon ideal
`(I : f)`. -/
theorem inf_span_singleton_eq_span_singleton_mul_colon (I : Ideal R) (f : R) :
    I ⊓ span {f} = span {f} * I.colon {f} := by
  ext x
  simp only [mem_inf, mem_span_singleton_mul, mem_span_singleton', Submodule.mem_colon_singleton,
    smul_eq_mul]
  constructor
  · rintro ⟨hx, a, rfl⟩
    exact ⟨a, hx, mul_comm f a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨mul_comm f a ▸ ha, a, mul_comm a f⟩

/-- Let `J` be an ideal of `A` contracted from its extension to an `A`-algebra `B`. An element that
becomes a unit in `B` can be cancelled from membership in `J`. -/
theorem mul_mem_iff_of_isUnit_algebraMap {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] {J : Ideal A} (hJ : (J.map (algebraMap A B)).comap (algebraMap A B) = J)
    {s a : A} (hs : IsUnit (algebraMap A B s)) : s * a ∈ J ↔ a ∈ J := by
  rw [← hJ, mem_comap, mem_comap, map_mul, unit_mul_mem_iff_mem _ hs]

/-- Let `J` be an ideal of `A` contracted from its extension to an `A`-algebra `B`. An element `s`
that becomes a unit in `B` can be cancelled from membership in `J` modulo a multiple of `s`. -/
theorem mul_mem_sup_span_mul_iff_of_isUnit_algebraMap {A B : Type*} [CommRing A] [CommSemiring B]
    [Algebra A B] {J : Ideal A} (hJ : (J.map (algebraMap A B)).comap (algebraMap A B) = J)
    {s a b : A} (hs : IsUnit (algebraMap A B s)) :
    s * a ∈ J ⊔ span {s * b} ↔ a ∈ J ⊔ span {b} := by
  simp only [Submodule.mem_sup, mem_span_singleton]
  constructor
  · rintro ⟨x, hx, _, ⟨t, rfl⟩, h⟩
    refine ⟨a - b * t, (mul_mem_iff_of_isUnit_algebraMap hJ hs).1 ?_, b * t, ⟨t, rfl⟩,
      sub_add_cancel _ _⟩
    rwa [mul_sub, ← mul_assoc, ← h, add_sub_cancel_right]
  · rintro ⟨x, hx, _, ⟨t, rfl⟩, rfl⟩
    exact ⟨s * x, J.mul_mem_left _ hx, s * b * t, ⟨t, rfl⟩, by ring⟩

/-- Let `J` be an ideal of `A` contracted from its extension to an `A`-algebra `B` in which `s`
becomes a unit, and let `W ⊆ J`. The elements of `J` that lie in `W` modulo `s` lie in `W` modulo
`s J`. -/
theorem inf_sup_span_singleton_of_isUnit_algebraMap {A B : Type*} [CommRing A] [CommSemiring B]
    [Algebra A B] {J W : Ideal A} (hJ : (J.map (algebraMap A B)).comap (algebraMap A B) = J)
    {s : A} (hs : IsUnit (algebraMap A B s)) (hW : W ≤ J) :
    J ⊓ (W ⊔ span {s}) = W ⊔ span {s} * J := by
  have hcolon : J.colon {s} = J := by
    ext a
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm,
      mul_mem_iff_of_isUnit_algebraMap hJ hs]
  rw [inf_comm, sup_inf_assoc_of_le _ hW, inf_comm, inf_span_singleton_eq_span_singleton_mul_colon,
    hcolon]

/-- **Colon ideals from intersections.** If `f` is regular and `I ∩ (f) = f · J`, then the colon
ideal `(I : f)` is `J`. -/
theorem colon_singleton_eq_of_inf_span_singleton_eq (hf : IsLeftRegular f)
    (h : I ⊓ span {f} = span {f} * J) : I.colon {f} = J := by
  rw [inf_span_singleton_eq_span_singleton_mul_colon, span_singleton_mul_eq_span_singleton_mul]
    at h
  refine le_antisymm (fun x hx ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨y, hy, hxy⟩ := h.1 x hx
    exact hf hxy ▸ hy
  · obtain ⟨x, hx, hxy⟩ := h.2 y hy
    exact hf hxy ▸ hx

/-- A regular principal factor cancels from the corresponding colon ideal. -/
theorem span_singleton_mul_colon_singleton (hf : IsLeftRegular f) (J : Ideal R) :
    (span {f} * J).colon {f} = J :=
  colon_singleton_eq_of_inf_span_singleton_eq hf (inf_eq_left.mpr mul_le_left)

/-- Dividing a principal product by its regular first factor leaves the second factor. -/
theorem span_mul_colon_singleton (hf : IsLeftRegular f) (g : R) :
    (span {f * g}).colon {f} = span {g} := by
  rw [← span_singleton_mul_span_singleton]
  exact span_singleton_mul_colon_singleton hf _

/-- **Extracting a power of a principal ideal.** If an ideal `I` does not lie in every power of
`(f)`, then `I = (f ^ k) · (I : f ^ k)` for some `k`, where the colon ideal `(I : f ^ k)` does not
lie in `(f)`. -/
theorem exists_eq_span_pow_mul_colon_not_le (h : ∃ n, ¬ I ≤ span {f ^ n}) :
    ∃ k, I = span {f ^ k} * I.colon {f ^ k} ∧ ¬ I.colon {f ^ k} ≤ span {f} := by
  classical
  have h' : ∃ k, ¬ I ≤ span {f ^ (k + 1)} := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, fun hle ↦ hn (hle.trans
      (span_singleton_le_span_singleton.2 (pow_dvd_pow f n.le_succ)))⟩
  have hIk : I ≤ span {f ^ Nat.find h'} := by
    rcases hk : Nat.find h' with _ | j
    · simp
    · exact not_not.1 (Nat.find_min h' (by omega))
  refine ⟨Nat.find h', ?_, fun hle ↦ Nat.find_spec h' fun x hx ↦ ?_⟩
  · rw [← inf_span_singleton_eq_span_singleton_mul_colon, inf_eq_left.2 hIk]
  · obtain ⟨a, rfl⟩ := mem_span_singleton'.1 (hIk hx)
    obtain ⟨d, rfl⟩ := mem_span_singleton'.1 (hle (Submodule.mem_colon_singleton.2 hx))
    exact mem_span_singleton'.2 ⟨d, by ring⟩

/-- Colon conditions compose: if `r I ⊆ J` and `s J ⊆ K`, then `(s r) I ⊆ K`. -/
theorem le_colon_singleton_mul {I J K : Ideal R} {r s : R} (hIJ : I ≤ J.colon {r})
    (hJK : J ≤ K.colon {s}) : I ≤ K.colon {s * r} := fun a ha ↦ by
  have h : a * r * s ∈ K := by simpa using hJK (by simpa using hIJ ha : a * r ∈ J)
  simpa [mul_comm s r, ← mul_assoc] using h

/-- For `x ∈ I` and `i ≤ j`, multiplication by `x ^ (j - i)` carries `I ^ i` into `I ^ j`. -/
theorem pow_le_colon_singleton_pow {x : R} (hx : x ∈ I) {i j : ℕ} (hij : i ≤ j) :
    I ^ i ≤ (I ^ j).colon {x ^ (j - i)} := fun a ha ↦ by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  simpa [Submodule.mem_colon_singleton, pow_add, mul_comm] using mul_mem_mul (pow_mem_pow hx k) ha

variable {ι : Type*}

/-- If `r` lies in the saturation of `I` by any ideal `J`, there is a common exponent `n`
such that `x ^ n * r ∈ I` for every `x ∈ J`. -/
theorem exists_pow_mul_mem_of_mem_iSup_colon_pow {I J : Ideal R} {r : R}
    (h : r ∈ ⨆ n : ℕ, I.colon (↑(J ^ n) : Set R)) :
    ∃ n : ℕ, ∀ x ∈ J, x ^ n * r ∈ I := by
  have hmono : Monotone (fun n : ℕ ↦ I.colon (↑(J ^ n) : Set R)) :=
    fun _ _ h ↦ Submodule.colon_mono le_rfl (pow_le_pow_right h)
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp h
  refine ⟨n, fun x hx ↦ ?_⟩
  rw [mul_comm]
  simpa only [smul_eq_mul] using Submodule.mem_colon.mp hn _ (pow_mem_pow hx n)

/-- If the family `x` spans a finitely generated ideal, `r` belongs to the saturation of `I`
by that ideal exactly when
for each `i` some power of `x i` multiplies `r` into `I`. The exponent may depend on `i`. -/
theorem mem_iSup_colon_pow_span_range_iff_forall_exists
    (I : Ideal R) (x : ι → R) (r : R) (hx : (span (Set.range x)).FG) :
    r ∈ ⨆ n : ℕ, I.colon (↑(span (Set.range x) ^ n) : Set R) ↔
      ∀ i, ∃ n : ℕ, x i ^ n * r ∈ I := by
  constructor
  · intro h i
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_iSup_colon_pow h
    exact ⟨n, hn (x i) mem_span_range_self⟩
  · intro hpow
    obtain ⟨m, hm⟩ :=
      (Submodule.exists_forall_mem_span_pow_smul_mem_iff I r hx).mpr
        (by simpa only [Set.forall_mem_range, smul_eq_mul] using hpow)
    refine Submodule.mem_iSup_of_mem m (Submodule.mem_colon.mpr fun s hs ↦ ?_)
    simpa only [smul_eq_mul, mul_comm r] using hm s hs

/-- If the family `x` spans a finitely generated ideal, `r` belongs to the saturation of `I`
by that ideal exactly when
there is a common exponent `n` such that `x i ^ n * r ∈ I` for every `i`. -/
theorem mem_iSup_colon_pow_span_range_iff
    (I : Ideal R) (x : ι → R) (r : R) (hx : (span (Set.range x)).FG) :
    r ∈ ⨆ n : ℕ, I.colon (↑(span (Set.range x) ^ n) : Set R) ↔
      ∃ n : ℕ, ∀ i, x i ^ n * r ∈ I := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_iSup_colon_pow h
    exact ⟨n, fun i ↦ hn (x i) mem_span_range_self⟩
  · rintro ⟨n, hn⟩
    exact (I.mem_iSup_colon_pow_span_range_iff_forall_exists x r hx).mpr fun i ↦ ⟨n, hn i⟩

end Ideal
