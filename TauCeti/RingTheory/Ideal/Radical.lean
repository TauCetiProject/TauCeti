/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Radicals of finitely generated subideals and principal ideals

The radical of an ideal `I` of a commutative semiring is the directed supremum of the radicals of
the finitely generated ideals contained in `I`: if `x ^ n ∈ I` then `x` already lies in the
radical of the principal ideal `(x ^ n) ≤ I`. In particular a radical ideal is the directed
supremum of the radicals of its finitely generated subideals. This reduces statements about
quotients by radical ideals that pass to directed unions to the radicals of finitely generated
ideals, for instance the vanishing of `Tor` of radical quotients of perfect rings.

For a principal ideal `I` containing a squarefree element `s`, its principal generator is
squarefree (`Ideal.squarefree_generator`), and in a decomposition monoid `I` is radical
(`Ideal.isRadical_of_mem_squarefree`), yielding kernel radicality and power-vanishing for any ring
homomorphism with principal kernel. In a domain, the ideal of a product `p * q` of two
non-associated primes is radical (`Ideal.isRadical_span_singleton_mul`), with no decomposition
hypothesis.

## Main results

* `Ideal.le_nilradical_of_isNilpotent`: a nilpotent ideal is contained in the nilradical.
* `Ideal.directed_radical_fg`: the radicals of the finitely generated subideals of `I` form a
  directed family.
* `Ideal.iSup_radical_fg`: their supremum is the radical of `I`.
* `Ideal.sup_eq_top_iff_of_le_radical` and `Ideal.sup_span_singleton_eq_top_iff_of_mem_radical`:
  taking the supremum with an ideal contained in `I.radical` (or adjoining an element of
  `I.radical`) does not change whether `I` is the unit ideal.
* `Ideal.map_mem_radical_span_singleton` and `Ideal.radical_span_pair_map_eq_of_radical_eq`: a
  monoid homomorphism `t : R →* S` carries the radical of `(b)` into the radical of `(t b)`, and the
  radical of `(x, t a)` depends only on `x` and the radical of `(a)`.
* `Ideal.squarefree_generator` and `Ideal.isRadical_of_mem_squarefree`: a principal ideal
  containing a squarefree element has squarefree generator and (in a decomposition monoid) is
  radical.
* `Ideal.isRadical_span_singleton_mul`: in a domain, the ideal of a product of two non-associated
  primes is radical.
* `Ideal.IsRadical.exists_notMem_algebraMap_mul_mem_iff`: membership in a radical ideal of an
  `R`-algebra after localization at a prime `p` of `R` is tested on the primes contracting into `p`.
* `Ideal.sup_span_singleton_pow_eq_top_of_forall_prime`: if `x, y` are coprime and every prime
  containing `L` contains `x`, then `L ⊔ (y ^ k) = ⊤`.
* `RingHom.squarefree_generator_ker`, `RingHom.isRadical_ker_of_map_squarefree_eq_zero`, and
  `RingHom.map_eq_zero_of_map_pow_eq_zero_of_squarefree`: kernel radicality and power-vanishing
  for ring homomorphisms with principal kernel.
-/

public section

namespace Ideal

variable {R : Type*} [CommSemiring R]

/-- A nilpotent ideal is contained in the nilradical. -/
theorem le_nilradical_of_isNilpotent {I : Ideal R} (hI : IsNilpotent I) : I ≤ nilradical R := by
  obtain ⟨n, hn⟩ := hI
  exact fun _ hx ↦ mem_nilradical.mpr ⟨n, by simpa [hn] using Ideal.pow_mem_pow hx n⟩

/-- The radicals of the finitely generated subideals of an ideal `I` form a directed family. -/
theorem directed_radical_fg (I : Ideal R) :
    Directed (· ≤ ·) fun N : {N : Ideal R // N.FG ∧ N ≤ I} ↦ N.val.radical := fun N₁ N₂ ↦
  ⟨⟨N₁.val ⊔ N₂.val, Submodule.FG.sup N₁.property.1 N₂.property.1,
      sup_le N₁.property.2 N₂.property.2⟩,
    radical_mono le_sup_left, radical_mono le_sup_right⟩

/-- The radical of an ideal `I` is the supremum of the radicals of the finitely generated ideals
contained in `I`. -/
theorem iSup_radical_fg (I : Ideal R) :
    ⨆ N : {N : Ideal R // N.FG ∧ N ≤ I}, N.val.radical = I.radical := by
  refine le_antisymm (iSup_le fun N ↦ radical_mono N.property.2) fun x ⟨n, hx⟩ ↦ ?_
  refine Submodule.mem_iSup_of_mem (⟨span {x ^ n}, Submodule.fg_span_singleton _,
    (span_singleton_le_iff_mem I).2 hx⟩ : {N : Ideal R // N.FG ∧ N ≤ I}) ⟨n, ?_⟩
  exact mem_span_singleton_self _

/-- Taking the supremum with an ideal contained in `I.radical` does not change whether `I` is the
unit ideal. -/
theorem sup_eq_top_iff_of_le_radical {I J : Ideal R} (hJ : J ≤ I.radical) :
    I ⊔ J = ⊤ ↔ I = ⊤ :=
  ⟨fun h ↦ radical_eq_top.mp (top_le_iff.mp (h.symm.trans_le (sup_le le_radical hJ))),
    fun h ↦ by rw [h, top_sup_eq]⟩

/-- Adjoining an element of `I.radical` does not change whether `I` is the unit ideal. -/
theorem sup_span_singleton_eq_top_iff_of_mem_radical {I : Ideal R} {x : R} (hx : x ∈ I.radical) :
    I ⊔ span {x} = ⊤ ↔ I = ⊤ :=
  sup_eq_top_iff_of_le_radical ((span_singleton_le_iff_mem _).mpr hx)

section MonoidHom

variable {S : Type*} [CommSemiring S] {a b : R}

/-- A monoid homomorphism `t : R →* S` carries the radical of `(b)` into the radical of `(t b)`:
`b ∣ a ^ n` gives `t b ∣ t a ^ n`. No compatibility of `t` with addition is needed. -/
theorem map_mem_radical_span_singleton (t : R →* S) (h : a ∈ (span {b}).radical) :
    t a ∈ (span {t b}).radical := by
  obtain ⟨n, hn⟩ := h
  rw [mem_span_singleton] at hn
  exact ⟨n, mem_span_singleton.mpr (map_pow t a n ▸ map_dvd t hn)⟩

/-- Let `t : R →* S` be a monoid homomorphism and `x : S`. If `a` and `b` generate ideals of `R`
with the same radical, then `(x, t a)` and `(x, t b)` have the same radical in `S`. -/
theorem radical_span_pair_map_eq_of_radical_eq (t : R →* S) (x : S)
    (h : (span {a}).radical = (span {b}).radical) :
    (span {x, t a}).radical = (span {x, t b}).radical := by
  have key : (span {t a}).radical = (span {t b}).radical := by
    simp only [le_antisymm_iff, radical_le_radical_iff, span_singleton_le_iff_mem]
    exact ⟨map_mem_radical_span_singleton t (h.le (le_radical (mem_span_singleton_self a))),
      map_mem_radical_span_singleton t (h.ge (le_radical (mem_span_singleton_self b)))⟩
  rw [span_insert, span_insert, radical_sup, key, ← radical_sup]

end MonoidHom

/-- If a principal ideal `I` of a commutative semiring contains a squarefree element `s`, then
its principal generator is squarefree. -/
theorem squarefree_generator (I : Ideal R) [I.IsPrincipal] {s : R} (hs : Squarefree s)
    (hsI : s ∈ I) : Squarefree (Submodule.IsPrincipal.generator I) :=
  hs.squarefree_of_dvd ((Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hsI)

/-- If a principal ideal `I` of a commutative semiring with a decomposition monoid structure
contains a squarefree element `s`, then `I` is a radical ideal. -/
theorem isRadical_of_mem_squarefree [DecompositionMonoid R] (I : Ideal R) [I.IsPrincipal]
    {s : R} (hs : Squarefree s) (hsI : s ∈ I) : I.IsRadical := by
  simpa only [span_singleton_generator] using
    isRadical_iff_span_singleton.mp (I.squarefree_generator hs hsI).isRadical

/-- In a domain, the ideal of a product `p * q` of two non-associated prime elements is
radical. -/
theorem isRadical_span_singleton_mul [IsDomain R] {p q : R} (hp : Prime p) (hq : Prime q)
    (hpq : ¬Associated p q) : (span {p * q}).IsRadical := by
  rintro x ⟨n, hn⟩
  rw [mem_span_singleton] at hn ⊢
  obtain ⟨y, rfl⟩ := hp.dvd_of_dvd_pow ((dvd_mul_right p q).trans hn)
  refine mul_dvd_mul_left p <| (hq.dvd_or_dvd (hq.dvd_of_dvd_pow
    ((dvd_mul_left q p).trans hn))).resolve_left fun h ↦ hpq (hq.associated_of_dvd hp h).symm

/-- Let `J` be a radical ideal of an `R`-algebra `S` and `p` a prime of `R`. An element `y` of `S`
lies in `J` after localization at `p`, that is, some multiple of `y` by an element outside `p` lies
in `J`, if and only if `y` lies in every prime containing `J` whose contraction is contained in
`p`. -/
theorem IsRadical.exists_notMem_algebraMap_mul_mem_iff {S : Type*} [CommSemiring S] [Algebra R S]
    {J : Ideal S} (hJ : J.IsRadical) {p : Ideal R} [p.IsPrime] {y : S} :
    (∃ t ∉ p, algebraMap R S t * y ∈ J) ↔
      ∀ Q : Ideal S, Q.IsPrime → J ≤ Q → Q.comap (algebraMap R S) ≤ p → y ∈ Q := by
  refine ⟨fun ⟨t, ht, hty⟩ Q hQ hJQ hQp ↦
    (hQ.mem_or_mem (hJQ hty)).resolve_left fun h ↦ ht (hQp h), fun h ↦ ?_⟩
  by_contra! hcon
  -- Otherwise some prime over `J` avoids the powers of `y` and the image of the complement of `p`.
  let M := p.primeCompl.map (algebraMap R S) ⊔ Submonoid.powers y
  obtain ⟨Q, hQ, hJQ, hQM⟩ := J.exists_le_prime_disjoint M <| Set.disjoint_left.2 fun z hz hzM ↦ by
    obtain ⟨_, ⟨t, ht, rfl⟩, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hzM
    refine hcon t ht (hJ ⟨n + 1, ?_⟩)
    convert J.mul_mem_left (algebraMap R S t ^ n * y) hz using 1
    ring
  refine Set.disjoint_left.1 hQM (h Q hQ hJQ fun r hr ↦ ?_)
    (Submonoid.mem_sup_right (Submonoid.mem_powers y))
  by_contra hrp
  exact Set.disjoint_left.1 hQM hr (Submonoid.mem_sup_left ⟨r, hrp, rfl⟩)

/-- If `x` and `y` are coprime and every prime containing `L` contains `x`, then `L` is comaximal
with every power of `y`. -/
theorem sup_span_singleton_pow_eq_top_of_forall_prime {L : Ideal R} {x y : R} (hxy : IsCoprime x y)
    (hs : ∀ P : Ideal R, P.IsPrime → L ≤ P → x ∈ P) (k : ℕ) : L ⊔ span {y ^ k} = ⊤ :=
  (coprime_of_no_prime_ge fun P hLP hp hP ↦ by
    have := hP
    exact hP.notMem_of_isCoprime_of_mem hxy (hs P hP hLP)
      (hP.mem_of_pow_mem _ ((span_singleton_le_iff_mem P).mp hp))).sup_eq

end Ideal

namespace RingHom

variable {R A : Type*} [CommSemiring R] [Semiring A] (φ : R →+* A) [(RingHom.ker φ).IsPrincipal]

/-- If a ring homomorphism `φ : R →+* A` with principal kernel vanishes on a squarefree element
`s`, then the principal generator of `RingHom.ker φ` is squarefree. -/
theorem squarefree_generator_ker {s : R} (hs : Squarefree s) (hφs : φ s = 0) :
    Squarefree (Submodule.IsPrincipal.generator (RingHom.ker φ)) :=
  (RingHom.ker φ).squarefree_generator hs (RingHom.mem_ker.mpr hφs)

/-- If a ring homomorphism `φ : R →+* A` from a commutative decomposition monoid has principal
kernel and vanishes on a squarefree element `s`, then `RingHom.ker φ` is a radical ideal. -/
theorem isRadical_ker_of_map_squarefree_eq_zero [DecompositionMonoid R] {s : R}
    (hs : Squarefree s) (hφs : φ s = 0) : (RingHom.ker φ).IsRadical :=
  (RingHom.ker φ).isRadical_of_mem_squarefree hs (RingHom.mem_ker.mpr hφs)

/-- If a ring homomorphism `φ : R →+* A` from a commutative decomposition monoid has principal
kernel and vanishes on a squarefree element `s`, then `φ (r ^ n) = 0` implies `φ r = 0`. -/
theorem map_eq_zero_of_map_pow_eq_zero_of_squarefree [DecompositionMonoid R] {s r : R} {n : ℕ}
    (hs : Squarefree s) (hφs : φ s = 0) (hr : φ (r ^ n) = 0) : φ r = 0 := by
  have hrad := φ.isRadical_ker_of_map_squarefree_eq_zero hs hφs
  have hmem : r ∈ (RingHom.ker φ).radical := Ideal.mem_radical_iff.mpr ⟨n, RingHom.mem_ker.mpr hr⟩
  rw [hrad.radical] at hmem
  exact RingHom.mem_ker.mp hmem

end RingHom

end
