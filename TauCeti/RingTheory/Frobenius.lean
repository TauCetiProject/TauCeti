/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Frobenius

import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.PrimesOver.Transport
import TauCeti.RingTheory.Invariant.Basic

/-!
# Frobenius elements for a group acting on a ring extension

This file supplements Mathlib's `IsArithFrobAt` API with facts about a monoid or group acting on
a commutative ring extension `S/R`. All of them are stated at ring level, so they are available
independently of any number-field or Legendre-symbol specialization.

Several are properties of a single Frobenius element. The defining congruence has `#(R ⧸ Q ∩ R)` as
its exponent, so it makes that residue ring finite and therefore forces `Q ≠ ⊥` over an infinite
base. Iterating it `n` times replaces the exponent by its `n`-th power, which is what a Frobenius
over an intermediate ring of residue degree `n` is required to satisfy. Multiplying a Frobenius
by an element of the inertia subgroup, which acts trivially on `S ⧸ Q`, gives another Frobenius.
At a prime `Q` whose residue ring is infinite, the inverse of a Frobenius element is never itself
a Frobenius element at `Q`: otherwise every element of the domain `S ⧸ Q` would be a root of the
nonzero polynomial `X ^ (q²) - X`.

For an ideal `p` of `R`, an element `σ` of the acting group cuts out the set of primes of `S` above
`p` that admit `σ` as an arithmetic Frobenius. These sets need not be disjoint: at a ramified prime
several elements are a Frobenius at once, so this is a family of fibers rather than a partition.
Disjointness at a prime `Q` is what `IsArithFrobAt.eq_of_isUnramifiedAt` below supplies, under
hypotheses of its own: a faithful action, `S` Noetherian, `Q.primeCompl ≤ S⁰`, and
`Algebra.IsUnramifiedAt R Q`. Exhaustion of the primes above `p` needs a Frobenius to exist at
each of them, which again carries hypotheses of its own, such as those of
`IsArithFrobAt.exists_of_isInvariant`.

## Main results

* `IsArithFrobAt.eq_of_isUnramifiedAt` — a Frobenius element is unique for a faithful action at an
  unramified prime of a Noetherian ring whose prime complement consists of non-zero-divisors.
* `IsArithFrobAt.ne_bot` — a prime carrying a Frobenius element over an infinite base ring is
  nonzero.
* `IsArithFrobAt.mk_pow_smul` — the `n`-th power of a Frobenius element acts on the residue ring
  by the `q ^ n`-th power map.
* `AlgHom.IsArithFrobAt.mk_pow_apply` — the same for the `n`-th iterate of an arithmetic
  Frobenius `φ : S →ₐ[R] S`.
* `AlgHom.IsArithFrobAt.map_ringEquiv` — an arithmetic Frobenius travels along a commuting square
  of ring isomorphisms `R ≃+* R'` and `S ≃+* S'`.
* `IsArithFrobAt.sub_smul_mem` — an element congruent modulo `Q` to an element of the base is
  congruent to its image under a Frobenius element.
* `IsArithFrobAt.mul_of_mem_inertia` — a Frobenius element times an element of the inertia
  subgroup is again a Frobenius element.
* `IsArithFrobAt.iff_mul_inv_mem_inertia` — given one Frobenius element at `Q`, the Frobenius
  elements at `Q` are exactly one coset of the inertia subgroup.
* `IsArithFrobAt.quotientMk_eq_iff` — the same in the quotient of a subgroup by its inertia
  elements.
* `IsArithFrobAt.not_inv` — at a prime with infinite residue ring, the inverse of a Frobenius
  element is not a Frobenius element.
* `IsArithFrobAt.mem_stabilizer_of_isIntegral` — when `S` is an integral extension of `R` that is a
  domain, a Frobenius element at any ideal `Q` stabilizes `Q`.
* `IsArithFrobAt.mul_zpow_smul_eq_ite` — for an arithmetic Frobenius `σ` at `Q` and a
  conjugation `c` whose square fixes `Q`, commuting with `σ` at `Q` suffices for even powers
  of `c * σ` to return `Q` and odd powers to return `c • Q`, which may equal `Q`. This
  specializes `MulAction.mul_zpow_smul_eq_ite_of_smul_eq` using Mathlib's
  `IsArithFrobAt.mem_stabilizer`.
* `Ideal.mem_stabilizer_of_forall_smul_sub_pow_mem` — an element raising every element to the
  `q`-th power modulo a prime ideal stabilizes it, with no integrality hypothesis.
* `IsArithFrobAt.of_le` — a Frobenius element at `Q` is one at any larger ideal with the same
  contraction to the base.
* `IsArithFrobAt.mul_inv_pow_mem_inertia_comap` — under a change of the base ring that raises the
  residue cardinality to its `f`-th power, a Frobenius element restricts to the `f`-th power of a
  Frobenius element, up to inertia.
* `Ideal.exists_isArithFrobAt_smul` — translating a member of the fiber of `σ` by `c` gives a
  member of the fiber of `c * σ * c⁻¹`.
* `Ideal.nonempty_frobenius_fiber_equiv_of_isConj` — conjugate elements have equipotent fibers
  above a fixed ideal of the base, as a bijection between them.
* `Ideal.frobenius_fiber_card_eq_of_isConj` — the `Nat.card` form of that equipotence.

The equipotence is the "distributed evenly" step of Chebotarev's density theorem: where the fibers
do partition the primes above `p`, it is what lets a count over a whole conjugacy class be
recovered from the count at a single representative. Because `S` is an arbitrary commutative ring
the fibers may be infinite, and `Nat.card` is `0` on an infinite type; the bijection is therefore
the primary statement and the `Nat.card` identity is derived from it.

## Implementation notes

The bijection realizing the equipotence is not conjugation itself but the pointwise action
`P ↦ c • P` of a witnessing element `c`; Mathlib's `IsArithFrobAt.conj` is what transports the
Frobenius condition along it, sending a Frobenius `σ` at `P` to the Frobenius `c * σ * c⁻¹` at
`c • P`.

The source states the equipotence for the rings of integers of a Galois extension of number
fields and under an unramifiedness hypothesis on `p` that it never uses. Both restrictions are
dropped here: the transport argument uses only the generic Frobenius group-action API, and it is
available at every prime.

## References

* Sharifi, *Algebraic Number Theory*, Theorem 7.2.2 (p. 143).
* Stevenhagen–Lenstra, *Chebotarëv and his density theorem*, Appendix.
* Birkbeck–Brasca, [chebotarev-density](https://github.com/CBirkbeck/chebotarev-density)
  (Apache-2.0), commit `8575c9df1ae0a61120ab5c964c7911414254bec7`, file
  `CebotarevDensity/FixedFieldDensity.lean`, declaration `frobeniusFibre_card_eq_of_isConj`
  (source line 54). The transport argument of `nonempty_frobenius_fiber_equiv_of_isConj` below,
  and the statement of the `frobenius_fiber_card_eq_of_isConj` derived from it, are adapted from
  that declaration; the source states only the `Nat.card` form.
* The signed Frobenius convention is that of `New.Data.IsMarked.exists_frobeniusCycle` in
  `grh/src/New/UpperBound/Divisibility/MarkOperator.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
  (revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open nonZeroDivisors

open scoped Pointwise

/-- **A Frobenius travels along a commuting square of ring isomorphisms.** Let `i : R ≃+* R'` and
`j : S ≃+* S'` commute with the structure maps, and let `j` intertwine `φ : S →ₐ[R] S` with
`φ' : S' →ₐ[R'] S'`. If `φ` is an arithmetic Frobenius at an ideal `Q` of `S`, then `φ'` is one at
the image of `Q`. The residue rings of the two contractions are identified by `i`, so the two
Frobenius exponents agree. -/
theorem AlgHom.IsArithFrobAt.map_ringEquiv {R S R' S' : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing R'] [CommRing S'] [Algebra R' S'] {φ : S →ₐ[R] S} {φ' : S' →ₐ[R'] S'}
    {Q : Ideal S} (H : φ.IsArithFrobAt Q) (i : R ≃+* R') (j : S ≃+* S')
    (h : (algebraMap R' S').comp (i : R →+* R') = (j : S →+* S').comp (algebraMap R S))
    (hj : Function.Semiconj j φ φ') : φ'.IsArithFrobAt (Q.map (j : S →+* S')) := by
  have hcard : Nat.card (R' ⧸ (Q.map (j : S →+* S')).under R') = Nat.card (R ⧸ Q.under R) := by
    rw [← ((Q.liesOver_map_ringEquiv_iff _ i j h).mpr (Ideal.over_under Q)).over]
    exact (Nat.card_congr (Ideal.quotientEquiv _ _ i rfl).toEquiv).symm
  intro y
  obtain ⟨x, rfl⟩ := j.surjective y
  rw [hcard, ← hj x, ← map_pow, ← map_sub]
  exact Ideal.mem_map_of_mem (j : S →+* S') (H x)

namespace IsArithFrobAt

/-- Let `σ` be an arithmetic Frobenius at `Q` and let `c ^ 2` fix `Q`. If `c` and `σ` commute
at `Q`, the even powers of `c * σ` fix `Q`, and the odd powers send it to `c • Q`, which may
equal `Q`. -/
theorem mul_zpow_smul_eq_ite {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Group G] [MulSemiringAction G S] [SMulCommClass G R S] {Q : Ideal S} [Q.IsPrime]
    {σ c : G} (hσ : IsArithFrobAt R σ Q) (hcσ : (σ * c) • Q = (c * σ) • Q)
    (hc : c ^ 2 • Q = Q) (n : ℤ) :
    (c * σ) ^ n • Q = if Even n then Q else c • Q := by
  have hfix : σ • Q = Q := MulAction.mem_stabilizer_iff.mp hσ.mem_stabilizer
  have hconj : σ • (c • Q) = c • Q := by simpa only [mul_smul, hfix] using hcσ
  exact MulAction.mul_zpow_smul_eq_ite_of_smul_eq hfix hconj hc n

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Monoid G]
  [MulSemiringAction G S] [SMulCommClass G R S] {Q : Ideal S} {σ : G}

/-- Suppose `S` is Noetherian and `Q` is a prime of `S` containing all zero-divisors. If the
action of `G` on `S` is faithful and the extension is unramified at `Q`, then a Frobenius element
of `G` at `Q` is unique. -/
theorem eq_of_isUnramifiedAt [FaithfulSMul G S] [Q.IsPrime] (hQ : Q.primeCompl ≤ S⁰)
    [Algebra.IsUnramifiedAt R Q] [IsNoetherianRing S]
    {τ : G} (hσ : IsArithFrobAt R σ Q) (hτ : IsArithFrobAt R τ Q) : σ = τ :=
  MulSemiringAction.toAlgHom_injective R S (AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ hτ hQ)

/-- **A prime carrying an arithmetic Frobenius over an infinite base is nonzero.** The defining
congruence has the cardinality of `R ⧸ Q ∩ R` as its exponent, so it forces that residue ring to
be finite; over an infinite `R` this rules out `Q = ⊥`. -/
theorem ne_bot [FaithfulSMul R S] [Infinite R] (H : IsArithFrobAt R σ Q) : Q ≠ ⊥ := by
  rintro rfl
  have := H.finite_quotient
  rw [Ideal.under_bot] at this
  exact not_finite_iff_infinite.mpr ‹_› (Finite.of_equiv _ (RingEquiv.quotientBot R).toEquiv)

/-- **Powers of an arithmetic Frobenius raise the exponent.** If `σ` is an arithmetic Frobenius at
`Q`, then `σ ^ n` acts on the residue ring `S ⧸ Q` as the `q ^ n`-th power map, where
`q = #(R ⧸ Q ∩ R)`.

This is the congruence a tower formula rests on: over an intermediate ring whose prime below `Q`
has residue ring of cardinality `q ^ n`, the `n`-th power of a Frobenius over the base satisfies
the defining congruence of a Frobenius over that intermediate ring. -/
theorem mk_pow_smul (H : IsArithFrobAt R σ Q) (n : ℕ) (x : S) :
    Ideal.Quotient.mk Q ((σ ^ n) • x) =
      Ideal.Quotient.mk Q x ^ Nat.card (R ⧸ Q.under R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, pow_succ, pow_mul, ← ih]
    exact H.mk_apply _

/-- The `n`-th iterate of an arithmetic Frobenius `φ : S →ₐ[R] S` at `Q` acts on `S ⧸ Q` as the
`q ^ n`-th power map, where `q = #(R ⧸ Q ∩ R)`. This is the `AlgHom` form of `mk_pow_smul`. -/
theorem _root_.AlgHom.IsArithFrobAt.mk_pow_apply {φ : S →ₐ[R] S} (H : φ.IsArithFrobAt Q) (n : ℕ)
    (x : S) :
    Ideal.Quotient.mk Q ((φ ^ n) x) = Ideal.Quotient.mk Q x ^ Nat.card (R ⧸ Q.under R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgHom.mul_apply, H.mk_apply, ih, ← pow_mul, pow_succ]

/-- An element of `S` congruent modulo `Q` to an element of `R` is congruent modulo `Q` to its
image under an arithmetic Frobenius at `Q`. -/
theorem sub_smul_mem (H : IsArithFrobAt R σ Q) {r : R} {b : S} (h : algebraMap R S r - b ∈ Q) :
    b - σ • b ∈ Q := by
  have hσ : MulSemiringAction.toAlgHom R S σ (algebraMap R S r - b) ∈ Q := H.le_comap h
  rw [map_sub, AlgHom.commutes, MulSemiringAction.toAlgHom_apply] at hσ
  simpa only [sub_sub_sub_cancel_left] using Q.sub_mem hσ h

/-- **A Frobenius times an inertia element is a Frobenius.** If `σ` is an arithmetic Frobenius at
an ideal `Q` and `τ` lies in the inertia subgroup of `Q`, then `σ * τ` is again an arithmetic
Frobenius at `Q`: `τ` acts trivially on `S ⧸ Q`. Together with Mathlib's
`IsArithFrobAt.mul_inv_mem_inertia`, this says that the Frobenius elements at `Q` form one coset
of the inertia subgroup. -/
theorem mul_of_mem_inertia {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
    {σ τ : G} (H : IsArithFrobAt R σ Q) (hτ : τ ∈ Q.inertia G) : IsArithFrobAt R (σ * τ) Q := by
  intro x
  -- `σ` maps `Q` into itself, so it carries `τ • x - x ∈ Q` into `Q`
  have hστ : σ • (τ • x - x) ∈ Q := H.le_comap (Ideal.mem_inertia.mp hτ x)
  simpa [mul_smul, smul_sub] using Q.add_mem hστ (H x)

/-- A Frobenius element at `Q` is a Frobenius element at any larger ideal `P` with the same
contraction to `R`. -/
theorem of_le {P : Ideal S} (H : IsArithFrobAt R σ Q) (hQP : Q ≤ P)
    (h : P.under R = Q.under R) : IsArithFrobAt R σ P := fun x ↦ by
  rw [h]
  exact hQP (H x)

/-- **The Frobenius elements at `Q` form one coset of the inertia subgroup.** Given one arithmetic
Frobenius `σ` at `Q`, an element `τ` is an arithmetic Frobenius at `Q` exactly when
`τ σ⁻¹ ∈ I_Q`. -/
theorem iff_mul_inv_mem_inertia {G : Type*} [Group G] [MulSemiringAction G S]
    [SMulCommClass G R S] {σ τ : G} (hσ : IsArithFrobAt R σ Q) :
    IsArithFrobAt R τ Q ↔ τ * σ⁻¹ ∈ Q.inertia G := by
  refine ⟨fun hτ ↦ hτ.mul_inv_mem_inertia hσ, fun h x ↦ ?_⟩
  have := Q.add_mem (Ideal.mem_inertia.mp h (σ • x)) (hσ x)
  simpa [mul_smul] using this

/-- **The Frobenius elements at `Q` in `D` form one class modulo inertia.** Let `D` be a subgroup in
which the elements of the inertia subgroup form a normal subgroup, for example the stabilizer of
`Q`. Given one arithmetic Frobenius `σ ∈ D` at `Q`, an element of `D` has the class of `σ` exactly
when it is an arithmetic Frobenius at `Q`. -/
theorem quotientMk_eq_iff {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
    {D : Subgroup G} [((Q.inertia G).subgroupOf D).Normal] {σ τ : D}
    (hσ : IsArithFrobAt R (σ : G) Q) :
    (τ : D ⧸ (Q.inertia G).subgroupOf D) = σ ↔ IsArithFrobAt R (τ : G) Q := by
  rw [iff_mul_inv_mem_inertia hσ, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv,
    Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]

/-- **Change of base for a Frobenius element, modulo inertia.** Let `j : S → S'` be a ring
homomorphism, let `Q'` be an ideal of `S'` and let `g ∈ G` act on `S` as `τ` acts on `S'`, that is
`j (g • x) = τ • j x`. Let `τ` be an arithmetic Frobenius at `Q'` over `R'` and `σ ∈ G` one at the
contraction `j⁻¹(Q')` over `R`. If the residue ring of `R'` below `Q'` has `q ^ f` elements, where
`q` is the number of elements of the residue ring of `R` below `j⁻¹(Q')`, then `g` is `σ ^ f` up to
an element of the inertia group of `j⁻¹(Q')`.

The usual case is a tower of Galois extensions, where `g` is the restriction of `τ` and `f` is the
residue degree of the larger base over the smaller one. -/
theorem mul_inv_pow_mem_inertia_comap {R S G R' S' G' : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Group G] [MulSemiringAction G S] [SMulCommClass G R S] [CommRing R']
    [CommRing S'] [Algebra R' S'] [Monoid G'] [MulSemiringAction G' S'] [SMulCommClass G' R' S']
    {j : S →+* S'} {Q' : Ideal S'} {σ g : G} {τ : G'} (hσ : IsArithFrobAt R σ (Q'.comap j))
    (hτ : IsArithFrobAt R' τ Q') (hg : ∀ x, j (g • x) = τ • j x) {f : ℕ}
    (hf : Nat.card (R' ⧸ Q'.under R') = Nat.card (R ⧸ (Q'.comap j).under R) ^ f) :
    g * (σ ^ f)⁻¹ ∈ (Q'.comap j).inertia G := by
  rw [Ideal.mem_inertia]
  intro x
  -- Both `g` and `σ ^ f` act on the residues modulo `j⁻¹(Q')` by `y ↦ y ^ (q ^ f)`.
  have hres (y : S) : Ideal.Quotient.mk (Q'.comap j) (g • y) =
      Ideal.Quotient.mk (Q'.comap j) ((σ ^ f) • y) := by
    rw [hσ.mk_pow_smul, ← hf, ← map_pow, Ideal.Quotient.eq, Ideal.mem_comap, map_sub, map_pow, hg]
    exact hτ (j y)
  rw [← Ideal.Quotient.eq, mul_smul, hres, smul_inv_smul]

/-- **The inverse of an arithmetic Frobenius is not an arithmetic Frobenius** at a prime `Q`
whose residue ring `S ⧸ Q` is infinite. -/
theorem not_inv {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S] {σ : G}
    [Q.IsPrime] [Infinite (S ⧸ Q)] (hσ : IsArithFrobAt R σ Q) : ¬IsArithFrobAt R σ⁻¹ Q := by
  intro hσ'
  set q := Nat.card (R ⧸ Q.under R)
  -- In `S ⧸ Q`, both `σ` and `σ⁻¹` act as `x ↦ x ^ q`, so `x = (σ⁻¹ x) ^ q = x ^ (q * q)`.
  have hpow (z : S ⧸ Q) : z ^ (q * q) = z := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [pow_mul]
    have h₁ := hσ'.mk_apply x
    have h₂ := hσ.mk_apply (σ⁻¹ • x)
    simp only [MulSemiringAction.toAlgHom_apply, smul_inv_smul] at h₁ h₂
    rw [← h₁, ← h₂]
  -- `q ≠ 1`, since `Q ∩ R` is a proper ideal, and `q ≠ 0`, so `2 ≤ q * q`.
  have hq1 : q ≠ 1 := by
    intro h
    have : Subsingleton (R ⧸ Q.under R) := (Nat.card_eq_one_iff_unique.mp h).1
    exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.Quotient.subsingleton_iff.mp this)
  have hge : 2 ≤ q * q := by
    have := hσ.card_pos
    have hq : 2 ≤ q := by omega
    nlinarith
  -- The roots of the nonzero polynomial `X ^ (q * q) - X` form a finite set.
  have hfin := Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_X_ne_zero (R := S ⧸ Q) (n := q * q) hge)
  refine Set.infinite_univ (hfin.subset fun z _ ↦ ?_)
  simp [Polynomial.IsRoot, hpow z]

/-- **An arithmetic Frobenius stabilizes its ideal**, for an integral extension `S` of `R` that is a
domain, without assuming the ideal prime. -/
theorem mem_stabilizer_of_isIntegral {G : Type*} [Group G] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsDomain S] [Algebra.IsIntegral R S] {σ : G}
    (h : IsArithFrobAt R σ Q) : σ ∈ MulAction.stabilizer G Q := by
  have hle (n : ℕ) : ∀ y ∈ Q, (σ ^ n) • y ∈ Q := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      rw [pow_succ, mul_smul]
      exact ih _ (h.le_comap hy)
  -- The Frobenius congruence gives `σ • Q ≤ Q`; the reverse inclusion holds because every element
  -- has a finite `σ`-orbit.
  rw [MulAction.mem_stabilizer_iff]
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [Ideal.pointwise_smul_def, Ideal.map_le_iff_le_comap]
    exact h.le_comap
  · obtain ⟨n, hn⟩ := TauCeti.MulSemiringAction.exists_pow_succ_smul_eq_of_isIntegral R σ x
    rw [← hn, pow_succ', mul_smul]
    exact Ideal.smul_mem_pointwise_smul σ _ Q (hle n x hx)

end IsArithFrobAt

namespace Ideal

/-- An element raising every element of `S` to the `q`-th power modulo a prime `P` stabilizes
`P`. -/
theorem mem_stabilizer_of_forall_smul_sub_pow_mem {S G : Type*} [CommRing S] [Group G]
    [MulSemiringAction G S] {P : Ideal S} [P.IsPrime] {g : G} {q : ℕ}
    (hg : ∀ b : S, g • b - b ^ q ∈ P) : g ∈ MulAction.stabilizer G P := by
  rcases q.eq_zero_or_pos with rfl | hq
  · exact absurd (by simpa using hg 0) (P.ne_top_iff_one.mp ‹P.IsPrime›.ne_top)
  have hcomap := comap_eq_self_of_forall_sub_pow_mem ‹P.IsPrime›.isRadical hq.ne'
    (φ := MulSemiringAction.toRingHom G S g) hg
  have hiff (b : S) : g • b ∈ P ↔ b ∈ P := by
    simpa using SetLike.ext_iff.mp hcomap b
  refine MulAction.mem_stabilizer_iff.mpr (SetLike.ext fun b ↦ ?_)
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hiff, smul_inv_smul]

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [MulSemiringAction G S] [SMulCommClass G R S]

/-- **Translating a Frobenius fiber.** If `P` is a nonzero prime of `S` above `p` at which `σ` is an
arithmetic Frobenius, then `c • P` is a nonzero prime above `p` at which the conjugate
`τ = c * σ * c⁻¹` is an arithmetic Frobenius. This is the map underlying
`nonempty_frobenius_fiber_equiv_of_isConj`. -/
theorem exists_isArithFrobAt_smul {p : Ideal R} {σ τ c : G} {P : Ideal S}
    (hτ : c * σ * c⁻¹ = τ)
    (h : ∃ (_ : P.IsPrime) (_ : P.LiesOver p) (_ : P ≠ ⊥), IsArithFrobAt R σ P) :
    ∃ (_ : (c • P).IsPrime) (_ : (c • P).LiesOver p) (_ : c • P ≠ ⊥),
      IsArithFrobAt R τ (c • P) := by
  obtain ⟨_, _, hne, hfrob⟩ := h
  refine ⟨inferInstance, inferInstance, ?_, hτ ▸ hfrob.conj c⟩
  simpa using (MulAction.injective c).ne hne

/-- **Equipotent Frobenius fibers.** For `IsConj σ σ'`, the action of a witnessing conjugator is a
bijection from the nonzero primes of `S` above `p` with arithmetic Frobenius `σ` onto those with
arithmetic Frobenius `σ'`. The bijection depends on the choice of conjugator, so it is stated as
`Nonempty`. -/
theorem nonempty_frobenius_fiber_equiv_of_isConj (p : Ideal R) {σ σ' : G} (hc : IsConj σ σ') :
    Nonempty ({P : Ideal S // ∃ (_ : P.IsPrime) (_ : P.LiesOver p) (_ : P ≠ ⊥),
        IsArithFrobAt R σ P} ≃
      {P : Ideal S // ∃ (_ : P.IsPrime) (_ : P.LiesOver p) (_ : P ≠ ⊥),
        IsArithFrobAt R σ' P}) := by
  -- conjugating by a witnessing element `c` is the bijection between the two fibers
  obtain ⟨c, rfl⟩ := isConj_iff.mp hc
  refine ⟨Equiv.subtypeEquiv (MulAction.toPerm c) fun P ↦ ?_⟩
  simp only [MulAction.toPerm_apply]
  refine ⟨exists_isArithFrobAt_smul rfl, fun h ↦ ?_⟩
  -- the reverse direction is the same transport along `c⁻¹`
  simpa using exists_isArithFrobAt_smul (c := c⁻¹) (τ := σ) (by group) h

/-- Conjugate elements have fibers of the same `Nat.card` above a fixed ideal of the base. This is
the cardinality shadow of `nonempty_frobenius_fiber_equiv_of_isConj`: when the fibers are infinite
both sides are `0`, so it is the bijection there that carries the content. -/
theorem frobenius_fiber_card_eq_of_isConj (p : Ideal R) {σ σ' : G} (hc : IsConj σ σ') :
    Nat.card {P : Ideal S // ∃ (_ : P.IsPrime) (_ : P.LiesOver p) (_ : P ≠ ⊥),
        IsArithFrobAt R σ P} =
      Nat.card {P : Ideal S // ∃ (_ : P.IsPrime) (_ : P.LiesOver p) (_ : P ≠ ⊥),
        IsArithFrobAt R σ' P} :=
  (nonempty_frobenius_fiber_equiv_of_isConj p hc).elim Nat.card_congr

end Ideal
