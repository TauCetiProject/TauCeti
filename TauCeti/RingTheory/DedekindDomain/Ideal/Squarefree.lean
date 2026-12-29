/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Grade
public import TauCeti.RingTheory.DedekindDomain.Factorization
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Products of distinct height-one primes

In a Dedekind domain `R`, a height-one prime `𝔭_v` divides another one `𝔭_w` only when `v = w`,
since both are maximal. Consequently, for a finite set `s` of height-one primes, the prime
divisors of the ideal `∏_{w ∈ s} 𝔭_w` among the height-one primes are exactly the members of `s`,
and this product is squarefree.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.asIdeal_dvd_asIdeal_iff`: `𝔭_v ∣ 𝔭_w` exactly when `v = w`.
* `IsDedekindDomain.HeightOneSpectrum.asIdeal_dvd_prod_asIdeal_iff`: `𝔭_v ∣ ∏_{w ∈ s} 𝔭_w`
  exactly when `v ∈ s`.
* `IsDedekindDomain.HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff`: `∏_{w ∈ s} 𝔭_w ≤ 𝔭_v`
  exactly when `v ∈ s`.
* `IsDedekindDomain.HeightOneSpectrum.squarefree_prod_asIdeal`: `∏_{w ∈ s} 𝔭_w` is squarefree.
* `Ideal.isRadical_of_squarefree`: a squarefree ideal is radical.
* `Ideal.exists_heightOneSpectrum_notMem_of_squarefree`: an element outside a squarefree ideal
  lies outside one of its prime divisors.
* `IsDedekindDomain.HeightOneSpectrum.exists_one_add_mul_sub_mem_and_mul_mem`: for `r ∉ v`, every
  residue modulo `v` is that of some `1 + c r` with `c r` in the other primes of a finite set.

## Squarefree conductors supported on a set of primes

The indices of Kolyvagin systems are squarefree products of auxiliary primes
(Mazur and Rubin, *Kolyvagin systems*, Chapter 3, and *Controlling Selmer groups in the
higher core rank case*, Definition 4.1). The auxiliary set may be infinite.

`Set.squarefreeConductorOrderIso` identifies finite subsets of the allowed primes with
these ideals ordered by divisibility, the reverse of ideal inclusion. In particular one
can index families by finite sets, use their cardinalities for the number of prime factors,
and still express the edges of the Selmer graph by ideal multiplication.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {v w : HeightOneSpectrum R}

/-- One height-one prime divides another exactly when they are equal. -/
@[simp]
theorem asIdeal_dvd_asIdeal_iff : v.asIdeal ∣ w.asIdeal ↔ v = w :=
  (prime_dvd_prime_iff_eq v.prime w.prime).trans asIdeal_injective.eq_iff

/-- A height-one prime divides a product of height-one primes over a finite set `s` exactly when
it belongs to `s`. -/
@[simp]
theorem asIdeal_dvd_prod_asIdeal_iff {s : Finset (HeightOneSpectrum R)} :
    v.asIdeal ∣ ∏ w ∈ s, w.asIdeal ↔ v ∈ s := by
  simp [v.prime.dvd_finsetProd_iff]

/-- A prime from a set divides the indexed product exactly when it occurs
in the index. -/
@[simp] theorem asIdeal_dvd_prod_subtype_iff {P : Set (HeightOneSpectrum R)}
    {s : Finset P} {q : P} :
    q.val.asIdeal ∣ ∏ p ∈ s, p.val.asIdeal ↔ q ∈ s := by
  simpa only [Finset.prod_map, Function.Embedding.subtype_apply, Finset.mem_map,
    Subtype.val_inj, exists_eq_right] using
    (asIdeal_dvd_prod_asIdeal_iff (v := q.val) (s := s.map (Function.Embedding.subtype _)))

/-- A product of height-one primes over a finite set `s` is contained in a height-one prime exactly
when that prime belongs to `s`. -/
@[simp]
theorem prod_asIdeal_le_asIdeal_iff {s : Finset (HeightOneSpectrum R)} :
    ∏ w ∈ s, w.asIdeal ≤ v.asIdeal ↔ v ∈ s :=
  Ideal.dvd_iff_le.symm.trans asIdeal_dvd_prod_asIdeal_iff

/-- A product of distinct height-one primes is squarefree. -/
theorem squarefree_prod_asIdeal (s : Finset (HeightOneSpectrum R)) :
    Squarefree (∏ w ∈ s, w.asIdeal) :=
  Finset.squarefree_prod_of_pairwise_isCoprime (fun v _ _ _ hvw ↦
    v.prime.irreducible.isRelPrime_iff_not_dvd.2 (asIdeal_dvd_asIdeal_iff.not.2 hvw))
    fun v _ ↦ v.prime.squarefree

/-- In a Dedekind domain a squarefree ideal is radical. -/
theorem _root_.Ideal.isRadical_of_squarefree {I : Ideal R} (hI : Squarefree I) : I.IsRadical := by
  rintro r ⟨n, hn⟩
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  refine hI.isRadical n _ ?_
  rwa [Ideal.dvd_iff_le, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]

/-- In a Dedekind domain, an element outside a squarefree ideal `I` lies outside some height-one
prime containing `I`. -/
theorem _root_.Ideal.exists_heightOneSpectrum_notMem_of_squarefree {I : Ideal R}
    (hI : Squarefree I) {r : R} (hr : r ∉ I) :
    ∃ v : HeightOneSpectrum R, I ≤ v.asIdeal ∧ r ∉ v.asIdeal := by
  by_contra! h
  have hI0 : I ≠ ⊥ := by simpa using hI.ne_zero
  rw [← (Ideal.isRadical_of_squarefree hI).radical, ← Ideal.iInf_heightOneSpectrum_eq_radical hI0,
    Ideal.mem_iInf] at hr
  exact hr fun v ↦ h v v.property

/-- For a finite set `Q` of height-one primes, a height-one prime `v` and `r ∉ v`, every `y` is
congruent modulo `v` to an element `1 + c r` with `c r` in every other prime of `Q`. -/
theorem exists_one_add_mul_sub_mem_and_mul_mem (Q : Finset (HeightOneSpectrum R)) {r : R}
    (hr : r ∉ v.asIdeal) (y : R) :
    ∃ c : R, 1 + c * r - y ∈ v.asIdeal ∧ ∀ w ∈ Q, w ≠ v → c * r ∈ w.asIdeal := by
  classical
  -- an element `e` of the other primes of `Q` that is not in `v`, and an inverse `t` of `e r`
  -- modulo `v`
  obtain ⟨e, he, hev⟩ := not_le_iff_exists_mem_notMem.1
    ((prod_asIdeal_le_asIdeal_iff (s := Q.erase v)).not.2 (Finset.notMem_erase v Q))
  obtain ⟨t, i, hi, hti⟩ := v.isMaximal.exists_inv (x := e * r)
    fun h ↦ (v.isPrime.mem_or_mem h).elim hev hr
  refine ⟨t * (y - 1) * e, ?_, fun w hw hwv ↦ ?_⟩
  · have : 1 + t * (y - 1) * e * r - y = -((y - 1) * i) := by linear_combination (y - 1) * hti
    rw [this]
    exact neg_mem (Ideal.mul_mem_left _ _ hi)
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
      (prod_asIdeal_le_asIdeal_iff.2 (Finset.mem_erase.2 ⟨hwv, hw⟩) he))

end IsDedekindDomain.HeightOneSpectrum

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Set

variable {R : Type*} [CommRing R]
  {P Q : Set (HeightOneSpectrum R)} {I J : Ideal R} {v w : HeightOneSpectrum R}

/-- The squarefree conductors supported on `P`, including the unit ideal. -/
def squarefreeConductors (P : Set (HeightOneSpectrum R)) : Set (Ideal R) :=
  {I | Squarefree I ∧ ∀ v : HeightOneSpectrum R, v.asIdeal ∣ I → v ∈ P}

theorem mem_squarefreeConductors_iff :
    I ∈ P.squarefreeConductors ↔ Squarefree I ∧
      ∀ v : HeightOneSpectrum R, v.asIdeal ∣ I → v ∈ P := Iff.rfl

/-- Restricting the allowed prime set restricts the conductors. -/
@[gcongr] theorem squarefreeConductors_mono (h : P ⊆ Q) :
    P.squarefreeConductors ⊆ Q.squarefreeConductors :=
  fun _ hI ↦ ⟨hI.1, fun v hv ↦ h (hI.2 v hv)⟩

/-- Every divisor of an allowed conductor is allowed. -/
theorem mem_squarefreeConductors_of_dvd (hJ : J ∈ P.squarefreeConductors) (h : I ∣ J) :
    I ∈ P.squarefreeConductors :=
  ⟨hJ.1.squarefree_of_dvd h, fun v hv ↦ hJ.2 v (hv.trans h)⟩

/-- Primes in an excluded set (for example, the support of a Selmer structure) cannot
divide an allowed conductor. -/
theorem not_dvd_of_mem_squarefreeConductors (hI : I ∈ P.squarefreeConductors)
    (h : Disjoint P Q) (hv : v ∈ Q) : ¬ v.asIdeal ∣ I :=
  fun hd ↦ Set.disjoint_left.mp h (hI.2 v hd) hv

@[simp] theorem top_mem_squarefreeConductors : (⊤ : Ideal R) ∈ P.squarefreeConductors := by
  rw [← Ideal.one_eq_top]
  exact
    ⟨squarefree_one, fun v h ↦
      (v.isPrime.ne_top (Ideal.isUnit_iff.mp (isUnit_of_dvd_one h))).elim⟩

@[simp] theorem sq_asIdeal_notMem_squarefreeConductors :
    v.asIdeal ^ 2 ∉ P.squarefreeConductors := by
  rw [sq]
  exact fun h ↦ v.isPrime.ne_top (Ideal.isUnit_iff.mp (h.1 _ dvd_rfl))

/-- A squarefree conductor is prime to every prime outside the allowed set. -/
theorem mem_squarefreeConductors_iff_isPrimeTo [Nontrivial R] :
    I ∈ P.squarefreeConductors ↔ Squarefree I ∧ Ideal.IsPrimeTo I Pᶜ := by
  refine ⟨fun h ↦ ⟨h.1, Ideal.isPrimeTo_iff.mpr
    ⟨h.1.ne_zero, fun v hv hd ↦ hv (h.2 v hd)⟩⟩, ?_⟩
  exact fun h ↦ ⟨h.1, fun _ hd ↦ Classical.byContradiction fun hv ↦ h.2.not_dvd hv hd⟩

variable [IsDedekindDomain R]

@[simp] theorem asIdeal_mem_squarefreeConductors_iff :
    v.asIdeal ∈ P.squarefreeConductors ↔ v ∈ P := by
  simp [mem_squarefreeConductors_iff_isPrimeTo, v.prime.squarefree]

/-- A product is allowed precisely when its factors are allowed and relatively prime. -/
theorem mul_mem_squarefreeConductors_iff :
    I * J ∈ P.squarefreeConductors ↔
      I ∈ P.squarefreeConductors ∧ J ∈ P.squarefreeConductors ∧ IsRelPrime I J := by
  simp only [mem_squarefreeConductors_iff_isPrimeTo, squarefree_mul_iff, Ideal.isPrimeTo_mul_iff]
  tauto

/-- A step by one prime must use a new prime from the auxiliary set. -/
@[simp] theorem mul_asIdeal_mem_squarefreeConductors_iff :
    I * v.asIdeal ∈ P.squarefreeConductors ↔
      I ∈ P.squarefreeConductors ∧ v ∈ P ∧ ¬ v.asIdeal ∣ I := by
  rw [mul_mem_squarefreeConductors_iff, asIdeal_mem_squarefreeConductors_iff,
    isRelPrime_comm, v.prime.irreducible.isRelPrime_iff_not_dvd]

/-- The finite-set presentation of the conductor index set. -/
theorem mem_squarefreeConductors_iff_exists_finset :
    I ∈ P.squarefreeConductors ↔
      ∃ s : Finset (HeightOneSpectrum R), ↑s ⊆ P ∧ ∏ v ∈ s, v.asIdeal = I := by
  constructor
  · intro h
    have hf := Ideal.finite_factors h.1.ne_zero
    exact ⟨hf.toFinset, fun v hv ↦ h.2 v (hf.mem_toFinset.mp hv),
      Ideal.prod_asIdeal_eq_of_squarefree I h.1 fun _ ↦ hf.mem_toFinset⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨squarefree_prod_asIdeal s, fun _ hv ↦ hs (asIdeal_dvd_prod_asIdeal_iff.mp hv)⟩

@[simp] theorem squarefreeConductors_empty :
    squarefreeConductors (∅ : Set (HeightOneSpectrum R)) = {1} := by
  ext I
  rw [mem_squarefreeConductors_iff_isPrimeTo, compl_empty, Ideal.isPrimeTo_univ_iff,
    ← Ideal.one_eq_top, mem_singleton_iff]
  exact and_iff_right_of_imp (by rintro rfl; exact squarefree_one)

/-- Adjoining a new prime adds exactly the multiples of the old conductors by that prime. -/
theorem squarefreeConductors_insert (hv : v ∉ P) :
    squarefreeConductors (insert v P) =
      P.squarefreeConductors ∪ (· * v.asIdeal) '' P.squarefreeConductors := by
  ext I
  constructor
  · intro h
    obtain ⟨hsq, hp⟩ := mem_squarefreeConductors_iff_isPrimeTo.mp h
    obtain ⟨n, J, hJ, rfl⟩ := hp.exists_eq_pow_mul
    have hmem : J ∈ P.squarefreeConductors :=
      mem_squarefreeConductors_iff_isPrimeTo.mpr ⟨hsq.of_mul_right, hJ⟩
    rcases hsq.of_mul_left.eq_zero_or_one_of_pow_of_not_isUnit v.prime.not_isUnit with rfl | rfl
    · exact Or.inl (by simpa using hmem)
    · exact Or.inr ⟨J, hmem, by rw [pow_one, mul_comm]⟩
  · rintro (h | ⟨J, hJ, rfl⟩)
    · exact squarefreeConductors_mono (subset_insert _ _) h
    · exact mul_asIdeal_mem_squarefreeConductors_iff.mpr
        ⟨squarefreeConductors_mono (subset_insert _ _) hJ, mem_insert _ _, fun h ↦ hv (hJ.2 v h)⟩

/-- The four conductors supported on two distinct primes. -/
theorem squarefreeConductors_pair (h : v ≠ w) :
    squarefreeConductors {v, w} = {1, v.asIdeal, w.asIdeal, v.asIdeal * w.asIdeal} := by
  rw [squarefreeConductors_insert (by simpa using h),
    ← insert_empty_eq w, squarefreeConductors_insert (notMem_empty _), squarefreeConductors_empty]
  ext I
  simp [mul_comm]
  tauto

open OrderDual

/-- Finite subsets of the auxiliary primes, ordered by inclusion, correspond to
squarefree conductors ordered by divisibility. -/
noncomputable def squarefreeConductorOrderIso (P : Set (HeightOneSpectrum R)) :
    Finset P ≃o (P.squarefreeConductors)ᵒᵈ := by
  classical
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun s ↦ toDual (⟨∏ p ∈ s, p.val.asIdeal, ?_⟩ : P.squarefreeConductors)) ?_) ?_
  · exact mem_squarefreeConductors_iff_exists_finset.mpr
      ⟨_, s.map_subtype_subset, Finset.prod_map _ _ _⟩
  · intro s t
    rw [toDual_le_toDual, Subtype.mk_le_mk, ← Ideal.dvd_iff_le]
    refine ⟨fun h q hq ↦ asIdeal_dvd_prod_subtype_iff.mp ?_,
      Finset.prod_dvd_prod_of_subset s t _⟩
    exact (asIdeal_dvd_prod_subtype_iff.mpr hq).trans h
  · intro J
    obtain ⟨s, hs, he⟩ := mem_squarefreeConductors_iff_exists_finset.mp (ofDual J).property
    refine ⟨s.subtype (· ∈ P), ofDual.injective (Subtype.ext ?_)⟩
    exact (Finset.prod_subtype_of_mem (s := s) (p := (· ∈ P)) asIdeal (fun _ hx ↦ hs hx)).trans he

@[simp] theorem squarefreeConductorOrderIso_apply (P : Set (HeightOneSpectrum R))
    (s : Finset P) :
    (ofDual (P.squarefreeConductorOrderIso s)).val = ∏ p ∈ s, p.val.asIdeal := (rfl)

/-- The inverse recovers the prime divisors of the conductor. -/
@[simp] theorem mem_squarefreeConductorOrderIso_symm_iff
    {J : (P.squarefreeConductors)ᵒᵈ} {q : P} :
    q ∈ P.squarefreeConductorOrderIso.symm J ↔ q.val.asIdeal ∣ (ofDual J).val := by
  obtain ⟨s, rfl⟩ := P.squarefreeConductorOrderIso.surjective J
  simp

/-- Covers of indices are precisely the single-prime steps of the Selmer graph. -/
theorem _root_.Finset.covBy_iff_exists_mul_asIdeal {s t : Finset P} :
    s ⋖ t ↔ ∃ q : P, (∏ p ∈ s, p.val.asIdeal) * q.val.asIdeal = ∏ p ∈ t, p.val.asIdeal := by
  classical
  rw [Finset.covBy_iff_exists_insert]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, by rw [Finset.prod_insert hq, mul_comm]⟩
  · rintro ⟨q, h⟩
    have ht := (ofDual (P.squarefreeConductorOrderIso t)).property
    rw [squarefreeConductorOrderIso_apply, ← h, mul_asIdeal_mem_squarefreeConductors_iff,
      asIdeal_dvd_prod_subtype_iff] at ht
    refine ⟨q, ht.2.2, P.squarefreeConductorOrderIso.injective
      (ofDual.injective (Subtype.ext ?_))⟩
    rw [squarefreeConductorOrderIso_apply, squarefreeConductorOrderIso_apply,
      Finset.prod_insert ht.2.2, mul_comm, h]

end Set
