/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Huber.Basic
import TauCeti.RingTheory.Henselian.CommonIdeal
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.UniversalHomeomorphism
import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# Henselian data of a nonarchimedean ring

Let `A` be a nonarchimedean commutative topological ring, `A°` its power-bounded subring and
`A°° ⊆ A°` the ideal of topologically nilpotent elements. Huber calls a pair `(B, I)` with `B ⊆ A°`
an open subring and `I` an open ideal of `B` contained in `A°°` a henselian datum of `A`. Whether
`(B, I)` is a henselian pair does not depend on the datum: it holds exactly when `(A°, A°°)` is a
henselian pair. Hence one henselian datum is a henselian pair if and only if all of them are;
Huber calls `A` henselian when they are.

The comparison runs in three steps. First, the radical of `I` is `B ∩ A°°`, and henselianity
depends only on the radical. Second, every topologically nilpotent element has all large powers in
the open subring `B`. So `B → B + A°°` is integral and injective, and two maps from `B + A°°` to a
field that agree on `B` are equal; hence it induces a universal homeomorphism of spectra, along
which henselian pairs descend. Third, `A°°` is an ideal of both `B + A°°` and `A°`, and a
henselian pair depends only on its ideal as a non-unital ring. No completeness, noetherian or Tate
hypothesis is used, and `A°` may be unbounded.

For a Huber ring `A`, the open radical ideals of `B` are exactly those containing `B ∩ A°°`
(`TauCeti.Huber.isOpen_iff_setOf_isTopologicallyNilpotent_coe_subset_of_isRadical`). Consequently
`Spec B` is henselian along the closed set of its open prime ideals exactly when `(A°, A°°)` is a
henselian pair. These are the four equivalent conditions with which Huber opens §3.1.

## Main results

* `TauCeti.Huber.radical_eq_comap_topologicallyNilpotentIdeal`: the radical of an open ideal
  `I ⊆ A°°` of a subring `B ⊆ A°` is `B ∩ A°°`.
* `TauCeti.Huber.henselianRing_comap_topologicallyNilpotentIdeal_iff`: for an open subring
  `B ⊆ A°`, `(B, B ∩ A°°)` is henselian if and only if `(A°, A°°)` is.
* `TauCeti.Huber.henselianRing_iff_henselianRing_topologicallyNilpotentIdeal`: a henselian datum
  `(B, I)` is a henselian pair if and only if `(A°, A°°)` is.
* `TauCeti.Huber.henselianRing_iff_of_forall_isPrime`: `B` is henselian along any ideal cutting
  out its open prime ideals if and only if `(A°, A°°)` is henselian.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, §3.1, opening, p. 163.
* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, Lemma 7.2.3 and its proof.
* Stacks Project, Tag 09XK, henselian pairs and universal homeomorphisms.
-/

public section

open Filter Topology AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]

/-- The radical of an open ideal `I` of a subring `B ⊆ A°` consisting of topologically nilpotent
elements is the ideal `B ∩ A°°` of elements of `B` that are topologically nilpotent. Here `B`
carries the subspace topology and need not be open. -/
theorem radical_eq_comap_topologicallyNilpotentIdeal {B : Subring A}
    (hle : B ≤ powerBoundedSubring A) {I : Ideal B} (hIo : IsOpen (I : Set B))
    (hI : ∀ x ∈ I, IsTopologicallyNilpotent (x : A)) :
    I.radical = (topologicallyNilpotentIdeal A).comap (Subring.inclusion hle) := by
  ext x
  simp only [Ideal.mem_radical_iff, Ideal.mem_comap, mem_topologicallyNilpotentIdeal,
    Subring.coe_inclusion]
  constructor
  · rintro ⟨n, hn⟩
    have := hI _ (I.mul_mem_left x hn)
    rw [← pow_succ'] at this
    exact IsTopologicallyNilpotent.of_pow n.succ_ne_zero (by exact_mod_cast this)
  · intro hx
    -- the powers of `x` also tend to `0` in the subspace topology, so one of them lies in `I`
    have hx₀ : Tendsto (fun n : ℕ ↦ (x : A) ^ n) atTop (𝓝 0) := hx
    have hx' : IsTopologicallyNilpotent x :=
      IsInducing.subtypeVal.tendsto_nhds_iff.mpr (by simpa [Function.comp_def] using hx₀)
    exact hx'.exists_pow_mem_of_mem_nhds (hIo.mem_nhds I.zero_mem)

/-! ### The subring `B + A°°` -/

section AddTopologicallyNilpotent

variable {B : Subring A}

/-- The subring `B + A°°` of `A`, for a subring `B ⊆ A°`: the elements differing from an element
of `B` by a topologically nilpotent element. -/
private def addTopologicallyNilpotent (hle : B ≤ powerBoundedSubring A) : Subring A where
  carrier := {a | ∃ b ∈ B, IsTopologicallyNilpotent (a - b)}
  mul_mem' := by
    rintro a a' ⟨b, hb, ha⟩ ⟨b', hb', ha'⟩
    refine ⟨b * b', B.mul_mem hb hb', ?_⟩
    have ha'b : IsPowerBounded a' := by
      simpa using (IsPowerBounded.of_isTopologicallyNilpotent ha').add
        (mem_powerBoundedSubring.mp (hle hb'))
    rw [show a * a' - b * b' = a' * (a - b) + b * (a' - b') by ring]
    exact isTopologicallyNilpotent_add (ha'b.isTopologicallyNilpotent_mul ha)
      ((mem_powerBoundedSubring.mp (hle hb)).isTopologicallyNilpotent_mul ha')
  one_mem' := ⟨1, B.one_mem, by simpa using IsTopologicallyNilpotent.zero⟩
  add_mem' := by
    rintro a a' ⟨b, hb, ha⟩ ⟨b', hb', ha'⟩
    refine ⟨b + b', B.add_mem hb hb', ?_⟩
    rw [add_sub_add_comm]
    exact isTopologicallyNilpotent_add ha ha'
  zero_mem' := ⟨0, B.zero_mem, by simpa using IsTopologicallyNilpotent.zero⟩
  neg_mem' := by
    rintro a ⟨b, hb, ha⟩
    refine ⟨-b, B.neg_mem hb, ?_⟩
    rw [show -a - -b = -(a - b) by ring]
    exact ha.neg

private theorem le_addTopologicallyNilpotent (hle : B ≤ powerBoundedSubring A) :
    B ≤ addTopologicallyNilpotent hle :=
  fun b hb ↦ ⟨b, hb, by simpa using IsTopologicallyNilpotent.zero⟩

private theorem addTopologicallyNilpotent_le (hle : B ≤ powerBoundedSubring A) :
    addTopologicallyNilpotent hle ≤ powerBoundedSubring A := by
  rintro a ⟨b, hb, ha⟩
  simpa using (IsPowerBounded.of_isTopologicallyNilpotent ha).add
    (mem_powerBoundedSubring.mp (hle hb))

private theorem mem_addTopologicallyNilpotent (hle : B ≤ powerBoundedSubring A) {a : A}
    (ha : IsTopologicallyNilpotent a) :
    a ∈ addTopologicallyNilpotent hle :=
  ⟨0, B.zero_mem, by simpa using ha⟩

/-- Every element of `B + A°°` is the sum of an element of `B` and a topologically nilpotent
element of `B + A°°`. -/
private theorem exists_eq_inclusion_add (hle : B ≤ powerBoundedSubring A)
    (s : addTopologicallyNilpotent hle) : ∃ b : B, ∃ t : addTopologicallyNilpotent hle,
      IsTopologicallyNilpotent (t : A) ∧
        s = Subring.inclusion (le_addTopologicallyNilpotent hle) b + t := by
  obtain ⟨b, hb, hs⟩ := s.property
  exact ⟨⟨b, hb⟩, ⟨_, mem_addTopologicallyNilpotent hle hs⟩, hs, Subtype.ext (by simp)⟩

/-- If `B` is open, all large powers of a topologically nilpotent element of `B + A°°` lie in
`B`. -/
private theorem exists_forall_pow_eq_inclusion (hB : IsOpen (B : Set A))
    (hle : B ≤ powerBoundedSubring A) {t : addTopologicallyNilpotent hle}
    (ht : IsTopologicallyNilpotent (t : A)) :
    ∃ N, ∀ n ≥ N, ∃ c : B, t ^ n = Subring.inclusion (le_addTopologicallyNilpotent hle) c := by
  obtain ⟨N, hN⟩ := (ht.eventually_mem (hB.mem_nhds B.zero_mem)).exists_forall_of_atTop
  exact ⟨N, fun n hn ↦ ⟨⟨_, hN n hn⟩, Subtype.ext (by simp)⟩⟩

/-- Two elements of a field with equal `n`-th and `(n + 1)`-st powers are equal. -/
private theorem eq_of_pow_eq_of_pow_succ_eq {K : Type*} [Field K] {u v : K} {n : ℕ}
    (h : u ^ n = v ^ n) (h' : u ^ (n + 1) = v ^ (n + 1)) : u = v := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_pow n.succ_ne_zero, eq_comm, pow_eq_zero_iff n.succ_ne_zero] at h'
    exact h'.symm
  · rw [pow_succ, pow_succ, h] at h'
    exact mul_left_cancel₀ (h ▸ pow_ne_zero n hu) h'

/-- If `B` is open, the inclusion `B → B + A°°` induces a universal homeomorphism of prime
spectra: it is integral and injective, and two maps to a field agreeing on `B` agree. -/
private theorem isUniversalHomeomorphism_inclusion (hB : IsOpen (B : Set A))
    (hle : B ≤ powerBoundedSubring A) : IsUniversalHomeomorphism
      (Spec.map (CommRingCat.ofHom (Subring.inclusion (le_addTopologicallyNilpotent hle)))) := by
  set φ := Subring.inclusion (le_addTopologicallyNilpotent hle)
  have hint : φ.IsIntegral := by
    algebraize [φ]
    intro s
    obtain ⟨b, t, ht, rfl⟩ := exists_eq_inclusion_add hle s
    obtain ⟨N, hN⟩ := exists_forall_pow_eq_inclusion hB hle ht
    obtain ⟨c, hc⟩ := hN (N + 1) (by omega)
    exact (isIntegral_algebraMap (R := B) (x := b)).add
      (IsIntegral.of_pow N.succ_pos (by rw [hc]; exact isIntegral_algebraMap))
  refine (IsUniversalHomeomorphism.SpecMap_iff _).mpr ⟨hint, fun K _ g g' hgg' ↦ ?_,
    hint.comap_surjective (Subring.inclusion_injective _)⟩
  have hφ (b : B) : g (φ b) = g' (φ b) := RingHom.congr_fun hgg' b
  refine RingHom.ext fun s ↦ ?_
  obtain ⟨b, t, ht, rfl⟩ := exists_eq_inclusion_add hle s
  obtain ⟨N, hN⟩ := exists_forall_pow_eq_inclusion hB hle ht
  obtain ⟨c, hc⟩ := hN N le_rfl
  obtain ⟨c', hc'⟩ := hN (N + 1) (by omega)
  rw [map_add, map_add, hφ b]
  congr 1
  exact eq_of_pow_eq_of_pow_succ_eq (by rw [← map_pow, ← map_pow, hc, hφ])
    (by rw [← map_pow, ← map_pow, hc', hφ])

end AddTopologicallyNilpotent

/-- **Independence of the henselian datum.** For an open subring `B` of the power-bounded
elements, the pair `(B, B ∩ A°°)` is henselian if and only if `(A°, A°°)` is. -/
theorem henselianRing_comap_topologicallyNilpotentIdeal_iff {B : Subring A}
    (hB : IsOpen (B : Set A)) (hle : B ≤ powerBoundedSubring A) :
    HenselianRing B ((topologicallyNilpotentIdeal A).comap (Subring.inclusion hle)) ↔
      HenselianRing (powerBoundedSubring A) (topologicallyNilpotentIdeal A) := by
  set S := addTopologicallyNilpotent hle
  have hSA := addTopologicallyNilpotent_le hle
  let : Algebra B S := (Subring.inclusion (le_addTopologicallyNilpotent hle)).toAlgebra
  have := isUniversalHomeomorphism_inclusion hB hle
  -- Compare the extension of `B ∩ A°°` to `S` with the ideal `S ∩ A°°` up to radicals.
  set I := (topologicallyNilpotentIdeal A).comap (Subring.inclusion hle)
  set J : Ideal S := (topologicallyNilpotentIdeal A).comap (Subring.inclusion hSA)
  have hIJ : I.map (algebraMap B S) ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    simpa [I, J, RingHom.algebraMap_toAlgebra] using hx
  have hJI : J ≤ (I.map (algebraMap B S)).radical := by
    intro t ht
    have ht : IsTopologicallyNilpotent (t : A) := by simpa [J] using ht
    obtain ⟨N, hN⟩ := exists_forall_pow_eq_inclusion hB hle ht
    obtain ⟨c, hc⟩ := hN (N + 1) (by omega)
    refine ⟨N + 1, hc ▸ Ideal.mem_map_of_mem _ ?_⟩
    have : (c : A) = (t : A) ^ (N + 1) := by simpa using congrArg Subtype.val hc.symm
    simpa [I, this] using ht.pow N.succ_ne_zero
  rw [← @Ideal.henselianRing_map_iff_of_isUniversalHomeomorphism _ _ _ _ _ this,
    Ideal.henselianRing_iff_of_radical_eq (J := J)
      (le_antisymm (Ideal.radical_mono hIJ) (Ideal.radical_le_radical_iff.mpr hJI))]
  -- `A°°` is an ideal of both `S` and `A°`.
  refine (Subring.inclusion hSA).henselianRing_iff_of_bijOn
    ⟨fun _ hx ↦ hx, (Subring.inclusion_injective hSA).injOn, fun y hy ↦ ?_⟩
  have hy' : IsTopologicallyNilpotent (y : A) := by simpa using hy
  exact ⟨⟨y, mem_addTopologicallyNilpotent hle hy'⟩, by simpa [J] using hy', rfl⟩

/-- **Henselian data.** Let `B ⊆ A°` be an open subring and `I` an open ideal of `B` consisting of
topologically nilpotent elements. Then `(B, I)` is a henselian pair if and only if `(A°, A°°)` is.
In particular one such datum is a henselian pair if and only if all of them are. -/
theorem henselianRing_iff_henselianRing_topologicallyNilpotentIdeal {B : Subring A}
    (hB : IsOpen (B : Set A)) (hle : B ≤ powerBoundedSubring A) {I : Ideal B}
    (hIo : IsOpen (I : Set B)) (hI : ∀ x ∈ I, IsTopologicallyNilpotent (x : A)) :
    HenselianRing B I ↔ HenselianRing (powerBoundedSubring A) (topologicallyNilpotentIdeal A) := by
  rw [← henselianRing_comap_topologicallyNilpotentIdeal_iff hB hle,
    ← Ideal.henselianRing_radical_iff, radical_eq_comap_topologicallyNilpotentIdeal hle hIo hI]

/-! ### Henselian along the open prime ideals -/

section IsHuberRing

variable [IsHuberRing A]

/-- **Henselian along the open primes.** Let `B ⊆ A°` be an open subring of a Huber ring and `J`
an ideal of `B` whose zero locus is the set of open prime ideals. Then `(B, J)` is a henselian pair
if and only if `(A°, A°°)` is. -/
theorem henselianRing_iff_of_forall_isPrime {B : Subring A} (hB : IsOpen (B : Set A))
    (hle : B ≤ powerBoundedSubring A) {J : Ideal B}
    (hJ : ∀ p : Ideal B, p.IsPrime → (J ≤ p ↔ IsOpen (p : Set B))) :
    HenselianRing B J ↔ HenselianRing (powerBoundedSubring A) (topologicallyNilpotentIdeal A) := by
  rw [← henselianRing_comap_topologicallyNilpotentIdeal_iff hB hle]
  refine Ideal.henselianRing_iff_of_radical_eq ?_
  simp only [Ideal.radical_eq_sInf]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, and_congr_left_iff]
  intro hp
  rw [hJ p hp, isOpen_iff_setOf_isTopologicallyNilpotent_coe_subset_of_isRadical hp.isRadical]
  exact ⟨fun h x hx ↦ h (by simpa using hx), fun h x hx ↦ h (by simpa using hx)⟩

end IsHuberRing

end TauCeti.Huber
