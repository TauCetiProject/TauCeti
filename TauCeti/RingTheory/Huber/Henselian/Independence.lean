/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Basic
public import TauCeti.RingTheory.Huber.Henselian.IsHenselian
public import TauCeti.RingTheory.Huber.Pair
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.RingTheory.Henselian.CommonIdeal
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.UniversalHomeomorphism
import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.RingTheory.Huber.RingOfDefinition
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# Henselian data of a nonarchimedean ring

Let `A` be a nonarchimedean commutative topological ring, `A°` its power-bounded subring and
`A°° ⊆ A°` the ideal of topologically nilpotent elements. Huber calls a pair `(B, I)` with `B ⊆ A°`
an open subring and `I` an open ideal of `B` contained in `A°°` a henselian datum of `A`. Whether
`(B, I)` is a henselian pair does not depend on the datum: it holds exactly when `(A°, A°°)` is a
henselian pair, that is, when `A` is henselian (`TauCeti.Huber.IsHenselian`). Hence one henselian
datum is a henselian pair if and only if all of them are.

Consequently a henselian ring has henselian data in a strong sense: every open subring `B ⊆ A°` is
henselian along every ideal of topologically nilpotent elements, open or not, since henselian
pairs pass to smaller ideals. This applies to rings of integral elements `A⁺` and to rings of
definition. Conversely `A` is henselian as soon as one ring of definition is henselian along its
ideal of definition, which for a Tate ring means that `(A₀, ϖ A₀)` is a henselian pair.

The comparison runs in three steps. First, the radical of `I` is `B ∩ A°°`, and henselianity
depends only on the radical. Second, every topologically nilpotent element has all large powers in
the open subring `B`. So `B → B + A°°` is integral and injective, and two maps from `B + A°°` to a
field that agree on `B` are equal; hence it induces a universal homeomorphism of spectra, along
which henselian pairs descend. Third, `A°°` is an ideal of both `B + A°°` and `A°`, and a
henselian pair depends only on its ideal as a non-unital ring. No completeness, noetherian or Tate
hypothesis is used, and `A°` may be unbounded.

For a Huber ring `A`, the open radical ideals of `B` are exactly those containing `B ∩ A°°`
(`TauCeti.Huber.isOpen_iff_setOf_isTopologicallyNilpotent_coe_subset_of_isRadical`). Consequently
`Spec B` is henselian along the closed set of its open prime ideals exactly when `A` is
henselian. These are the four equivalent conditions with which Huber opens §3.1.

## Main results

* `TauCeti.Huber.radical_eq_comap_topologicallyNilpotentIdeal`: the radical of an open ideal
  `I ⊆ A°°` of a subring `B ⊆ A°` is `B ∩ A°°`.
* `TauCeti.Huber.henselianRing_comap_topologicallyNilpotentIdeal_iff`: for an open subring
  `B ⊆ A°`, `(B, B ∩ A°°)` is henselian if and only if `A` is.
* `TauCeti.Huber.henselianRing_iff_isHenselian`: a henselian datum `(B, I)` is a henselian pair if
  and only if `A` is henselian.
* `TauCeti.Huber.henselianRing_of_isOpen_subring`: if `A` is henselian, every open subring of `A°`
  is henselian along every ideal of topologically nilpotent elements.
* `TauCeti.Huber.PairOfDefinition.henselianRing_iff_isHenselian`: `A` is henselian if and only if
  a ring of definition is henselian along its ideal of definition.
* `TauCeti.Huber.henselianRing_span_singleton_iff_isHenselian`: for an open bounded subring `A₀`
  containing a pseudouniformizer `ϖ`, `A` is henselian if and only if `(A₀, ϖ A₀)` is a henselian
  pair.
* `TauCeti.Huber.henselianRing_iff_of_forall_isPrime`: `B` is henselian along any ideal cutting
  out its open prime ideals if and only if `A` is henselian.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, §3.1, opening, p. 163.
* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, Lemma 7.2.3 and its proof.
* Stacks Project, Tag 0DYD, henselian pairs and smaller ideals.
* Stacks Project, Tag 09XK, henselian pairs and universal homeomorphisms.
-/

public section

open Topology AlgebraicGeometry TauCeti.AlgebraicGeometry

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
    exact (isTopologicallyNilpotent_pow_iff n.succ_ne_zero).mp (by exact_mod_cast this)
  · intro hx
    -- `x` is also topologically nilpotent in the subspace topology, so a power of it lies in `I`.
    have hx' : IsTopologicallyNilpotent x := isTopologicallyNilpotent_mk x.property hx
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
elements, the pair `(B, B ∩ A°°)` is henselian if and only if `A` is henselian, that is, if and
only if `(A°, A°°)` is a henselian pair. -/
theorem henselianRing_comap_topologicallyNilpotentIdeal_iff {B : Subring A}
    (hB : IsOpen (B : Set A)) (hle : B ≤ powerBoundedSubring A) :
    HenselianRing B ((topologicallyNilpotentIdeal A).comap (Subring.inclusion hle)) ↔
      IsHenselian A := by
  rw [isHenselian_iff]
  set S := addTopologicallyNilpotent hle
  have hSA := addTopologicallyNilpotent_le hle
  let : Algebra B S := (Subring.inclusion (le_addTopologicallyNilpotent hle)).toAlgebra
  have : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap B S))) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact isUniversalHomeomorphism_inclusion hB hle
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
  rw [← Ideal.henselianRing_map_iff_of_isUniversalHomeomorphism (R := S),
    Ideal.henselianRing_iff_of_radical_eq (J := J)
      (le_antisymm (Ideal.radical_mono hIJ) (Ideal.radical_le_radical_iff.mpr hJI))]
  -- `A°°` is an ideal of both `S` and `A°`.
  refine (Subring.inclusion hSA).henselianRing_iff_of_bijOn
    ⟨fun _ hx ↦ Ideal.mem_comap.mp hx, (Subring.inclusion_injective hSA).injOn, fun y hy ↦ ?_⟩
  have hy' : IsTopologicallyNilpotent (y : A) := by simpa using hy
  exact ⟨⟨y, mem_addTopologicallyNilpotent hle hy'⟩, by simpa [J] using hy', rfl⟩

/-- **Henselian data.** Let `B ⊆ A°` be an open subring and `I` an open ideal of `B` consisting of
topologically nilpotent elements. Then `(B, I)` is a henselian pair if and only if `A` is
henselian. In particular one such datum is a henselian pair if and only if all of them are. -/
theorem henselianRing_iff_isHenselian {B : Subring A}
    (hB : IsOpen (B : Set A)) (hle : B ≤ powerBoundedSubring A) {I : Ideal B}
    (hIo : IsOpen (I : Set B)) (hI : ∀ x ∈ I, IsTopologicallyNilpotent (x : A)) :
    HenselianRing B I ↔ IsHenselian A := by
  rw [← henselianRing_comap_topologicallyNilpotentIdeal_iff hB hle,
    ← Ideal.henselianRing_radical_iff, radical_eq_comap_topologicallyNilpotentIdeal hle hIo hI]

/-! ### Henselian data of a henselian ring -/

/-- **Henselian rings have henselian data.** If `A` is henselian, then every open subring
`B ⊆ A°` is henselian along every ideal whose elements are topologically nilpotent in `A`. The
ideal need not be open. -/
theorem henselianRing_of_isOpen_subring [IsHenselian A] {B : Subring A}
    (hB : IsOpen (B : Set A)) (hle : B ≤ powerBoundedSubring A) {I : Ideal B}
    (hI : ∀ x ∈ I, IsTopologicallyNilpotent (x : A)) : HenselianRing B I :=
  have := (henselianRing_comap_topologicallyNilpotentIdeal_iff hB hle).mpr ‹_›
  Ideal.henselianRing_of_le (I := (topologicallyNilpotentIdeal A).comap (Subring.inclusion hle))
    fun x hx ↦ by simpa using hI x hx

/-- An open subring of the power-bounded elements of a henselian ring is henselian along the
principal ideal of any of its elements that is topologically nilpotent in the ambient ring, for
instance a pseudouniformizer of a Tate ring. -/
theorem henselianRing_span_singleton_of_isOpen_subring [IsHenselian A] {B : Subring A}
    (hB : IsOpen (B : Set A)) (hle : B ≤ powerBoundedSubring A)
    (ϖ : B) (hϖ : IsTopologicallyNilpotent (ϖ : A)) :
    HenselianRing B (Ideal.span {ϖ}) := by
  refine henselianRing_of_isOpen_subring hB hle fun x hx ↦ ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  exact (mem_powerBoundedSubring.mp (hle c.property)).isTopologicallyNilpotent_mul hϖ

/-- A ring of integral elements `A⁺` of a henselian ring is henselian along every ideal whose
elements are topologically nilpotent in the ambient ring, for instance `A⁺ ∩ A°°`. The ring of
integral elements plays no role in whether a Huber pair `(A, A⁺)` is henselian. -/
theorem IsRingOfIntegralElements.henselianRing [IsHenselian A] {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) {I : Ideal Aplus}
    (hI : ∀ x ∈ I, IsTopologicallyNilpotent (x : A)) :
    HenselianRing Aplus I :=
  henselianRing_of_isOpen_subring h.isOpen h.le_powerBoundedSubring hI

/-- **Henselianity via a pair of definition.** A ring `A` is henselian exactly when a ring of
definition `A₀` is henselian along its ideal of definition `J`. Henselianity only sees the radical
`√J = A₀ ∩ A°°`. -/
theorem PairOfDefinition.henselianRing_iff_isHenselian (P : PairOfDefinition A) :
    HenselianRing P.ringOfDefinition P.idealOfDefinition ↔ IsHenselian A := by
  have hrad : P.idealOfDefinition.radical =
      (topologicallyNilpotentIdeal A).comap (Subring.inclusion P.le_powerBoundedSubring) := by
    ext x
    simpa using P.mem_radical_idealOfDefinition_iff
  rw [← Ideal.henselianRing_radical_iff, hrad,
    henselianRing_comap_topologicallyNilpotentIdeal_iff P.isOpen_ringOfDefinition]

/-- **The Tate case.** Let `A₀` be an open bounded subring of `A` containing a pseudouniformizer
`ϖ`. Then `A` is henselian exactly when `(A₀, ϖ A₀)` is a henselian pair. -/
theorem henselianRing_span_singleton_iff_isHenselian {A₀ : Subring A}
    (hA₀ : IsOpen (A₀ : Set A)) (hb : IsBounded (A₀ : Set A)) {ϖ : A}
    (hϖ : IsPseudoUniformizer ϖ) (hϖA₀ : ϖ ∈ A₀) :
    HenselianRing A₀ (Ideal.span {⟨ϖ, hϖA₀⟩}) ↔ IsHenselian A := by
  have hle : A₀ ≤ powerBoundedSubring A := fun _ ha ↦
    mem_powerBoundedSubring.mpr (hb.isPowerBounded_of_mem ha)
  refine henselianRing_iff_isHenselian hA₀ hle ?_ fun x hx ↦ ?_
  · simpa using ((isAdic_iff.mp
      (A₀.isAdic_span_singleton_of_isOpen_of_isBounded hA₀ hb hϖ hϖA₀)).1 1)
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact (mem_powerBoundedSubring.mp (hle c.property)).isTopologicallyNilpotent_mul
      hϖ.isTopologicallyNilpotent

/-! ### Henselian along the open prime ideals -/

section IsHuberRing

variable [IsHuberRing A]

/-- **Henselian along the open primes.** Let `B ⊆ A°` be an open subring of a Huber ring and `J`
an ideal of `B` whose zero locus is the set of open prime ideals. Then `(B, J)` is a henselian pair
if and only if `A` is henselian. -/
theorem henselianRing_iff_of_forall_isPrime {B : Subring A} (hB : IsOpen (B : Set A))
    (hle : B ≤ powerBoundedSubring A) {J : Ideal B}
    (hJ : ∀ p : Ideal B, p.IsPrime → (J ≤ p ↔ IsOpen (p : Set B))) :
    HenselianRing B J ↔ IsHenselian A := by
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
