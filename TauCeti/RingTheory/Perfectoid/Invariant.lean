/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow
public import TauCeti.RingTheory.Huber.Pair.Invariant
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.RingTheory.Invariant.Frobenius

/-!
# Invariants of perfectoid Tate rings under finite groups

Let a finite group `G` act on a complete Hausdorff Tate ring `A` by continuous ring automorphisms,
and let `Aᴳ` be the fixed subring with the subspace topology, a complete Tate ring
(`TauCeti.Huber.isTateRing_fixedPoints`). When `A` is perfectoid, so is `Aᴳ`, with no condition
on the order of `G`. The proof works directly in `A°`, without tilting.

* **Invariant pseudouniformisers.** If `(u ^ n) ^ m ∣ p` in `A°` and `|G| ≤ n`, then the orbit
  product `N(u) = ∏ g, g • u` satisfies `N(u) ^ m ∣ p` in `(Aᴳ)°`: the divisibility holds after
  raising both sides to the `n`-th power, and `A°` is integrally closed in `A`.
* **Groups of order `p ^ k`.** Take `m = p ^ (k + 1)` and `ϖ = N(u)` as above. For `x ∈ (Aᴳ)°`,
  take a `p ^ (k + 1)`-st root `y` of `x` modulo `p` in `A°`. The translates of `y ^ p` agree
  modulo `ϖ ^ p`, so `N(y) ^ p` agrees with `x` modulo `ϖ ^ p`. This gives Frobenius
  surjectivity in the fixed ring.
* **Descent along a subgroup of index prime to `p`.** If `H ≤ G` has index `m` prime to `p` and
  `Aᴴ` is perfectoid, then so is `Aᴳ`
  (`TauCeti.Perfectoid.IsPerfectoidTateRing.fixedPoints_of_not_dvd_index`). The invariant
  pseudouniformiser handles the divisibility condition and uniformity descends from `Aᴴ`. For
  Frobenius, write `x ∈ (Aᴳ)°` as `y ^ p + p z` in `(Aᴴ)°` and apply the relative trace
  `T(a) = ∑ q : G ⧸ H, q.out • a`, which takes `Aᴴ` to `Aᴳ`: `m x = ∑ (q.out • y) ^ p + p T(z)`,
  and `∑ (q.out • y) ^ p ≡ T(y) ^ p` modulo `p`. Since `m` is a unit modulo `p`, `x` is a `p`-th
  power modulo `ϖ ^ p` in `(Aᴳ)°`. Taking `H` a Sylow `p`-subgroup finishes the proof.

## Main results

* `TauCeti.Perfectoid.exists_isPseudoUniformizer_fixedPoints_pow_dvd_natCast`: an invariant
  pseudouniformiser with a prescribed power dividing `p` given a sufficiently deep root in `A`.
* `TauCeti.Perfectoid.exists_dvd_sub_pow_fixedPoints_of_card_eq_prime_pow`: Frobenius
  surjectivity for `p`-group invariants.
* `TauCeti.Perfectoid.exists_dvd_sub_pow_fixedPoints_of_not_dvd_index`: Frobenius surjectivity
  descends from `(Aᴴ)° ⧸ p` to `(Aᴳ)° ⧸ ϖ ^ p` along a subgroup of index prime to `p`.
* `TauCeti.Perfectoid.IsPerfectoidTateRing.fixedPoints`: invariants of perfectoid Tate rings
  under arbitrary finite groups are perfectoid.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory, II: imperfect period rings*,
  Theorem 3.3.26: invariants of a perfectoid ring under a finite group are perfectoid.
* D. Hansen, *Quotients of adic spaces by finite groups*, Math. Res. Lett. 28 (2021),
  Theorems 3.5 and 3.6.
-/

public section

open TauCeti.Huber

namespace TauCeti.Perfectoid

section Topological

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]

/-- If a pseudouniformiser `u ∈ A°` satisfies `(u ^ n) ^ m ∣ p` with `|G| ≤ n`, there is an
invariant pseudouniformiser `ϖ ∈ (Aᴳ)°` with `ϖ ^ m ∣ p` in `(Aᴳ)°`. -/
theorem exists_isPseudoUniformizer_fixedPoints_pow_dvd_natCast {p m n : ℕ}
    {u : powerBoundedSubring A} (hu : IsPseudoUniformizer (u : A))
    (hn : Nat.card G ≤ n) (hdvd : (u ^ n) ^ m ∣ (p : powerBoundedSubring A)) :
    ∃ ϖ : powerBoundedSubring (FixedPoints.subring A G),
      IsPseudoUniformizer (ϖ : FixedPoints.subring A G) ∧
        ϖ ^ m ∣ (p : powerBoundedSubring (FixedPoints.subring A G)) := by
  have := Fintype.ofFinite G
  have hn0 : n ≠ 0 := (Nat.card_pos.trans_le hn).ne'
  have hw := hu.orbitProd G
  have hcoe : ↑(orbitProd G u) = orbitProd G (u : A) := by
    simp only [orbitProd_def, SubmonoidClass.coe_finsetProd]
    exact Finset.prod_congr rfl fun g _ ↦ (IsInvariantSubring.subtypeHom G _).map_smul g u
  -- Multiply divisibilities in `A°`, then remove the common exponent `n`.
  have hprod : (orbitProd G u ^ m) ^ n ∣ (p : powerBoundedSubring A) ^ n := by
    refine Dvd.dvd.trans ?_ (pow_dvd_pow _ hn)
    rw [pow_right_comm, orbitProd_def, ← Finset.prod_pow, ← Finset.prod_pow]
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun g _ ↦ ?_
    simpa only [map_pow, map_natCast, MulSemiringAction.toRingHom_apply] using
      map_dvd (MulSemiringAction.toRingHom G (powerBoundedSubring A) g) hdvd
  have hunit : IsUnit (algebraMap (powerBoundedSubring A) A (orbitProd G u ^ m)) := by
    rw [Algebra.algebraMap_ofSubsemiring_apply, Subring.coe_pow, hcoe]
    exact hw.isUnit.pow m
  obtain ⟨d, hd⟩ := (IsIntegrallyClosedIn.pow_dvd_pow_iff hn0 hunit).mp hprod
  refine ⟨⟨⟨_, orbitProd_mem_subring G (u : A)⟩, mem_powerBoundedSubring_fixedPoints.mpr
    (.of_isTopologicallyNilpotent hw.isTopologicallyNilpotent)⟩, hu.orbitProd_fixedPoints G, ?_⟩
  exact (dvd_powerBoundedSubring_fixedPoints_iff (hw.isUnit.pow m)).mpr
    ⟨_, mem_powerBoundedSubring.mp d.property, by simpa [hcoe] using congrArg Subtype.val hd⟩

end Topological

section FrobeniusModP

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]

omit [Finite G] in
/-- The relative trace computation behind
`TauCeti.Perfectoid.exists_dvd_sub_pow_fixedPoints_of_not_dvd_index`: if `X ∈ Aᴳ` is
`Y ^ p + p Z` with `Y` and `Z` power-bounded, then `[G : H] X ≡ T(Y) ^ p` modulo `p A°`, where
`T(Y) = ∑ q : G ⧸ H, q.out • Y`. -/
private theorem exists_natCast_index_mul_sub_pow_eq {p : ℕ} (hp : p.Prime) (H : Subgroup G)
    [Fintype (G ⧸ H)] {X Y Z : A} (hX : ∀ g : G, g • X = X) (hY : IsPowerBounded Y)
    (hZ : IsPowerBounded Z) (hXYZ : X = Y ^ p + p * Z) :
    ∃ D : A, IsPowerBounded D ∧
      (H.index : A) * X - (∑ q : G ⧸ H, q.out • Y) ^ p = p * D := by
  -- `T(Y) ^ p - ∑ (q.out • Y) ^ p = p E` with `E ∈ A°`.
  obtain ⟨E, hE⟩ := natCast_dvd_sum_pow_sub_sum_pow hp Finset.univ fun q : G ⧸ H ↦
    (⟨q.out • Y, mem_powerBoundedSubring.mpr (hY.smul q.out)⟩ : powerBoundedSubring A)
  have hE' : (∑ q : G ⧸ H, q.out • Y) ^ p - ∑ q : G ⧸ H, (q.out • Y) ^ p = p * (E : A) := by
    simpa using congrArg Subtype.val hE
  refine ⟨∑ q : G ⧸ H, q.out • Z - E, ?_, ?_⟩
  · rw [← mem_powerBoundedSubring]
    exact sub_mem (Subring.sum_mem _ fun q _ ↦ mem_powerBoundedSubring.mpr (hZ.smul q.out))
      E.property
  -- `[G : H] X = ∑ q.out • X = ∑ (q.out • Y) ^ p + p ∑ q.out • Z`.
  have hsum : ∑ q : G ⧸ H, q.out • X = (H.index : A) * X := by
    simp [hX, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hgp (g : G) : g • (p : A) = p := map_natCast (MulSemiringAction.toRingHom G A g) p
  rw [← hsum]
  conv_lhs => enter [1, 2, q]; rw [hXYZ, smul_add, smul_pow', smul_mul', hgp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination -hE'

/-- **Frobenius surjectivity descends along a subgroup of index prime to `p`.** Let `H ≤ G` be a
subgroup whose index is prime to the prime `p`, such that every element of `(Aᴴ)°` is a `p`-th
power modulo `p`. Let `ϖ ∈ (Aᴳ)°` be a unit of `A` with `ϖ ^ p ∣ p` in `(Aᴳ)°`. Then every
element of `(Aᴳ)°` is a `p`-th power modulo `ϖ ^ p`. If `x = y ^ p + p z` in `(Aᴴ)°`, a `p`-th
root of `x` modulo `ϖ ^ p` is `c T(y)`, where `T(y) = ∑ q : G ⧸ H, q.out • y` is the relative
trace and `c` inverts the index modulo `p`. -/
theorem exists_dvd_sub_pow_fixedPoints_of_not_dvd_index {p : ℕ} [hp : Fact p.Prime]
    {H : Subgroup G} (hH : ¬p ∣ H.index)
    (hfrob : ∀ x : powerBoundedSubring (FixedPoints.subring A H),
      ∃ y, (p : powerBoundedSubring (FixedPoints.subring A H)) ∣ x - y ^ p)
    {ϖ : powerBoundedSubring (FixedPoints.subring A G)}
    (hϖ : IsUnit ((ϖ : FixedPoints.subring A G) : A))
    (hdvd : ϖ ^ p ∣ (p : powerBoundedSubring (FixedPoints.subring A G)))
    (x : powerBoundedSubring (FixedPoints.subring A G)) : ∃ y, ϖ ^ p ∣ x - y ^ p := by
  classical
  have := Fintype.ofFinite G
  set X : A := ((x : FixedPoints.subring A G) : A)
  have hXG : ∀ g : G, g • X = X := (x : FixedPoints.subring A G).property
  have hXpb : IsPowerBounded X := mem_powerBoundedSubring_fixedPoints.mp x.property
  -- A `p`-th root `y` of `x` modulo `p` in `(Aᴴ)°`, and its relative trace `T`.
  obtain ⟨y, z, hyz⟩ := hfrob ⟨⟨X, fun h ↦ hXG h⟩, mem_powerBoundedSubring_fixedPoints.mpr hXpb⟩
  have hXYZ : X = ((y : FixedPoints.subring A H) : A) ^ p + p * (z : FixedPoints.subring A H) := by
    have h := congrArg (fun t : powerBoundedSubring (FixedPoints.subring A H) ↦
      ((t : FixedPoints.subring A H) : A)) hyz
    push_cast at h
    linear_combination h
  set T : A := ∑ q : G ⧸ H, q.out • ((y : FixedPoints.subring A H) : A)
  have hTG : ∀ g : G, g • T = T :=
    Subgroup.smul_sum_out_smul fun h hh ↦ (y : FixedPoints.subring A H).property ⟨h, hh⟩
  have hTpb : IsPowerBounded T := by
    rw [← mem_powerBoundedSubring]
    exact Subring.sum_mem _ fun q _ ↦ mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring_fixedPoints.mp y.property).smul q.out)
  obtain ⟨D, hDpb, hD⟩ := exists_natCast_index_mul_sub_pow_eq hp.out H hXG
    (mem_powerBoundedSubring_fixedPoints.mp y.property)
    (mem_powerBoundedSubring_fixedPoints.mp z.property) hXYZ
  -- Hence `ϖ ^ p ∣ [G : H] x - T ^ p` in `(Aᴳ)°`, and the index can be divided out.
  obtain ⟨e, he⟩ := id hdvd
  have he' : (p : A) =
      ((ϖ : FixedPoints.subring A G) : A) ^ p * ((e : FixedPoints.subring A G) : A) := by
    simpa using congrArg (fun t : powerBoundedSubring (FixedPoints.subring A G) ↦
      ((t : FixedPoints.subring A G) : A)) he
  set T' : powerBoundedSubring (FixedPoints.subring A G) :=
    ⟨⟨T, hTG⟩, mem_powerBoundedSubring_fixedPoints.mpr hTpb⟩
  refine exists_dvd_sub_pow_of_dvd_natCast_mul_sub_pow hp.out hH hdvd (t := T') <|
    (dvd_powerBoundedSubring_fixedPoints_iff (hϖ.pow p)).mpr
      ⟨_, (mem_powerBoundedSubring_fixedPoints.mp e.property).mul hDpb, ?_⟩
  push_cast
  rw [hD, he', mul_assoc]

variable (G) in
/-- The inclusion `(Aᴳ)° → A°` of power-bounded subrings. -/
private def powerBoundedSubringInclusion :
    powerBoundedSubring (FixedPoints.subring A G) →+* powerBoundedSubring A :=
  (FixedPoints.subring A G).subtype.restrict _ _ fun _ hx ↦
    mem_powerBoundedSubring.mpr (mem_powerBoundedSubring_fixedPoints.mp hx)

/-- **Frobenius for `p`-group invariants.** Suppose `|G| = p ^ k` and Frobenius is surjective
on `A° ⧸ p`. For any power-bounded invariant unit `ϖ` of `A` with `ϖ ^ p ^ (k + 1) ∣ p` in
`(Aᴳ)°`, every element of `(Aᴳ)°` is a `p`-th power modulo `ϖ ^ p` there. No choice of
compatible roots of `ϖ` is required. -/
theorem exists_dvd_sub_pow_fixedPoints_of_card_eq_prime_pow {p k : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p ^ k)
    (hfrob : ∀ x : powerBoundedSubring A, ∃ y, (p : powerBoundedSubring A) ∣ x - y ^ p)
    {ϖ : powerBoundedSubring (FixedPoints.subring A G)}
    (hϖ : IsUnit ((ϖ : FixedPoints.subring A G) : A))
    (hdvd : ϖ ^ p ^ (k + 1) ∣ (p : powerBoundedSubring (FixedPoints.subring A G)))
    (x : powerBoundedSubring (FixedPoints.subring A G)) : ∃ y, ϖ ^ p ∣ x - y ^ p := by
  have := Fintype.ofFinite G
  let ι := powerBoundedSubringInclusion (A := A) G
  have hx (g : G) : g • ι x = ι x := Subtype.ext ((x : FixedPoints.subring A G).property g)
  have hd : (ι ϖ ^ p) ^ p ^ k ∣ (p : powerBoundedSubring A) := by
    simpa only [map_pow, map_natCast, pow_succ' p k, pow_mul] using map_dvd ι hdvd
  -- Take an approximate root upstairs, then descend its orbit product.
  have hs := ((surjective_pow_modP_iff _).mpr hfrob).iterate (k + 1)
  rw [pow_iterate] at hs
  obtain ⟨y, hy⟩ := hs (Ideal.Quotient.mk _ (ι x))
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hy' : (p : powerBoundedSubring A) ∣ ι x - y ^ p ^ (k + 1) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_pow]
    exact hy.symm
  obtain ⟨z, hz⟩ := dvd_sub_orbitProd_pow_of_card_eq_prime_pow (A := A) hG
    (a := ι ϖ ^ p) (hϖ.pow p) hd hx hy'
  let w := orbitProd G y
  have hw : (w : A) ∈ FixedPoints.subring A G := fun g ↦
    congrArg Subtype.val (smul_orbitProd G g y)
  have hwpb := mem_powerBoundedSubring.mp w.property
  refine ⟨⟨⟨w, hw⟩, mem_powerBoundedSubring_fixedPoints.mpr hwpb⟩,
    (dvd_powerBoundedSubring_fixedPoints_iff (hϖ.pow p)).mpr
      ⟨z, mem_powerBoundedSubring.mp z.property, ?_⟩⟩
  simpa only [AddSubgroupClass.coe_sub, Subring.coe_pow, Subring.coe_mul, ι, w,
    powerBoundedSubringInclusion, RingHom.coe_restrict_apply, Subring.subtype_apply] using
    congrArg Subtype.val hz

end FrobeniusModP

section Perfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]

/-- **Invariants under a subgroup of index prime to `p`.** Let a finite group `G` act on a complete
Hausdorff Tate ring `A` by continuous ring automorphisms, and let `H ≤ G` be a subgroup whose index
is prime to `p`. If the fixed subring `Aᴴ` is a perfectoid Tate ring, then so is `Aᴳ`. -/
theorem IsPerfectoidTateRing.fixedPoints_of_not_dvd_index (H : Subgroup G) (hH : ¬p ∣ H.index)
    [IsPerfectoidTateRing p (FixedPoints.subring A H)] :
    IsPerfectoidTateRing p (FixedPoints.subring A G) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have := IsPerfectoidTateRing.isUniform p (R := FixedPoints.subring A H)
  obtain ⟨ϖ₀, hϖ₀, hmem⟩ := exists_isPseudoUniformizer_mem_fixedPoints (A := A) G
  have : IsUniform (FixedPoints.subring A G) :=
    Subring.isUniform_of_le (T := FixedPoints.subring A H) (fun _ hx h ↦ hx h) hϖ₀ hmem
  -- A root `ϖ_H ^ (1 / p ^ n)` of a pseudouniformiser of `Aᴴ` with compatible roots, for
  -- `|G| ≤ p ^ n`, gives an invariant pseudouniformiser with `ϖ ^ p ∣ p` in `(Aᴳ)°`.
  obtain ⟨ϖH⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := FixedPoints.subring A H)
  have hn : Nat.card G ≤ p ^ Nat.card G := (Nat.lt_pow_self hp.one_lt).le
  set u := powerBoundedSubringInclusion H (ϖH.rootPB (Nat.card G))
  have hu : IsPseudoUniformizer (u : A) := by
    have h := (ϖH.isPseudoUniformizer_root (Nat.card G)).map
      (φ := (FixedPoints.subring A H).subtype) continuous_subtypeVal
    rwa [← PseudoUniformizerRoots.coe_rootPB] at h
  have hdvd : (u ^ p ^ Nat.card G) ^ p ∣ (p : powerBoundedSubring A) := by
    rw [← map_pow, ϖH.rootPB_pow, ← map_natCast (powerBoundedSubringInclusion H)]
    exact map_dvd _ (ϖH.rootPB_pow_dvd 0)
  obtain ⟨ϖ, hϖ, hϖp⟩ := exists_isPseudoUniformizer_fixedPoints_pow_dvd_natCast hu hn hdvd
  exact .of_surjective ϖ hϖ hϖp <| exists_dvd_sub_pow_fixedPoints_of_not_dvd_index hH
    IsPerfectoidTateRing.exists_natCast_dvd_sub_pow
    (hϖ.isUnit.map (FixedPoints.subring A G).subtype) hϖp

/-- **Reduction to a Sylow subgroup.** If the fixed subring `Aᴾ` of a Sylow `p`-subgroup `P` of
`G` is a perfectoid Tate ring, then so is `Aᴳ`. -/
theorem IsPerfectoidTateRing.fixedPoints_of_sylow (P : Sylow p G)
    [IsPerfectoidTateRing p (FixedPoints.subring A (P : Subgroup G))] :
    IsPerfectoidTateRing p (FixedPoints.subring A G) :=
  fixedPoints_of_not_dvd_index (P : Subgroup G) P.not_dvd_index

variable [IsPerfectoidTateRing p A]

/-- **Invariants of a perfectoid Tate ring under a finite group are perfectoid**
(Kedlaya–Liu, Theorem 3.3.26). The action need only be continuous, with no restriction on
`|G|` and no perfectoid base field. -/
instance IsPerfectoidTateRing.fixedPoints : IsPerfectoidTateRing p (FixedPoints.subring A G) := by
  obtain ⟨P⟩ := (Sylow.nonempty : Nonempty (Sylow p G))
  suffices IsPerfectoidTateRing p (FixedPoints.subring A (P : Subgroup G)) from
    fixedPoints_of_sylow P
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsUniform (FixedPoints.subring A (P : Subgroup G)) := by
    rw [isUniform_iff_isBounded_powerBoundedSubring, powerBoundedSubring_fixedPoints]
    exact Subring.isBounded_preimage_subtype _ (isBounded_powerBoundedSubring p)
  -- Taking the orbit product costs `k` root levels; Frobenius descent needs another `k`.
  obtain ⟨t⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  have hd : (t.rootPB (k + k) ^ p ^ k) ^ p ^ (k + 1) ∣ (p : powerBoundedSubring A) := by
    rw [t.rootPB_add_pow, pow_succ, pow_mul, t.rootPB_pow]
    exact t.rootPB_pow_dvd 0
  obtain ⟨ϖ, hϖ, hdvd⟩ := exists_isPseudoUniformizer_fixedPoints_pow_dvd_natCast
    (G := (P : Subgroup G)) (u := t.rootPB (k + k))
    (by rw [t.coe_rootPB]; exact t.isPseudoUniformizer_root _) hk.le hd
  have hϖp := (pow_dvd_pow ϖ (Nat.le_self_pow (Nat.succ_ne_zero k) p)).trans hdvd
  exact .of_surjective ϖ hϖ hϖp (exists_dvd_sub_pow_fixedPoints_of_card_eq_prime_pow hk
    IsPerfectoidTateRing.exists_natCast_dvd_sub_pow
    (hϖ.isUnit.map (FixedPoints.subring A (P : Subgroup G)).subtype) hdvd)

end Perfectoid

end TauCeti.Perfectoid
