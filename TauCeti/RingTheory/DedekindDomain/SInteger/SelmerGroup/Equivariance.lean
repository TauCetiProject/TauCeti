/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
public import TauCeti.NumberTheory.ClassGroup.Equiv
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Transport

import TauCeti.RingTheory.Localization.Action
import TauCeti.RingTheory.Localization.FractionRing

/-!
# Equivariance and isomorphism transport for Selmer groups of Dedekind domains

An isomorphism `e : R ≃+* R'` of Dedekind domains induces an isomorphism
`σ = IsFractionRing.ringEquivOfRingEquiv e : K ≃+* K'` of their fraction fields, transports the
height one primes via `HeightOneSpectrum.equivOfRingEquiv e`, and preserves the adic valuations,
also modulo `n`. Whenever a set of primes `S : Set (HeightOneSpectrum R)` maps into (respectively
onto) `S' : Set (HeightOneSpectrum R')`, pushing power classes along `σ` maps `selmerGroup` into
`selmerGroup` (respectively yields a group isomorphism `selmerGroup.equivOfRingEquiv` between the
two Selmer groups, over the ring isomorphism `IsDedekindDomain.integerRingEquiv` of the rings of
`S`-integers).

The right-hand map `IsDedekindDomain.selmerGroup.toClassGroup` sends a Selmer class represented by
an `n`-divisible unit `u` to the ideal class of an `n`-th root of the principal fractional ideal
`(u)`. For `n ≠ 0` that root is unique, the invertible fractional ideals having unique `n`-th
roots; for `n = 0` the construction takes the unit ideal, and the class is trivial. Because
`FractionalIdeal.ringEquivOfRingEquiv` commutes with forming principal ideals and with `n`-th
powers, `toClassGroup` is functorial under `e` (`selmerGroup.toClassGroup_equivOfRingEquiv`), and
for the empty-set Selmer group `K⟮∅, n⟯` it is intertwined with `ClassGroup.mulEquiv e` on
`ClassGroup R` (`selmerGroup.toClassGroup_empty_equivOfRingEquiv`).

Specialising to a group `G` acting on `R` by ring automorphisms gives an action of `G` on
`selmerGroup K S n` for a `G`-stable `S`, and `G`-equivariance of `toClassGroup`
(`selmerGroup.mulAutAction`, `selmerGroup.toClassGroup_mulAutAction`), in particular for the
empty-set Selmer group (`selmerGroup.emptyMulAutAction`,
`selmerGroup.toClassGroup_emptyMulAutAction`). When `G` also acts on `K` compatibly with its action
on `R`, this is the action on power classes induced by the action on `K`
(`selmerGroup.coe_mulAutAction`).

The empty-set Selmer group `K⟮∅, n⟯` consists of the classes whose valuation is divisible by `n` at
every height one prime. It is not the unramified Kummer radical, the classes whose `n`-th roots
generate extensions unramified at every finite prime. That radical lies inside `K⟮∅, n⟯`, an
inclusion not formalized here; once it is established, the equivariance results below apply to the
radical by restriction.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_ringEquivOfRingEquiv` and
  `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_ringEquivOfRingEquiv`: the unit-valued
  and the modulo-`n` adic valuations transport along `e` and `σ`.
* `IsDedekindDomain.selmerGroup.equivOfRingEquiv`: the group isomorphism
  `selmerGroup K S n ≃* selmerGroup K' S' n` induced by `e`, with `_refl`, `_symm` and `_trans`.
* `IsDedekindDomain.selmerGroup.toClassGroup_equivOfRingEquiv` and
  `IsDedekindDomain.selmerGroup.toClassGroup_empty_equivOfRingEquiv`: functoriality of
  `toClassGroup` with respect to `ClassGroup.mulEquiv`.
* `IsDedekindDomain.selmerGroup.mulAutAction`,
  `IsDedekindDomain.selmerGroup.toClassGroup_mulAutAction`,
  `IsDedekindDomain.selmerGroup.emptyMulAutAction`, and
  `IsDedekindDomain.selmerGroup.toClassGroup_emptyMulAutAction`: for `G` acting on `R`, the action
  of `G` on `selmerGroup K S n` (for `G`-stable `S`, and unconditionally for `S = ∅`) and
  `G`-equivariance of `toClassGroup`.
* `IsDedekindDomain.selmerGroup.coe_mulAutAction`: for an action of `G` on `K` compatible with the
  one on `R`, the action of `g` on Selmer classes is the action of `g` on representatives.
-/

public section

open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K']

/-- **The nonzero adic valuation transports along a ring isomorphism.** With
`σ = IsFractionRing.ringEquivOfRingEquiv e` and `w` the image of `v` under `e`, the
multiplicative `w`-adic valuation `valuationOfNeZero` of the unit `σ u` agrees with
`v.valuationOfNeZero u`. -/
theorem valuationOfNeZero_ringEquivOfRingEquiv (e : R ≃+* R') {v : HeightOneSpectrum R}
    {w : HeightOneSpectrum R'} (hvw : w.asIdeal = Ideal.map e v.asIdeal) (u : Kˣ) :
    w.valuationOfNeZero
        (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv u) =
      v.valuationOfNeZero u := by
  apply WithZero.coe_injective
  rw [valuationOfNeZero_eq, valuationOfNeZero_eq, Units.coe_mapEquiv, RingEquiv.toMulEquiv_eq_coe,
    RingEquiv.coe_toMulEquiv]
  exact valuation_ringEquivOfRingEquiv e hvw (u : K)

/-- **The nonzero adic valuation transports to the transported prime `equivOfRingEquiv e v`.** -/
theorem valuationOfNeZero_equivOfRingEquiv (e : R ≃+* R') (v : HeightOneSpectrum R) (u : Kˣ) :
    (equivOfRingEquiv e v).valuationOfNeZero
        (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv u) =
      v.valuationOfNeZero u :=
  valuationOfNeZero_ringEquivOfRingEquiv e (asIdeal_equivOfRingEquiv e v) u

/-- **The modulo-`n` adic valuation transports along a ring isomorphism.** Pushing a power class
in `Kˣ ⧸ (powMonoidHom n).range` along `IsFractionRing.ringEquivOfRingEquiv e` commutes with
taking the modulo-`n` valuation at `w` when `w` is the image of `v` under `e`. -/
theorem valuationOfNeZeroMod_ringEquivOfRingEquiv (e : R ≃+* R') {v : HeightOneSpectrum R}
    {w : HeightOneSpectrum R'} (hvw : w.asIdeal = Ideal.map e v.asIdeal) (n : ℕ)
    (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :
    w.valuationOfNeZeroMod n
        (QuotientGroup.congrRangePowMonoidHom
          (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv) n x) =
      v.valuationOfNeZeroMod n x := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    rw [QuotientGroup.congrRangePowMonoidHom_mk, valuationOfNeZeroMod_mk, valuationOfNeZeroMod_mk,
      valuationOfNeZero_ringEquivOfRingEquiv e hvw]

/-- **The modulo-`n` adic valuation transports to the transported prime `equivOfRingEquiv e v`.** -/
theorem valuationOfNeZeroMod_equivOfRingEquiv (e : R ≃+* R') (v : HeightOneSpectrum R) (n : ℕ)
    (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :
    (equivOfRingEquiv e v).valuationOfNeZeroMod n
        (QuotientGroup.congrRangePowMonoidHom
          (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv) n x) =
      v.valuationOfNeZeroMod n x :=
  valuationOfNeZeroMod_ringEquivOfRingEquiv e (asIdeal_equivOfRingEquiv e v) n x

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.selmerGroup

open TauCeti.AlgebraicGeometry.WeilDivisor

section RingEquivTransport

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K']

/-- Pushing a Selmer class in `K⟮S, n⟯` forward along `σ = IsFractionRing.ringEquivOfRingEquiv e`
lands in `K'⟮S', n⟯` whenever `HeightOneSpectrum.equivOfRingEquiv e '' S ⊆ S'`. -/
theorem congrRangePowMonoidHom_mem_of_subset (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S ⊆ S') {n : ℕ}
    {x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range}
    (hx : x ∈ selmerGroup (R := R) (K := K) (S := S) (n := n)) :
    QuotientGroup.congrRangePowMonoidHom
        (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv) n x ∈
      selmerGroup (R := R') (K := K') (S := S') (n := n) := by
  intro w hwS'
  obtain ⟨v, rfl⟩ := (HeightOneSpectrum.equivOfRingEquiv e).surjective w
  rw [HeightOneSpectrum.valuationOfNeZeroMod_equivOfRingEquiv]
  exact hx v fun hv ↦ hwS' (hS (Set.mem_image_of_mem _ hv))

/-- A power class belongs to `K⟮S, n⟯` if and only if its pushforward along
`IsFractionRing.ringEquivOfRingEquiv e` belongs to `K'⟮S', n⟯`, when
`equivOfRingEquiv e '' S = S'`. -/
theorem congrRangePowMonoidHom_mem_iff (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') {n : ℕ}
    (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :
    QuotientGroup.congrRangePowMonoidHom
          (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv) n x ∈
        selmerGroup (R := R') (K := K') (S := S') (n := n) ↔
      x ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) := by
  refine ⟨fun hx v hvS ↦ ?_, congrRangePowMonoidHom_mem_of_subset e hS.subset⟩
  rw [← HeightOneSpectrum.valuationOfNeZeroMod_equivOfRingEquiv (K' := K') e v n x]
  refine hx _ ?_
  rw [← hS, (HeightOneSpectrum.equivOfRingEquiv e).injective.mem_set_image]
  exact hvS

private lemma selmerGroup_map_congrRangePowMonoidHom (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (n : ℕ) :
    (selmerGroup (R := R) (K := K) (S := S) (n := n)).map
        (QuotientGroup.congrRangePowMonoidHom
          (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv)
          n).toMonoidHom =
      selmerGroup (R := R') (K := K') (S := S') (n := n) := by
  let Φ := QuotientGroup.congrRangePowMonoidHom
    (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') e).toMulEquiv) n
  ext y
  rw [Subgroup.mem_map]
  refine ⟨?_, fun hy ↦ ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact congrRangePowMonoidHom_mem_of_subset e hS.subset hx
  · exact (congrRangePowMonoidHom_mem_iff (K := K) (K' := K') e hS (Φ.symm y)).mp
      (by rwa [Φ.apply_symm_apply])

variable (K K') in
/-- An isomorphism `e : R ≃+* R'` matching `S` with `S'` induces a group isomorphism between
Selmer groups `K⟮S, n⟯ ≃* K'⟮S', n⟯`. -/
noncomputable def equivOfRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (n : ℕ) :
    selmerGroup (R := R) (K := K) (S := S) (n := n) ≃*
      selmerGroup (R := R') (K := K') (S := S') (n := n) :=
  let Φ := QuotientGroup.congrRangePowMonoidHom
    (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') e).toMulEquiv) n
  ((selmerGroup (R := R) (K := K) (S := S) (n := n)).equivMapOfInjective
    Φ.toMonoidHom Φ.injective).trans
      (MulEquiv.subgroupCongr (selmerGroup_map_congrRangePowMonoidHom e hS n))

/-- Underneath the subgroup coercion, `selmerGroup.equivOfRingEquiv` is
`QuotientGroup.congrRangePowMonoidHom` along `IsFractionRing.ringEquivOfRingEquiv e`. -/
@[simp]
theorem coe_equivOfRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (n : ℕ)
    (x : selmerGroup (R := R) (K := K) (S := S) (n := n)) :
    (equivOfRingEquiv K K' e hS n x : K'ˣ ⧸ (powMonoidHom n : K'ˣ →* K'ˣ).range) =
      QuotientGroup.congrRangePowMonoidHom
        (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv) n
        (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :=
  (rfl)

/-- `selmerGroup.equivOfRingEquiv` sends the class of an `n`-divisible unit to the class of its
transported `n`-divisible unit. -/
@[simp]
theorem equivOfRingEquiv_fromUnitsNDivisible (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (n : ℕ)
    (u : unitsNDivisible (S.integer K) K n) :
    equivOfRingEquiv K K' e hS n (fromUnitsNDivisible K S n u) =
      fromUnitsNDivisible K' S' n (unitsNDivisibleEquiv K K' (integerRingEquiv K K' e hS) n u) := by
  ext1
  rw [coe_equivOfRingEquiv, coe_fromUnitsNDivisible, coe_fromUnitsNDivisible,
    QuotientGroup.congrRangePowMonoidHom_mk, coe_unitsNDivisibleEquiv,
    ringEquivOfRingEquiv_integerRingEquiv e hS]

/-- The identity isomorphism induces the identity on `selmerGroup`. -/
@[simp]
theorem equivOfRingEquiv_refl (S : Set (HeightOneSpectrum R)) (n : ℕ) :
    equivOfRingEquiv K K (RingEquiv.refl R) (S' := S)
        (by rw [HeightOneSpectrum.equivOfRingEquiv_refl, Equiv.coe_refl, Set.image_id]) n =
      MulEquiv.refl _ := by
  ext x
  obtain ⟨u, rfl⟩ := fromUnitsNDivisible_surjective K S n x
  rw [coe_equivOfRingEquiv, coe_fromUnitsNDivisible, MulEquiv.refl_apply,
    coe_fromUnitsNDivisible, QuotientGroup.congrRangePowMonoidHom_mk,
    IsFractionRing.ringEquivOfRingEquiv_refl]
  exact congrArg QuotientGroup.mk (Units.ext (by simp))

/-- The inverse of `equivOfRingEquiv e` is `equivOfRingEquiv e.symm`. -/
@[simp]
theorem equivOfRingEquiv_symm (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (n : ℕ) :
    (equivOfRingEquiv K K' e hS n).symm =
      equivOfRingEquiv K' K e.symm (HeightOneSpectrum.image_equivOfRingEquiv_symm e hS) n := by
  refine MulEquiv.ext fun y ↦ ?_
  rw [MulEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [coe_equivOfRingEquiv, coe_equivOfRingEquiv,
    ← TauCeti.IsFractionRing.unitsMapEquiv_ringEquivOfRingEquiv_symm,
    ← QuotientGroup.congrRangePowMonoidHom_symm, MulEquiv.apply_symm_apply]

/-- Composition of `selmerGroup.equivOfRingEquiv` along two ring isomorphisms. -/
theorem equivOfRingEquiv_trans {R'' K'' : Type*} [CommRing R''] [IsDedekindDomain R'']
    [Field K''] [Algebra R'' K''] [IsFractionRing R'' K'']
    (e : R ≃+* R') (e' : R' ≃+* R'')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    {S'' : Set (HeightOneSpectrum R'')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S')
    (hS' : HeightOneSpectrum.equivOfRingEquiv e' '' S' = S'') (n : ℕ) :
    (equivOfRingEquiv K K' e hS n).trans (equivOfRingEquiv K' K'' e' hS' n) =
      equivOfRingEquiv K K'' (e.trans e')
        (by rw [HeightOneSpectrum.equivOfRingEquiv_trans, Equiv.coe_trans, Set.image_comp, hS, hS'])
        n := by
  ext x
  obtain ⟨u, rfl⟩ := fromUnitsNDivisible_surjective K S n x
  rw [MulEquiv.trans_apply, coe_equivOfRingEquiv, coe_equivOfRingEquiv, coe_equivOfRingEquiv,
    coe_fromUnitsNDivisible, QuotientGroup.congrRangePowMonoidHom_mk,
    QuotientGroup.congrRangePowMonoidHom_mk, QuotientGroup.congrRangePowMonoidHom_mk,
    IsFractionRing.ringEquivOfRingEquiv_comp K K' K'' e e']
  exact congrArg QuotientGroup.mk (Units.ext (by simp))

/-- **Functoriality of `selmerGroup.toClassGroup`.** Passing to the `S`-integer class group via
`toClassGroup` intertwines `selmerGroup.equivOfRingEquiv` with
`ClassGroup.mulEquiv (integerRingEquiv ...)`. -/
theorem toClassGroup_equivOfRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (n : ℕ)
    (x : selmerGroup (R := R) (K := K) (S := S) (n := n)) :
    ClassGroup.mulEquiv (integerRingEquiv K K' e hS) (toClassGroup K S n x) =
      toClassGroup K' S' n (equivOfRingEquiv K K' e hS n x) := by
  obtain ⟨u, rfl⟩ := fromUnitsNDivisible_surjective K S n x
  rw [toClassGroup_fromUnitsNDivisible, equivOfRingEquiv_fromUnitsNDivisible,
    toClassGroup_fromUnitsNDivisible,
    nthRootClass_unitsNDivisibleEquiv K' (integerRingEquiv K K' e hS) n u]

/-- **Functoriality into the base class group, for the empty-set Selmer group.** For `S = ∅`,
composing `toClassGroup` with `ClassGroup.mulEquiv (integerEmptyEquiv R K)` into `ClassGroup R`
intertwines `selmerGroup.equivOfRingEquiv` with `ClassGroup.mulEquiv e`. -/
theorem toClassGroup_empty_equivOfRingEquiv (e : R ≃+* R') (n : ℕ)
    (x : selmerGroup (R := R) (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) :
    ClassGroup.mulEquiv e
        (ClassGroup.mulEquiv (integerEmptyEquiv R K) (toClassGroup K ∅ n x)) =
      ClassGroup.mulEquiv (integerEmptyEquiv R' K')
        (toClassGroup K' ∅ n (equivOfRingEquiv K K' e (Set.image_empty _) n x)) := by
  rw [← ClassGroup.mulEquiv_trans_apply, integerEmptyEquiv_trans_ringEquiv (K := K) (K' := K') e,
    ClassGroup.mulEquiv_trans_apply, toClassGroup_equivOfRingEquiv e (Set.image_empty _) n x]

end RingEquivTransport

section GroupAction

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {G : Type*} [Group G] [MulSemiringAction G R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable (G K) in
/-- **The `G`-action on a `G`-stable Selmer group `K⟮S, n⟯`.** When `G` acts on `R` by ring
automorphisms and stabilizes `S` setwise, it acts by group automorphisms on `selmerGroup K S n`:
the element `g` acts by `selmerGroup.equivOfRingEquiv` along the automorphism `g` of `R`. For an
action of `G` on `K` compatible with the one on `R`, this is the action on power classes induced
by the action on `K` (`coe_mulAutAction`). -/
noncomputable def mulAutAction (S : Set (HeightOneSpectrum R))
    (hS : ∀ g : G, g • S = S) (n : ℕ) :
    G →* MulAut (selmerGroup (R := R) (K := K) (S := S) (n := n)) where
  toFun g := equivOfRingEquiv K K (MulSemiringAction.toRingEquiv G R g)
    ((HeightOneSpectrum.image_equivOfRingEquiv_toRingEquiv g S).trans (hS g)) n
  map_one' := by
    rw [MulAut.one_def, ← equivOfRingEquiv_refl S n]
    -- the image hypotheses on the two sides agree by proof irrelevance
    simp only [map_one, RingAut.one_eq_refl]
  map_mul' g h := by
    have hgh : MulSemiringAction.toRingEquiv G R (g * h) =
        (MulSemiringAction.toRingEquiv G R h).trans (MulSemiringAction.toRingEquiv G R g) :=
      map_mul _ g h
    rw [MulAut.mul_def, equivOfRingEquiv_trans]
    -- the image hypotheses on the two sides agree by proof irrelevance
    simp only [hgh]

/-- `mulAutAction G K S hS n g` is `selmerGroup.equivOfRingEquiv` along the automorphism `g` of
`R`. -/
theorem mulAutAction_apply (S : Set (HeightOneSpectrum R)) (hS : ∀ g : G, g • S = S) (n : ℕ)
    (g : G) :
    mulAutAction G K S hS n g =
      equivOfRingEquiv K K (MulSemiringAction.toRingEquiv G R g)
        ((HeightOneSpectrum.image_equivOfRingEquiv_toRingEquiv g S).trans (hS g)) n :=
  (rfl)

/-- **Equivariance of `toClassGroup` for a `G`-stable set `S`.** When `G` stabilizes `S` setwise,
`toClassGroup K S n` intertwines `mulAutAction G K S hS n g` with `ClassGroup.mulEquiv` of the
restricted action on `S.integer K`. -/
theorem toClassGroup_mulAutAction {S : Set (HeightOneSpectrum R)} (hS : ∀ g : G, g • S = S)
    (n : ℕ) (g : G) (x : selmerGroup (R := R) (K := K) (S := S) (n := n)) :
    ClassGroup.mulEquiv
        (integerRingEquiv K K (MulSemiringAction.toRingEquiv G R g)
          ((HeightOneSpectrum.image_equivOfRingEquiv_toRingEquiv g S).trans (hS g)))
        (toClassGroup K S n x) =
      toClassGroup K S n (mulAutAction G K S hS n g x) := by
  rw [mulAutAction_apply]
  exact toClassGroup_equivOfRingEquiv (MulSemiringAction.toRingEquiv G R g) _ n x

variable (G K) in
/-- **The `G`-action on the empty-set Selmer group `K⟮∅, n⟯`.** When `G` acts on `R` by ring
automorphisms, it stabilizes the empty set of primes and therefore acts by group automorphisms on
`selmerGroup K ∅ n`. -/
noncomputable def emptyMulAutAction (n : ℕ) :
    G →* MulAut
      (selmerGroup (R := R) (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) :=
  mulAutAction G K ∅ (fun _ ↦ Set.smul_set_empty) n

/-- **Galois / automorphism equivariance of `toClassGroup` on the empty-set Selmer group.** For
`S = ∅`, composing `toClassGroup` with `ClassGroup.mulEquiv (integerEmptyEquiv R K)` into
`ClassGroup R` is equivariant for the `G`-actions given by `ClassGroup.mulEquivHom` and
`emptyMulAutAction`. -/
theorem toClassGroup_emptyMulAutAction (n : ℕ) (g : G)
    (x : selmerGroup (R := R) (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) :
    ClassGroup.mulEquivHom (MulSemiringAction.toRingAut G R g)
        (ClassGroup.mulEquiv (integerEmptyEquiv R K) (toClassGroup K ∅ n x)) =
      ClassGroup.mulEquiv (integerEmptyEquiv R K)
        (toClassGroup K ∅ n (emptyMulAutAction G K n g x)) := by
  rw [ClassGroup.mulEquivHom_apply, MulSemiringAction.toRingAut_apply, emptyMulAutAction,
    mulAutAction_apply]
  exact toClassGroup_empty_equivOfRingEquiv (K := K) (K' := K)
    (MulSemiringAction.toRingEquiv G R g) n x

/-! ### A compatible action on the fraction field -/

variable [MulSemiringAction G K] [SMulDistribClass G R K]

/-- Pushing a Selmer class in `K⟮S, n⟯` along `g : G` lands in `K⟮S', n⟯` whenever `g • S ⊆ S'`. -/
theorem congrRangePowMonoidHom_toRingEquiv_mem_of_subset (g : G)
    {S S' : Set (HeightOneSpectrum R)} (hS : g • S ⊆ S') {n : ℕ}
    {x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range}
    (hx : x ∈ selmerGroup (R := R) (K := K) (S := S) (n := n)) :
    QuotientGroup.congrRangePowMonoidHom
        (Units.mapEquiv (MulSemiringAction.toRingEquiv G K g).toMulEquiv) n x ∈
      selmerGroup (R := R) (K := K) (S := S') (n := n) := by
  have h := congrRangePowMonoidHom_mem_of_subset (K := K) (K' := K) (S' := S')
    (MulSemiringAction.toRingEquiv G R g)
    (by rw [HeightOneSpectrum.image_equivOfRingEquiv_toRingEquiv]; exact hS) hx
  rwa [TauCeti.IsFractionRing.ringEquivOfRingEquiv_toRingEquiv] at h

/-- A power class belongs to `K⟮S, n⟯` if and only if its `g`-translate belongs to `K⟮S', n⟯`,
whenever `g • S = S'`. -/
theorem congrRangePowMonoidHom_toRingEquiv_mem_iff (g : G)
    {S S' : Set (HeightOneSpectrum R)} (hS : g • S = S') {n : ℕ}
    (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :
    QuotientGroup.congrRangePowMonoidHom
          (Units.mapEquiv (MulSemiringAction.toRingEquiv G K g).toMulEquiv) n x ∈
        selmerGroup (R := R) (K := K) (S := S') (n := n) ↔
      x ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) := by
  have h := congrRangePowMonoidHom_mem_iff (K := K) (K' := K)
    (MulSemiringAction.toRingEquiv G R g)
    ((HeightOneSpectrum.image_equivOfRingEquiv_toRingEquiv g S).trans hS) x
  rwa [TauCeti.IsFractionRing.ringEquivOfRingEquiv_toRingEquiv] at h

/-- On the quotient `Kˣ ⧸ (Kˣ)ⁿ`, `mulAutAction G K S hS n g` acts by
`MulSemiringAction.toRingEquiv G K g`. -/
@[simp]
theorem coe_mulAutAction (S : Set (HeightOneSpectrum R)) (hS : ∀ g : G, g • S = S) (n : ℕ)
    (g : G) (x : selmerGroup (R := R) (K := K) (S := S) (n := n)) :
    (mulAutAction G K S hS n g x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      QuotientGroup.congrRangePowMonoidHom
        (Units.mapEquiv (MulSemiringAction.toRingEquiv G K g).toMulEquiv) n
        (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) := by
  rw [mulAutAction_apply, coe_equivOfRingEquiv,
    TauCeti.IsFractionRing.ringEquivOfRingEquiv_toRingEquiv]

/-- On the quotient `Kˣ ⧸ (Kˣ)ⁿ`, `emptyMulAutAction G K n g` acts by
`MulSemiringAction.toRingEquiv G K g`. -/
@[simp]
theorem coe_emptyMulAutAction (n : ℕ) (g : G)
    (x : selmerGroup (R := R) (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) :
    (emptyMulAutAction G K n g x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      QuotientGroup.congrRangePowMonoidHom
        (Units.mapEquiv (MulSemiringAction.toRingEquiv G K g).toMulEquiv) n
        (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :=
  coe_mulAutAction ∅ (fun _ ↦ Set.smul_set_empty) n g x

end GroupAction

end IsDedekindDomain.selmerGroup
