/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Operations
public import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
public import TauCeti.NumberTheory.ClassGroup.Equiv
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
public import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Basic

/-!
# Equivariance and isomorphism transport for Selmer groups of Dedekind domains

An isomorphism `e : R ≃+* R'` of Dedekind domains induces an isomorphism
`σ = IsFractionRing.ringEquivOfRingEquiv e : K ≃+* K'` of their fraction fields, transports the
height one primes via `HeightOneSpectrum.equivOfRingEquiv e`, and preserves the adic valuations
modulo `n`. Whenever a set of primes `S : Set (HeightOneSpectrum R)` maps into (respectively onto)
`S' : Set (HeightOneSpectrum R')`, pushing power classes along `σ` maps `selmerGroup` into
`selmerGroup` (respectively yields a group isomorphism `selmerGroup.equivOfRingEquiv` between
the two Selmer groups and a ring isomorphism `integerRingEquiv` between the rings of `S`-integers).

The right-hand map `IsDedekindDomain.selmerGroup.toClassGroup` sends a Selmer class represented by
an `n`-divisible unit `u` to the ideal class of the unique `n`-th root of the principal fractional
ideal `(u)`. Because `FractionalIdeal.ringEquivOfRingEquiv` commutes with forming principal ideals
and taking `n`-th powers in a torsion-free unit ideal group, `toClassGroup` is functorial under
`e` (`selmerGroup.toClassGroup_equivOfRingEquiv`), and in the unramified case `S = ∅` it is
intertwined with `ClassGroup.mulEquiv e` on `ClassGroup R`
(`selmerGroup.toClassGroup_empty_equivOfRingEquiv`).

Specialising to a group `G` acting compatibly on `R` and `K` by ring automorphisms gives the
Galois / automorphism stability of `IsDedekindDomain.selmerGroup` and equivariance of
`toClassGroup` (`selmerGroup.emptyMulAutAction`, `selmerGroup.toClassGroup_emptyMulAutAction`).

## Main results

* `IsDedekindDomain.integerRingEquiv`: the ring isomorphism `S.integer K ≃+* S'.integer K'`
  induced by `e : R ≃+* R'` when `HeightOneSpectrum.equivOfRingEquiv e '' S = S'`.
* `IsDedekindDomain.integerEmptyEquiv`: the canonical ring isomorphism
  `(∅ : Set (HeightOneSpectrum R)).integer K ≃+* R`.
* `TauCeti.AlgebraicGeometry.WeilDivisor.unitsNDivisibleEquiv` and
  `TauCeti.AlgebraicGeometry.WeilDivisor.nthRootClass_unitsNDivisibleEquiv`: functoriality of
  `n`-divisible units and the `n`-th root class map under a Dedekind domain isomorphism.
* `IsDedekindDomain.selmerGroup.equivOfRingEquiv`: the group isomorphism
  `selmerGroup K S n ≃* selmerGroup K' S' n` induced by `e`.
* `IsDedekindDomain.selmerGroup.toClassGroup_equivOfRingEquiv` and
  `IsDedekindDomain.selmerGroup.toClassGroup_empty_equivOfRingEquiv`: functoriality of
  `toClassGroup` with respect to `ClassGroup.mulEquiv`.
* `IsDedekindDomain.selmerGroup.mulAutAction`,
  `IsDedekindDomain.selmerGroup.toClassGroup_mulAutAction`,
  `IsDedekindDomain.selmerGroup.emptyMulAutAction`, and
  `IsDedekindDomain.selmerGroup.toClassGroup_emptyMulAutAction`: for `G` acting compatibly on `R`
  and `K`, the action of `G` on `selmerGroup K S n` (for `G`-stable `S`, and unconditionally for
  `S = ∅`) and `G`-equivariance of `toClassGroup`.
-/

public section

open scoped nonZeroDivisors Pointwise

namespace TauCeti.AlgebraicGeometry.WeilDivisor

section NDivisible

private lemma fractionalIdeal_units_pow_injective (B L : Type*) [CommRing B] [IsDedekindDomain B]
    [Field L] [Algebra B L] [IsFractionRing B L] {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun J : (FractionalIdeal B⁰ L)ˣ ↦ J ^ n) := by
  intro J₁ J₂ h
  refine FractionalIdeal.units_ext_count fun v ↦ ?_
  have hcount := congrArg (fun I : (FractionalIdeal B⁰ L)ˣ ↦
    FractionalIdeal.count L v (I : FractionalIdeal B⁰ L)) h
  simpa [Units.val_pow_eq_pow_val, FractionalIdeal.count_pow, hn] using hcount

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
  {K : Type*} (L : Type*) [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra B L]
  [IsFractionRing B L]

private lemma toPrincipalIdeal_unitsMap_ringEquivOfRingEquiv (f : A ≃+* B) (u : Kˣ) :
    Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K L f).toMulEquiv
        (toPrincipalIdeal A K u) =
      toPrincipalIdeal B L
        (Units.map (IsFractionRing.ringEquivOfRingEquiv (L := L) f).toMonoidHom u) := by
  refine Units.ext ?_
  rw [Units.coe_mapEquiv, coe_toPrincipalIdeal, coe_toPrincipalIdeal]
  exact FractionalIdeal.ringEquivOfRingEquiv_spanSingleton K L f (u : K)

private lemma unitsMap_mem_unitsNDivisible_of_mem (f : A ≃+* B) {n : ℕ} {u : Kˣ}
    (hu : u ∈ unitsNDivisible A K n) :
    Units.map (IsFractionRing.ringEquivOfRingEquiv (L := L) f).toMonoidHom u ∈
      unitsNDivisible B L n := by
  rw [mem_unitsNDivisible]
  intro w
  rw [← coe_toPrincipalIdeal, ← toPrincipalIdeal_unitsMap_ringEquivOfRingEquiv L f u,
    ← coe_unitsNDivisibleToNDivisible A K n ⟨u, hu⟩,
    ← nthRootHom_pow A K n (unitsNDivisibleToNDivisible A K n ⟨u, hu⟩), map_pow,
    Units.val_pow_eq_pow_val, FractionalIdeal.count_pow]
  exact dvd_mul_right _ _

/-- The image of a unit under `IsFractionRing.ringEquivOfRingEquiv f` is `n`-divisible
(as a fractional ideal) if and only if the original unit is `n`-divisible. -/
theorem unitsMap_mem_unitsNDivisible_iff (f : A ≃+* B) (n : ℕ) (u : Kˣ) :
    Units.map (IsFractionRing.ringEquivOfRingEquiv (L := L) f).toMonoidHom u ∈
        unitsNDivisible B L n ↔ u ∈ unitsNDivisible A K n := by
  refine ⟨fun h ↦ ?_, unitsMap_mem_unitsNDivisible_of_mem L f⟩
  have hsymm := unitsMap_mem_unitsNDivisible_of_mem K f.symm h
  have hEq :
      Units.map (IsFractionRing.ringEquivOfRingEquiv (L := K) f.symm).toMonoidHom
        (Units.map (IsFractionRing.ringEquivOfRingEquiv (L := L) f).toMonoidHom u) = u := by
    refine Units.ext ?_
    rw [Units.coe_map, Units.coe_map]
    change IsFractionRing.ringEquivOfRingEquiv (L := K) f.symm
      (IsFractionRing.ringEquivOfRingEquiv (L := L) f ((u : Kˣ) : K)) = ((u : Kˣ) : K)
    rw [← IsFractionRing.ringEquivOfRingEquiv_symm, RingEquiv.symm_apply_apply]
  rwa [hEq] at hsymm

variable (K) in
/-- A Dedekind domain isomorphism `f : A ≃+* B` induces a group isomorphism between the subgroups
of `n`-divisible units in their fraction fields. -/
noncomputable def unitsNDivisibleEquiv (f : A ≃+* B) (n : ℕ) :
    unitsNDivisible A K n ≃* unitsNDivisible B L n where
  toFun u :=
    ⟨Units.map (IsFractionRing.ringEquivOfRingEquiv (L := L) f).toMonoidHom (u : Kˣ),
      unitsMap_mem_unitsNDivisible_of_mem L f u.property⟩
  invFun v :=
    ⟨Units.map (IsFractionRing.ringEquivOfRingEquiv (L := K) f.symm).toMonoidHom (v : Lˣ),
      unitsMap_mem_unitsNDivisible_of_mem K f.symm v.property⟩
  left_inv u := Subtype.ext <| Units.ext <| by
    rw [Units.coe_map, Units.coe_map]
    change IsFractionRing.ringEquivOfRingEquiv (L := K) f.symm
      (IsFractionRing.ringEquivOfRingEquiv (L := L) f ((u : Kˣ) : K)) = ((u : Kˣ) : K)
    rw [← IsFractionRing.ringEquivOfRingEquiv_symm, RingEquiv.symm_apply_apply]
  right_inv v := Subtype.ext <| Units.ext <| by
    rw [Units.coe_map, Units.coe_map]
    change IsFractionRing.ringEquivOfRingEquiv (L := L) f
      (IsFractionRing.ringEquivOfRingEquiv (L := K) f.symm ((v : Lˣ) : L)) = ((v : Lˣ) : L)
    rw [← IsFractionRing.ringEquivOfRingEquiv_symm, RingEquiv.apply_symm_apply]
  map_mul' u₁ u₂ := Subtype.ext <| Units.ext <| by
    simp [Units.map]

/-- Underneath the subgroup coercion, `unitsNDivisibleEquiv` acts by
`IsFractionRing.ringEquivOfRingEquiv f`. -/
@[simp]
theorem coe_unitsNDivisibleEquiv (f : A ≃+* B) (n : ℕ) (u : unitsNDivisible A K n) :
    (unitsNDivisibleEquiv K L f n u : Lˣ) =
      Units.map (IsFractionRing.ringEquivOfRingEquiv (L := L) f).toMonoidHom (u : Kˣ) := by
  unfold unitsNDivisibleEquiv
  rfl

/-- Functoriality of the `n`-th root class map `nthRootClass` along a ring isomorphism `f`:
passing to the quotient in `ClassGroup` intertwines `ClassGroup.mulEquiv f` with the induced
action on `n`-divisible units. -/
theorem nthRootClass_unitsNDivisibleEquiv (f : A ≃+* B) (n : ℕ) (u : unitsNDivisible A K n) :
    ClassGroup.mulEquiv f (nthRootClass A K n u) =
      nthRootClass B L n (unitsNDivisibleEquiv K L f n u) := by
  rw [nthRootClass_apply, nthRootClass_apply, ClassGroup.mulEquiv_mk L f]
  congr 1
  rcases eq_or_ne n 0 with rfl | hn
  · have hrootA : nthRootHom A K 0 (unitsNDivisibleToNDivisible A K 0 u) = 1 :=
      FractionalIdeal.units_ext_count fun v ↦ by
        rw [count_nthRootHom, Nat.cast_zero, Int.ediv_zero, Units.val_one,
          FractionalIdeal.count_one]
    have hrootB :
        nthRootHom B L 0 (unitsNDivisibleToNDivisible B L 0 (unitsNDivisibleEquiv K L f 0 u)) =
          1 :=
      FractionalIdeal.units_ext_count fun w ↦ by
        rw [count_nthRootHom, Nat.cast_zero, Int.ediv_zero, Units.val_one,
          FractionalIdeal.count_one]
    rw [hrootA, hrootB, map_one]
  · refine fractionalIdeal_units_pow_injective B L hn ?_
    dsimp only
    rw [← map_pow, nthRootHom_pow, nthRootHom_pow, coe_unitsNDivisibleToNDivisible,
      coe_unitsNDivisibleToNDivisible, toPrincipalIdeal_unitsMap_ringEquivOfRingEquiv L f (u : Kˣ),
      coe_unitsNDivisibleEquiv]

end NDivisible

end TauCeti.AlgebraicGeometry.WeilDivisor

namespace IsDedekindDomain

section RingEquivTransport

private lemma equivOfRingEquiv_symm_eq {R R' : Type*} [CommRing R] [CommRing R']
    (e : R ≃+* R') (w : HeightOneSpectrum R') :
    (HeightOneSpectrum.equivOfRingEquiv e).symm w =
      HeightOneSpectrum.equivOfRingEquiv e.symm w := by
  ext x
  rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv_symm, HeightOneSpectrum.asIdeal_equivOfRingEquiv,
    Ideal.mem_comap, ← Ideal.symm_apply_mem_of_equiv_iff (f := e.symm)]
  rfl

/-- Transporting a set of height one primes along `e` and then along `e.symm` returns the original
set. -/
theorem equivOfRingEquiv_image_symm {R R' : Type*} [CommRing R] [CommRing R']
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')} (e : R ≃+* R')
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    HeightOneSpectrum.equivOfRingEquiv e.symm '' S' = S := by
  ext v
  refine ⟨?_,
    fun hvS ↦ ⟨HeightOneSpectrum.equivOfRingEquiv e v, hS ▸ ⟨v, hvS, rfl⟩, ?_⟩⟩
  · rintro ⟨w, hwS', hw⟩
    rw [← equivOfRingEquiv_symm_eq, Equiv.symm_apply_eq] at hw
    subst hw
    rw [← hS] at hwS'
    rcases hwS' with ⟨u, huS, huEq⟩
    rwa [← (HeightOneSpectrum.equivOfRingEquiv e).injective huEq]
  · rw [← equivOfRingEquiv_symm_eq, Equiv.symm_apply_apply]

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K']

/-- An element `σ f` is an `S'`-integer of `K'` precisely when `f` is an `S`-integer of `K`, where
`σ = IsFractionRing.ringEquivOfRingEquiv e` and `equivOfRingEquiv e '' S = S'`. -/
theorem mem_integer_ringEquivOfRingEquiv_iff (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (x : K) :
    IsFractionRing.ringEquivOfRingEquiv (L := K') e x ∈ S'.integer K' ↔ x ∈ S.integer K := by
  refine ⟨fun hx v hvS ↦ ?_, fun hx w hwS' ↦ ?_⟩
  · rw [← HeightOneSpectrum.valuation_equivOfRingEquiv (K' := K') e v x]
    refine hx (HeightOneSpectrum.equivOfRingEquiv e v) ?_
    rw [← hS]
    rintro ⟨u, hu, huEq⟩
    exact hvS ((HeightOneSpectrum.equivOfRingEquiv e).injective huEq ▸ hu)
  · have hv : (HeightOneSpectrum.equivOfRingEquiv e).symm w ∉ S := fun hvS ↦
      hwS' (hS ▸ ⟨_, hvS, (HeightOneSpectrum.equivOfRingEquiv e).apply_symm_apply w⟩)
    have hval := HeightOneSpectrum.valuation_equivOfRingEquiv (K' := K') e
      ((HeightOneSpectrum.equivOfRingEquiv e).symm w) x
    rw [(HeightOneSpectrum.equivOfRingEquiv e).apply_symm_apply w] at hval
    exact hval.symm ▸ hx _ hv

variable (K K') in
/-- A ring isomorphism `e : R ≃+* R'` matching `S` with `S'` restricts to a ring isomorphism
between the rings of `S`-integers `S.integer K ≃+* S'.integer K'`. -/
noncomputable def integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    S.integer K ≃+* S'.integer K' where
  toFun x := ⟨IsFractionRing.ringEquivOfRingEquiv (L := K') e (x : K),
    (mem_integer_ringEquivOfRingEquiv_iff e hS (x : K)).mpr x.property⟩
  invFun y := ⟨(IsFractionRing.ringEquivOfRingEquiv (L := K') e).symm (y : K'),
    (mem_integer_ringEquivOfRingEquiv_iff e hS
      ((IsFractionRing.ringEquivOfRingEquiv (L := K') e).symm (y : K'))).mp
      (by rw [RingEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (RingEquiv.symm_apply_apply _ (x : K))
  right_inv y := Subtype.ext (RingEquiv.apply_symm_apply _ (y : K'))
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The underlying element in `K'` of `integerRingEquiv K K' e hS x` is the image of `(x : K)`
under `IsFractionRing.ringEquivOfRingEquiv e`. -/
@[simp]
theorem coe_integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (x : S.integer K) :
    ((integerRingEquiv K K' e hS x : S'.integer K') : K') =
      IsFractionRing.ringEquivOfRingEquiv (L := K') e (x : K) := by
  unfold integerRingEquiv
  rfl

/-- Applying `algebraMap (S'.integer K') K'` to `integerRingEquiv K K' e hS x` yields the image of
`algebraMap (S.integer K) K x` under `IsFractionRing.ringEquivOfRingEquiv e`. -/
theorem algebraMap_integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (x : S.integer K) :
    algebraMap (S'.integer K') K' (integerRingEquiv K K' e hS x) =
      IsFractionRing.ringEquivOfRingEquiv (L := K') e (algebraMap (S.integer K) K x) := by
  unfold integerRingEquiv
  rfl

/-- The isomorphism of fraction fields induced by `integerRingEquiv K K' e hS` coincides with the
one induced directly by `e`. -/
theorem ringEquivOfRingEquiv_integerRingEquiv (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K') (integerRingEquiv K K' e hS) =
      IsFractionRing.ringEquivOfRingEquiv (L := K') e := by
  ext f
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S.integer K) f
  rw [map_div₀, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, algebraMap_integerRingEquiv,
    algebraMap_integerRingEquiv]

variable (R K) in
/-- The canonical ring isomorphism `(∅ : Set (HeightOneSpectrum R)).integer K ≃+* R` identifying
the `∅`-integers with the base ring `R`. -/
noncomputable def integerEmptyEquiv :
    (∅ : Set (HeightOneSpectrum R)).integer K ≃+* R :=
  ((Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K)).trans
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K))).toRingEquiv

/-- Passing to `K` along `algebraMap R K` recovers the underlying element of a `∅`-integer. -/
@[simp]
theorem algebraMap_integerEmptyEquiv (x : (∅ : Set (HeightOneSpectrum R)).integer K) :
    algebraMap R K (integerEmptyEquiv R K x) = (x : K) := by
  unfold integerEmptyEquiv
  exact Algebra.algebraMap_botEquivOfInjective (IsFractionRing.injective R K)
    ((Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K)) x)

/-- The identification of `∅`-integers with the base ring commutes with `e : R ≃+* R'` and
`integerRingEquiv`. -/
theorem integerEmptyEquiv_trans_ringEquiv (e : R ≃+* R') :
    (integerEmptyEquiv R K).trans e =
      (integerRingEquiv K K' e (Set.image_empty _)).trans (integerEmptyEquiv R' K') := by
  ext x
  apply IsFractionRing.injective R' K'
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply,
    ← IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K) (L := K') e,
    algebraMap_integerEmptyEquiv, algebraMap_integerEmptyEquiv, coe_integerRingEquiv]

end RingEquivTransport

namespace selmerGroup

open TauCeti.AlgebraicGeometry.WeilDivisor

section RingEquivTransport

variable {R R' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing R'] [IsDedekindDomain R']
  {K K' : Type*} [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K']
  [IsFractionRing R' K']

omit [IsDedekindDomain R] [IsDedekindDomain R'] in
private lemma congrRangePowMonoidHom_comp_symm (e : R ≃+* R') (n : ℕ)
    (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :
    QuotientGroup.congrRangePowMonoidHom
        (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K) e.symm).toMulEquiv) n
        (QuotientGroup.congrRangePowMonoidHom
          (Units.mapEquiv (IsFractionRing.ringEquivOfRingEquiv (L := K') e).toMulEquiv) n x) =
      x := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    rw [QuotientGroup.congrRangePowMonoidHom_mk, QuotientGroup.congrRangePowMonoidHom_mk]
    refine congrArg QuotientGroup.mk (Units.ext ?_)
    change IsFractionRing.ringEquivOfRingEquiv (L := K) e.symm
      (IsFractionRing.ringEquivOfRingEquiv (L := K') e ((u : Kˣ) : K)) = ((u : Kˣ) : K)
    rw [← IsFractionRing.ringEquivOfRingEquiv_symm, RingEquiv.symm_apply_apply]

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
  let v := (HeightOneSpectrum.equivOfRingEquiv e).symm w
  have hvS : v ∉ S := fun hv ↦
    hwS' (hS ⟨v, hv, (HeightOneSpectrum.equivOfRingEquiv e).apply_symm_apply w⟩)
  have hval := HeightOneSpectrum.valuationOfNeZeroMod_equivOfRingEquiv (K' := K') e v n x
  rw [(HeightOneSpectrum.equivOfRingEquiv e).apply_symm_apply w] at hval
  exact hval.trans (hx v hvS)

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
  refine ⟨fun hx ↦ ?_, congrRangePowMonoidHom_mem_of_subset e hS.subset⟩
  have hback := congrRangePowMonoidHom_mem_of_subset (K := K') (K' := K) e.symm
    (equivOfRingEquiv_image_symm e hS).subset hx
  rwa [congrRangePowMonoidHom_comp_symm e n x] at hback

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
        (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) := by
  unfold equivOfRingEquiv
  rfl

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
    QuotientGroup.congrRangePowMonoidHom_mk]
  congr 1
  ext1
  rw [Units.coe_mapEquiv]
  change IsFractionRing.ringEquivOfRingEquiv (L := K') e ((u : Kˣ) : K) =
    IsFractionRing.ringEquivOfRingEquiv (L := K') (integerRingEquiv K K' e hS) ((u : Kˣ) : K)
  rw [ringEquivOfRingEquiv_integerRingEquiv e hS]

/-- The identity isomorphism induces the identity on `selmerGroup`. -/
@[simp]
theorem equivOfRingEquiv_refl (S : Set (HeightOneSpectrum R)) (n : ℕ) :
    equivOfRingEquiv K K (RingEquiv.refl R) (S' := S)
        (by
          ext v
          simp only [Set.mem_image]
          refine ⟨?_, fun hv ↦ ⟨v, hv, by ext1; simp⟩⟩
          rintro ⟨u, hu, huEq⟩
          have hu' : u = v := by
            rw [← huEq]
            ext1
            simp
          exact hu' ▸ hu)
        n =
      MulEquiv.refl _ := by
  ext x
  obtain ⟨u, rfl⟩ := fromUnitsNDivisible_surjective K S n x
  rw [coe_equivOfRingEquiv, coe_fromUnitsNDivisible, MulEquiv.refl_apply,
    coe_fromUnitsNDivisible, QuotientGroup.congrRangePowMonoidHom_mk]
  exact congrArg QuotientGroup.mk (Units.ext (by simp [IsFractionRing.ringEquivOfRingEquiv_refl]))

/-- The inverse of `equivOfRingEquiv e` is `equivOfRingEquiv e.symm`. -/
@[simp]
theorem equivOfRingEquiv_symm (e : R ≃+* R')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S') (n : ℕ) :
    (equivOfRingEquiv K K' e hS n).symm =
      equivOfRingEquiv K' K e.symm (equivOfRingEquiv_image_symm e hS) n := by
  refine MulEquiv.ext fun y ↦ ?_
  rw [MulEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [coe_equivOfRingEquiv, coe_equivOfRingEquiv]
  exact (congrRangePowMonoidHom_comp_symm e.symm n
    (y : K'ˣ ⧸ (powMonoidHom n : K'ˣ →* K'ˣ).range)).symm

/-- Composition of `selmerGroup.equivOfRingEquiv` along two ring isomorphisms. -/
theorem equivOfRingEquiv_trans {R'' K'' : Type*} [CommRing R''] [IsDedekindDomain R'']
    [Field K''] [Algebra R'' K''] [IsFractionRing R'' K'']
    (e : R ≃+* R') (e' : R' ≃+* R'')
    {S : Set (HeightOneSpectrum R)} {S' : Set (HeightOneSpectrum R')}
    {S'' : Set (HeightOneSpectrum R'')}
    (hS : HeightOneSpectrum.equivOfRingEquiv e '' S = S')
    (hS' : HeightOneSpectrum.equivOfRingEquiv e' '' S' = S'')
    (hSS'' : HeightOneSpectrum.equivOfRingEquiv (e.trans e') '' S = S'') (n : ℕ) :
    (equivOfRingEquiv K K' e hS n).trans (equivOfRingEquiv K' K'' e' hS' n) =
      equivOfRingEquiv K K'' (e.trans e') hSS'' n := by
  ext x
  obtain ⟨u, rfl⟩ := fromUnitsNDivisible_surjective K S n x
  simp only [MulEquiv.trans_apply, coe_equivOfRingEquiv, coe_fromUnitsNDivisible,
    QuotientGroup.congrRangePowMonoidHom_mk]
  refine congrArg QuotientGroup.mk (Units.ext ?_)
  change IsFractionRing.ringEquivOfRingEquiv (L := K'') e'
      (IsFractionRing.ringEquivOfRingEquiv (L := K') e ((u : Kˣ) : K)) =
    IsFractionRing.ringEquivOfRingEquiv (L := K'') (e.trans e') ((u : Kˣ) : K)
  rw [IsFractionRing.ringEquivOfRingEquiv_comp (K := K) (L := K') (M := K'') e e']
  rfl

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

/-- **Functoriality into the base class group.** In the unramified case `S = ∅`, composing
`toClassGroup` with `ClassGroup.mulEquiv (integerEmptyEquiv R K)` into `ClassGroup R` intertwines
`selmerGroup.equivOfRingEquiv` with `ClassGroup.mulEquiv e`. -/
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

/-- Transporting a height one prime along `MulSemiringAction.toRingEquiv G R g` agrees with the
pointwise action `g • v` from `HeightOneSpectrum.pointwiseMulAction`. -/
theorem equivOfRingEquiv_toRingEquiv {R G : Type*} [CommRing R] [Group G] [MulSemiringAction G R]
    (g : G) (v : HeightOneSpectrum R) :
    HeightOneSpectrum.equivOfRingEquiv (MulSemiringAction.toRingEquiv G R g) v = g • v := by
  ext1
  rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv, HeightOneSpectrum.asIdeal_smul]
  rfl

/-- Transporting a set of height one primes along `MulSemiringAction.toRingEquiv G R g` preserves
`g • S = S'`. -/
theorem equivOfRingEquiv_toRingEquiv_image_eq {R G : Type*} [CommRing R] [Group G]
    [MulSemiringAction G R] {S S' : Set (HeightOneSpectrum R)} (g : G) (hS : g • S = S') :
    HeightOneSpectrum.equivOfRingEquiv (MulSemiringAction.toRingEquiv G R g) '' S = S' := by
  rw [← hS]
  ext w
  simp only [Set.mem_image, Set.mem_smul_set, equivOfRingEquiv_toRingEquiv]

/-- The fraction-field isomorphism induced by the action of `g : G` on `R` coincides with the
action of `g` on `K`. -/
theorem ringEquivOfRingEquiv_toRingEquiv {R G K : Type*} [CommRing R] [Group G]
    [MulSemiringAction G R] [Field K] [Algebra R K] [IsFractionRing R K]
    [MulSemiringAction G K] [SMulDistribClass G R K] (g : G) :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K)
        (MulSemiringAction.toRingEquiv G R g) =
      MulSemiringAction.toRingEquiv G K g := by
  ext f
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  have hmap (r : R) :
      MulSemiringAction.toRingEquiv G K g (algebraMap R K r) =
        algebraMap R K (MulSemiringAction.toRingEquiv G R g r) := by
    change g • algebraMap R K r = algebraMap R K (g • r)
    rw [Algebra.algebraMap_eq_smul_one, smul_distrib_smul, smul_one, Algebra.algebraMap_eq_smul_one]
  rw [map_div₀, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, hmap a, hmap b]

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {G : Type*} [Group G] [MulSemiringAction G R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [MulSemiringAction G K] [SMulDistribClass G R K]

/-- Pushing a Selmer class in `K⟮S, n⟯` along `g : G` lands in `K⟮S', n⟯` whenever `g • S ⊆ S'`. -/
theorem congrRangePowMonoidHom_toRingEquiv_mem_of_subset (g : G)
    {S S' : Set (HeightOneSpectrum R)} (hS : g • S ⊆ S') {n : ℕ}
    {x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range}
    (hx : x ∈ selmerGroup (R := R) (K := K) (S := S) (n := n)) :
    QuotientGroup.congrRangePowMonoidHom
        (Units.mapEquiv (MulSemiringAction.toRingEquiv G K g).toMulEquiv) n x ∈
      selmerGroup (R := R) (K := K) (S := S') (n := n) := by
  have himg :
      HeightOneSpectrum.equivOfRingEquiv (MulSemiringAction.toRingEquiv G R g) '' S ⊆ S' := by
    rintro _ ⟨v, hv, rfl⟩
    rw [equivOfRingEquiv_toRingEquiv]
    exact hS (Set.smul_mem_smul_set hv)
  have h := congrRangePowMonoidHom_mem_of_subset (K := K) (K' := K)
    (MulSemiringAction.toRingEquiv G R g) himg hx
  rwa [ringEquivOfRingEquiv_toRingEquiv] at h

/-- A power class belongs to `K⟮S, n⟯` if and only if its `g`-translate does, whenever
`g • S = S'`. -/
theorem congrRangePowMonoidHom_toRingEquiv_mem_iff (g : G)
    {S S' : Set (HeightOneSpectrum R)} (hS : g • S = S') {n : ℕ}
    (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :
    QuotientGroup.congrRangePowMonoidHom
          (Units.mapEquiv (MulSemiringAction.toRingEquiv G K g).toMulEquiv) n x ∈
        selmerGroup (R := R) (K := K) (S := S') (n := n) ↔
      x ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) := by
  have h := congrRangePowMonoidHom_mem_iff (K := K) (K' := K)
    (MulSemiringAction.toRingEquiv G R g) (equivOfRingEquiv_toRingEquiv_image_eq g hS) x
  rwa [ringEquivOfRingEquiv_toRingEquiv] at h

variable (G K) in
/-- **The `G`-action on a `G`-stable Selmer group `K⟮S, n⟯`.** When `G` acts compatibly on `R`
and `K` and stabilizes `S` setwise, it acts by group automorphisms on `selmerGroup K S n`. -/
noncomputable def mulAutAction (S : Set (HeightOneSpectrum R))
    (hS : ∀ g : G, g • S = S) (n : ℕ) :
    G →* MulAut (selmerGroup (R := R) (K := K) (S := S) (n := n)) where
  toFun g := equivOfRingEquiv K K (MulSemiringAction.toRingEquiv G R g)
    (equivOfRingEquiv_toRingEquiv_image_eq g (hS g)) n
  map_one' := by
    ext x
    obtain ⟨u, rfl⟩ := fromUnitsNDivisible_surjective K S n x
    change (equivOfRingEquiv K K (MulSemiringAction.toRingEquiv G R 1)
        (equivOfRingEquiv_toRingEquiv_image_eq 1 (hS 1)) n (fromUnitsNDivisible K S n u) :
          Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      ((1 : MulAut (selmerGroup (R := R) (K := K) (S := S) (n := n)))
        (fromUnitsNDivisible K S n u) : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)
    simp only [MulAut.one_apply, coe_equivOfRingEquiv, coe_fromUnitsNDivisible,
      ringEquivOfRingEquiv_toRingEquiv, QuotientGroup.congrRangePowMonoidHom_mk]
    refine congrArg QuotientGroup.mk (Units.ext ?_)
    change (1 : G) • ((u : Kˣ) : K) = ((u : Kˣ) : K)
    exact one_smul G _
  map_mul' g h := by
    ext x
    obtain ⟨u, rfl⟩ := fromUnitsNDivisible_surjective K S n x
    change (equivOfRingEquiv K K (MulSemiringAction.toRingEquiv G R (g * h))
        (equivOfRingEquiv_toRingEquiv_image_eq (g * h) (hS (g * h))) n
        (fromUnitsNDivisible K S n u) : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      (equivOfRingEquiv K K (MulSemiringAction.toRingEquiv G R g)
        (equivOfRingEquiv_toRingEquiv_image_eq g (hS g)) n
        (equivOfRingEquiv K K (MulSemiringAction.toRingEquiv G R h)
          (equivOfRingEquiv_toRingEquiv_image_eq h (hS h)) n
          (fromUnitsNDivisible K S n u)) : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)
    simp only [coe_equivOfRingEquiv, coe_fromUnitsNDivisible, ringEquivOfRingEquiv_toRingEquiv,
      QuotientGroup.congrRangePowMonoidHom_mk]
    refine congrArg QuotientGroup.mk (Units.ext ?_)
    change (g * h) • ((u : Kˣ) : K) = g • (h • ((u : Kˣ) : K))
    exact mul_smul g h _

/-- On the quotient `Kˣ ⧸ (Kˣ)ⁿ`, `mulAutAction G K S hS n g` acts by
`MulSemiringAction.toRingEquiv G K g`. -/
@[simp]
theorem coe_mulAutAction (S : Set (HeightOneSpectrum R)) (hS : ∀ g : G, g • S = S) (n : ℕ)
    (g : G) (x : selmerGroup (R := R) (K := K) (S := S) (n := n)) :
    (mulAutAction G K S hS n g x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      QuotientGroup.congrRangePowMonoidHom
        (Units.mapEquiv (MulSemiringAction.toRingEquiv G K g).toMulEquiv) n
        (x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) := by
  change (equivOfRingEquiv K K (MulSemiringAction.toRingEquiv G R g)
      (equivOfRingEquiv_toRingEquiv_image_eq g (hS g)) n x :
      Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) = _
  rw [coe_equivOfRingEquiv, ringEquivOfRingEquiv_toRingEquiv]

/-- **Equivariance of `toClassGroup` for a `G`-stable set `S`.** When `G` stabilizes `S` setwise,
`toClassGroup K S n` intertwines `mulAutAction G K S hS n g` with `ClassGroup.mulEquiv` of the
restricted action on `S.integer K`. -/
theorem toClassGroup_mulAutAction {S : Set (HeightOneSpectrum R)} (hS : ∀ g : G, g • S = S)
    (n : ℕ) (g : G) (x : selmerGroup (R := R) (K := K) (S := S) (n := n)) :
    ClassGroup.mulEquiv
        (integerRingEquiv K K (MulSemiringAction.toRingEquiv G R g)
          (equivOfRingEquiv_toRingEquiv_image_eq g (hS g)))
        (toClassGroup K S n x) =
      toClassGroup K S n (mulAutAction G K S hS n g x) :=
  toClassGroup_equivOfRingEquiv (MulSemiringAction.toRingEquiv G R g)
    (equivOfRingEquiv_toRingEquiv_image_eq g (hS g)) n x

variable (G K) in
/-- **The `G`-action on the unramified Selmer group `K⟮∅, n⟯`.** When `G` acts compatibly on `R`
and `K`, it stabilizes the empty set of primes and therefore acts by group automorphisms on
`selmerGroup K ∅ n`. -/
noncomputable def emptyMulAutAction (n : ℕ) :
    G →* MulAut
      (selmerGroup (R := R) (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) :=
  mulAutAction G K ∅ (fun _ ↦ Set.smul_set_empty) n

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

/-- **Galois / automorphism equivariance of `toClassGroup`.** For `S = ∅`, composing
`toClassGroup` with `ClassGroup.mulEquiv (integerEmptyEquiv R K)` into `ClassGroup R` is
equivariant for the `G`-actions given by `ClassGroup.mulEquivHom` and `emptyMulAutAction`. -/
theorem toClassGroup_emptyMulAutAction (n : ℕ) (g : G)
    (x : selmerGroup (R := R) (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) :
    ClassGroup.mulEquivHom (MulSemiringAction.toRingAut G R g)
        (ClassGroup.mulEquiv (integerEmptyEquiv R K) (toClassGroup K ∅ n x)) =
      ClassGroup.mulEquiv (integerEmptyEquiv R K)
        (toClassGroup K ∅ n (emptyMulAutAction G K n g x)) := by
  rw [ClassGroup.mulEquivHom_apply]
  exact toClassGroup_empty_equivOfRingEquiv (K := K) (K' := K)
    (MulSemiringAction.toRingEquiv G R g) n x

/-- For a Galois / algebra automorphism `σ : K ≃ₐ[F] K`, the pushforward on power classes acts
on a unit representative via Mathlib's scalar multiplication `σ • u` on `Kˣ`. -/
theorem congrRangePowMonoidHom_algEquiv_mk {F : Type*} [CommRing F] [Algebra F K]
    (σ : K ≃ₐ[F] K) (n : ℕ) (u : Kˣ) :
    QuotientGroup.congrRangePowMonoidHom (Units.mapEquiv σ.toRingEquiv.toMulEquiv) n
        (QuotientGroup.mk u) =
      QuotientGroup.mk (σ • u) := by
  rw [QuotientGroup.congrRangePowMonoidHom_mk, AlgEquiv.smul_units_def]
  rfl

end GroupAction

end selmerGroup

end IsDedekindDomain
