/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.LocalRing.ResidueField.FrobeniusFixed
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.FrobeniusEigenspace
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.StandardCohomology

import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Injective
import TauCeti.RingTheory.WittVector.Ramified.StrictLift.Basic
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The cohomology of the structure sheaf: Frobenius invariants on relative period annuli

Let `B_[r,s]` be the interval ring of an `O`-algebra `A` with `π = 0` and a power-multiplicative
ring seminorm `f` (`TauCeti.RamifiedWittVector.IntervalRing`), that is, the ring of functions on the
relative period annulus with exponents in `[r, s]`, and let `q` be the cardinality of the residue
field of `O`. This file computes the kernel and the cokernel of `φ - 1` on these functions, where
`φ` is the Frobenius.

Let `A₀` be the subalgebra of solutions of `a ^ q = a` in `A`
(`IsLocalRing.frobeniusFixedSubalgebra`).

* If `A` is complete for the norm `f` and its `q`-th power map is surjective, then the functions `b`
  with `φ(b) = b` form the ring `W_π(A₀)[1/π]`, and the functions of norm at most `1` among them
  form `W_π(A₀)`. If `O` is complete and the spectrum of `A` is connected, for instance if `A` is a
  domain, then this is the ring `O[1/π]`.
* If the maps `a ↦ a ^ q` and `a ↦ a ^ q - a` on `A` are surjective, for instance if `A` is an
  algebraically closed field, then `φ - 1` is surjective, from the functions on the fundamental
  annulus with exponents in `[r, q r]` to the functions on its boundary circle.

If `(A, A⁺)` is a perfectoid Tate pair and `S = Spa(A, A⁺)`, then these are statements on the
cohomology of the structure sheaf of the relative Fargues–Fontaine curve `X_S`, in terms of the
Banach rings of the annuli: `H⁰(X_S, 𝒪)` is the ring of continuous functions from `S` to the
fraction field `E` of `O`, and `H¹(X_S, 𝒪)` vanishes if the étale cohomology `H¹(S, κ)` of the
residue field `κ` of `O` vanishes. The nonzero slopes are treated in
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.StandardCohomology`. The identification with
the cohomology of a vector bundle on the relative curve, and that of `W_π(A₀)[1/π]` with a ring of
continuous functions, are not proved here.

## Proofs

Both proofs approximate a function by finite sums of monomials `πⁱ [a]`. The map `φ - ρ`, where `ρ`
is the restriction to the boundary circle, sends `πⁱ [a]` to `πⁱ [a ^ q - a]` up to a factor `c`,
the norm of `π`. If `f(a) ≠ 1`, then this has the same norm as `πⁱ [a]`
(`TauCeti.RamifiedWittVector.norm_teichmullerMonomial_pow_sub_self`).

* Let `b` be invariant with `‖b‖ ≤ 1`. Then the coefficients `dᵢ` of an approximation of `b`
  almost satisfy `a ^ q = a`. So the terms with `i ≠ 0` have norm at most `c`, and `d₀` is close to
  a solution of `e ^ q = e`. Hence `b = [e] + π b'` for an invariant `b'` with `‖b'‖ ≤ 1`, and
  repeating this gives the coordinates of a ramified Witt vector.
* If `e ^ q - e = a`, then `πⁱ [e]` is an approximate preimage of `πⁱ [a]`, except if `f(a)` is
  small and `f(e) = 1`. In that case `-πⁱ [a]` is one. So successive approximation applies.

## Main definitions

* `TauCeti.RamifiedWittVector.frobeniusInvariants`: the ring of functions `b` with `φ(b) = b`.
* `TauCeti.RamifiedWittVector.toFrobeniusInvariants`: the map from `W_π(A₀)` to this ring.

## Main results

* `TauCeti.RamifiedWittVector.mem_range_toFrobeniusInvariants_iff`: the image of `W_π(A₀)` is the
  unit ball.
* `TauCeti.RamifiedWittVector.isLocalizationAway_frobeniusInvariants`: the ring of invariants is
  `W_π(A₀)[1/π]`.
* `TauCeti.RamifiedWittVector.isLocalizationAway_frobeniusInvariants_of_connectedSpace`:
  if the spectrum of `A` is connected, it is `O[1/π]`.
* `TauCeti.RamifiedWittVector.boundaryFrobenius_sub_boundaryRestrict_surjective`: the surjectivity
  of `φ - ρ`. `TauCeti.RamifiedWittVector.exists_boundaryFrobenius_sub_boundaryRestrict_eq_norm_le`
  bounds the preimages.
* `TauCeti.RamifiedWittVector.mem_ker_standardDifference_zero_zero_iff`,
  `TauCeti.RamifiedWittVector.standardDifference_zero_zero_surjective`: the two statements in terms
  of the map `F - 1` of the cyclic Frobenius module of rank one and degree zero.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition II.2.5, for the statements. The proofs here are by direct
  estimates.
* The invariants of the Frobenius in equal characteristic, for series over the punctured open unit
  disc, are in `TauCeti.RingTheory.Robba.PuncturedDisc.FixedRing`.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Filter Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
  (hr : 0 < r) (hrs : r ≤ s)

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

/-- The interval ring of an interval. -/
local notation "B[" hr ", " hs "]" => IntervalRing hpow hπ hc hr hs

/-- The Teichmüller monomials in the interval ring of an interval. -/
local notation "t[" hr ", " hs "]" => teichmullerMonomial hpow hπ hc hr hs

/-- Multiplication by `q` preserves positive exponents. -/
local notation "q*" hr:max => mul_pos (Iff.mpr Nat.cast_pos (Nat.card_pos (α := ResidueField O))) hr

/-- Multiplication by `q` increases positive exponents. -/
local notation "≤q*" hr:max => le_mul_of_one_le_left (le_of_lt hr)
  (Iff.mpr Nat.one_le_cast (Nat.card_pos (α := ResidueField O)))

/-- Multiplication by `q` preserves inequalities of exponents. -/
local notation "mono" hrs:max =>
  mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg (Nat.card (ResidueField O)))

/-- The subalgebra of solutions of `a ^ q = a` in `A`. -/
local notation "A₀" => frobeniusFixedSubalgebra (O := O) (A := A)
  (le_trans (le_of_eq Fact.out) (Iff.mpr (Ideal.span_singleton_le_iff_mem _)
    (Iff.mpr RingHom.mem_ker hπ)))

/-! ### The ring of Frobenius invariants -/

/-- **The ring of Frobenius invariants** on the annulus with exponents in `[r, q s]`: the functions
`b` with `φ(b) = b` on the annulus with exponents in `[r, s]`. This is the eigenspace
`TauCeti.RamifiedWittVector.frobeniusEigenspace` for the eigenvalue `1`, as a subalgebra. -/
noncomputable def frobeniusInvariants : Subalgebra O B[hr, q*(hr.trans_le hrs)] :=
  (frobeniusEigenspace hpow hπ hc hr hrs 1).toSubalgebra one_mem_frobeniusEigenspace_one
    fun _ _ hb hb' ↦ by simpa using mul_mem_frobeniusEigenspace hb hb'

variable {hpow hπ hc hr hrs}

@[simp]
theorem mem_frobeniusInvariants {b : B[hr, q*(hr.trans_le hrs)]} :
    b ∈ frobeniusInvariants hpow hπ hc hr hrs ↔ b ∈ frobeniusEigenspace hpow hπ hc hr hrs 1 := by
  rw [frobeniusInvariants, Submodule.mem_toSubalgebra]

/-- On the fundamental annulus, the invariants are the functions with `φ(b) = ρ(b)`. -/
theorem mem_frobeniusInvariants_le_rfl {b : B[hr, q*hr]} :
    b ∈ frobeniusInvariants hpow hπ hc hr le_rfl ↔
      boundaryFrobenius hpow hπ hc hr b = boundaryRestrict hpow hπ hc hr b := by
  rw [mem_frobeniusInvariants, mem_frobeniusEigenspace_le_rfl, map_one, one_mul]

/-- The kernel of `F - 1` for the cyclic Frobenius module of rank one and degree zero consists of
the Frobenius invariants. -/
theorem mem_ker_standardDifference_zero_zero_iff {x : Fin 1 → B[hr, q*hr]} :
    x ∈ LinearMap.ker (standardDifference hpow hπ hc hr 0 0) ↔
      x 0 ∈ frobeniusInvariants hpow hπ hc hr le_rfl := by
  rw [mem_ker_standardDifference_iff, mem_frobeniusInvariants_le_rfl]
  simp

variable (hπ) in
/-- The Frobenius of `W_π(A₀)` is the identity. -/
private theorem frobenius_fixed : (frobenius : W A₀ →ₐ[O] W A₀) = 1 :=
  AlgHom.ext fun x ↦ (frobenius_eq_self_iff (Subtype.ext hπ)).2 fun n ↦
    Subtype.ext (mem_frobeniusFixedSubalgebra.1 (x.coeff n).property)

variable (hpow hπ hc hr hrs) in
/-- **The map from `W_π(A₀)` to the Frobenius invariants**, where `A₀` is the subalgebra of
solutions of `a ^ q = a` in `A`. -/
noncomputable def toFrobeniusInvariants : W A₀ →ₐ[O] frobeniusInvariants hpow hπ hc hr hrs :=
  (toIntervalRing hpow hπ hc hr (q*(hr.trans_le hrs)) fun _ ↦
    hpow.apply_le_one_of_mem_frobeniusFixedSubalgebra).codRestrict _
    fun x ↦ by
      rw [mem_frobeniusInvariants, mem_frobeniusEigenspace, map_one, one_mul,
        intervalRingRestrict_toIntervalRing, intervalRingRestrict_toIntervalRing,
        intervalRingFrobenius_toIntervalRing, frobenius_fixed hπ, AlgHom.one_apply]

@[simp]
theorem coe_toFrobeniusInvariants (x : W A₀) :
    (toFrobeniusInvariants hpow hπ hc hr hrs x : B[hr, q*(hr.trans_le hrs)]) =
      toIntervalRing hpow hπ hc hr _
        (fun _ ↦ hpow.apply_le_one_of_mem_frobeniusFixedSubalgebra) x :=
  (rfl)

/-- The image of `W_π(A₀)` lies in the unit ball. -/
theorem norm_toFrobeniusInvariants_le_one (x : W A₀) :
    ‖toFrobeniusInvariants hpow hπ hc hr hrs x‖ ≤ 1 := by
  rw [AddSubgroupClass.coe_norm, coe_toFrobeniusInvariants]
  exact norm_toIntervalRing_le_one ..

/-- The image of a Teichmüller representative in the Frobenius invariants. -/
theorem coe_toFrobeniusInvariants_teichmuller (e : A₀) :
    (toFrobeniusInvariants hpow hπ hc hr hrs (teichmuller e) : B[hr, q*(hr.trans_le hrs)]) =
      t[hr, q*(hr.trans_le hrs)] 0 (e : A) := by
  rw [coe_toFrobeniusInvariants, toIntervalRing_teichmuller, teichmullerMonomial_zero_left]

/-- The uniformizer `π` is invertible in the ring of Frobenius invariants. -/
theorem isUnit_algebraMap_self_frobeniusInvariants :
    IsUnit (algebraMap O (frobeniusInvariants hpow hπ hc hr hrs) π) := by
  let u := intervalRingUniformizer hpow hπ hc hr (q*(hr.trans_le hrs))
  refine .of_mul_eq_one ⟨((u⁻¹ : B[hr, q*(hr.trans_le hrs)]ˣ) : B[hr, q*(hr.trans_le hrs)]), ?_⟩
    (Subtype.ext ?_)
  · rw [mem_frobeniusInvariants, mem_frobeniusEigenspace, map_one, one_mul]
    simp [u]
  · simp [u]

/-- If `f` is a norm, then `W_π(A₀)` embeds into the Frobenius invariants. -/
theorem toFrobeniusInvariants_injective (hdef : ∀ a, f a = 0 → a = 0) :
    Function.Injective (toFrobeniusInvariants hpow hπ hc hr hrs) := fun x y h ↦ by
  have h' := congrArg Subtype.val h
  rw [coe_toFrobeniusInvariants, coe_toFrobeniusInvariants, toIntervalRing_apply,
    toIntervalRing_apply] at h'
  exact mapBounded_injective _ _ hπ _ (algebraMap_intervalRing_injective hpow hπ hc hr _ hdef h')

section Map

variable {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*} [FunLike F' A' ℝ]
  [RingSeminormClass F' A' ℝ] {f' : F'} {hpow' : IsPowMul f'} {hπ' : algebraMap O A' π = 0}
  {g : A →ₐ[O] A'}

/-- The map from `W_π(A₀)` to the Frobenius invariants is functorial in the coefficient algebra. -/
theorem intervalRingMap_toFrobeniusInvariants (hg : ∀ a, f' (g a) ≤ f a) (x : W A₀) :
    intervalRingMap hpow hπ hc hr (q*(hr.trans_le hrs)) hpow' hπ' g hg
        (toFrobeniusInvariants hpow hπ hc hr hrs x) =
      toFrobeniusInvariants hpow' hπ' hc hr hrs (map (frobeniusFixedSubalgebraMap g) x) := by
  rw [coe_toFrobeniusInvariants, coe_toFrobeniusInvariants]
  exact intervalRingMap_toIntervalRing hg _ (by simp) x

end Map

/-! ### The invariants are the ramified Witt vectors of the fixed subalgebra -/

/-- The terms with `i ≠ 0` of an approximate invariant of norm at most `1` are small. -/
private theorem norm_teichmullerMonomial_le_of_ne_zero {i : ℤ} (hi : i ≠ 0) {a : A}
    (h1 : ‖t[hr, q*hr] i a‖ ≤ 1) (ha : ‖t[hr, hr] i (a ^ q - a)‖ ≤ c) :
    ‖t[hr, q*hr] i a‖ ≤ c := by
  by_cases h : f a = 1
  · have hn : ‖t[hr, q*hr] i a‖ = c ^ i := by simp [norm_teichmullerMonomial, h]
    have hi0 : 0 ≤ i := by
      rw [hn] at h1
      contrapose! h1
      exact one_lt_zpow_of_neg₀ hc.1 hc.2 h1
    rw [hn]
    simpa using zpow_le_zpow_right_of_le_one₀ hc.1 hc.2.le (show 1 ≤ i by omega)
  · rwa [← norm_teichmullerMonomial_pow_sub_self i h]

/-- The term with `i = 0` of an approximate invariant of norm at most `1` is close to `[e]` for a
solution of `e ^ q = e`. -/
private theorem exists_norm_teichmullerMonomial_zero_sub_le
    (hlift : ∀ a : A, f (a ^ q - a) < 1 → ∃ e ∈ A₀, f (a - e) ≤ f (a ^ q - a)) {a : A}
    (h1 : ‖t[hr, q*hr] 0 a‖ ≤ 1) (ha : ‖t[hr, hr] 0 (a ^ q - a)‖ ≤ c) :
    ∃ e ∈ A₀, ‖t[hr, q*hr] 0 a - t[hr, q*hr] 0 e‖ ≤ c := by
  rw [norm_teichmullerMonomial_le_iff, neg_zero, zpow_zero, one_mul] at ha
  have hlt : f (a ^ q - a) < 1 :=
    (Real.rpow_lt_one_iff' (apply_nonneg f _) hr).1 (ha.trans_lt hc.2)
  obtain ⟨e, he, hae⟩ := hlift _ hlt
  have he0 : ‖t[hr, q*hr] 0 (a - e)‖ ≤ c := by
    rw [norm_teichmullerMonomial_eq_of_le_one 0 (hae.trans hlt.le), zpow_zero, one_mul]
    exact (Real.rpow_le_rpow (apply_nonneg f _) hae hr.le).trans ha
  have he1 : ‖t[hr, q*hr] 0 e‖ ≤ 1 := by
    have h := hpow.apply_le_one_of_mem_frobeniusFixedSubalgebra he
    rw [norm_teichmullerMonomial_eq_of_le_one 0 h, zpow_zero, one_mul]
    exact Real.rpow_le_one (apply_nonneg f e) h hr.le
  exact ⟨e, he, IsUltrametricDist.norm_le_of_norm_sub_le he0 <|
    (norm_teichmullerMonomial_sub_teichmullerMonomial_sub_le ..).trans
      (mul_le_of_le_one_right hc.1.le (max_le h1 he1))⟩

/-- **An invariant of norm at most `1` is congruent to a Teichmüller representative** `[e]` with
`e ^ q = e` up to an error of norm at most `c`, the norm of `π`. The hypothesis `hlift` holds if `A`
is complete. -/
private theorem exists_norm_sub_teichmullerMonomial_zero_le
    (hA : Function.Surjective fun a : A ↦ a ^ q)
    (hlift : ∀ a : A, f (a ^ q - a) < 1 → ∃ e ∈ A₀, f (a - e) ≤ f (a ^ q - a))
    {b : B[hr, q*hr]} (hb : b ∈ frobeniusInvariants hpow hπ hc hr le_rfl)
    (hb1 : ‖b‖ ≤ 1) : ∃ e ∈ A₀, ‖b - t[hr, q*hr] 0 e‖ ≤ c := by
  rw [mem_frobeniusInvariants_le_rfl] at hb
  obtain ⟨S, d, hS, hg⟩ : ∃ (S : Finset ℤ) (d : ℤ → A), 0 ∈ S ∧
      ‖b - ∑ i ∈ S, t[hr, q*hr] i (d i)‖ < c := by
    obtain ⟨S, d, hdS, hg⟩ := exists_norm_sub_sum_teichmullerMonomial_lt hA b hc.1
    refine ⟨insert 0 S, d, Finset.mem_insert_self 0 S, ?_⟩
    rwa [Finset.sum_insert_of_eq_zero_if_notMem fun h ↦ by simp [hdS 0 h]]
  set g := ∑ i ∈ S, t[hr, q*hr] i (d i) with hgdef
  have hg1 : ‖g‖ ≤ 1 := IsUltrametricDist.norm_le_of_norm_sub_le hb1
    ((norm_sub_rev _ _).trans_le (hg.le.trans hc.2.le))
  have hd1 {i : ℤ} (hi : i ∈ S) : ‖t[hr, q*hr] i (d i)‖ ≤ 1 :=
    (norm_teichmullerMonomial_le_norm_sum d hi).trans hg1
  -- Since `b` is fixed, `g` is almost fixed, and hence so are its coefficients.
  have hφρ : ‖boundaryFrobenius hpow hπ hc hr g - boundaryRestrict hpow hπ hc hr g‖ ≤ c := by
    rw [← sub_sub_sub_cancel_left _ _ (boundaryRestrict hpow hπ hc hr b), ← map_sub, ← hb,
      ← map_sub]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans
      (max_le ((norm_boundaryRestrict_le _).trans hg.le)
        ((norm_boundaryFrobenius_le _).trans hg.le))
  have hd {i : ℤ} (hi : i ∈ S) : ‖t[hr, hr] i (d i ^ q - d i)‖ ≤ c := by
    have hφ : boundaryFrobenius hpow hπ hc hr g = ∑ i ∈ S, t[hr, hr] i (d i ^ q) := by simp [g]
    have hρ : boundaryRestrict hpow hπ hc hr g = ∑ i ∈ S, t[hr, hr] i (d i) := by simp [g]
    rw [hφ, hρ] at hφρ
    exact (norm_teichmullerMonomial_sub_le_of_norm_sum_le
      (hφ ▸ (norm_boundaryFrobenius_le g).trans hg1) (hφρ.trans_eq (mul_one c).symm) hi).trans_eq
        (mul_one c)
  -- Only the constant term matters, and it is close to `[e]` for a solution of `e ^ q = e`.
  obtain ⟨e, he, hde⟩ := exists_norm_teichmullerMonomial_zero_sub_le hlift (hd1 hS) (hd hS)
  have h0 : ‖g - t[hr, q*hr] 0 (d 0)‖ ≤ c := by
    rw [hgdef, ← Finset.sum_erase_eq_sub hS]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc.1.le fun i hi ↦ ?_
    have hiS := Finset.mem_of_mem_erase hi
    exact norm_teichmullerMonomial_le_of_ne_zero (Finset.ne_of_mem_erase hi) (hd1 hiS) (hd hiS)
  refine ⟨e, he, ?_⟩
  rw [← sub_add_sub_cancel b g, ← sub_add_sub_cancel g (t[hr, q*hr] 0 (d 0))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le hg.le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h0 hde)))

/-- An invariant of norm at most `1` on the fundamental annulus is the sum of a Teichmüller
representative and `π` times another such invariant. -/
private theorem exists_eq_teichmuller_add (hA : Function.Surjective fun a : A ↦ a ^ q)
    (hlift : ∀ a : A, f (a ^ q - a) < 1 → ∃ e ∈ A₀, f (a - e) ≤ f (a ^ q - a))
    (b : {b : frobeniusInvariants hpow hπ hc hr le_rfl // ‖b‖ ≤ 1}) :
    ∃ (e : A₀) (b' : {b : frobeniusInvariants hpow hπ hc hr le_rfl // ‖b‖ ≤ 1}),
      (b : frobeniusInvariants hpow hπ hc hr le_rfl) =
        toFrobeniusInvariants hpow hπ hc hr le_rfl (teichmuller e) +
          algebraMap O (frobeniusInvariants hpow hπ hc hr le_rfl) π * b' := by
  obtain ⟨e, he, hbe⟩ :=
    exists_norm_sub_teichmullerMonomial_zero_le hA hlift b.val.property b.property
  obtain ⟨b', hb'⟩ := (isUnit_algebraMap_self_frobeniusInvariants (hrs := le_rfl)).dvd
    (a := (b : frobeniusInvariants hpow hπ hc hr le_rfl) -
      toFrobeniusInvariants hpow hπ hc hr le_rfl (teichmuller ⟨e, he⟩))
  refine ⟨⟨e, he⟩, ⟨b', ?_⟩, by rw [← hb', add_sub_cancel]⟩
  rw [← coe_toFrobeniusInvariants_teichmuller (hrs := le_rfl) ⟨e, he⟩,
    ← AddSubgroupClass.coe_sub, hb', MulMemClass.coe_mul, Subalgebra.coe_algebraMap,
    norm_algebraMap_self_mul_intervalRing] at hbe
  exact le_of_mul_le_mul_left (hbe.trans_eq (mul_one c).symm) hc.1

/-- An invariant of norm at most `1` on the fundamental annulus comes from `W_π(A₀)`. The
coordinates are found one at a time. -/
private theorem exists_toFrobeniusInvariants_eq (hA : Function.Surjective fun a : A ↦ a ^ q)
    (hlift : ∀ a : A, f (a ^ q - a) < 1 → ∃ e ∈ A₀, f (a - e) ≤ f (a ^ q - a))
    {b : frobeniusInvariants hpow hπ hc hr le_rfl} (hb : ‖b‖ ≤ 1) :
    ∃ x, toFrobeniusInvariants hpow hπ hc hr le_rfl x = b := by
  let I := frobeniusInvariants hpow hπ hc hr le_rfl
  let T : W A₀ →ₐ[O] I := toFrobeniusInvariants hpow hπ hc hr le_rfl
  choose e next hnext using exists_eq_teichmuller_add (hpow := hpow) (hπ := hπ) (hc := hc)
    (hr := hr) hA hlift
  let β (n : ℕ) := next^[n] ⟨b, hb⟩
  let x : W A₀ := mk fun n ↦ e (β n)
  have hV (n : ℕ) (y : W A₀) : (verschiebung ^ n) y = algebraMap O (W A₀) π ^ n * y := by
    rw [← verschiebung_pow_frobenius_pow (Subtype.ext hπ), frobenius_fixed hπ, one_pow,
      AlgHom.one_apply]
  -- The first `n` coordinates of `x` give `b` up to a multiple of `π ^ n`.
  have hx (n : ℕ) : b - T (∑ i ∈ Finset.range n, (verschiebung ^ i) (teichmuller (x.coeff i))) =
      algebraMap O I π ^ n * β n := by
    induction n with
    | zero =>
      have h0 : (β 0 : I) = b := congrArg Subtype.val (Function.iterate_zero_apply next ⟨b, hb⟩)
      simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ← sub_sub, ih, hV, map_mul, map_pow, AlgHom.commutes,
        ← mul_sub, hnext (β n), coeff_mk, add_sub_cancel_left, ← mul_assoc, ← pow_succ]
      simp only [β, Function.iterate_succ_apply']
  refine ⟨x, (sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2) fun n ↦ ?_))).symm⟩
  rw [← sub_sub_sub_cancel_right _ _
    (T (∑ i ∈ Finset.range n, (verschiebung ^ i) (teichmuller (x.coeff i)))), ← map_sub,
    sub_eq_of_eq_add' (sum_verschiebung_pow_teichmuller_add x n).symm, hx]
  refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · rw [AddSubgroupClass.coe_norm, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      Subalgebra.coe_algebraMap, norm_algebraMap_self_pow_mul_intervalRing]
    exact mul_le_of_le_one_right (pow_nonneg hc.1.le n) (β n).property
  · rw [AddSubgroupClass.coe_norm, coe_toFrobeniusInvariants]
    exact norm_toIntervalRing_verschiebung_pow_le ..

section Complete

variable [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T0Space A]
  (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε})

include hf

/-- **The unit ball of the ring of Frobenius invariants is `W_π(A₀)`**, if `A` is complete for the
norm `f` and its `q`-th power map is surjective. -/
theorem mem_range_toFrobeniusInvariants_iff (hA : Function.Surjective fun a : A ↦ a ^ q)
    {b : frobeniusInvariants hpow hπ hc hr hrs} :
    b ∈ (toFrobeniusInvariants hpow hπ hc hr hrs).range ↔ ‖b‖ ≤ 1 := by
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact norm_toFrobeniusInvariants_le_one x
  -- Restrict `b` to the fundamental annulus with exponents in `[r, q r]`.
  have hb' := intervalRingRestrict_mem_frobeniusEigenspace (mem_frobeniusInvariants.1 b.property)
    le_rfl le_rfl hrs
  obtain ⟨x, hx⟩ := exists_toFrobeniusInvariants_eq hA (fun a ha ↦
    hpow.exists_mem_frobeniusFixedSubalgebra_apply_sub_le _ hf ha)
    (b := ⟨_, mem_frobeniusInvariants.2 hb'⟩) ((norm_intervalRingRestrict_le ..).trans hb)
  refine ⟨x, Subtype.ext (intervalRingRestrict_injective le_rfl (≤q*hr) (mono hrs) ?_)⟩
  simpa using congrArg Subtype.val hx

/-- Every Frobenius invariant comes from `W_π(A₀)` after multiplication by a power of `π`. -/
theorem exists_algebraMap_self_pow_mul_eq_toFrobeniusInvariants
    (hA : Function.Surjective fun a : A ↦ a ^ q) (b : frobeniusInvariants hpow hπ hc hr hrs) :
    ∃ (n : ℕ) (x : W A₀),
      algebraMap O _ π ^ n * b = toFrobeniusInvariants hpow hπ hc hr hrs x := by
  obtain ⟨n, hn⟩ := exists_mul_pow_lt ‖b‖ hc.2 one_pos
  obtain ⟨x, hx⟩ := (mem_range_toFrobeniusInvariants_iff hf hA (hrs := hrs)
    (b := algebraMap O _ π ^ n * b)).2 (by
      rw [AddSubgroupClass.coe_norm, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
        Subalgebra.coe_algebraMap, norm_algebraMap_self_pow_mul_intervalRing]
      exact (mul_comm _ _).trans_le hn.le)
  exact ⟨n, x, hx.symm⟩

/-- **`H⁰` in slope zero.** If `A` is complete for the norm `f` and its `q`-th power map is
surjective, then the ring of Frobenius invariants is `W_π(A₀)[1/π]`, where `A₀` is the subalgebra of
solutions of `a ^ q = a` in `A`. -/
theorem isLocalizationAway_frobeniusInvariants (hA : Function.Surjective fun a : A ↦ a ^ q) :
    letI := (toFrobeniusInvariants hpow hπ hc hr hrs).toRingHom.toAlgebra
    IsLocalization.Away (algebraMap O (W A₀) π) (frobeniusInvariants hpow hπ hc hr hrs) := by
  let T := toFrobeniusInvariants hpow hπ hc hr hrs
  let := T.toRingHom.toAlgebra
  have hT (x : W A₀) : algebraMap (W A₀) (frobeniusInvariants hpow hπ hc hr hrs) x = T x := by
    rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine IsLocalization.Away.mk _ ?_ (fun b ↦ ?_) fun x y h ↦ ⟨0, ?_⟩
  · rw [hT, AlgHom.commutes]
    exact isUnit_algebraMap_self_frobeniusInvariants
  · obtain ⟨n, x, hx⟩ := exists_algebraMap_self_pow_mul_eq_toFrobeniusInvariants hf hA b
    exact ⟨n, x, by rw [hT, hT, AlgHom.commutes, mul_comm b, hx]⟩
  · rw [hT, hT] at h
    rw [toFrobeniusInvariants_injective (fun _ ↦ hf.eq_zero_of_apply_eq_zero) h]

/-- **`H⁰` in slope zero over a connected base.** Suppose moreover that `O` is `π`-adically complete
and that the spectrum of `A` is connected. Then the ring of Frobenius invariants is `O[1/π]`. -/
theorem isLocalizationAway_frobeniusInvariants_of_connectedSpace
    [ConnectedSpace (PrimeSpectrum A)] [IsAdicComplete (Ideal.span {π}) O]
    (hA : Function.Surjective fun a : A ↦ a ^ q) :
    IsLocalization.Away π (frobeniusInvariants hpow hπ hc hr hrs) := by
  have := nontrivial_of_connectedSpace_primeSpectrum (R := A)
  let T := toFrobeniusInvariants hpow hπ hc hr hrs
  -- The algebra `O` is a strict lift of the subalgebra `A₀`, which is its residue field.
  have hρ : IsStrictLift π (Algebra.ofId O A₀) :=
    { isAdicComplete := by simpa
      mem_nonZeroDivisors := Fact.out
      surjective := fun a ↦ by
        obtain ⟨y, hy⟩ := Algebra.mem_bot.1
          (frobeniusFixedSubalgebra_eq_bot.le a.property)
        exact ⟨y, Subtype.ext hy⟩
      ker_eq := by
        have hle : Ideal.span {π} ≤ RingHom.ker (algebraMap O A₀) :=
          (Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 (Subtype.ext hπ))
        have hmax : (Ideal.span {π}).IsMaximal :=
          (Fact.out : maximalIdeal O = Ideal.span {π}) ▸ maximalIdeal.isMaximal O
        simpa using (hmax.eq_of_le (RingHom.ker_ne_top _) hle).symm
      perfectRing := ⟨by
        have hid : (fun a : A₀ ↦ a ^ q) = id := funext fun a ↦
          Subtype.ext (mem_frobeniusFixedSubalgebra.1 a.property)
        exact hid ▸ Function.bijective_id⟩ }
  have hW (x : W A₀) : algebraMap O (W A₀) (hρ.wittEquiv x) = x := by
    rw [← AlgEquiv.commutes hρ.wittEquiv.symm, Algebra.algebraMap_self_apply,
      AlgEquiv.symm_apply_apply]
  refine IsLocalization.Away.mk _ isUnit_algebraMap_self_frobeniusInvariants (fun b ↦ ?_)
    fun x y h ↦ ⟨0, ?_⟩
  · obtain ⟨n, x, hx⟩ := exists_algebraMap_self_pow_mul_eq_toFrobeniusInvariants hf hA b
    exact ⟨n, hρ.wittEquiv x, by rw [mul_comm b, hx, ← T.commutes, hW]⟩
  · rw [← T.commutes, ← T.commutes] at h
    have h' := congrArg hρ.wittEquiv
      (toFrobeniusInvariants_injective (fun _ ↦ hf.eq_zero_of_apply_eq_zero) h)
    rw [AlgEquiv.commutes, AlgEquiv.commutes] at h'
    simpa using h'

end Complete

/-! ### Vanishing of `H¹` -/

/-- If `f(a)` is small, then `-πⁱ [a]` is an approximate preimage of `πⁱ [a]` under `φ - ρ`. -/
private theorem norm_sub_teichmullerMonomial_neg_le (i : ℤ) {a : A} (ha : f a ^ r ≤ √c) :
    ‖boundaryFrobenius hpow hπ hc hr (-t[hr, q*hr] i a) -
      boundaryRestrict hpow hπ hc hr (-t[hr, q*hr] i a) - t[hr, hr] i a‖ ≤
        √c * ‖t[hr, hr] i a‖ := by
  have h0 := Real.rpow_nonneg (apply_nonneg f a) r
  have hci := zpow_pos hc.1 i
  have hpow' : (f a ^ r) ^ q ≤ √c * f a ^ r := calc
    (f a ^ r) ^ q ≤ (f a ^ r) ^ 2 :=
      pow_le_pow_of_le_one h0 (ha.trans (Real.sqrt_le_one.2 hc.2.le)) Finite.one_lt_card
    _ ≤ √c * f a ^ r := by
      rw [sq]
      gcongr
  have hv : boundaryFrobenius hpow hπ hc hr (-t[hr, q*hr] i a) -
      boundaryRestrict hpow hπ hc hr (-t[hr, q*hr] i a) - t[hr, hr] i a =
        -t[hr, hr] i (a ^ q) := by
    simp
  rw [hv, norm_neg, norm_teichmullerMonomial, norm_teichmullerMonomial, max_self, max_self,
    hpow a Nat.card_pos, ← Real.rpow_pow_comm (apply_nonneg f a), mul_left_comm]
  gcongr

/-- If `e ^ q - e = a`, then `πⁱ [e]` is an approximate preimage of `πⁱ [a]` under `φ - ρ`. -/
private theorem norm_sub_teichmullerMonomial_le (i : ℤ) {a e : A} (he : e ^ q - e = a) :
    ‖boundaryFrobenius hpow hπ hc hr (t[hr, q*hr] i e) -
      boundaryRestrict hpow hπ hc hr (t[hr, q*hr] i e) - t[hr, hr] i a‖ ≤
        c * ‖t[hr, q*hr] i e‖ := by
  have h := norm_teichmullerMonomial_sub_teichmullerMonomial_sub_le (hpow := hpow) (hπ := hπ)
    (hc := hc) (hr := hr) (hs := hr) i (e ^ q) e
  rw [he, ← boundaryFrobenius_teichmullerMonomial, ← boundaryRestrict_teichmullerMonomial] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (max_le (norm_boundaryFrobenius_le _) (norm_boundaryRestrict_le _)) hc.1.le)

/-- **Approximate preimages of monomials under `φ - ρ`**, with a relative error of at most `√c`. -/
private theorem exists_norm_sub_teichmullerMonomial_le
    (hAS : Function.Surjective fun a : A ↦ a ^ q - a) (i : ℤ) (a : A) :
    ∃ v : B[hr, q*hr], ‖boundaryFrobenius hpow hπ hc hr v - boundaryRestrict hpow hπ hc hr v -
      t[hr, hr] i a‖ ≤ √c * ‖t[hr, hr] i a‖ ∧ √c * ‖v‖ ≤ ‖t[hr, hr] i a‖ := by
  have hc0 := hc.1
  have hκ1 : √c ≤ 1 := Real.sqrt_le_one.2 hc.2.le
  obtain ⟨e, he : e ^ q - e = a⟩ := hAS a
  -- It suffices that `πⁱ [e]` is not much larger than `πⁱ [a]`.
  suffices h : √c * ‖t[hr, q*hr] i e‖ ≤ ‖t[hr, hr] i a‖ ∨ f a ≤ 1 ∧ f a ^ r ≤ √c by
    rcases h with h | ⟨ha1, h⟩
    · refine ⟨_, (norm_sub_teichmullerMonomial_le i he).trans ?_, h⟩
      nth_rw 1 [← Real.mul_self_sqrt hc0.le, mul_assoc]
      gcongr
    · refine ⟨_, norm_sub_teichmullerMonomial_neg_le i h, ?_⟩
      rw [norm_neg, norm_teichmullerMonomial_eq_of_le_one i ha1, norm_teichmullerMonomial, max_self]
      exact mul_le_of_le_one_left
        (mul_nonneg (zpow_pos hc0 i).le (Real.rpow_nonneg (apply_nonneg f a) r)) hκ1
  by_cases h1 : f e = 1
  · refine (le_total (√c) (f a ^ r)).imp (fun h ↦ ?_) fun h ↦ ⟨?_, h⟩
    · rw [norm_teichmullerMonomial_eq_of_le_one i h1.le, h1, Real.one_rpow, mul_one, mul_comm,
        norm_teichmullerMonomial, max_self]
      exact mul_le_mul_of_nonneg_left h (zpow_pos hc0 i).le
    · have hna := hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
      rw [← he]
      simpa [sub_eq_add_neg, hpow e Nat.card_pos, h1] using hna (e ^ q) (-e)
  · left
    rw [← norm_teichmullerMonomial_pow_sub_self i h1, he]
    exact mul_le_of_le_one_left (norm_nonneg _) hκ1

/-- **Bounded preimages under `φ - ρ`.** If the maps `a ↦ a ^ q` and `a ↦ a ^ q - a` on `A` are
surjective, then every function `y` on the boundary circle is `φ x - ρ x` for a function `x` on the
fundamental annulus whose norm is at most a fixed multiple of the norm of `y`. -/
theorem exists_boundaryFrobenius_sub_boundaryRestrict_eq_norm_le
    (hA : Function.Surjective fun a : A ↦ a ^ q) (hAS : Function.Surjective fun a : A ↦ a ^ q - a)
    (y : B[hr, hr]) : ∃ x : B[hr, q*hr],
      boundaryFrobenius hpow hπ hc hr x - boundaryRestrict hpow hπ hc hr x = y ∧
        ‖x‖ ≤ (√c)⁻¹ / (1 - √c) * ‖y‖ := by
  have hκ0 : 0 < √c := Real.sqrt_pos.2 hc.1
  have hκ1 : √c < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hc.2)
  let T : B[hr, q*hr] →L[O] B[hr, hr] := ⟨(boundaryFrobenius hpow hπ hc hr).toLinearMap -
    (boundaryRestrict hpow hπ hc hr).toLinearMap,
      continuous_boundaryFrobenius.sub continuous_boundaryRestrict⟩
  -- This is the definition of `T`.
  have hT (x : B[hr, q*hr]) :
      T x = boundaryFrobenius hpow hπ hc hr x - boundaryRestrict hpow hπ hc hr x := rfl
  simp only [← hT]
  refine T.exists_preimage_norm_le_of_approx hκ1 (fun y ↦ ?_) y
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp⟩
  have hy0 := norm_pos_iff.2 hy
  obtain ⟨S, d, -, hg⟩ := exists_norm_sub_sum_teichmullerMonomial_lt hA y (mul_pos hκ0 hy0)
  have hd {i : ℤ} (hi : i ∈ S) : ‖t[hr, hr] i (d i)‖ ≤ ‖y‖ :=
    (norm_teichmullerMonomial_le_norm_sum d hi).trans <|
      IsUltrametricDist.norm_le_of_norm_sub_le le_rfl <|
        ((norm_sub_rev _ _).trans_le hg.le).trans (mul_le_of_le_one_left hy0.le hκ1.le)
  choose v hv hv' using fun i ↦ exists_norm_sub_teichmullerMonomial_le (hpow := hpow) (hπ := hπ)
    (hc := hc) (hr := hr) hAS i (d i)
  refine ⟨∑ i ∈ S, v i, ?_, ?_⟩
  · rw [dist_eq_norm, ← sub_add_sub_cancel _ (∑ i ∈ S, t[hr, hr] i (d i))]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ ((norm_sub_rev _ _).trans_le hg.le))
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
    rw [hT]
    exact (hv i).trans (mul_le_mul_of_nonneg_left (hd hi) hκ0.le)
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦
      (le_inv_mul_iff₀ hκ0).2 ((hv' i).trans (hd hi))

/-- **Vanishing of `H¹` in slope zero.** If the maps `a ↦ a ^ q` and `a ↦ a ^ q - a` on `A` are
surjective, then every function on the boundary circle is `φ x - ρ x` for a function `x` on the
fundamental annulus. -/
theorem boundaryFrobenius_sub_boundaryRestrict_surjective
    (hA : Function.Surjective fun a : A ↦ a ^ q)
    (hAS : Function.Surjective fun a : A ↦ a ^ q - a) :
    Function.Surjective fun x ↦
      boundaryFrobenius hpow hπ hc hr x - boundaryRestrict hpow hπ hc hr x := fun y ↦
  let ⟨x, hx, _⟩ := exists_boundaryFrobenius_sub_boundaryRestrict_eq_norm_le hA hAS y
  ⟨x, hx⟩

/-- **Vanishing of `H¹` in slope zero**, for the map `F - 1` of the cyclic Frobenius module of rank
one and degree zero. -/
theorem standardDifference_zero_zero_surjective (hA : Function.Surjective fun a : A ↦ a ^ q)
    (hAS : Function.Surjective fun a : A ↦ a ^ q - a) :
    Function.Surjective (standardDifference hpow hπ hc hr 0 0) := fun y ↦ by
  obtain ⟨x, hx⟩ := boundaryFrobenius_sub_boundaryRestrict_surjective hA hAS (y 0)
  refine ⟨fun _ ↦ x, funext fun i ↦ ?_⟩
  cases i using Fin.cases with
  | zero => simpa using hx
  | succ i => exact i.elim0

end TauCeti.RamifiedWittVector
