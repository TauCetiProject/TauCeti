/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Ideal.Span.Basic
public import TauCeti.RingTheory.LocalRing.ResidueField.FrobeniusFixed
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.FrobeniusEigenspace
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.StandardCohomology

import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.FrobeniusFixed
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.UnitClosedBall
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Surjective
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.WittVector.Ramified.Complete
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Injective
import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.PowMap
import TauCeti.RingTheory.WittVector.Ramified.StrictLift.Basic
import TauCeti.Topology.MetricSpace.Ultra.Completion
import TauCeti.Topology.Separation.Basic

/-!
# The cohomology of the structure sheaf: Frobenius invariants on relative period annuli

Let `B_[r,s]` be the interval ring of an `O`-algebra `A` with `π = 0` and a power-multiplicative
ring seminorm `f` (`TauCeti.RamifiedWittVector.IntervalRing`), that is, the ring of functions on the
relative period annulus with exponents in `[r, s]`, and let `q` be the cardinality of the residue
field of `O`. This file computes the kernel and the cokernel of `φ - 1` on these functions, where
`φ` is the Frobenius.

Let `A₀` be the subalgebra of solutions of `a ^ q = a` in `A`
(`TauCeti.IsLocalRing.frobeniusFixedSubalgebra`).

* If `A` is complete for the norm `f`, then the functions `b` with `φ(b) = b` form the ring
  `W_π(A₀)[1/π]`, and the functions of norm at most `1` among them form `W_π(A₀)`. If `O` is
  complete and the spectrum of `A` is connected, for instance if `A` is a domain, then this is the
  ring `O[1/π]`.
* If the map `a ↦ a ^ q - a` on `A` is surjective, for instance if `A` is a separably closed
  field, then `φ - 1` is surjective, from the functions on the fundamental annulus with exponents in
  `[r, q r]` to the functions on its boundary circle.

The algebra `A` need not be perfect. If `(A, A⁺)` is a perfectoid Tate pair and `S = Spa(A, A⁺)`,
then these are statements on the cohomology of the structure sheaf of the relative Fargues–Fontaine
curve `X_S`, in terms of the Banach rings of the annuli: `H⁰(X_S, 𝒪)` is the ring of continuous
functions from `S` to the fraction field `E` of `O`, and `H¹(X_S, 𝒪)` vanishes if the étale
cohomology `H¹(S, κ)` of the residue field `κ` of `O` vanishes. The nonzero slopes are treated in
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.StandardCohomology`. The identification with
the cohomology of a vector bundle on the relative curve, and that of `W_π(A₀)[1/π]` with a ring of
continuous functions, are not proved here.

## Proofs

Both proofs approximate a function by finite sums of monomials `πⁱ [a]`. If the `q`-th power map of
`A` is not surjective, this is in general possible only after passing to a larger ring, which
contains roots of the elements of `A`, by the isometric map
`TauCeti.RamifiedWittVector.intervalRingPowMap`. The map `φ - ρ`, where `ρ` is the restriction to
the boundary circle, sends `πⁱ [a]` to `πⁱ [a ^ q - a]` up to an error of norm at most `c ‖πⁱ [a]‖`,
where `c` is the norm of `π`. If `f(a) ≠ 1`, then `πⁱ [a ^ q - a]` has the same norm as `πⁱ [a]`
(`TauCeti.RamifiedWittVector.norm_teichmullerMonomial_pow_sub_self`).

* Let `b` be invariant with `‖b‖ ≤ 1`. Then the coefficients `dᵢ` of an approximation of `b`
  almost satisfy `a ^ q = a`. So the terms with `i ≠ 0` have norm at most `c`, and `d₀` is close to
  a solution of `e ^ q = e`. Hence `b = [e] + π b'` for an invariant `b'` with `‖b'‖ ≤ 1`. So the
  map from `W_π(A₀)` to the unit ball of the invariants is surjective modulo `π`, and hence
  surjective by successive approximation.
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

open _root_.IsLocalRing TauCeti.IsLocalRing Filter Topology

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
  (Ideal.le_ker_of_le_span_singleton (le_of_eq Fact.out) hπ)

/-! ### The ring of Frobenius invariants -/

/-- **The ring of Frobenius invariants** on the annulus with exponents in `[r, q s]`: the functions
`b` with `φ(b) = b` on the annulus with exponents in `[r, s]`. This is the eigenspace
`TauCeti.RamifiedWittVector.frobeniusEigenspace` for the eigenvalue `1`, as a subalgebra. -/
noncomputable def frobeniusInvariants : Subalgebra O B[hr, q*(hr.trans_le hrs)] :=
  (frobeniusEigenspace hpow hπ hc hr hrs 1).toSubalgebra one_mem_frobeniusEigenspace_one
    fun _ _ hb hb' ↦ by simpa using mul_mem_frobeniusEigenspace hb hb'

variable {hpow hπ hc hr hrs}

/-- The underlying submodule of the ring of Frobenius invariants is the eigenspace for the
eigenvalue `1`. -/
@[simp]
theorem toSubmodule_frobeniusInvariants :
    Subalgebra.toSubmodule (frobeniusInvariants hpow hπ hc hr hrs) =
      frobeniusEigenspace hpow hπ hc hr hrs 1 := by
  rw [frobeniusInvariants, Submodule.toSubalgebra_toSubmodule]

@[simp]
theorem mem_frobeniusInvariants_iff_mem_frobeniusEigenspace {b : B[hr, q*(hr.trans_le hrs)]} :
    b ∈ frobeniusInvariants hpow hπ hc hr hrs ↔ b ∈ frobeniusEigenspace hpow hπ hc hr hrs 1 := by
  rw [frobeniusInvariants, Submodule.mem_toSubalgebra]

/-- **The equation of the Frobenius invariants**: `φ(b) = b` on the annulus with exponents in
`[r, s]`. -/
theorem mem_frobeniusInvariants {b : B[hr, q*(hr.trans_le hrs)]} :
    b ∈ frobeniusInvariants hpow hπ hc hr hrs ↔
      intervalRingFrobenius hpow hπ hc hr (hr.trans_le hrs)
        (intervalRingRestrict hpow hπ hc hr _ (≤q*hr) (mono hrs) le_rfl b) =
          intervalRingRestrict hpow hπ hc hr _ le_rfl hrs (≤q*(hr.trans_le hrs)) b := by
  rw [mem_frobeniusInvariants_iff_mem_frobeniusEigenspace, mem_frobeniusEigenspace, map_one,
    one_mul]

/-- On the fundamental annulus, the invariants are the functions with `φ(b) = ρ(b)`. -/
theorem mem_frobeniusInvariants_iff_boundaryFrobenius_eq {b : B[hr, q*hr]} :
    b ∈ frobeniusInvariants hpow hπ hc hr le_rfl ↔
      boundaryFrobenius hpow hπ hc hr b = boundaryRestrict hpow hπ hc hr b := by
  rw [mem_frobeniusInvariants_iff_mem_frobeniusEigenspace,
    mem_frobeniusEigenspace_iff_boundaryFrobenius_eq, map_one, one_mul]

/-- The kernel of `F - 1` for the cyclic Frobenius module of rank one and degree zero consists of
the Frobenius invariants. -/
theorem mem_ker_standardDifference_zero_zero_iff {x : Fin 1 → B[hr, q*hr]} :
    x ∈ LinearMap.ker (standardDifference hpow hπ hc hr 0 0) ↔
      x 0 ∈ frobeniusInvariants hpow hπ hc hr le_rfl := by
  rw [mem_ker_standardDifference_iff, mem_frobeniusInvariants_iff_boundaryFrobenius_eq]
  simp

variable (hpow hπ hc hr hrs) in
/-- **The map from `W_π(A₀)` to the Frobenius invariants**, where `A₀` is the subalgebra of
solutions of `a ^ q = a` in `A`. -/
noncomputable def toFrobeniusInvariants : W A₀ →ₐ[O] frobeniusInvariants hpow hπ hc hr hrs :=
  (toIntervalRing hpow hπ hc hr (q*(hr.trans_le hrs)) fun a : A₀ ↦
    hpow.apply_le_one_of_mem_frobeniusFixedSubalgebra a.property).codRestrict _
    fun x ↦ by
      rw [mem_frobeniusInvariants, intervalRingRestrict_toIntervalRing,
        intervalRingRestrict_toIntervalRing, intervalRingFrobenius_toIntervalRing,
        frobenius_eq_id_iff.2 fun a ↦
          Subtype.ext (mem_frobeniusFixedSubalgebra.1 a.property), AlgHom.id_apply]

@[simp]
theorem coe_toFrobeniusInvariants (x : W A₀) :
    (toFrobeniusInvariants hpow hπ hc hr hrs x : B[hr, q*(hr.trans_le hrs)]) =
      toIntervalRing hpow hπ hc hr _
        (fun a : A₀ ↦ hpow.apply_le_one_of_mem_frobeniusFixedSubalgebra a.property) x :=
  (rfl)

/-- The image of `W_π(A₀)` lies in the unit ball. -/
theorem norm_toFrobeniusInvariants_le_one (x : W A₀) :
    ‖toFrobeniusInvariants hpow hπ hc hr hrs x‖ ≤ 1 := by
  rw [AddSubgroupClass.coe_norm, coe_toFrobeniusInvariants]
  exact norm_toIntervalRing_le_one ..

/-- The uniformizer `π` is invertible in the ring of Frobenius invariants. -/
theorem isUnit_algebraMap_self_frobeniusInvariants :
    IsUnit (algebraMap O (frobeniusInvariants hpow hπ hc hr hrs) π) := by
  let u := intervalRingUniformizer hpow hπ hc hr (q*(hr.trans_le hrs))
  refine .of_mul_eq_one ⟨((u⁻¹ : B[hr, q*(hr.trans_le hrs)]ˣ) : B[hr, q*(hr.trans_le hrs)]), ?_⟩
    (Subtype.ext ?_)
  · rw [mem_frobeniusInvariants]
    simp [u]
  · simp [u]

/-- If `f` vanishes only at `0` on `A₀`, for instance if `f` is a norm, then `W_π(A₀)` embeds into
the Frobenius invariants. -/
theorem toFrobeniusInvariants_injective (hdef : ∀ a ∈ A₀, f a = 0 → a = 0) :
    Function.Injective (toFrobeniusInvariants hpow hπ hc hr hrs) := fun x y h ↦
  toIntervalRing_injective hpow hπ hc hr _ _
    (fun a ha ↦ Subtype.ext (hdef a a.property ha)) <| by
    simpa only [coe_toFrobeniusInvariants] using congrArg Subtype.val h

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
  · rwa [← norm_teichmullerMonomial_pow_sub_self le_rfl i h]

/-- The term with `i = 0` of an approximate invariant of norm at most `1` is close to `[e]` for a
solution of `e ^ q = e`. -/
private theorem exists_norm_teichmullerMonomial_zero_sub_le
    (hlift : ∀ a : A, ∃ e ∈ A₀, f (a - e) ≤ f (a ^ q - a)) {a : A}
    (ha : ‖t[hr, hr] 0 (a ^ q - a)‖ ≤ c) : ∃ e ∈ A₀, ‖t[hr, q*hr] 0 a - t[hr, q*hr] 0 e‖ ≤ c := by
  rw [norm_teichmullerMonomial_le_iff, neg_zero, zpow_zero, one_mul] at ha
  have hlt : f (a ^ q - a) < 1 :=
    (Real.rpow_lt_one_iff' (apply_nonneg f _) hr).1 (ha.trans_lt hc.2)
  obtain ⟨e, he, hae⟩ := hlift a
  have he0 : ‖t[hr, q*hr] 0 (a - e)‖ ≤ c := by
    rw [norm_teichmullerMonomial_eq_of_le_one (≤q*hr) 0 (hae.trans hlt.le), zpow_zero, one_mul]
    exact (Real.rpow_le_rpow (apply_nonneg f _) hae hr.le).trans ha
  -- Both `f(e)` and `f(a)` are at most `1`.
  have h1 {x : A} (hx : f x ≤ 1) : ‖t[hr, q*hr] 0 x‖ ≤ 1 := by
    rw [norm_teichmullerMonomial_eq_of_le_one (≤q*hr) 0 hx, zpow_zero, one_mul]
    exact Real.rpow_le_one (apply_nonneg f x) hx hr.le
  have he1 := hpow.apply_le_one_of_mem_frobeniusFixedSubalgebra he
  have ha1 : f a ≤ 1 := by
    simpa using (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ (a - e) e).trans
      (max_le (hae.trans hlt.le) he1)
  exact ⟨e, he, IsUltrametricDist.norm_le_of_norm_sub_le he0 <|
    (norm_teichmullerMonomial_sub_teichmullerMonomial_sub_le ..).trans
      (mul_le_of_le_one_right hc.1.le (max_le (h1 ha1) (h1 he1)))⟩

/-- **An invariant of norm at most `1` is congruent to a Teichmüller representative** `[e]` with
`e ^ q = e` up to an error of norm at most `c`, the norm of `π`, if it is approximated by a finite
sum of monomials. The hypothesis `hlift` holds if `A` is complete. -/
private theorem exists_norm_sub_teichmullerMonomial_zero_le_of_norm_sub_sum_lt
    (hlift : ∀ a : A, ∃ e ∈ A₀, f (a - e) ≤ f (a ^ q - a))
    {b : B[hr, q*hr]} (hb : b ∈ frobeniusInvariants hpow hπ hc hr le_rfl) (hb1 : ‖b‖ ≤ 1)
    {S₀ : Finset ℤ} {d₀ : ℤ → A} (hb₀ : ‖b - ∑ i ∈ S₀, t[hr, q*hr] i (d₀ i)‖ < c) :
    ∃ e ∈ A₀, ‖b - t[hr, q*hr] 0 e‖ ≤ c := by
  obtain ⟨S, d, hS, hg⟩ : ∃ (S : Finset ℤ) (d : ℤ → A), 0 ∈ S ∧
      ‖b - ∑ i ∈ S, t[hr, q*hr] i (d i)‖ < c := by
    refine ⟨insert 0 S₀, (S₀ : Set ℤ).indicator d₀, Finset.mem_insert_self 0 S₀, ?_⟩
    rwa [Finset.sum_indicator_subset_of_eq_zero d₀ t[hr, q*hr] (Finset.subset_insert 0 S₀)
      teichmullerMonomial_zero_right]
  set g := ∑ i ∈ S, t[hr, q*hr] i (d i) with hgdef
  have hg1 : ‖g‖ ≤ 1 := IsUltrametricDist.norm_le_of_norm_sub_le hb1
    ((norm_sub_rev _ _).trans_le (hg.le.trans hc.2.le))
  have hd1 {i : ℤ} (hi : i ∈ S) : ‖t[hr, q*hr] i (d i)‖ ≤ 1 :=
    (norm_teichmullerMonomial_le_norm_sum d hi).trans hg1
  -- Since `b` is fixed, `g` is almost fixed, and hence so are its coefficients.
  have hφρ : ‖boundaryFrobenius hpow hπ hc hr g - boundaryRestrict hpow hπ hc hr g‖ ≤ c := by
    simpa using (norm_boundaryFrobenius_sub_algebraMap_mul_boundaryRestrict_le
      (mem_frobeniusInvariants_iff_mem_frobeniusEigenspace.1 hb) g).trans
        ((norm_sub_rev _ _).trans_le hg.le)
  have hd {i : ℤ} (hi : i ∈ S) : ‖t[hr, hr] i (d i ^ q - d i)‖ ≤ c := by
    have hφ : boundaryFrobenius hpow hπ hc hr g = ∑ i ∈ S, t[hr, hr] i (d i ^ q) := by simp [g]
    have hρ : boundaryRestrict hpow hπ hc hr g = ∑ i ∈ S, t[hr, hr] i (d i) := by simp [g]
    rw [hφ, hρ] at hφρ
    exact (norm_teichmullerMonomial_sub_le_of_norm_sum_le
      (hφ ▸ (norm_boundaryFrobenius_le g).trans hg1) (hφρ.trans_eq (mul_one c).symm) hi).trans_eq
        (mul_one c)
  -- Only the constant term matters, and it is close to `[e]` for a solution of `e ^ q = e`.
  obtain ⟨e, he, hde⟩ := exists_norm_teichmullerMonomial_zero_sub_le hlift (hd hS)
  have h0 : ‖g - t[hr, q*hr] 0 (d 0)‖ ≤ c := by
    rw [hgdef, ← Finset.sum_erase_eq_sub hS]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc.1.le fun i hi ↦ ?_
    have hiS := Finset.mem_of_mem_erase hi
    exact norm_teichmullerMonomial_le_of_ne_zero (Finset.ne_of_mem_erase hi) (hd1 hiS) (hd hiS)
  refine ⟨e, he, ?_⟩
  rw [← sub_add_sub_cancel b g, ← sub_add_sub_cancel g (t[hr, q*hr] 0 (d 0))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le hg.le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h0 hde)))

/-- The approximation of an invariant of norm at most `1` by a Teichmüller representative, without
a hypothesis on the `q`-th power map of `A`. -/
private theorem exists_norm_sub_teichmullerMonomial_zero_le
    (hlift : ∀ a : A, ∃ e ∈ A₀, f (a - e) ≤ f (a ^ q - a))
    {b : B[hr, q*hr]} (hb : b ∈ frobeniusInvariants hpow hπ hc hr le_rfl) (hb1 : ‖b‖ ≤ 1) :
    ∃ e ∈ A₀, ‖b - t[hr, q*hr] 0 e‖ ≤ c := by
  -- Pass to the seminorm `f ^ (1 / qⁿ)`, for which `b` is approximated by monomials.
  obtain ⟨n, S, d, -, hd⟩ :=
    exists_norm_intervalRingPowMap_sub_sum_teichmullerMonomial_lt b hc.1
  obtain ⟨e, he, hbe⟩ := exists_norm_sub_teichmullerMonomial_zero_le_of_norm_sub_sum_lt
    (hpow := hpow.ringSeminormNthRoot (q ^ n)) (fun a ↦
      (hlift a).imp fun e he ↦ ⟨he.1, RingSeminorm.nthRoot_le_nthRoot_iff.2 he.2⟩)
    (by rw [mem_frobeniusInvariants_iff_boundaryFrobenius_eq,
      ← intervalRingPowMap_boundaryFrobenius, ← intervalRingPowMap_boundaryRestrict,
      mem_frobeniusInvariants_iff_boundaryFrobenius_eq.1 hb])
    ((norm_intervalRingPowMap ..).trans_le hb1) hd
  refine ⟨e, he, ?_⟩
  rwa [← norm_intervalRingPowMap hpow hπ hc hr _ n, map_sub,
    intervalRingPowMap_teichmullerMonomial, pow_pow_eq_self (mem_frobeniusFixedSubalgebra.1 he) n]

/-- An invariant of norm at most `1` on the fundamental annulus is the sum of a Teichmüller
representative and `π` times another such invariant. -/
private theorem exists_sub_teichmuller_eq_smul
    (hlift : ∀ a : A, ∃ e ∈ A₀, f (a - e) ≤ f (a ^ q - a))
    {b : frobeniusInvariants hpow hπ hc hr le_rfl} (hb : ‖b‖ ≤ 1) :
    ∃ (e : A₀) (b' : frobeniusInvariants hpow hπ hc hr le_rfl), ‖b'‖ ≤ 1 ∧
      b - toFrobeniusInvariants hpow hπ hc hr le_rfl (teichmuller e) = π • b' := by
  obtain ⟨e, he, hbe⟩ := exists_norm_sub_teichmullerMonomial_zero_le hlift b.property hb
  replace hbe : ‖b - toFrobeniusInvariants hpow hπ hc hr le_rfl (teichmuller ⟨e, he⟩)‖ ≤ c := by
    simpa using hbe
  obtain ⟨b', hb'⟩ := (isUnit_algebraMap_self_frobeniusInvariants (hrs := le_rfl)).dvd
    (a := b - toFrobeniusInvariants hpow hπ hc hr le_rfl (teichmuller ⟨e, he⟩))
  refine ⟨⟨e, he⟩, b', ?_, by rw [hb', Algebra.smul_def]⟩
  replace hbe : c * ‖b'‖ ≤ c := by simpa [hb'] using hbe
  exact le_of_mul_le_mul_left (hbe.trans_eq (mul_one c).symm) hc.1

/-- An invariant of norm at most `1` on the fundamental annulus comes from `W_π(A₀)`: the map from
`W_π(A₀)` to the unit ball is surjective modulo `π`, and hence surjective. -/
private theorem exists_toFrobeniusInvariants_eq
    (hlift : ∀ a : A, ∃ e ∈ A₀, f (a - e) ≤ f (a ^ q - a))
    {b : frobeniusInvariants hpow hπ hc hr le_rfl} (hb : ‖b‖ ≤ 1) :
    ∃ x, toFrobeniusInvariants hpow hπ hc hr le_rfl x = b := by
  let I := frobeniusInvariants hpow hπ hc hr le_rfl
  have hna : IsNonarchimedean (normRingSeminorm I) := fun x y ↦ by
    simpa only [normRingSeminorm_apply] using IsUltrametricDist.norm_add_le_max x y
  let U : Subalgebra O I := hna.unitClosedBall fun a ↦ by
    simpa using norm_algebraMap_intervalRing_le_one a
  have hU {x : I} : x ∈ U ↔ ‖x‖ ≤ 1 := by rw [hna.mem_unitClosedBall, normRingSeminorm_apply]
  let T : W A₀ →ₐ[O] U := (toFrobeniusInvariants hpow hπ hc hr le_rfl).codRestrict U
    fun x ↦ hU.2 (norm_toFrobeniusInvariants_le_one x)
  have hTval (x : W A₀) : (T x : I) = toFrobeniusInvariants hpow hπ hc hr le_rfl x :=
    AlgHom.coe_codRestrict ..
  have : IsAdicComplete (Ideal.span {π}) (W A₀) := (IsAdicComplete.span_algebraMap_iff π).1
    (isAdicComplete_span_algebraMap_self (Subtype.ext hπ))
  have : IsHausdorff (Ideal.span {π}) U := ⟨fun y hy ↦ by
    refine Subtype.ext (norm_le_zero_iff.1 (ge_of_tendsto'
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2) fun n ↦ ?_))
    have hn := hy n
    rw [SModEq.zero, Ideal.span_singleton_pow, Submodule.mem_span_singleton_smul_top_iff] at hn
    obtain ⟨z, rfl⟩ := hn
    have h : ‖((π ^ n • z : U) : I)‖ = c ^ n * ‖(z : I)‖ := by simp [Algebra.smul_def]
    exact h.trans_le (mul_le_of_le_one_right (pow_nonneg hc.1.le n) (hU.1 z.property))⟩
  have hT (y : U) : ∃ x z, y - T x = π • z := by
    obtain ⟨e, b', hb', h⟩ := exists_sub_teichmuller_eq_smul hlift (hU.1 y.property)
    exact ⟨teichmuller e, ⟨b', hU.2 hb'⟩, Subtype.ext (by simpa [hTval] using h)⟩
  obtain ⟨x, hx⟩ := (T : W A₀ →+ U).surjective_of_forall_exists_sub_eq_smul (map_smul T π) hT
    ⟨b, hU.2 hb⟩
  exact ⟨x, by simpa [hTval] using congrArg Subtype.val hx⟩

section Complete

variable [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T0Space A]
  (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε})

include hf

/-- **The unit ball of the ring of Frobenius invariants is `W_π(A₀)`**, if `A` is complete for the
norm `f`. -/
theorem mem_range_toFrobeniusInvariants_iff {b : frobeniusInvariants hpow hπ hc hr hrs} :
    b ∈ (toFrobeniusInvariants hpow hπ hc hr hrs).range ↔ ‖b‖ ≤ 1 := by
  rw [AlgHom.mem_range]
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact norm_toFrobeniusInvariants_le_one x
  -- Restrict `b` to the fundamental annulus with exponents in `[r, q r]`.
  have hb' := intervalRingRestrict_mem_frobeniusEigenspace
    (mem_frobeniusInvariants_iff_mem_frobeniusEigenspace.1 b.property) le_rfl le_rfl hrs
  have hadd (x y : A) : (x + y) ^ q = x ^ q + y ^ q := by
    simpa using add_pow_natCard_residueField_pow
      (Ideal.le_ker_of_le_span_singleton (le_of_eq Fact.out) hπ) x y 1
  obtain ⟨x, hx⟩ := exists_toFrobeniusInvariants_eq
    (fun a ↦ by
      simpa only [mem_frobeniusFixedSubalgebra] using
        hpow.exists_pow_eq_self_apply_sub_le (map_add_le_add f) hf hadd a)
    (b := ⟨_, mem_frobeniusInvariants_iff_mem_frobeniusEigenspace.2 hb'⟩)
    ((norm_intervalRingRestrict_le ..).trans hb)
  refine ⟨x, Subtype.ext (intervalRingRestrict_injective le_rfl (≤q*hr) (mono hrs) ?_)⟩
  simpa using congrArg Subtype.val hx

/-- Every Frobenius invariant comes from `W_π(A₀)` after multiplication by a power of `π`. -/
theorem exists_algebraMap_self_pow_mul_eq_toFrobeniusInvariants
    (b : frobeniusInvariants hpow hπ hc hr hrs) :
    ∃ (n : ℕ) (x : W A₀),
      algebraMap O _ π ^ n * b = toFrobeniusInvariants hpow hπ hc hr hrs x := by
  obtain ⟨n, hn⟩ := exists_mul_pow_lt ‖b‖ hc.2 one_pos
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).1 <| (mem_range_toFrobeniusInvariants_iff hf (hrs := hrs)
    (b := algebraMap O _ π ^ n * b)).2 <| by
      simpa using ((mul_comm (c ^ n) ‖b‖).trans_lt hn).le
  exact ⟨n, x, hx.symm⟩

/-- **`H⁰` in slope zero.** If `A` is complete for the norm `f`, then the ring of Frobenius
invariants is `W_π(A₀)[1/π]`, where `A₀` is the subalgebra of solutions of `a ^ q = a` in `A`. -/
theorem isLocalizationAway_frobeniusInvariants :
    letI := (toFrobeniusInvariants hpow hπ hc hr hrs).toRingHom.toAlgebra
    IsLocalization.Away (algebraMap O (W A₀) π) (frobeniusInvariants hpow hπ hc hr hrs) := by
  let T := toFrobeniusInvariants hpow hπ hc hr hrs
  let := T.toRingHom.toAlgebra
  have hT (x : W A₀) : algebraMap (W A₀) (frobeniusInvariants hpow hπ hc hr hrs) x = T x := by
    rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine IsLocalization.Away.mk _ ?_ (fun b ↦ ?_) fun x y h ↦ ⟨0, ?_⟩
  · rw [hT, AlgHom.commutes]
    exact isUnit_algebraMap_self_frobeniusInvariants
  · obtain ⟨n, x, hx⟩ := exists_algebraMap_self_pow_mul_eq_toFrobeniusInvariants hf b
    exact ⟨n, x, by rw [hT, hT, AlgHom.commutes, mul_comm b, hx]⟩
  · rw [hT, hT] at h
    rw [toFrobeniusInvariants_injective (fun _ _ ha ↦ hf.eq_of_apply_nonpos ha.le) h]

/-- **`H⁰` in slope zero over a connected base.** Suppose moreover that `O` is `π`-adically complete
and that the spectrum of `A` is connected. Then the ring of Frobenius invariants is `O[1/π]`. -/
theorem isLocalizationAway_frobeniusInvariants_of_connectedSpace
    [ConnectedSpace (PrimeSpectrum A)] [IsAdicComplete (Ideal.span {π}) O] :
    IsLocalization.Away π (frobeniusInvariants hpow hπ hc hr hrs) := by
  have := nontrivial_of_connectedSpace_primeSpectrum (R := A)
  let T := toFrobeniusInvariants hpow hπ hc hr hrs
  -- The algebra `O` is a strict lift of the subalgebra `A₀`, which is its residue field.
  have hρ : IsStrictLift π (Algebra.ofId O A₀) :=
    isStrictLift_ofId_of_surjective Fact.out Fact.out (Subtype.ext hπ) fun a ↦
      let ⟨y, hy⟩ := Algebra.mem_bot.1 (frobeniusFixedSubalgebra_eq_bot.le a.property)
      ⟨y, Subtype.ext hy⟩
  have hW (x : O) : hρ.wittEquiv.symm x = algebraMap O (W A₀) x := hρ.wittEquiv.symm.commutes x
  let := T.toRingHom.toAlgebra
  have := isLocalizationAway_frobeniusInvariants (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
    (hrs := hrs) hf
  refine IsLocalization.of_ringEquiv_left hρ.wittEquiv.symm.toRingEquiv
    (M₁ := .powers (algebraMap O (W A₀) π)) ?_ fun x ↦ ?_
  · simp [Submonoid.map_powers, hW]
  · simp [RingHom.algebraMap_toAlgebra, hW]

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
  have hq : f (a ^ q) ^ r = (f a ^ r) ^ q := by
    rw [hpow a Nat.card_pos, Real.rpow_pow_comm (apply_nonneg f a)]
  calc _ = c ^ i * (f a ^ r) ^ q := by simp [norm_teichmullerMonomial, hq]
    _ ≤ c ^ i * (√c * f a ^ r) := by gcongr
    _ = _ := by simp only [norm_teichmullerMonomial, max_self, mul_left_comm (√c)]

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

/-- If `e ^ q - e = a`, then `πⁱ [e]` is not much larger than `πⁱ [a]`, or `f(a)` is small. -/
private theorem sqrt_mul_norm_teichmullerMonomial_le_or (i : ℤ) {a e : A} (he : e ^ q - e = a) :
    √c * ‖t[hr, q*hr] i e‖ ≤ ‖t[hr, hr] i a‖ ∨ f a ≤ 1 ∧ f a ^ r ≤ √c := by
  by_cases h1 : f e = 1
  · refine (le_total (√c) (f a ^ r)).imp (fun h ↦ ?_) fun h ↦ ⟨?_, h⟩
    · have hci := (zpow_pos hc.1 i).le
      simpa [norm_teichmullerMonomial, h1, mul_comm] using mul_le_mul_of_nonneg_left h hci
    · have hna := hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
      rw [← he]
      simpa [sub_eq_add_neg, hpow e Nat.card_pos, h1] using hna (e ^ q) (-e)
  · left
    rw [← norm_teichmullerMonomial_pow_sub_self le_rfl i h1, he]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.2 hc.2.le)

/-- **Approximate preimages of monomials under `φ - ρ`**, with a relative error of at most `√c`: if
`e ^ q - e = a`, then `πⁱ [e]` or `-πⁱ [a]` is an approximate preimage of `πⁱ [a]`. -/
private theorem exists_norm_sub_teichmullerMonomial_le (i : ℤ) {a e : A} (he : e ^ q - e = a) :
    ∃ v : B[hr, q*hr], (v = t[hr, q*hr] i e ∨ v = -t[hr, q*hr] i a) ∧
      ‖boundaryFrobenius hpow hπ hc hr v - boundaryRestrict hpow hπ hc hr v - t[hr, hr] i a‖ ≤
        √c * ‖t[hr, hr] i a‖ ∧ √c * ‖v‖ ≤ ‖t[hr, hr] i a‖ := by
  obtain h | ⟨ha1, h⟩ := sqrt_mul_norm_teichmullerMonomial_le_or (hpow := hpow) (hπ := hπ)
    (hc := hc) (hr := hr) i he
  · refine ⟨_, .inl rfl, (norm_sub_teichmullerMonomial_le i he).trans ?_, h⟩
    nth_rw 1 [← Real.mul_self_sqrt hc.1.le, mul_assoc]
    gcongr
  · refine ⟨_, .inr rfl, norm_sub_teichmullerMonomial_neg_le i h, ?_⟩
    rw [norm_neg, norm_teichmullerMonomial_eq_of_le_one (≤q*hr) i ha1,
      norm_teichmullerMonomial_eq_of_le_one le_rfl i ha1]
    exact mul_le_of_le_one_left (mul_nonneg (zpow_pos hc.1 i).le
      (Real.rpow_nonneg (apply_nonneg f a) r)) (Real.sqrt_le_one.2 hc.2.le)

/-- **Approximate preimages of roots of monomials under `φ - ρ`**: the statement of
`exists_norm_sub_teichmullerMonomial_le` for an element `y` that becomes a monomial after passing to
the seminorm `f ^ (1 / qⁿ)`. -/
private theorem exists_norm_sub_le_of_intervalRingPowMap_eq
    (hAS : Function.Surjective fun a : A ↦ a ^ q - a) {n : ℕ} {i : ℤ} {a : A} {y : B[hr, hr]}
    (hy : intervalRingPowMap hpow hπ hc hr hr n y =
      teichmullerMonomial (hpow.ringSeminormNthRoot (q ^ n)) hπ hc hr hr i a) :
    ∃ v : B[hr, q*hr],
      ‖boundaryFrobenius hpow hπ hc hr v - boundaryRestrict hpow hπ hc hr v - y‖ ≤ √c * ‖y‖ ∧
        √c * ‖v‖ ≤ ‖y‖ := by
  obtain ⟨e, he⟩ := hAS a
  obtain ⟨v', hv', h₁, h₂⟩ := exists_norm_sub_teichmullerMonomial_le
    (hpow := hpow.ringSeminormNthRoot (q ^ n)) (hπ := hπ) (hc := hc) (hr := hr) i he
  -- The approximate preimage lies in the image of the smaller ring.
  obtain ⟨v, rfl⟩ := (AlgHom.mem_range _).1 <|
      show v' ∈ (intervalRingPowMap hpow hπ hc hr (q*hr) n).range by
    rcases hv' with rfl | rfl
    · exact teichmullerMonomial_mem_range_intervalRingPowMap n i e
    · exact neg_mem (teichmullerMonomial_mem_range_intervalRingPowMap n i a)
  refine ⟨v, ?_, ?_⟩
  · simpa only [← hy, ← intervalRingPowMap_boundaryFrobenius, ← intervalRingPowMap_boundaryRestrict,
      ← map_sub, norm_intervalRingPowMap] using h₁
  · simpa only [← hy, norm_intervalRingPowMap] using h₂

/-- **Bounded preimages under `φ - ρ`.** If the map `a ↦ a ^ q - a` on `A` is surjective, then
every function `y` on the boundary circle is `φ x - ρ x` for a function `x` on the fundamental
annulus whose norm is at most a fixed multiple of the norm of `y`. -/
theorem exists_boundaryFrobenius_sub_boundaryRestrict_eq_norm_le
    (hAS : Function.Surjective fun a : A ↦ a ^ q - a) (y : B[hr, hr]) : ∃ x : B[hr, q*hr],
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
  -- Approximate `y` by a sum of elements that become monomials after passing to a larger ring.
  obtain ⟨n, z, hg, hz, hmon⟩ :=
    exists_norm_sub_sum_lt_and_intervalRingPowMap_eq_teichmullerMonomial y (mul_pos hκ0 hy0)
  have hd {k : ℕ} (hk : k ∈ Finset.range n) : ‖z k‖ ≤ ‖y‖ :=
    (hz k hk).trans <| IsUltrametricDist.norm_le_of_norm_sub_le le_rfl <|
      ((norm_sub_rev _ _).trans_le hg.le).trans (mul_le_of_le_one_left hy0.le hκ1.le)
  choose i a hia using hmon
  choose v hv hv' using fun k ↦ exists_norm_sub_le_of_intervalRingPowMap_eq hAS (hia k)
  refine ⟨∑ k ∈ Finset.range n, v k, ?_, ?_⟩
  · rw [dist_eq_norm, ← sub_add_sub_cancel _ (∑ k ∈ Finset.range n, z k)]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ ((norm_sub_rev _ _).trans_le hg.le))
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
    rw [hT]
    exact (hv i).trans (mul_le_mul_of_nonneg_left (hd hi) hκ0.le)
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦
      (le_inv_mul_iff₀ hκ0).2 ((hv' i).trans (hd hi))

/-- **Vanishing of `H¹` in slope zero.** If the map `a ↦ a ^ q - a` on `A` is surjective, then every
function on the boundary circle is `φ x - ρ x` for a function `x` on the fundamental annulus. -/
theorem boundaryFrobenius_sub_boundaryRestrict_surjective
    (hAS : Function.Surjective fun a : A ↦ a ^ q - a) :
    Function.Surjective fun x ↦
      boundaryFrobenius hpow hπ hc hr x - boundaryRestrict hpow hπ hc hr x := fun y ↦
  let ⟨x, hx, _⟩ := exists_boundaryFrobenius_sub_boundaryRestrict_eq_norm_le hAS y
  ⟨x, hx⟩

/-- **Vanishing of `H¹` in slope zero**, for the map `F - 1` of the cyclic Frobenius module of rank
one and degree zero. -/
theorem standardDifference_zero_zero_surjective
    (hAS : Function.Surjective fun a : A ↦ a ^ q - a) :
    Function.Surjective (standardDifference hpow hπ hc hr 0 0) := fun y ↦ by
  obtain ⟨x, hx⟩ := boundaryFrobenius_sub_boundaryRestrict_surjective hAS (y 0)
  refine ⟨fun _ ↦ x, funext fun i ↦ ?_⟩
  cases i using Fin.cases with
  | zero => simpa using hx
  | succ i => exact i.elim0

end TauCeti.RamifiedWittVector
