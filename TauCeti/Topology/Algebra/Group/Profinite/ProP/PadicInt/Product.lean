/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import TauCeti.NumberTheory.Padics.FiniteSublattice
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.Topology.Algebra.ContinuousMonoidHom.TypeTags
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# Uniform levels of products of `p`-adic integers

This file studies the group `Multiplicative (ι → ℤ_[p])`, the product of `ι` copies of the
additive group of the `p`-adic integers, for an arbitrary index type `ι`. The **uniform level**
`p ^ n` is the range of the group power map `x ↦ x ^ (p ^ n)`, which multiplies each additive
coordinate by `p ^ n`. Its quotient is the product `ι → ZMod (p ^ n)` of the truncations.
The level is a closed characteristic subgroup whose intersection over all `n` is trivial.
For finite `ι` it is open of index `p ^ (n * #ι)`; for infinite `ι` it is not open as soon as
`n` is positive.

The product topology has a neighbourhood basis of **congruence subgroups**, which constrain the
coordinates in a finite set `s` modulo `p ^ n` and leave the other coordinates free. Consequently
every continuous homomorphism from `Multiplicative (ι → ℤ_[p])` to a discrete group kills a
congruence subgroup and a uniform level and factors continuously through both corresponding
quotients. Its range is a `p`-group, so every finite discrete continuous quotient is a finite
`p`-group. These are
the group-theoretic inputs for the uniform layers of a multivariate `ℤ_p`-extension.

## Main results

* `TauCeti.padicIntPiToZModPow`: coordinatewise reduction modulo `p ^ n`, as a continuous
  homomorphism to `Multiplicative (ι → ZMod (p ^ n))`.
* `TauCeti.padicIntPiPowSubgroup`: the uniform level, the kernel of that reduction, equivalently
  the range of the group power map `x ↦ x ^ (p ^ n)`. It is closed
  (`isClosed_padicIntPiPowSubgroup`) and characteristic (`characteristic_padicIntPiPowSubgroup`),
  the levels are antitone (`padicIntPiPowSubgroup_antitone`), and their intersection is trivial
  (`iInf_padicIntPiPowSubgroup_eq_bot`).
* `TauCeti.padicIntPiPowEquiv`: the group power map `x ↦ x ^ (p ^ n)`, as a topological
  isomorphism onto the uniform level.
* `TauCeti.padicIntPiQuotientEquiv`: the quotient by the uniform level, topologically isomorphic
  to `Multiplicative (ι → ZMod (p ^ n))`.
* `TauCeti.padicIntPiLevel`: for finite `ι`, the uniform level as an open normal subgroup, of
  index `p ^ (n * Nat.card ι)` (`index_padicIntPiPowSubgroup`). For infinite `ι` and positive `n`
  it is not open (`not_isOpen_padicIntPiPowSubgroup_of_infinite`).
* `TauCeti.padicIntPiCongruenceSubgroup`: the congruence subgroup imposing reductions modulo
  `p ^ n` at the coordinates in a finite set `s`. Its quotient is the product of the retained
  truncations (`padicIntPiCongruenceQuotientEquiv`), of order `p ^ (n * s.card)`
  (`index_padicIntPiCongruenceSubgroup`). Every open subgroup contains one
  (`exists_padicIntPiCongruenceSubgroup_le`), and they form a neighbourhood basis of `1`
  (`hasBasis_nhds_one_padicIntPiCongruenceSubgroup`).
* `TauCeti.exists_padicIntPiCongruenceSubgroup_le_ker`: a continuous homomorphism to a discrete
  group kills a congruence subgroup, hence a uniform level
  (`exists_padicIntPiPowSubgroup_le_ker`), and factors continuously through the corresponding
  quotients (`exists_padicIntPiCongruenceSubgroup_lift`, `exists_padicIntPiPowSubgroup_lift`).
  Its range is a `p`-group
  (`isPGroup_range_of_continuous_discrete`).

## References

* The product constructions adapt the rank-one `TauCeti.padicIntLevel`,
  `TauCeti.padicIntLevel_toSubgroup`, `TauCeti.padicIntLevelEquiv`, and
  `TauCeti.coe_padicIntLevelEquiv_apply` from
  `TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic`.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.2.
-/

public section

namespace TauCeti

open Multiplicative

universe u

variable (p : ℕ) [Fact p.Prime] (ι : Type u) (n : ℕ)

/-! ## Coordinatewise reduction -/

/-- Coordinatewise reduction modulo `p ^ n` on `ℤ_[p] ^ ι`, written multiplicatively. Its
underlying additive map is the existing coordinatewise reduction `padicVectorReduction` of
`p`-adic vectors. -/
noncomputable def padicIntPiToZModPow :
    Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative (ι → ZMod (p ^ n)) :=
  ContinuousAddMonoidHom.toMultiplicative
    ⟨(padicVectorReduction ι p n).toAddMonoidHom,
      by
        convert Pi.continuous_postcomp (ι := ι) (PadicInt.continuous_toZModPow (p := p) n) using 1
        funext x i
        exact padicVectorReduction_apply ι p n x i⟩

/-- Coordinatewise reduction modulo `p ^ n` evaluates as the truncation in each coordinate. -/
@[simp]
theorem padicIntPiToZModPow_apply (x : Multiplicative (ι → ℤ_[p])) (i : ι) :
    (padicIntPiToZModPow p ι n x).toAdd i = PadicInt.toZModPow n (x.toAdd i) := by
  rw [padicIntPiToZModPow, ContinuousAddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd]
  exact padicVectorReduction_apply ι p n x.toAdd i

/-- Coordinatewise reduction modulo `p ^ n` is surjective, because the coordinatewise reduction of
p-adic vectors is. -/
theorem surjective_padicIntPiToZModPow :
    Function.Surjective (padicIntPiToZModPow p ι n) := by
  unfold padicIntPiToZModPow
  apply (ContinuousAddMonoidHom.surjective_toMultiplicative_iff _).mpr
  exact padicVectorReduction_surjective ι p n

/-! ## The uniform level -/

/-- **The uniform level `p ^ n` of `ℤ_[p] ^ ι`.** The subgroup of vectors all of whose
coordinates are divisible by `p ^ n`, equivalently the kernel of the coordinatewise reduction
modulo `p ^ n`.
It is the range of the group power map `x ↦ x ^ (p ^ n)`
(`padicIntPiPowSubgroup_eq_range`). -/
noncomputable def padicIntPiPowSubgroup : Subgroup (Multiplicative (ι → ℤ_[p])) :=
  (padicIntPiToZModPow p ι n).toMonoidHom.ker

/-- The uniform level is the kernel of coordinatewise reduction modulo `p ^ n`. -/
theorem padicIntPiPowSubgroup_eq_ker :
    padicIntPiPowSubgroup p ι n = (padicIntPiToZModPow p ι n).toMonoidHom.ker := (rfl)

/-- The uniform level `p ^ n` consists of the vectors whose coordinates are divisible by
`p ^ n`. -/
@[simp]
theorem mem_padicIntPiPowSubgroup_iff {x : Multiplicative (ι → ℤ_[p])} :
    x ∈ padicIntPiPowSubgroup p ι n ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ x.toAdd i := by
  rw [padicIntPiPowSubgroup_eq_ker, MonoidHom.mem_ker]
  simp [← toAdd_eq_zero, funext_iff, PadicInt.toZModPow_eq_zero_iff_dvd]

/-- The uniform level `p ^ n` is the range of the group power map `x ↦ x ^ (p ^ n)`. -/
theorem padicIntPiPowSubgroup_eq_range :
    padicIntPiPowSubgroup p ι n =
      (powMonoidHom (p ^ n) : Multiplicative (ι → ℤ_[p]) →* _).range := by
  ext x
  rw [mem_padicIntPiPowSubgroup_iff, ← pi_dvd_iff (x := fun _ : ι ↦ (p : ℤ_[p]) ^ n),
    dvd_def, MonoidHom.mem_range, Multiplicative.exists]
  simp [← toAdd.injective.eq_iff, funext_iff, nsmul_eq_mul, eq_comm]

/-- **The group power map `x ↦ x ^ (p ^ n)` identifies `ℤ_[p] ^ ι` with the uniform level
`p ^ n`**, as topological groups. It multiplies each additive coordinate by `p ^ n`. It is
injective because `ℤ_[p]` has no zero divisors, and its inverse is continuous because
`ℤ_[p] ^ ι` is compact. -/
noncomputable def padicIntPiPowEquiv :
    Multiplicative (ι → ℤ_[p]) ≃ₜ* padicIntPiPowSubgroup p ι n :=
  ContinuousMulEquiv.ofBijectiveOfCompact
    ((powMonoidHom (p ^ n)).codRestrict (padicIntPiPowSubgroup p ι n) fun x =>
      by simp [padicIntPiPowSubgroup_eq_range])
    ((continuous_pow (p ^ n)).subtype_mk _) <| by
    refine ⟨(MonoidHom.injective_codRestrict _ _ _).mpr
      (pow_left_injective (pow_ne_zero n (Fact.out : p.Prime).ne_zero)), ?_⟩
    exact (Set.surjective_codRestrict _).mpr
      (by rw [padicIntPiPowSubgroup_eq_range, MonoidHom.coe_range])

/-- The identification `ℤ_[p] ^ ι ≃ p ^ n ℤ_[p] ^ ι` is the group power map `x ↦ x ^ (p ^ n)`,
which acts on each additive coordinate by `t ↦ (p : ℤ_[p]) ^ n * t`. -/
@[simp]
theorem coe_padicIntPiPowEquiv_apply (x : Multiplicative (ι → ℤ_[p])) :
    (padicIntPiPowEquiv p ι n x : Multiplicative (ι → ℤ_[p])) = x ^ p ^ n :=
  -- `simp` cannot use `coe_ofBijectiveOfCompact` here: the codomain of the restricted power map
  -- is the subtype of the subgroup, which matches `padicIntPiPowSubgroup p ι n` only up to
  -- unfolding instances.
  congrArg Subtype.val (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) x)

/-- The uniform level `p ^ n` is closed. -/
theorem isClosed_padicIntPiPowSubgroup :
    IsClosed (padicIntPiPowSubgroup p ι n : Set (Multiplicative (ι → ℤ_[p]))) :=
  (padicIntPiToZModPow p ι n).isClosed_ker

/-- The uniform level `p ^ n` is characteristic because every group automorphism preserves the
range of the group power map `x ↦ x ^ (p ^ n)`. -/
theorem characteristic_padicIntPiPowSubgroup :
    (padicIntPiPowSubgroup p ι n).Characteristic := by
  rw [padicIntPiPowSubgroup_eq_range]
  exact Subgroup.characteristic_iff_map_eq.mpr fun φ =>
    MulEquiv.map_range_powMonoidHom φ (p ^ n)

omit n in
/-- The uniform levels are antitone: `p ^ m ℤ_[p] ^ ι ⊆ p ^ n ℤ_[p] ^ ι` for `n ≤ m`. -/
theorem padicIntPiPowSubgroup_antitone : Antitone (padicIntPiPowSubgroup p ι) := by
  intro m n hmn x hx
  rw [mem_padicIntPiPowSubgroup_iff] at hx ⊢
  exact fun i => (pow_dvd_pow (p : ℤ_[p]) hmn).trans (hx i)

omit n in
/-- The intersection of the uniform levels is trivial. -/
theorem iInf_padicIntPiPowSubgroup_eq_bot :
    (⨅ n, padicIntPiPowSubgroup p ι n) = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [Subgroup.mem_bot, ← toAdd_eq_zero]
  exact eq_zero_of_forall_pow_dvd (p : ℤ_[p]) fun m =>
    (mem_padicIntPiPowSubgroup_iff p ι m).mp (Subgroup.mem_iInf.mp hx m)

/-! ## The quotient by a uniform level -/

/-- **The quotient by the uniform level `p ^ n`** is the product of the truncations
`ι → ZMod (p ^ n)`, as a topological group. -/
noncomputable def padicIntPiQuotientEquiv :
    Multiplicative (ι → ℤ_[p]) ⧸ padicIntPiPowSubgroup p ι n ≃ₜ*
      Multiplicative (ι → ZMod (p ^ n)) :=
  ContinuousMonoidHom.quotientKerEquivOfSurjective (padicIntPiToZModPow p ι n)
    (surjective_padicIntPiToZModPow p ι n)

/-- The quotient isomorphism sends the class of `x` to the coordinatewise reduction of `x`. -/
@[simp]
theorem padicIntPiQuotientEquiv_mk (x : Multiplicative (ι → ℤ_[p])) :
    padicIntPiQuotientEquiv p ι n (QuotientGroup.mk x) = padicIntPiToZModPow p ι n x :=
  ContinuousMonoidHom.quotientKerEquivOfSurjective_apply_mk _ _ x

/-! ## The finite-rank levels -/

/-- For finite `ι`, the uniform level `p ^ n` is an open normal subgroup: it is the kernel of a
continuous homomorphism to the finite discrete group `ι → ZMod (p ^ n)`. -/
noncomputable def padicIntPiLevel [Finite ι] :
    OpenNormalSubgroup (Multiplicative (ι → ℤ_[p])) :=
  (⊥ : OpenNormalSubgroup (Multiplicative (ι → ZMod (p ^ n)))).comap
    (padicIntPiToZModPow p ι n).toMonoidHom (padicIntPiToZModPow p ι n).continuous

/-- The underlying subgroup of the finite-rank uniform level is `padicIntPiPowSubgroup`. -/
@[simp]
theorem padicIntPiLevel_toSubgroup [Finite ι] :
    (padicIntPiLevel p ι n).toSubgroup = padicIntPiPowSubgroup p ι n := by
  rw [padicIntPiLevel, OpenNormalSubgroup.toSubgroup_comap, OpenNormalSubgroup.toSubgroup_bot,
    MonoidHom.comap_bot, padicIntPiPowSubgroup]

/-- Membership in the open uniform level means divisibility by `p ^ n` in every coordinate. -/
@[simp]
theorem mem_padicIntPiLevel_iff [Finite ι] {x : Multiplicative (ι → ℤ_[p])} :
    x ∈ padicIntPiLevel p ι n ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ x.toAdd i := by
  rw [padicIntPiLevel, OpenNormalSubgroup.mem_comap, OpenNormalSubgroup.mem_bot,
    ← MonoidHom.mem_ker, ← padicIntPiPowSubgroup_eq_ker, mem_padicIntPiPowSubgroup_iff]

/-- **The finite-rank uniform level has index `p ^ (n * #ι)`.** -/
@[simp]
theorem index_padicIntPiPowSubgroup [Finite ι] :
    (padicIntPiPowSubgroup p ι n).index = p ^ (n * Nat.card ι) := by
  rw [Subgroup.index, Nat.card_congr
    ((padicIntPiQuotientEquiv p ι n).toEquiv.trans Multiplicative.toAdd)]
  simp [Nat.card_fun, pow_mul]

/-- **A positive uniform level of an infinite product is not open.** If `ι` is infinite and
`n ≠ 0`, then `ι → ZMod (p ^ n)` is infinite, so the uniform level has infinite index and
cannot be open in the compact group `ℤ_[p] ^ ι`. -/
theorem not_isOpen_padicIntPiPowSubgroup_of_infinite [Infinite ι] (hn : n ≠ 0) :
    ¬ IsOpen (padicIntPiPowSubgroup p ι n : Set (Multiplicative (ι → ℤ_[p]))) := by
  intro hopen
  have hfinite : Finite (Multiplicative (ι → ℤ_[p]) ⧸ padicIntPiPowSubgroup p ι n) :=
    Subgroup.quotient_finite_of_isOpen _ hopen
  have hnt : Nontrivial (ZMod (p ^ n)) :=
    ZMod.nontrivial_iff.mpr (Nat.one_lt_pow hn (Fact.out : p.Prime).one_lt).ne'
  have hinf : Infinite (ι → ZMod (p ^ n)) := Function.infinite_of_left
  exact hinf.not_finite
    (Finite.of_equiv _ ((padicIntPiQuotientEquiv p ι n).toEquiv.trans Multiplicative.toAdd))

/-! ## Congruence subgroups -/

/-- The homomorphism that reduces the coordinates in a finite set `s` modulo `p ^ n` and forgets
the other coordinates: it is the coordinatewise reduction of the restricted vector. -/
noncomputable def padicIntPiCongruenceHom (s : Finset ι) :
    Multiplicative (ι → ℤ_[p]) →ₜ* Multiplicative (s → ZMod (p ^ n)) :=
  (padicIntPiToZModPow p s n).comp <| ContinuousAddMonoidHom.toMultiplicative
    (.ofClass (Pi.compRightL ℤ_[p] (fun _ : ι ↦ ℤ_[p]) (Subtype.val : s → ι)))

/-- The congruence homomorphism evaluates as the truncation in each retained coordinate. -/
@[simp]
theorem padicIntPiCongruenceHom_apply (s : Finset ι) (x : Multiplicative (ι → ℤ_[p]))
    (i : s) :
    (padicIntPiCongruenceHom p ι n s x).toAdd i = PadicInt.toZModPow n (x.toAdd (i : ι)) := by
  simp only [padicIntPiCongruenceHom, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousAddMonoidHom.toMultiplicative_apply_apply, padicIntPiToZModPow_apply, toAdd_ofAdd,
    ContinuousAddMonoidHom.coe_ofClass, Pi.compRightL_apply]

/-- Reduction modulo `p ^ n` on any finite set of coordinates is surjective. -/
theorem surjective_padicIntPiCongruenceHom (s : Finset ι) :
    Function.Surjective (padicIntPiCongruenceHom p ι n s) := by
  unfold padicIntPiCongruenceHom
  apply (surjective_padicIntPiToZModPow p s n).comp
  apply (ContinuousAddMonoidHom.surjective_toMultiplicative_iff _).mpr
  rw [ContinuousAddMonoidHom.coe_ofClass]
  intro y
  obtain ⟨x, hx⟩ := Subtype.val_injective.surjective_comp_right y
  exact ⟨x, funext fun i ↦ (Pi.compRightL_apply _ _ _ x i).trans (congrFun hx i)⟩

/-- **The congruence subgroup of a finite set of coordinates.** It consists of the vectors whose
coordinates in `s` are divisible by `p ^ n`; the other coordinates are unconstrained. -/
noncomputable def padicIntPiCongruenceSubgroup (s : Finset ι) :
    OpenNormalSubgroup (Multiplicative (ι → ℤ_[p])) :=
  (⊥ : OpenNormalSubgroup (Multiplicative (s → ZMod (p ^ n)))).comap
    (padicIntPiCongruenceHom p ι n s).toMonoidHom (padicIntPiCongruenceHom p ι n s).continuous

/-- The underlying congruence subgroup is the kernel of reduction on the coordinates in `s`. -/
theorem padicIntPiCongruenceSubgroup_toSubgroup (s : Finset ι) :
    (padicIntPiCongruenceSubgroup p ι n s).toSubgroup =
      (padicIntPiCongruenceHom p ι n s).toMonoidHom.ker := by
  rw [padicIntPiCongruenceSubgroup, OpenNormalSubgroup.toSubgroup_comap,
    OpenNormalSubgroup.toSubgroup_bot, MonoidHom.comap_bot]

/-- The quotient by a finite-coordinate congruence subgroup is topologically isomorphic
to the product of the truncations on the retained coordinates. -/
noncomputable def padicIntPiCongruenceQuotientEquiv (s : Finset ι) :
    Multiplicative (ι → ℤ_[p]) ⧸ (padicIntPiCongruenceSubgroup p ι n s).toSubgroup ≃ₜ*
      Multiplicative (s → ZMod (p ^ n)) :=
  (Subgroup.quotientContinuousMulEquivOfEq (padicIntPiCongruenceSubgroup_toSubgroup p ι n s)).trans
    ((padicIntPiCongruenceHom p ι n s).quotientKerEquivOfSurjective
      (surjective_padicIntPiCongruenceHom p ι n s))

/-- The congruence quotient isomorphism sends the class of `x` to its retained truncations. -/
@[simp]
theorem padicIntPiCongruenceQuotientEquiv_mk (s : Finset ι) (x : Multiplicative (ι → ℤ_[p])) :
    padicIntPiCongruenceQuotientEquiv p ι n s (QuotientGroup.mk x) =
      padicIntPiCongruenceHom p ι n s x := by
  simp [padicIntPiCongruenceQuotientEquiv]

/-- The congruence subgroup on `s` has index `p ^ (n * s.card)`. -/
@[simp]
theorem index_padicIntPiCongruenceSubgroup (s : Finset ι) :
    (padicIntPiCongruenceSubgroup p ι n s).toSubgroup.index = p ^ (n * s.card) := by
  rw [Subgroup.index, Nat.card_congr
    ((padicIntPiCongruenceQuotientEquiv p ι n s).toEquiv.trans Multiplicative.toAdd)]
  simp [Nat.card_fun, Nat.card_eq_fintype_card, pow_mul]

/-- The congruence subgroup consists of the vectors whose coordinates in `s` are divisible by
`p ^ n`. -/
@[simp]
theorem mem_padicIntPiCongruenceSubgroup_iff {s : Finset ι}
    {x : Multiplicative (ι → ℤ_[p])} :
    x ∈ padicIntPiCongruenceSubgroup p ι n s ↔ ∀ i : s, (p : ℤ_[p]) ^ n ∣ x.toAdd (i : ι) := by
  rw [padicIntPiCongruenceSubgroup, OpenNormalSubgroup.mem_comap, OpenNormalSubgroup.mem_bot]
  simp [← toAdd_eq_zero, funext_iff, PadicInt.toZModPow_eq_zero_iff_dvd]

/-- Requiring congruences at more coordinates and to a higher power shrinks the subgroup. -/
theorem padicIntPiCongruenceSubgroup_anti {s t : Finset ι} {m : ℕ} (hst : s ⊆ t) (hnm : n ≤ m) :
    padicIntPiCongruenceSubgroup p ι m t ≤ padicIntPiCongruenceSubgroup p ι n s := by
  intro x hx
  exact (mem_padicIntPiCongruenceSubgroup_iff p ι n).mpr fun i ↦
    (pow_dvd_pow (p : ℤ_[p]) hnm).trans
      ((mem_padicIntPiCongruenceSubgroup_iff p ι m).mp hx ⟨i, hst i.property⟩)

/-- Imposing congruences on all coordinates gives the open uniform level. -/
@[simp]
theorem padicIntPiCongruenceSubgroup_univ [Fintype ι] :
    padicIntPiCongruenceSubgroup p ι n Finset.univ = padicIntPiLevel p ι n := by
  apply SetLike.ext
  intro x
  rw [mem_padicIntPiCongruenceSubgroup_iff, mem_padicIntPiLevel_iff]
  exact ⟨fun h i ↦ h ⟨i, Finset.mem_univ i⟩, fun h i ↦ h i⟩

/-- A uniform level is contained in every congruence subgroup with the same `n`. -/
theorem padicIntPiPowSubgroup_le_padicIntPiCongruenceSubgroup (s : Finset ι) :
    padicIntPiPowSubgroup p ι n ≤ (padicIntPiCongruenceSubgroup p ι n s).toSubgroup := by
  intro x hx
  exact OpenSubgroup.mem_toSubgroup.mpr <|
    (mem_padicIntPiCongruenceSubgroup_iff p ι n).mpr fun i ↦
      (mem_padicIntPiPowSubgroup_iff p ι n).mp hx (i : ι)

omit n in
/-- **The congruence subgroups form a neighbourhood basis of `1`.** Each basis set imposes
divisibility by a common power of `p` on finitely many coordinates. -/
theorem hasBasis_nhds_one_padicIntPiCongruenceSubgroup :
    (nhds (1 : Multiplicative (ι → ℤ_[p]))).HasBasis (fun _ : Finset ι × ℕ ↦ True)
      (fun a ↦ (padicIntPiCongruenceSubgroup p ι a.2 a.1 : Set _)) := by
  refine ⟨fun {U} ↦ ⟨fun hU ↦ ?_, ?_⟩⟩
  · have hU' : ofAdd ⁻¹' U ∈ nhds (0 : ι → ℤ_[p]) :=
      continuous_ofAdd.continuousAt.preimage_mem_nhds hU
    rw [nhds_pi] at hU'
    obtain ⟨⟨I, m⟩, ⟨hI, -⟩, hm⟩ :=
      (IsLocalRing.isAdic_maximalIdeal ℤ_[p]).hasBasis_nhds_zero.pi_self.mem_iff.mp hU'
    refine ⟨⟨hI.toFinset, m⟩, trivial, fun x hx ↦ ?_⟩
    rw [← ofAdd_toAdd x, ← Set.mem_preimage (f := ofAdd)]
    apply hm
    rw [Set.mem_pi]
    intro i hi
    have hd := (mem_padicIntPiCongruenceSubgroup_iff p ι m).mp hx
      ⟨i, hI.mem_toFinset.mpr hi⟩
    exact (IsLocalRing.mem_maximalIdeal_pow_iff_dvd PadicInt.maximalIdeal_eq_span_p).mpr hd
  · rintro ⟨⟨s, m⟩, -, hsub⟩
    exact Filter.mem_of_superset
      ((padicIntPiCongruenceSubgroup p ι m s).isOpen.mem_nhds
        (padicIntPiCongruenceSubgroup p ι m s).one_mem) hsub

omit n in
/-- Every open subgroup contains the congruence subgroup for some finite set of coordinates and
some exponent. -/
theorem exists_padicIntPiCongruenceSubgroup_le
    (U : OpenSubgroup (Multiplicative (ι → ℤ_[p]))) :
    ∃ (s : Finset ι) (n : ℕ),
      (padicIntPiCongruenceSubgroup p ι n s).toSubgroup ≤ U.toSubgroup := by
  obtain ⟨⟨s, m⟩, -, hsub⟩ := (hasBasis_nhds_one_padicIntPiCongruenceSubgroup p ι).mem_iff.mp
    (U.isOpen.mem_nhds U.one_mem)
  exact ⟨s, m, hsub⟩

omit n in
/-- An open subgroup is a product of an open subgroup on finitely many coordinates and
the full product on the complementary coordinates. The membership formula uses the original
coordinates, so in particular the unrestricted factors need no change of basis. -/
theorem _root_.OpenSubgroup.exists_finset_mem_iff_padicIntPi
    {p : ℕ} [Fact p.Prime] {ι : Type u}
    (H : OpenSubgroup (Multiplicative (ι → ℤ_[p]))) :
    ∃ (s : Finset ι) (U : OpenSubgroup (Multiplicative (s → ℤ_[p]))),
      ∀ x : Multiplicative (ι → ℤ_[p]), x ∈ H ↔ ofAdd (fun i : s ↦ x.toAdd i) ∈ U := by
  obtain ⟨s, n, hn⟩ := exists_padicIntPiCongruenceSubgroup_le p ι H
  let f := (padicIntPiCongruenceHom p ι n s).toMonoidHom
  have hker : f.ker ≤ H.toSubgroup := by
    rw [← padicIntPiCongruenceSubgroup_toSubgroup]
    exact hn
  -- Pass to the image in the finite quotient, then pull back along reduction on s.
  let V : OpenSubgroup (Multiplicative (s → ZMod (p ^ n))) :=
    ⟨H.toSubgroup.map f, isOpen_discrete _⟩
  let g := padicIntPiToZModPow p s n
  refine ⟨s, V.comap g.toMonoidHom g.continuous, fun x ↦ ?_⟩
  have hx : f x = g.toMonoidHom (ofAdd fun i : s ↦ x.toAdd i) := by
    apply Multiplicative.toAdd.injective
    funext i
    simp [f, g]
  rw [OpenSubgroup.mem_comap, ← hx]
  exact SetLike.ext_iff.mp (Subgroup.comap_map_eq_self hker).symm x

omit n in
/-- A continuous homomorphism from `ℤ_[p] ^ ι` to a discrete monoid kills a congruence
subgroup. -/
theorem exists_padicIntPiCongruenceSubgroup_le_ker {Q : Type*} [Monoid Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : Multiplicative (ι → ℤ_[p]) →ₜ* Q) :
    ∃ (s : Finset ι) (n : ℕ),
      (padicIntPiCongruenceSubgroup p ι n s).toSubgroup ≤ f.toMonoidHom.ker := by
  exact exists_padicIntPiCongruenceSubgroup_le p ι
    ⟨f.toMonoidHom.ker, f.toMonoidHom.continuous_iff_isOpen_ker.mp f.continuous⟩

omit n in
/-- A continuous homomorphism from `ℤ_[p] ^ ι` to a discrete monoid kills a uniform
level. -/
theorem exists_padicIntPiPowSubgroup_le_ker {Q : Type*} [Monoid Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : Multiplicative (ι → ℤ_[p]) →ₜ* Q) :
    ∃ n : ℕ, padicIntPiPowSubgroup p ι n ≤ f.toMonoidHom.ker := by
  obtain ⟨s, n, hn⟩ := exists_padicIntPiCongruenceSubgroup_le_ker p ι f
  exact ⟨n, (padicIntPiPowSubgroup_le_padicIntPiCongruenceSubgroup p ι n s).trans hn⟩

omit n in
/-- A continuous homomorphism to a discrete monoid factors continuously through the quotient by
a congruence subgroup on finitely many coordinates. -/
theorem exists_padicIntPiCongruenceSubgroup_lift {Q : Type*} [Monoid Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : Multiplicative (ι → ℤ_[p]) →ₜ* Q) :
    ∃ (s : Finset ι) (n : ℕ)
      (g : (Multiplicative (ι → ℤ_[p]) ⧸ (padicIntPiCongruenceSubgroup p ι n s).toSubgroup) →ₜ* Q),
      g.comp (QuotientTopGroup.mk (padicIntPiCongruenceSubgroup p ι n s).toSubgroup) = f := by
  obtain ⟨s, n, hn⟩ := exists_padicIntPiCongruenceSubgroup_le_ker p ι f
  exact ⟨s, n, f.quotientLift _ hn, f.quotientLift_comp_quotientMk _ hn⟩

omit n in
/-- A continuous homomorphism to a discrete monoid factors continuously through the quotient by
a uniform level. -/
theorem exists_padicIntPiPowSubgroup_lift {Q : Type*} [Monoid Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : Multiplicative (ι → ℤ_[p]) →ₜ* Q) :
    ∃ (n : ℕ) (g : (Multiplicative (ι → ℤ_[p]) ⧸ padicIntPiPowSubgroup p ι n) →ₜ* Q),
      g.comp (QuotientTopGroup.mk (padicIntPiPowSubgroup p ι n)) = f := by
  obtain ⟨n, hn⟩ := exists_padicIntPiPowSubgroup_le_ker p ι f
  exact ⟨n, f.quotientLift _ hn, f.quotientLift_comp_quotientMk _ hn⟩

omit n in
/-- **The range of a continuous homomorphism to a discrete group is a `p`-group.** -/
theorem isPGroup_range_of_continuous_discrete {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : Multiplicative (ι → ℤ_[p]) →ₜ* Q) :
    IsPGroup p f.toMonoidHom.range := by
  exact (isProP_multiplicative_pi_padicInt p ι).isPGroup_range f.toMonoidHom
    (f.toMonoidHom.continuous_iff_isOpen_ker.mp f.continuous)

omit n in
/-- **Every discrete continuous quotient of `ℤ_[p] ^ ι` is a `p`-group.** -/
theorem isPGroup_of_surjective_continuous_discrete {Q : Type*} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] (f : Multiplicative (ι → ℤ_[p]) →ₜ* Q)
    (hf : Function.Surjective f) : IsPGroup p Q :=
  isProP_iff_isPGroup.mp ((isProP_multiplicative_pi_padicInt p ι).of_surjective
    f.toMonoidHom f.continuous hf)

end TauCeti
