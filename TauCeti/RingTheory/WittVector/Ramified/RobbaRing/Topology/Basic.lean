/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.FinalTopology

import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# The inductive limit topology of the relative Robba ring

The relative Robba ring `ℛ` (`TauCeti.RamifiedWittVector.ExtendedRobbaRing`) is the increasing union
of the Fréchet rings `B_(0,r]` of functions on the punctured relative period discs with exponents in
`(0, r]`, for `r → 0`. This file equips it with the locally convex inductive limit topology, or *LF
topology*, in the sense of nonarchimedean functional analysis: the finest nonarchimedean group
topology for which all the inclusions `B_(0,r] → ℛ` are continuous
(`TauCeti.finalNonarchimedeanTopology`). A subgroup of `ℛ` is open exactly when its intersections
with all the rings `B_(0,r]` are open. The open `O`-submodules form a basis of neighbourhoods of
zero, so that `ℛ` is locally convex. Every family of exponents `u i > 0` arbitrarily close to `0`
gives the same topology. As a sequence of exponents suffices, an additive map from `ℛ` to any
topological additive monoid is continuous exactly when its restrictions to all the rings `B_(0,r]`
are.

Multiplication by a fixed element is continuous, so `ℛ` is a semitopological ring. This file does
not claim that multiplication is jointly continuous. The Frobenius is a homeomorphism, and the maps
induced by contractive maps of coefficient algebras are continuous.

The topology is Hausdorff, see `TauCeti.RamifiedWittVector.ExtendedRobbaRing.instT2Space` in
`TauCeti.RingTheory.WittVector.Ramified.RobbaRing.Topology.Hausdorff`.

## Main results

* `TauCeti.RamifiedWittVector.ExtendedRobbaRing.isOpen_addSubgroup_iff`,
  `TauCeti.RamifiedWittVector.ExtendedRobbaRing.hasBasis_nhds_zero`: the open subgroups.
* `TauCeti.RamifiedWittVector.ExtendedRobbaRing.continuous_iff`: the universal property.
* `TauCeti.RamifiedWittVector.ExtendedRobbaRing.instTopologicalSpace_eq_of_forall_exists_le`: the
  topology can be computed with any family of exponents arbitrarily close to `0`.
* `TauCeti.RamifiedWittVector.ExtendedRobbaRing.continuous_frobeniusEquiv`,
  `TauCeti.RamifiedWittVector.ExtendedRobbaRing.continuous_frobeniusEquiv_symm`,
  `TauCeti.RamifiedWittVector.ExtendedRobbaRing.continuous_map`: continuity of the Frobenius, of its
  inverse and of the induced maps.
* `TauCeti.RamifiedWittVector.ExtendedRobbaRing.dense_setOf_pow_mul_eq_algebraMap`: bounded vectors
  are dense after inverting `π`.
* `TauCeti.RamifiedWittVector.ExtendedRobbaRing.ringHom_ext_of_continuous`: continuous ring
  homomorphisms from `ℛ` to a Hausdorff ring are determined by their values on bounded vectors.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 5.1.1.
* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary Shimura
  varieties*, Annals of Mathematics 186 (2017), Definition 3.2.10.
* P. Schneider, *Nonarchimedean functional analysis*, Springer Monographs in Mathematics (2002),
  §5.E.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Set Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1} {r : ℝ}

local notation "q" => Nat.card (ResidueField O)

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The ring of functions on the punctured disc. -/
local notation "D" => PuncturedPeriodDiscRing hpow hπ hc

/-- The relative Robba ring. -/
local notation "R" => ExtendedRobbaRing hpow hπ hc

namespace ExtendedRobbaRing

/-- **The inductive limit topology of `ℛ`**: the finest nonarchimedean group topology for which the
inclusions `B_(0,r] → ℛ` are continuous. -/
noncomputable instance instTopologicalSpace : TopologicalSpace R :=
  finalNonarchimedeanTopology fun r : Ioi (0 : ℝ) ↦ (of hpow hπ hc r.property : D r.val →+ R)

/-- The topology of `ℛ` is the final nonarchimedean group topology for the inclusions
`B_(0,r] → ℛ`. -/
theorem instTopologicalSpace_def : (instTopologicalSpace : TopologicalSpace R) =
    finalNonarchimedeanTopology fun r : Ioi (0 : ℝ) ↦
      (of hpow hπ hc r.property : D r.val →+ R) := (rfl)

instance : NonarchimedeanAddGroup R := by
  rw [instTopologicalSpace_def]
  infer_instance

/-- The inclusions `B_(0,r] → ℛ` are continuous. -/
@[fun_prop]
theorem continuous_of (hr : 0 < r) : Continuous (of hpow hπ hc hr) :=
  FinalNonarchimedeanTopology.continuous
    (fun r : Ioi (0 : ℝ) ↦ (of hpow hπ hc r.property : D r.val →+ R)) ⟨r, hr⟩

/-- An additive subgroup of `ℛ` is open if and only if its preimages in the rings `B_(0,r]` are. -/
theorem isOpen_addSubgroup_iff {U : AddSubgroup R} :
    IsOpen (U : Set R) ↔ ∀ (r : ℝ) (hr : 0 < r), IsOpen (of hpow hπ hc hr ⁻¹' U) :=
  (FinalNonarchimedeanTopology.isOpen_addSubgroup_iff _ U).trans Subtype.forall

/-- A submodule of `ℛ` over any ring, such as an `O`-lattice, is open if and only if its preimages
in the rings `B_(0,r]` are. -/
theorem isOpen_submodule_iff {S : Type*} [Ring S] [Module S R] {U : Submodule S R} :
    IsOpen (U : Set R) ↔ ∀ (r : ℝ) (hr : 0 < r), IsOpen (of hpow hπ hc hr ⁻¹' U) :=
  isOpen_addSubgroup_iff (U := U.toAddSubgroup)

/-- The additive subgroups of `ℛ` whose preimages in the rings `B_(0,r]` are open form a basis of
the neighbourhoods of zero. -/
theorem hasBasis_nhds_zero : (𝓝 (0 : R)).HasBasis
    (fun U : AddSubgroup R ↦ ∀ (r : ℝ) (hr : 0 < r), IsOpen (of hpow hπ hc hr ⁻¹' U))
    fun U ↦ (U : Set R) := by
  simpa only [Subtype.forall, mem_Ioi, AddMonoidHom.coe_ofClass] using
    FinalNonarchimedeanTopology.hasBasis_nhds_zero
    fun r : Ioi (0 : ℝ) ↦ (of hpow hπ hc r.property : D r.val →+ R)

/-- **The ring `ℛ` is locally convex**: the open `O`-submodules are a basis of the neighbourhoods of
zero. -/
instance : IsLinearTopology O R :=
  -- The additive maps underlying these linear maps are by definition the inclusions that define the
  -- topology.
  FinalNonarchimedeanTopology.isLinearTopology fun r : Ioi (0 : ℝ) ↦
    ((of hpow hπ hc r.property).restrictScalars O).toLinearMap

/-- **The topology of `ℛ` can be computed with the rings `B_(0,u i]`** for any family of exponents
`u i > 0` arbitrarily close to `0`, for instance a sequence. -/
theorem instTopologicalSpace_eq_of_forall_exists_le {ι : Type*} {u : ι → ℝ} (hu0 : ∀ i, 0 < u i)
    (hu : ∀ s, 0 < s → ∃ i, u i ≤ s) : (instTopologicalSpace : TopologicalSpace R) =
      finalNonarchimedeanTopology fun i ↦ (of hpow hπ hc (hu0 i) : D (u i) →+ R) := by
  refine le_antisymm ((FinalNonarchimedeanTopology.le_iff _ _).2 fun r ↦ ?_)
    ((FinalNonarchimedeanTopology.le_iff _ _).2 fun i ↦ continuous_of (hu0 i))
  obtain ⟨i, hi⟩ := hu r.val r.property
  let := finalNonarchimedeanTopology fun i ↦ (of hpow hπ hc (hu0 i) : D (u i) →+ R)
  have h := (FinalNonarchimedeanTopology.continuous
    (fun i ↦ (of hpow hπ hc (hu0 i) : D (u i) →+ R)) i).comp (continuous_puncturedDiscRestrict hi)
  simpa [Function.comp_def] using h

/-- **The universal property of the topology of `ℛ`.** An additive map from `ℛ` to a
topological additive monoid is continuous if and only if its restrictions to the rings `B_(0,r]`
are. The target need not be a nonarchimedean group, because countably many exponents suffice. -/
theorem continuous_iff {X : Type*} [AddZeroClass X] [TopologicalSpace X] [ContinuousAdd X]
    {G : Type*} [FunLike G R X] [AddMonoidHomClass G R X] {g : G} :
    Continuous g ↔ ∀ (r : ℝ) (hr : 0 < r), Continuous fun x : D r ↦ g (of hpow hπ hc hr x) := by
  refine ⟨fun h r hr ↦ h.comp (continuous_of hr), fun h ↦ ?_⟩
  have (r : ℝ) : NonarchimedeanAddGroup (D r) := IsLinearTopology.nonarchimedeanAddGroup O
  rw [instTopologicalSpace_eq_of_forall_exists_le (u := fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
    (fun n ↦ Nat.one_div_pos_of_nat) fun s hs ↦ (exists_nat_one_div_lt hs).imp fun _ ↦ le_of_lt,
    FinalNonarchimedeanTopology.continuous_iff_of_countable]
  exact fun n ↦ h _ Nat.one_div_pos_of_nat

/-- A ring homomorphism out of `ℛ` given by a compatible family of continuous ring homomorphisms on
the rings `B_(0,r]` is continuous. -/
theorem continuous_lift {S : Type*} [Semiring S] [TopologicalSpace S] [ContinuousAdd S]
    {g : ∀ (r : ℝ), 0 < r → D r →+* S}
    (hg : ∀ (r r' : ℝ) (hr' : 0 < r') (h : r' ≤ r) (x : D r),
      g r' hr' (puncturedDiscRestrict hpow hπ hc h x) = g r (hr'.trans_le h) x)
    (hgc : ∀ (r : ℝ) (hr : 0 < r), Continuous (g r hr)) :
    Continuous (lift hpow hπ hc g hg) :=
  continuous_iff.2 fun r hr ↦ by simpa only [lift_of] using hgc r hr

/-- **Multiplication of `ℛ` is separately continuous.** -/
instance : IsSemitopologicalRing R :=
  have h (x : R) : Continuous (AddMonoidHom.mulLeft x) := by
    refine continuous_iff.2 fun r hr ↦ ?_
    -- Restrict to a disc on which `x` is defined, and multiply there.
    obtain ⟨s, hs, y, rfl⟩ := exists_of x
    have h (z : D r) : of hpow hπ hc hs y * of hpow hπ hc hr z =
        of hpow hπ hc (lt_min hs hr) (puncturedDiscRestrict hpow hπ hc (min_le_left s r) y *
          puncturedDiscRestrict hpow hπ hc (min_le_right s r) z) := by simp
    simp only [AddMonoidHom.coe_mulLeft, h]
    fun_prop
  { continuous_const_mul := fun {x} ↦ by simpa only [AddMonoidHom.coe_mulLeft] using h x
    continuous_mul_const := fun {x} ↦ by
      simpa only [AddMonoidHom.coe_mulLeft, mul_comm _ x] using h x }

/-- **The Frobenius of `ℛ` is continuous.** -/
@[fun_prop]
theorem continuous_frobeniusEquiv : Continuous (frobeniusEquiv hpow hπ hc) := by
  refine continuous_iff.2 fun r hr ↦ ?_
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 Nat.card_pos
  have hr' : 0 < r / q := div_pos hr hq
  have hle : q * (r / q) ≤ r := (mul_div_cancel₀ _ hq.ne').le
  have h (x : D r) : frobeniusEquiv hpow hπ hc (of hpow hπ hc hr x) = of hpow hπ hc hr'
      (puncturedDiscFrobenius hpow hπ hc _ (puncturedDiscRestrict hpow hπ hc hle x)) := by
    rw [← frobeniusEquiv_of, of_puncturedDiscRestrict]
  simp only [h]
  fun_prop

/-- **The inverse of the Frobenius of `ℛ` is continuous.** -/
@[fun_prop]
theorem continuous_frobeniusEquiv_symm : Continuous (frobeniusEquiv hpow hπ hc).symm :=
  continuous_iff.2 fun r hr ↦ by
    simp only [frobeniusEquiv_symm_of]
    exact (continuous_of _).comp continuous_puncturedDiscFrobeniusEquiv_symm

/-- The maps `ℛ(A) → ℛ(A')` induced by contractive maps `A → A'` are continuous. -/
@[fun_prop]
theorem continuous_map {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*} [FunLike F' A' ℝ]
    [RingSeminormClass F' A' ℝ] {f' : F'} {hpow' : IsPowMul f'} {hπ' : algebraMap O A' π = 0}
    {g : A →ₐ[O] A'} (hg : ∀ a, f' (g a) ≤ f a) :
    Continuous (map hpow hπ hc hpow' hπ' g hg) :=
  continuous_iff.2 fun r hr ↦ by
    simp only [map_of]
    fun_prop

/-- **Bounded ramified Witt vectors are dense in `ℛ` after inverting `π`**: the elements that become
bounded vectors after multiplication by a power of `π` are dense. -/
theorem dense_setOf_pow_mul_eq_algebraMap :
    Dense {x : R | ∃ (n : ℕ) (w : Wᵇ), algebraMap O R π ^ n * x = algebraMap Wᵇ R w} := by
  intro x
  obtain ⟨r, hr, y, rfl⟩ := exists_of x
  refine map_mem_closure (continuous_of hr)
    (dense_setOf_pow_mul_eq_algebraMap_puncturedPeriodDiscRing y) ?_
  rintro z ⟨n, w, h⟩
  exact ⟨n, w, (pow_mul_of_eq_algebraMap_iff hr).2 h⟩

/-- Continuous ring homomorphisms from `ℛ` to a semiring with a Hausdorff topology are equal if they
agree on bounded vectors. -/
theorem ringHom_ext_of_continuous {S : Type*} [Semiring S] [TopologicalSpace S] [T2Space S]
    {g h : R →+* S} (hg : Continuous g) (hh : Continuous h)
    (H : ∀ x, g (algebraMap Wᵇ R x) = h (algebraMap Wᵇ R x)) : g = h :=
  ringHom_ext fun r hr ↦ RingHom.congr_fun <| puncturedPeriodDiscRing_ringHom_ext
    (g := g.comp (of hpow hπ hc hr : D r →+* R)) (h := h.comp (of hpow hπ hc hr : D r →+* R))
    (hg.comp (continuous_of hr)) (hh.comp (continuous_of hr)) fun x ↦ by simpa using H x

end ExtendedRobbaRing

end TauCeti.RamifiedWittVector
