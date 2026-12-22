/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UniformSpace.AbstractCompletion
public import TauCeti.RingTheory.NovikovSeries.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.EnergyFiltration
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# The period-filtration topology on Novikov series

Let `H` be an additive group, `N : H →+ ℝ` a period homomorphism and `R` an additive commutative
group of coefficients. For a real cutoff `C`, the Novikov series whose coefficients vanish at every
exponent of period `< C` form an additive subgroup `U_C`
(`TauCeti.NovikovSeries.periodFiltration`). These subgroups decrease as `C` grows and meet only in
`0`; they form a basis of neighbourhoods of `0` for a separated group topology, the *period
topology*. A sequence of Novikov series converges in it when, below every period cutoff, its
coefficients are eventually constant.

The Novikov series are complete for this topology, and the finitely supported ones are dense: the
truncation `TauCeti.NovikovSeries.trunc C a` of a series `a`, which keeps the coefficients of
period `< C`, differs from `a` by an element of `U_C`. Consequently the Novikov series are the
completion of the group ring `H →₀ R` for the uniform structure of its period filtration
(`TauCeti.NovikovSeries.completionPkg`), and every uniformly continuous map from the group ring
to a complete separated uniform space extends uniquely to the Novikov series. The packaging as an
`AbstractCompletion` follows Mathlib's `LaurentSeries.LaurentSeriesPkg` in
`Mathlib/RingTheory/LaurentSeries.lean`; no code is copied from there.

## Main definitions

* `TauCeti.NovikovSeries.periodFiltration C`: the additive subgroup `U_C` of Novikov series with
  no nonzero coefficient of period `< C`.
* The instances `TopologicalSpace`, `IsTopologicalAddGroup`, `UniformSpace` and
  `IsUniformAddGroup` on `TauCeti.NovikovSeries R H N`: the period topology.
* `TauCeti.NovikovSeries.groupRingUniformSpace`: the uniform structure of the period filtration
  on the group ring `H →₀ R`.
* `TauCeti.NovikovSeries.completionPkg`: the Novikov series as an abstract completion of the
  group ring.

## Main results

* `TauCeti.NovikovSeries.exists_mem_periodFiltration`: every series lies in some `U_C`.
* `TauCeti.NovikovSeries.periodFiltration_eq_top_of_forall_le`,
  `TauCeti.NovikovSeries.periodFiltration_eq_bot_of_forall_lt`: `U_C` is everything below every
  period and zero above every period, so the zero period map has the trivial filtration.
* `TauCeti.NovikovSeries.mem_periodFiltration_iff_le_order`: a nonzero series lies in `U_C`
  exactly when `C` is at most its order.
* `TauCeti.NovikovSeries.mem_periodFiltration_intCast_add_one_iff`: a series on `ℤ` lies in
  `U_(m + 1)` exactly when its coefficients at the integers `h ≤ m` vanish.
* `TauCeti.NovikovSeries.exists_pos_mem_periodFiltration_iff`: a series vanishes at every exponent
  of period `≤ 0` exactly when it lies in `U_C` for some `C > 0`.
* `TauCeti.NovikovSeries.hasBasis_nhds_zero` and `TauCeti.NovikovSeries.hasBasis_uniformity`:
  the subgroups `U_C` form a basis of the period topology and its uniformity.
* `TauCeti.NovikovSeries.tendsto_nhds_iff`: convergence in the period topology means eventual
  agreement of coefficients below every cutoff.
* The instances `T2Space` and `CompleteSpace`: the period topology is separated and complete.
* The instances `NonarchimedeanAddGroup` and `ContinuousConstSMul`: the period topology has a
  basis of open subgroups, and coefficientwise scalar multiplication is continuous.
* `TauCeti.NovikovSeries.isEnergyFiltration_periodFiltration`: the subgroups `U_C` are an energy
  filtration, with the period as energy.
* `TauCeti.NovikovSeries.coeff_tsum_eq_zero`: a sum of series vanishing at an exponent vanishes
  there.
* `TauCeti.NovikovSeries.coeff_eq_finsum_of_hasSum`: a coefficient of a convergent sum is the
  finite sum of the coefficients of its terms.
* `TauCeti.NovikovSeries.coeff_of_hasSum_single`: a convergent sum of monomials at pairwise
  distinct exponents has their coefficients.
* `TauCeti.NovikovSeries.isClosed_setOf_support_subset`: series supported in any fixed set form a
  closed set.
* `TauCeti.NovikovSeries.summable_sigma_fin_iff` and `TauCeti.NovikovSeries.tsum_sigma_fin`:
  over coefficients without additive torsion, listing the `i`-th series of a family `c i` times
  has the summability and the sum of scaling it by `c i`.
* `TauCeti.NovikovSeries.tendsto_ofFinsupp_trunc` and
  `TauCeti.NovikovSeries.denseRange_ofFinsupp`: the truncations of a series converge to it, so the
  finitely supported series are dense.
* `TauCeti.NovikovSeries.isUniformInducing_ofFinsupp`: the period filtration uniformity of the
  group ring is induced from the Novikov series.

## References

* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
* A. Pajitnov, *Circle-valued Morse Theory*, de Gruyter 2006, Chapter 3.
-/

public section

noncomputable section

open Filter Function Set Topology Uniformity

namespace TauCeti

namespace NovikovSeries

variable {R H : Type*} [AddZeroClass H] {N : H →+ ℝ}

section Filtration

variable [AddGroup R] {C : ℝ} {a : NovikovSeries R H N}

variable (R N) in
/-- The additive subgroup `U_C` of Novikov series whose coefficients vanish at every exponent of
period `< C`. These subgroups form a basis of neighbourhoods of `0` in the period topology. -/
def periodFiltration (C : ℝ) : AddSubgroup (NovikovSeries R H N) where
  carrier := {a | ∀ h, N h < C → a.coeff h = 0}
  add_mem' ha hb h hh := by simp [ha h hh, hb h hh]
  zero_mem' _ _ := rfl
  neg_mem' ha h hh := by simp [ha h hh]

@[simp]
theorem mem_periodFiltration : a ∈ periodFiltration R N C ↔ ∀ h, N h < C → a.coeff h = 0 :=
  Iff.rfl

/-- A nonzero Novikov series lies in the period neighbourhood `U_C` exactly when `C` is at most
its order. -/
theorem mem_periodFiltration_iff_le_order (ha : a ≠ 0) :
    a ∈ periodFiltration R N C ↔ C ≤ a.order :=
  mem_periodFiltration.trans (le_order_iff ha).symm

theorem antitone_periodFiltration : Antitone (periodFiltration R N) :=
  fun _ _ hCD _ ha h hh => ha h (hh.trans_le hCD)

/-- A Novikov series vanishes at every exponent of period `≤ 0` exactly when it lies in `U_C` for
some positive cutoff `C`: a nonzero such series lies in `U_C` for its least support period `C`. -/
theorem exists_pos_mem_periodFiltration_iff :
    (∃ C, 0 < C ∧ a ∈ periodFiltration R N C) ↔ ∀ h, N h ≤ 0 → a.coeff h = 0 := by
  refine ⟨fun ⟨C, hC, ha⟩ h hh => ha h (hh.trans_lt hC), fun ha => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha₀
  · exact ⟨1, one_pos, zero_mem _⟩
  obtain ⟨g, hg, hmin⟩ := exists_isLeast_image_support (support_nonempty_iff.2 ha₀)
  exact ⟨N g, lt_of_not_ge fun hg₀ => mem_support.1 hg (ha g hg₀), fun h hh =>
    by_contra fun hh' => (hmin.2 ⟨h, mem_support.2 hh', rfl⟩).not_gt hh⟩

/-- An element of every `U_C` is zero. -/
theorem eq_zero_of_forall_mem_periodFiltration (ha : ∀ C, a ∈ periodFiltration R N C) : a = 0 :=
  ext fun h => ha (N h + 1) h (lt_add_one _)

/-- Every Novikov series lies in some `U_C`, since the periods of its support are bounded
below. -/
theorem exists_mem_periodFiltration (a : NovikovSeries R H N) :
    ∃ C, a ∈ periodFiltration R N C := by
  obtain ⟨C, hC⟩ := a.bddBelow_image_support
  exact ⟨C, fun h hh => by_contra fun ha => (hC ⟨h, mem_support.2 ha, rfl⟩).not_gt hh⟩

/-- If every exponent has period at least `C`, then `U_C` contains every series. For the zero
period map this is the case for every `C ≤ 0`. -/
theorem periodFiltration_eq_top_of_forall_le (hC : ∀ h, C ≤ N h) :
    periodFiltration R N C = ⊤ :=
  eq_top_iff.2 fun _ _ h hh => absurd (hC h) hh.not_ge

/-- If every exponent has period below `C`, then `U_C` is zero. For the zero period map this is
the case for every `C > 0`: the period filtration of `R[H]` with the zero period map is the
trivial filtration, everything up to `0` and nothing above. -/
theorem periodFiltration_eq_bot_of_forall_lt (hC : ∀ h, N h < C) :
    periodFiltration R N C = ⊥ :=
  eq_bot_iff.2 fun _ ha => (AddSubgroup.mem_bot).2 <| ext fun h => ha h (hC h)

/-- The monomial `r e^h` lies in `U_(N h)`. -/
theorem single_mem_periodFiltration (h : H) (r : R) :
    single h r ∈ periodFiltration R N (N h) := fun _ hg =>
  coeff_single_of_ne (ne_of_apply_ne N hg.ne) r

/-- A monomial lies in a period neighbourhood of `0` exactly when its coefficient vanishes or its
exponent has weight at least the cutoff. -/
theorem single_mem_periodFiltration_iff (g : H) (r : R) :
    single g r ∈ periodFiltration R N C ↔ r = 0 ∨ C ≤ N g := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hcon
    rw [not_or, not_le] at hcon
    exact hcon.1 (by simpa using mem_periodFiltration.1 h g hcon.2)
  · rcases h with rfl | h
    · simp
    · exact antitone_periodFiltration h (single_mem_periodFiltration _ _)

/-- Over coefficients without additive torsion, a nonzero natural multiple of a series lies in a
period neighbourhood of `0` exactly when the series does. -/
theorem nsmul_mem_periodFiltration_iff [IsAddTorsionFree R] {n : ℕ} (hn : n ≠ 0) :
    n • a ∈ periodFiltration R N C ↔ a ∈ periodFiltration R N C := by
  simp only [mem_periodFiltration, coeff_smul, nsmul_eq_zero_iff_right hn]

/-- Over coefficients without additive torsion, listing the `i`-th series of a family `c i` times
leaves finitely many terms outside a period neighbourhood of `0` exactly when scaling the `i`-th
series by `c i` does. -/
theorem finite_notMem_periodFiltration_sigma_iff [IsAddTorsionFree R] {ι : Type*} (c : ι → ℕ)
    (f : ι → NovikovSeries R H N) :
    {x : (i : ι) × Fin (c i) | f x.1 ∉ periodFiltration R N C}.Finite ↔
      {i : ι | c i • f i ∉ periodFiltration R N C}.Finite := by
  have hc (i : ι) : c i • f i ∉ periodFiltration R N C ↔
      c i ≠ 0 ∧ f i ∉ periodFiltration R N C := by
    by_cases h0 : c i = 0
    · simp [h0]
    · rw [nsmul_mem_periodFiltration_iff h0, and_iff_right h0]
  refine ⟨fun hA => (hA.image Sigma.fst).subset fun i hi => ?_, fun hB => ?_⟩
  · obtain ⟨hci, hf⟩ := (hc i).1 hi
    exact ⟨⟨i, ⟨0, Nat.pos_of_ne_zero hci⟩⟩, hf, rfl⟩
  · refine (hB.biUnion fun i _ => Set.finite_range (Sigma.mk i)).subset fun x hx => ?_
    exact Set.mem_biUnion ((hc x.1).2 ⟨(Fin.pos x.2).ne', hx⟩) ⟨x.2, rfl⟩

variable (R N) in
theorem iInf_periodFiltration : ⨅ C, periodFiltration R N C = ⊥ :=
  eq_bot_iff.2 fun _ ha =>
    eq_zero_of_forall_mem_periodFiltration fun C => AddSubgroup.mem_iInf.1 ha C

/-- A Novikov series on `ℤ` lies in the period neighbourhood `U_(m + 1)` of an integer `m`
exactly when its coefficients at the integers `h ≤ m` vanish. -/
theorem mem_periodFiltration_intCast_add_one_iff {b : NovikovSeries R ℤ (Int.castAddHom ℝ)}
    {m : ℤ} :
    b ∈ periodFiltration R (Int.castAddHom ℝ) (m + 1) ↔ ∀ h : ℤ, h ≤ m → b.coeff h = 0 :=
  mem_periodFiltration.trans <| forall_congr' fun h ↦ imp_congr_left <| by
    simpa using (Int.cast_lt (R := ℝ) (m := h) (n := m + 1)).trans Int.lt_add_one_iff

end Filtration

section Topology

variable [AddCommGroup R]

variable (R H N) in
/-- The additive group filter basis made of the subgroups `U_C`, which defines the period
topology. -/
@[instance_reducible]
def periodFilterBasis : AddGroupFilterBasis (NovikovSeries R H N) :=
  addGroupFilterBasisOfComm (range fun C => (periodFiltration R N C : Set _))
    (range_nonempty _)
    (by
      rintro _ _ ⟨C, rfl⟩ ⟨D, rfl⟩
      exact ⟨_, mem_range_self (max C D),
        subset_inter (antitone_periodFiltration (le_max_left C D))
          (antitone_periodFiltration (le_max_right C D))⟩)
    (by
      rintro _ ⟨C, rfl⟩
      exact zero_mem (periodFiltration R N C))
    (by
      rintro _ ⟨C, rfl⟩
      exact ⟨_, mem_range_self C, by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact add_mem ha hb⟩)
    (by
      rintro _ ⟨C, rfl⟩
      exact ⟨_, mem_range_self C, fun a ha => neg_mem ha⟩)

/-- The period topology on Novikov series: the subgroups `U_C` form a basis of neighbourhoods
of `0`. -/
instance : TopologicalSpace (NovikovSeries R H N) :=
  (periodFilterBasis R H N).topology

instance : IsTopologicalAddGroup (NovikovSeries R H N) :=
  (periodFilterBasis R H N).isTopologicalAddGroup

/-- The uniform structure of the period topology, for which `a` and `b` are close when `b - a`
lies in some `U_C`. -/
instance : UniformSpace (NovikovSeries R H N) :=
  IsTopologicalAddGroup.rightUniformSpace _

instance : IsUniformAddGroup (NovikovSeries R H N) :=
  isUniformAddGroup_of_addCommGroup

/-- The subgroups `U_C` form a basis of neighbourhoods of `0` in the period topology. -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : NovikovSeries R H N)).HasBasis (fun _ : ℝ => True)
      fun C => (periodFiltration R N C : Set (NovikovSeries R H N)) := by
  refine ((periodFilterBasis R H N).nhds_zero_hasBasis).to_hasBasis ?_ ?_
  · rintro _ ⟨C, rfl⟩
    exact ⟨C, trivial, subset_rfl⟩
  · exact fun C _ => ⟨_, mem_range_self C, subset_rfl⟩

/-- The period filtration is an energy filtration of the Novikov series: the subgroups `U_C`
decrease, exhaust the series and form a basis of neighbourhoods of `0`. -/
theorem isEnergyFiltration_periodFiltration :
    IsEnergyFiltration (periodFiltration R N : ℝ → AddSubgroup (NovikovSeries R H N)) where
  antitone := antitone_periodFiltration
  exists_mem := exists_mem_periodFiltration
  hasBasis_nhds_zero := hasBasis_nhds_zero

theorem periodFiltration_mem_nhds_zero (C : ℝ) :
    (periodFiltration R N C : Set (NovikovSeries R H N)) ∈ 𝓝 0 :=
  isEnergyFiltration_periodFiltration.mem_nhds_zero C

theorem isOpen_periodFiltration (C : ℝ) :
    IsOpen (periodFiltration R N C : Set (NovikovSeries R H N)) :=
  isEnergyFiltration_periodFiltration.isOpen C

theorem isClosed_periodFiltration (C : ℝ) :
    IsClosed (periodFiltration R N C : Set (NovikovSeries R H N)) :=
  isEnergyFiltration_periodFiltration.isClosed C

/-- The sets `{b | b - a ∈ U_C}` form a basis of neighbourhoods of `a` in the period topology. -/
theorem hasBasis_nhds (a : NovikovSeries R H N) :
    (𝓝 a).HasBasis (fun _ : ℝ => True) fun C => {b | b - a ∈ periodFiltration R N C} := by
  rw [← nhds_translation_sub a]
  exact hasBasis_nhds_zero.comap _

/-- The entourages `{(a, b) | b - a ∈ U_C}` form a basis of the period uniformity. -/
theorem hasBasis_uniformity :
    (𝓤 (NovikovSeries R H N)).HasBasis (fun _ : ℝ => True)
      fun C => {p | p.2 - p.1 ∈ periodFiltration R N C} := by
  rw [uniformity_eq_comap_nhds_zero]
  exact hasBasis_nhds_zero.comap _

/-- A family of Novikov series converges to `a` in the period topology if and only if, below
every period cutoff, its coefficients eventually agree with those of `a`. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → NovikovSeries R H N}
    {a : NovikovSeries R H N} :
    Tendsto f l (𝓝 a) ↔ ∀ C : ℝ, ∀ᶠ i in l, ∀ h, N h < C → (f i).coeff h = a.coeff h := by
  simp [(hasBasis_nhds a).tendsto_right_iff, mem_periodFiltration, sub_eq_zero]

instance : T2Space (NovikovSeries R H N) :=
  IsTopologicalAddGroup.t2Space_of_zero_sep fun a ha => by
    obtain ⟨h, hh⟩ := support_nonempty_iff.2 ha
    exact ⟨_, periodFiltration_mem_nhds_zero (N h + 1), fun ha' =>
      mem_support.1 hh (ha' h (lt_add_one _))⟩

/-- The period topology is nonarchimedean: the open subgroups `U_C` form a basis of
neighbourhoods of `0`. -/
instance : NonarchimedeanAddGroup (NovikovSeries R H N) :=
  isEnergyFiltration_periodFiltration.nonarchimedeanAddGroup

/-- Coefficientwise scalar multiplication is continuous in the period topology. -/
instance {S : Type*} [DistribSMul S R] : ContinuousConstSMul S (NovikovSeries R H N) where
  continuous_const_smul s := continuous_iff_continuousAt.2 fun a =>
    ((hasBasis_nhds a).tendsto_iff (hasBasis_nhds (s • a))).2 fun C _ =>
      ⟨C, trivial, fun b hb h hh => by
        have hbh := hb h hh
        rw [coeff_sub] at hbh ⊢
        rw [coeff_smul, coeff_smul, ← smul_sub, hbh, smul_zero]⟩

/-- The coefficient of a series at the exponent `h` is locally constant in the period
topology. -/
theorem isLocallyConstant_coeff (h : H) :
    IsLocallyConstant fun a : NovikovSeries R H N => a.coeff h :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
    filter_upwards [tendsto_nhds_iff.1 (tendsto_id (x := 𝓝 a)) (N h + 1)] with b hb
    exact hb h (lt_add_one _)

/-- The series supported in any fixed set of exponents form a closed set in the period
topology. -/
theorem isClosed_setOf_support_subset (s : Set H) :
    IsClosed {a : NovikovSeries R H N | a.support ⊆ s} := by
  have hset : {a : NovikovSeries R H N | a.support ⊆ s} =
      ⋂ h ∈ {h | h ∉ s}, {a | a.coeff h = 0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun ha h hh => not_not.1 fun hn => hh (ha (mem_support.2 hn)),
      fun ha h hh => not_not.1 fun hn => mem_support.1 hh (ha h hn)⟩
  rw [hset]
  exact isClosed_biInter fun h _ => (isLocallyConstant_coeff h).isClosed_fiber 0

/-- If every term of a family of Novikov series has coefficient `0` at the exponent `h`, so does
its sum. -/
theorem coeff_tsum_eq_zero {ι : Type*} {f : ι → NovikovSeries R H N} {h : H}
    (hf : ∀ i, (f i).coeff h = 0) : (∑' i, f i).coeff h = 0 := by
  -- The series with coefficient `0` at `h` form the kernel of the coefficient map at `h`, a closed
  -- additive subgroup.
  have hker : (((Pi.evalAddMonoidHom (fun _ => R) h).comp (coeffAddMonoidHom (N := N))).ker :
      Set (NovikovSeries R H N)) = {a | a.coeff h = 0} := by
    ext
    simp
  exact hker.subset (tsum_mem (hker ▸ (isLocallyConstant_coeff h).isClosed_fiber 0)
    fun i => hker.superset (hf i))

/-- **Coefficients of a convergent sum.** If a family of Novikov series has sum `a`, then the
coefficient of `a` at the exponent `h` is the finsum of the coefficients of the terms at `h`. -/
theorem coeff_eq_finsum_of_hasSum {ι : Type*} {f : ι → NovikovSeries R H N}
    {a : NovikovSeries R H N} (hf : HasSum f a) (h : H) : a.coeff h = ∑ᶠ i, (f i).coeff h := by
  classical
  -- Only the finitely many terms outside `U_(N h + 1)` can have a nonzero coefficient at `h`.
  have hfin : (Function.support fun i => (f i).coeff h).Finite := by
    refine (hf.summable.tendsto_cofinite_zero.eventually
      (periodFiltration_mem_nhds_zero (N h + 1))).subset fun i hi hU => hi ?_
    exact mem_periodFiltration.1 hU h (lt_add_one _)
  -- The coefficient at `h` is locally constant, so it is that of the partial sums eventually.
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.1 (hf.eventually
    ((IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_coeff h) a))
  rw [finsum_eq_sum_of_support_subset _ (s := s ∪ hfin.toFinset)
    (by simp), ← coeff_sum, hs _ Finset.subset_union_left]

/-- **Coefficients of a convergent sum of monomials.** If the monomials `c i e^(g i)`, at pairwise
distinct exponents `g i`, have sum `a`, then the coefficient of `a` at `g i` is `c i`. -/
theorem coeff_of_hasSum_single {ι : Type*} {g : ι → H} (hg : Injective g) {c : ι → R}
    {a : NovikovSeries R H N} (hf : HasSum (fun i => single (g i) (c i)) a) (i : ι) :
    a.coeff (g i) = c i := by
  rw [coeff_eq_finsum_of_hasSum hf,
    finsum_eq_single _ i fun j hj => coeff_single_of_ne (hg.ne hj).symm _, coeff_single_same]

/-- The Novikov series are complete for the period topology: the limit of a Cauchy filter has, at
each exponent, the coefficient on which the filter eventually agrees. -/
instance : CompleteSpace (NovikovSeries R H N) := by
  refine ⟨fun {F} hF => ?_⟩
  obtain ⟨hne, hF⟩ := hasBasis_uniformity.cauchy_iff.1 hF
  choose S hSF hS using fun C => hF C trivial
  have hS' : ∀ C, ∀ a ∈ S C, ∀ b ∈ S C, ∀ h, N h < C → a.coeff h = b.coeff h :=
    fun C a ha b hb h hh => (sub_eq_zero.1 (hS C a ha b hb h hh)).symm
  choose x hx using fun C => hne.nonempty_of_mem (hSF C)
  -- The coefficient of the limit at `h` is read off from the set `S (N h + 1)`.
  have hcoeff : ∀ C, ∀ a ∈ S C, ∀ h, N h < C → a.coeff h = (x (N h + 1)).coeff h := by
    intro C a ha h hh
    obtain ⟨b, hbC, hbh⟩ := hne.nonempty_of_mem (inter_mem (hSF C) (hSF (N h + 1)))
    exact (hS' C a ha b hbC h hh).trans
      (hS' _ b hbh _ (hx _) h (lt_add_one _))
  let lim : NovikovSeries R H N :=
    ⟨fun h => (x (N h + 1)).coeff h, fun C => ((x C).finite_lt C).subset fun h hh => by
      refine ⟨?_, hh.2⟩
      rw [hcoeff C (x C) (hx C) h hh.2]
      exact hh.1⟩
  refine ⟨lim, (hasBasis_nhds lim).ge_iff.2 fun C _ => mem_of_superset (hSF C) fun a ha h hh => ?_⟩
  simp [lim, hcoeff C a ha h hh]

/-- Over coefficients without additive torsion, the family in which the `i`-th series is listed
`c i` times is summable exactly when the family of the `i`-th series scaled by `c i` is. -/
theorem summable_sigma_fin_iff [IsAddTorsionFree R] {ι : Type*} (c : ι → ℕ)
    (f : ι → NovikovSeries R H N) :
    (Summable fun x : (i : ι) × Fin (c i) => f x.1) ↔ Summable fun i => c i • f i := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    hasBasis_nhds_zero.tendsto_right_iff, hasBasis_nhds_zero.tendsto_right_iff]
  refine forall₂_congr fun C _ => ?_
  simp only [eventually_cofinite, SetLike.mem_coe]
  exact finite_notMem_periodFiltration_sigma_iff c f

/-- Over coefficients without additive torsion, the sum of the family in which the `i`-th series
is listed `c i` times is the sum of the `i`-th series scaled by `c i`. -/
theorem tsum_sigma_fin [IsAddTorsionFree R] {ι : Type*} (c : ι → ℕ)
    (f : ι → NovikovSeries R H N) :
    ∑' x : (i : ι) × Fin (c i), f x.1 = ∑' i, c i • f i := by
  by_cases hs : Summable fun i => c i • f i
  · refine (((summable_sigma_fin_iff c f).2 hs).hasSum.sigma fun i => ?_).unique hs.hasSum
    simpa using hasSum_fintype fun _ : Fin (c i) => f i
  · rw [tsum_eq_zero_of_not_summable hs,
      tsum_eq_zero_of_not_summable (mt (summable_sigma_fin_iff c f).1 hs)]

end Topology

section Truncation

variable [AddCommGroup R]

/-- A Novikov series differs from its truncation below `C` by an element of `U_C`. -/
theorem sub_ofFinsupp_trunc_mem_periodFiltration (C : ℝ) (a : NovikovSeries R H N) :
    a - ofFinsupp (trunc C a) ∈ periodFiltration R N C := fun h hh => by
  simp [trunc_apply_of_lt hh]

/-- Truncation preserves membership in `U_D`. -/
theorem ofFinsupp_trunc_mem_periodFiltration {D : ℝ} (C : ℝ) {a : NovikovSeries R H N}
    (ha : a ∈ periodFiltration R N D) : ofFinsupp (trunc C a) ∈ periodFiltration R N D :=
  fun h hh => by simp [ha h hh]

/-- The truncations of a Novikov series converge to it as the cutoff tends to `+∞`. -/
theorem tendsto_ofFinsupp_trunc (a : NovikovSeries R H N) :
    Tendsto (fun C => ofFinsupp (trunc C a)) atTop (𝓝 a) :=
  (hasBasis_nhds a).tendsto_right_iff.2 fun C _ => by
    filter_upwards [eventually_ge_atTop C] with D hD
    rw [← neg_mem_iff, neg_sub]
    exact antitone_periodFiltration hD (sub_ofFinsupp_trunc_mem_periodFiltration D a)

/-- The finitely supported Novikov series are dense in the period topology. -/
theorem denseRange_ofFinsupp : DenseRange (ofFinsupp : (H →₀ R) → NovikovSeries R H N) :=
  fun a => mem_closure_of_tendsto (tendsto_ofFinsupp_trunc a) (Eventually.of_forall fun _ =>
    mem_range_self _)

end Truncation

section Completion

variable [AddCommGroup R]

variable (R H N) in
/-- The uniform structure of the period filtration on the group ring `H →₀ R`: the subgroups of
finitely supported functions vanishing at every exponent of period `< C` form a basis of
neighbourhoods of `0` (`TauCeti.NovikovSeries.hasBasis_groupRingUniformSpace`). It is the uniform
structure induced by the inclusion into the Novikov series. -/
@[instance_reducible]
def groupRingUniformSpace : UniformSpace (H →₀ R) :=
  UniformSpace.comap (ofFinsupp (N := N)) inferInstance

/-- The entourages of pairs of finitely supported functions that agree at every exponent of period
`< C` form a basis of the period filtration uniformity on the group ring. -/
theorem hasBasis_groupRingUniformSpace :
    (@uniformity (H →₀ R) (groupRingUniformSpace R H N)).HasBasis (fun _ : ℝ => True)
      fun C => {p | ∀ h, N h < C → p.1 h = p.2 h} := by
  refine (hasBasis_uniformity.comap (Prod.map ofFinsupp ofFinsupp)).to_hasBasis ?_ ?_ <;>
    refine fun C _ => ⟨C, trivial, fun p hp h hh => ?_⟩
  · simp [hp h hh]
  · exact (sub_eq_zero.1 (by simpa using hp h hh : p.2 h - p.1 h = 0)).symm

/-- The group ring carries the uniform structure induced by the inclusion into the Novikov
series. -/
theorem isUniformInducing_ofFinsupp :
    @IsUniformInducing _ _ (groupRingUniformSpace R H N) _ (ofFinsupp (R := R) (N := N)) :=
  @IsUniformInducing.mk _ _ (groupRingUniformSpace R H N) _ _ rfl

variable (R H N) in
/-- The Novikov series are the completion of the group ring `H →₀ R` for the uniform structure
of its period filtration: they are complete and separated, and the inclusion `ofFinsupp` is a
uniform inducing map with dense range. -/
@[expose]
def completionPkg : @AbstractCompletion (H →₀ R) (groupRingUniformSpace R H N) :=
  @AbstractCompletion.mk _ (groupRingUniformSpace R H N) (NovikovSeries R H N) ofFinsupp
    inferInstance inferInstance inferInstance
    isUniformInducing_ofFinsupp denseRange_ofFinsupp

@[simp]
theorem completionPkg_coe :
    @AbstractCompletion.coe _ (groupRingUniformSpace R H N) (completionPkg R H N) =
      ⇑(ofFinsupp (R := R) (N := N)) :=
  rfl

end Completion

end NovikovSeries

end TauCeti
