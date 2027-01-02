/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.LocallyConstant.Preconnected
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Algebra.DirectSum.Component

/-!
# Energy filtrations of topological groups

An *energy filtration* of a topological additive group `M` is a decreasing family of subgroups
`F c`, indexed by real cutoffs `c`, which exhausts `M` and whose members form a basis of
neighbourhoods of `0` (`TauCeti.IsEnergyFiltration`). An element of `F c` has *energy at least
`c`*, so that `x ∈ F c` reads `ν(x) ≥ c` for the valuation `ν` of the filtration; small elements
are those of large energy. The motivating example is the ring of Novikov series with its period
filtration, and the completed modules and Hom spaces built over it; in Floer theory `c` is
symplectic area.

Every member of an energy filtration is an open, hence closed, subgroup, and the topology is
nonarchimedean. On a complete group this gives the convergence criterion used throughout filtered
`A∞` algebra: a family whose energies tend to infinity is unconditionally summable
(`TauCeti.IsEnergyFiltration.summable_of_mem`), and its sum has energy at least any common lower
bound of the energies of its terms (`TauCeti.IsEnergyFiltration.tsum_mem`).

Filtrations also turn identities that hold only below each cutoff into exact ones. Let `f` be
defined on a preconnected space of parameters, with values in `M`, and suppose that below every
cutoff its values at nearby points of a dense set of regular parameters agree up to sign. Then its
values at any two regular parameters agree up to sign
(`TauCeti.eq_or_eq_neg_of_forall_exists_mem_nhds`). For an energy filtration of a `T₁` group, it
suffices that near every parameter the regular parameters fall into finitely many pieces along
which `f` converges, with limits agreeing up to sign
(`TauCeti.IsEnergyFiltration.eq_or_eq_neg_of_tendsto_nhdsWithin`). This is the form of
invariance arguments in Floer–Novikov theory, where finitely many events occur below each
cutoff but infinitely many may occur in all.

## Main definitions

* `TauCeti.IsEnergyFiltration`: a decreasing, exhaustive real filtration by subgroups that is a
  basis of neighbourhoods of `0`.

## Main results

* `TauCeti.IsEnergyFiltration.isOpen` and `TauCeti.IsEnergyFiltration.isClosed`: the members of
  the filtration are open and closed.
* `TauCeti.IsEnergyFiltration.nonarchimedeanAddGroup`: the topology is nonarchimedean.
* `TauCeti.IsEnergyFiltration.continuous_of_forall_mem`: an additive map that does not lower
  energy is continuous.
* `TauCeti.IsEnergyFiltration.isClosed_piece`: for a filtration by homogeneous subgroups of a
  graded module, the graded pieces are closed.
* `TauCeti.IsEnergyFiltration.continuousConstSMul`: for a filtration by submodules, scalar
  multiplication by a fixed scalar is continuous.
* `TauCeti.IsEnergyFiltration.tendsto_nhds_zero_iff`: a family tends to `0` exactly when it
  eventually has energy at least `c`, for every `c`.
* `TauCeti.IsEnergyFiltration.summable_of_mem`: on a complete group, a family whose energies
  tend to infinity is summable.
* `TauCeti.IsEnergyFiltration.tsum_mem`: an infinite sum of elements of energy at least `c` has
  energy at least `c`.
* `TauCeti.IsEnergyFiltration.summable_of_mem_add_nat_mul` and
  `TauCeti.IsEnergyFiltration.sub_sum_mem_of_hasSum` give convergence and truncation bounds
  for series with linearly increasing energy.
* `TauCeti.IsEnergyFiltration.iInf_eq_bot`: in a `T₁` group the filtration meets only in `0`.
* `TauCeti.eq_or_eq_neg_of_forall_exists_mem_nhds`: agreement up to sign below every cutoff near
  every parameter gives agreement up to sign on a preconnected parameter space.
* `TauCeti.IsEnergyFiltration.exists_mem_nhds_forall_sub_mem_or_add_mem`: limits along finitely
  many pieces agreeing up to sign give agreement up to sign below every cutoff nearby.
* `TauCeti.IsEnergyFiltration.eq_or_eq_neg_of_tendsto_nhdsWithin`: invariance up to sign from the
  limits at every parameter.

## References

* K. Fukaya, Y.-G. Oh, H. Ohta and K. Ono, *Lagrangian intersection Floer theory: anomaly and
  obstruction, Part I*, AMS/IP Studies in Advanced Mathematics 46.1, 2009, Chapter 3.
-/

public section

open Filter Topology

namespace TauCeti

variable {M : Type*} [AddCommGroup M]

section CutoffInvariance

variable {X : Type*} [TopologicalSpace X]

/-- **Agreement up to sign below every cutoff, near every parameter, is agreement up to sign.**
Let `F` be a decreasing family of subgroups of `M` meeting only in `0`, `S` a dense set of
parameters in a preconnected space `X`, and `f : X → M`. Suppose that for every cutoff `c` every
parameter, in `S` or not, has a neighbourhood whose points `y, z` in `S` satisfy
`f y ≡ ± f z` modulo `F c`. Then `f b = ± f a` for all `a, b ∈ S`.

The sign may differ from one cutoff to the next and between pairs of parameters; only the final
identity carries a single sign. This is how a quantity defined at the regular parameters of a
family and known to be invariant up to sign below each period cutoff across every event, such as
the torsion times the zeta function of a Floer–Novikov complex, is shown invariant up to sign on
the whole parameter space, without an induction over the events. -/
theorem eq_or_eq_neg_of_forall_exists_mem_nhds [PreconnectedSpace X] (F : ℝ → AddSubgroup M)
    (hF : Antitone F) (hsep : ⨅ c, F c = ⊥) {S : Set X} (hS : Dense S) {f : X → M}
    (h : ∀ c x, ∃ W ∈ 𝓝 x, ∀ y ∈ S ∩ W, ∀ z ∈ S ∩ W, f y - f z ∈ F c ∨ f y + f z ∈ F c)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : f b = f a ∨ f b = -f a := by
  -- Below each cutoff, agreement up to sign is transitive, so it propagates from `a` to `b`.
  have hc (c : ℝ) : f b - f a ∈ F c ∨ f b + f a ∈ F c := by
    let r : M → M → Prop := fun u v ↦ u - v ∈ F c ∨ u + v ∈ F c
    have : IsTrans M r := ⟨fun u v w huv hvw ↦ by
      rcases huv with huv | huv <;> rcases hvw with hvw | hvw
      · exact Or.inl (by convert add_mem huv hvw using 1; abel)
      · exact Or.inr (by convert add_mem huv hvw using 1; abel)
      · exact Or.inr (by convert sub_mem huv hvw using 1; abel)
      · exact Or.inl (by convert sub_mem huv hvw using 1; abel)⟩
    exact hS.rel_of_forall_mem_nhds (r := r) (h c) hb ha
  have hzero {v : M} (hv : ∀ c, v ∈ F c) : v = 0 := by
    simpa [hsep] using (AddSubgroup.mem_iInf.2 hv : v ∈ ⨅ c, F c)
  by_cases hd : ∀ c, f b - f a ∈ F c
  · exact Or.inl (sub_eq_zero.1 (hzero hd))
  · obtain ⟨c₀, hc₀⟩ := not_forall.1 hd
    -- Once the difference leaves `F c₀` it leaves every smaller subgroup, so the sum lies in
    -- `F c` for every `c`.
    refine Or.inr (eq_neg_of_add_eq_zero_left (hzero fun c ↦ ?_))
    rcases le_total c c₀ with hcc | hcc
    · exact hF hcc ((hc c₀).resolve_left hc₀)
    · exact (hc c).resolve_left fun h ↦ hc₀ (hF hcc h)

end CutoffInvariance

section TopologicalSpace

variable [TopologicalSpace M]

/-- An **energy filtration** of a topological additive group `M`: a decreasing family of subgroups
`F c`, `c : ℝ`, which exhausts `M` and whose members form a basis of neighbourhoods of `0`.
An element of `F c` has energy at least `c`. -/
structure IsEnergyFiltration (F : ℝ → AddSubgroup M) : Prop where
  /-- Raising the cutoff shrinks the subgroup. -/
  antitone : Antitone F
  /-- Every element has some finite energy. -/
  exists_mem (x : M) : ∃ c, x ∈ F c
  /-- The subgroups `F c` form a basis of neighbourhoods of `0`. -/
  hasBasis_nhds_zero : (𝓝 (0 : M)).HasBasis (fun _ : ℝ ↦ True) fun c ↦ (F c : Set M)

namespace IsEnergyFiltration

variable {F : ℝ → AddSubgroup M} (hF : IsEnergyFiltration F)
include hF

/-- Each member of an energy filtration is a neighbourhood of `0`. -/
theorem mem_nhds_zero (c : ℝ) : (F c : Set M) ∈ 𝓝 (0 : M) :=
  hF.hasBasis_nhds_zero.mem_of_mem trivial

/-- A family tends to `0` exactly when, for every cutoff `c`, it eventually has energy at
least `c`. -/
theorem tendsto_nhds_zero_iff {ι : Type*} {l : Filter ι} {f : ι → M} :
    Tendsto f l (𝓝 0) ↔ ∀ c, ∀ᶠ i in l, f i ∈ F c := by
  simp [hF.hasBasis_nhds_zero.tendsto_right_iff]

/-- A family whose energies tend to infinity tends to `0`. -/
theorem tendsto_nhds_zero_of_mem {ι : Type*} {l : Filter ι} {f : ι → M} {e : ι → ℝ}
    (hf : ∀ i, f i ∈ F (e i)) (he : Tendsto e l atTop) : Tendsto f l (𝓝 0) :=
  hF.tendsto_nhds_zero_iff.2 fun c ↦
    (he.eventually_ge_atTop c).mono fun i hi ↦ hF.antitone hi (hf i)

/-- In a `T₁` group the members of an energy filtration meet only in `0`: an element of every
`F c` lies in every neighbourhood of `0`. -/
theorem iInf_eq_bot [T1Space M] : ⨅ c, F c = ⊥ :=
  SetLike.coe_injective <| by
    simpa [AddSubgroup.coe_iInf] using biInter_basis_nhds hF.hasBasis_nhds_zero

variable [IsTopologicalAddGroup M]

/-- Each member of an energy filtration is open. -/
theorem isOpen (c : ℝ) : IsOpen (F c : Set M) :=
  AddSubgroup.isOpen_of_mem_nhds _ (hF.mem_nhds_zero c)

/-- Each member of an energy filtration is closed. -/
theorem isClosed (c : ℝ) : IsClosed (F c : Set M) :=
  AddSubgroup.isClosed_of_isOpen _ (hF.isOpen c)

/-- A topological group with an energy filtration is nonarchimedean: the open subgroups `F c`
form a basis of neighbourhoods of `0`. -/
theorem nonarchimedeanAddGroup : NonarchimedeanAddGroup M where
  is_nonarchimedean U hU := by
    obtain ⟨c, -, hc⟩ := hF.hasBasis_nhds_zero.mem_iff.1 hU
    exact ⟨⟨F c, hF.isOpen c⟩, hc⟩

/-- **A map that does not lower energy is continuous.** An additive map between groups with
energy filtrations `F` and `G` sending each `F c` into `G c` is continuous. -/
theorem continuous_of_forall_mem {N : Type*} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] {G : ℝ → AddSubgroup N} (hG : IsEnergyFiltration G) (f : M →+ N)
    (hf : ∀ c x, x ∈ F c → f x ∈ G c) : Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero]
  exact (hF.hasBasis_nhds_zero.tendsto_iff hG.hasBasis_nhds_zero).2
    fun c _ ↦ ⟨c, trivial, fun x hx ↦ hf c x hx⟩

/-- **The graded pieces are closed** for an energy filtration by homogeneous subgroups: the
projection to a piece does not lower energy, so it is continuous, and the piece is its set of fixed
points. -/
theorem isClosed_piece [T1Space M] {ι R : Type*} [DecidableEq ι] [Semiring R] [Module R M]
    {ℳ : ι → Submodule R M} [DirectSum.Decomposition ℳ]
    (hhom : ∀ c, DirectSum.SetLike.IsHomogeneous ℳ (F c)) (i : ι) :
    IsClosed (ℳ i : Set M) := by
  have hcont : Continuous (homogeneousComponent ℳ i) :=
    hF.continuous_of_forall_mem hF (homogeneousComponent ℳ i).toAddMonoidHom fun c x hx ↦ by
      simpa using hhom c i hx
  have hset : (ℳ i : Set M) = {x | homogeneousComponent ℳ i x = x} :=
    Set.ext fun _ ↦ mem_iff_homogeneousComponent_apply_eq ℳ
  rw [hset]
  exact isClosed_eq hcont continuous_id

/-- **Infinite sums do not lower energy.** An infinite sum of elements of energy at least `c` has
energy at least `c`, since `F c` is closed. -/
theorem tsum_mem {ι : Type*} {f : ι → M} {c : ℝ} (hf : ∀ i, f i ∈ F c) : ∑' i, f i ∈ F c :=
  _root_.tsum_mem (hF.isClosed c) hf

/-- If the energy of term `n` is at least `c + n * ε` with `ε ≥ 0`, the error after
summing the first `T` terms has energy at least `c + T * ε`. -/
theorem sub_sum_mem_of_hasSum {f : ℕ → M} {x : M} {c ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ n : ℕ, f n ∈ F (c + n * ε)) (hs : HasSum f x) (T : ℕ) :
    x - ∑ n ∈ Finset.range T, f n ∈ F (c + T * ε) := by
  refine ((hasSum_nat_add_iff' T).2 hs).mem (hF.isClosed _) fun n ↦ hF.antitone ?_ (hf (n + T))
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_add_left T n)) hε) _

section CutoffInvariance

variable {X : Type*} [TopologicalSpace X]

/-- **Limits along the pieces of a neighbourhood agreeing up to sign give agreement up to sign
below every cutoff.** Let `x` be a parameter near which the points of `S` lie in finitely many
pieces `P j`, along each of which `f` tends to a limit `v j`, and suppose any two of these limits
agree up to sign. Then for every cutoff `c`, the values of `f` at the points of `S` in some
neighbourhood of `x` agree up to sign modulo `F c`.

At a regular parameter there is one piece, the limit being the value there. At an event the
pieces are the regular parameters on either side of it, and the limits on the two sides are
related by the event identity. -/
theorem exists_mem_nhds_forall_sub_mem_or_add_mem {S : Set X} {f : X → M} {x : X} {n : ℕ}
    {P : Fin n → Set X} {v : Fin n → M} (hP : ∀ᶠ y in 𝓝 x, y ∈ S → ∃ j, y ∈ P j)
    (hv : ∀ j, Tendsto f (𝓝[P j] x) (𝓝 (v j))) (hsign : ∀ j k, v j = v k ∨ v j = -v k)
    (c : ℝ) : ∃ W ∈ 𝓝 x, ∀ y ∈ S ∩ W, ∀ z ∈ S ∩ W, f y - f z ∈ F c ∨ f y + f z ∈ F c := by
  -- Near `x`, along each piece, `f` is within `F c` of its limit there.
  have hW (j : Fin n) : ∃ W ∈ 𝓝 x, W ∩ P j ⊆ {y | f y - v j ∈ F c} :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hF.tendsto_nhds_zero_iff.1 (tendsto_sub_nhds_zero_iff.2 (hv j)) c)
  choose W hWx hW using hW
  refine ⟨(⋂ j, W j) ∩ {y | y ∈ S → ∃ j, y ∈ P j}, inter_mem (iInter_mem.2 hWx) hP, ?_⟩
  rintro y ⟨hyS, hyW, hyP⟩ z ⟨hzS, hzW, hzP⟩
  obtain ⟨j, hj⟩ := hyP hyS
  obtain ⟨k, hk⟩ := hzP hzS
  have hy : f y - v j ∈ F c := hW j ⟨Set.mem_iInter.1 hyW j, hj⟩
  have hz : f z - v k ∈ F c := hW k ⟨Set.mem_iInter.1 hzW k, hk⟩
  rcases hsign j k with hjk | hjk
  · exact Or.inl (by simpa [hjk] using sub_mem hy hz)
  · exact Or.inr (by convert add_mem hy hz using 1; rw [hjk]; abel)

/-- **Invariance up to sign from the limits at every parameter.** Let `S` be a dense set of
parameters in a preconnected space `X` and `f : X → M` a map into a `T₁` group with an energy
filtration. Suppose that near every parameter the points of `S` lie in finitely many pieces, along
each of which `f` has a limit, any two of these limits agreeing up to sign. Then `f b = ± f a` for
all `a, b ∈ S`.

This is the invariance of a quantity defined at the regular parameters of a generic family, read
off from its continuity between events and the identities relating its limits on the two sides of
each event, on the whole parameter space at once
(`TauCeti.IsEnergyFiltration.exists_mem_nhds_forall_sub_mem_or_add_mem`,
`TauCeti.eq_or_eq_neg_of_forall_exists_mem_nhds`). The events may accumulate: no induction over
them, and no completeness of `M`, is used. -/
theorem eq_or_eq_neg_of_tendsto_nhdsWithin [T1Space M] [PreconnectedSpace X] {S : Set X}
    (hS : Dense S) {f : X → M}
    (h : ∀ x, ∃ (n : ℕ) (P : Fin n → Set X) (v : Fin n → M),
      (∀ᶠ y in 𝓝 x, y ∈ S → ∃ j, y ∈ P j) ∧ (∀ j, Tendsto f (𝓝[P j] x) (𝓝 (v j))) ∧
        ∀ j k, v j = v k ∨ v j = -v k)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : f b = f a ∨ f b = -f a :=
  eq_or_eq_neg_of_forall_exists_mem_nhds F hF.antitone hF.iInf_eq_bot hS
    (fun c x ↦
      let ⟨_, _, _, hP, hv, hsign⟩ := h x
      hF.exists_mem_nhds_forall_sub_mem_or_add_mem hP hv hsign c) ha hb

end CutoffInvariance

end IsEnergyFiltration

/-- **Scalar multiplication is continuous for a filtration by submodules.** If an energy
filtration of a module consists of submodules, multiplication by each fixed scalar is continuous,
as it sends each member of the filtration into itself. -/
theorem IsEnergyFiltration.continuousConstSMul [IsTopologicalAddGroup M] {R : Type*} [Ring R]
    [Module R M] {F : ℝ → Submodule R M} (hF : IsEnergyFiltration fun c ↦ (F c).toAddSubgroup) :
    ContinuousConstSMul R M where
  continuous_const_smul r := hF.continuous_of_forall_mem hF (DistribSMul.toAddMonoidHom M r)
    fun c _ hx ↦ (F c).smul_mem r hx

end TopologicalSpace

namespace IsEnergyFiltration

variable [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M] {F : ℝ → AddSubgroup M}

/-- **Convergence by energy.** On a complete group with an energy filtration, a family whose
energies tend to infinity along the cofinite filter is unconditionally summable. -/
theorem summable_of_mem (hF : IsEnergyFiltration F) {ι : Type*} {f : ι → M} {e : ι → ℝ}
    (hf : ∀ i, f i ∈ F (e i)) (he : Tendsto e cofinite atTop) : Summable f :=
  have := hF.nonarchimedeanAddGroup
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (hF.tendsto_nhds_zero_of_mem hf he)

/-- On a complete group, a positive linear lower bound on energy growth gives summability. -/
theorem summable_of_mem_add_nat_mul (hF : IsEnergyFiltration F) {f : ℕ → M} {c ε : ℝ}
    (hε : 0 < ε) (hf : ∀ n : ℕ, f n ∈ F (c + n * ε)) : Summable f := by
  refine hF.summable_of_mem hf ?_
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_atTop_add_const_left _ c
    (Tendsto.atTop_mul_const hε tendsto_natCast_atTop_atTop)

end IsEnergyFiltration

end TauCeti
