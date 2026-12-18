/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.GroupAction.Covering

/-!
# A local box for a group action

Choose a compact set of representatives at a base point and a closed
identity neighborhood. In this box a sufficiently small displacement
is unique. If all the powers of a displacement stay in the neighborhood,
the displacement is trivial.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Lemma 9.2.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]

/-- Local injectivity and a bound that excludes nontrivial powers. -/
structure LocalBox (G X : Type*) [Group G] [TopologicalSpace G] [MulAction G X] where
  /-- The center of the box. -/
  center : X
  /-- Group representatives for the closed box. -/
  K : Set G
  /-- The set of representatives is compact. -/
  isCompact_K : IsCompact K
  /-- The range of small displacements. -/
  U : Set G
  /-- This range contains an identity neighborhood. -/
  U_mem_nhds : U ∈ 𝓝 1
  /-- Limits of small displacements stay in range. -/
  isClosed_U : IsClosed U
  /-- Ratios of representatives stay in range. -/
  div_mem : ∀ p ∈ K, ∀ q ∈ K, q / p ∈ U
  /-- A small displacement between two points has only one value. -/
  eq_div_of_smul_eq : ∀ p ∈ K, ∀ q ∈ K, ∀ g ∈ U, g • (p • center) = q • center → g = q / p
  /-- Only the identity has all positive powers in range. -/
  eq_one_of_forall_pow_mem : ∀ g : G, (∀ n : ℕ, g ^ n ∈ U) → g = 1

namespace LocalBox

variable (L : LocalBox G X)

/-- The closed box in the space. -/
def domain : Set X := (fun g : G ↦ g • L.center) '' L.K

@[simp] theorem mem_domain {x : X} : x ∈ L.domain ↔ ∃ g ∈ L.K, g • L.center = x :=
  Iff.rfl

theorem isCompact_domain [TopologicalSpace X] [ContinuousSMul G X] : IsCompact L.domain :=
  L.isCompact_K.image (continuous_id.smul continuous_const)

/-- The local representative, with default value one outside the box. -/
noncomputable def lift (x : X) : G := by
  classical
  exact if hx : x ∈ L.domain then Classical.choose hx else 1

theorem lift_spec {x : X} (hx : x ∈ L.domain) :
    L.lift x ∈ L.K ∧ L.lift x • L.center = x := by
  rw [lift, dite_eq_left hx]
  exact Classical.choose_spec hx

theorem lift_eq_one_of_notMem {x : X} (h : x ∉ L.domain) : L.lift x = 1 := by
  rw [lift, dite_eq_right h]

theorem lift_smul {p : G} (hp : p ∈ L.K) : L.lift (p • L.center) = p := by
  obtain ⟨h, he⟩ := L.lift_spec (show p • L.center ∈ L.domain from ⟨p, hp, rfl⟩)
  have h1 := L.eq_div_of_smul_eq p hp _ h 1 (mem_of_mem_nhds L.U_mem_nhds)
    ((one_smul G _).trans he.symm)
  exact div_eq_one.mp h1.symm

theorem div_lift_mem {x y : X} (hx : x ∈ L.domain) (hy : y ∈ L.domain) :
    L.lift y / L.lift x ∈ L.U :=
  L.div_mem _ (L.lift_spec hx).1 _ (L.lift_spec hy).1

theorem div_lift_smul {x y : X} (hx : x ∈ L.domain) (hy : y ∈ L.domain) :
    (L.lift y / L.lift x) • x = y := by
  have he := (L.lift_spec hx).2
  rw [div_eq_mul_inv, mul_smul, inv_smul_eq_iff.mpr he.symm, (L.lift_spec hy).2]

theorem eq_div_lift {x y : X} (hx : x ∈ L.domain) (hy : y ∈ L.domain)
    {g : G} (hg : g ∈ L.U) (he : g • x = y) :
    g = L.lift y / L.lift x := by
  apply L.eq_div_of_smul_eq _ (L.lift_spec hx).1 _ (L.lift_spec hy).1 g hg
  rw [(L.lift_spec hx).2, (L.lift_spec hy).2, he]

/-- A small displacement that preserves a nonempty part of this box
in the forward direction is trivial. -/
theorem eq_one_of_mapsTo {s : Set X} (hs : s ⊆ L.domain) (hne : s.Nonempty)
    {c : G} (hc : c ∈ L.U) (hm : MapsTo (c • ·) s s) : c = 1 := by
  obtain ⟨x, hx⟩ := hne
  have hn (n : ℕ) : c ^ n • x ∈ s := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', mul_smul]; exact hm ih
  have he (n : ℕ) : c ^ n = L.lift (c ^ n • x) / L.lift x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul]
      have he := L.eq_div_lift (hs (hn n)) (hs (hm (hn n))) hc rfl
      conv_lhs => rw [ih]
      exact (congrArg (· * (L.lift (c ^ n • x) / L.lift x)) he).trans (div_mul_div_cancel _ _ _)
  apply L.eq_one_of_forall_pow_mem
  intro n
  rw [he n]
  exact L.div_lift_mem (hs hx) (hs (hn n))

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Suppose the stabilizer of `z` is discrete and only the identity has all its powers in
the identity neighborhood `O`. Then some local box centered at `z` has `K ∈ 𝓝 1` and `U ⊆ O`. -/
theorem exists_of_discrete (z : X) [DiscreteTopology (MulAction.stabilizer G z)]
    {O : Set G} (hO : O ∈ 𝓝 1) (hnss : ∀ g : G, (∀ n : ℕ, g ^ n ∈ O) → g = 1) :
    ∃ L : LocalBox G X, L.center = z ∧ L.K ∈ 𝓝 1 ∧ L.U ⊆ O := by
  obtain ⟨V, hv, hi⟩ := isLocallyInjective_iff_nhds.mp
    (isLocallyInjective_smul_const (y := z)) (1 : G)
  obtain ⟨A, ha, hmul⟩ := exists_nhds_one_split hv
  obtain ⟨U, hU, hcl, hu⟩ := exists_mem_nhds_isClosed_subset (inter_mem hO ha)
  have hdiv : {p : G × G | p.2 / p.1 ∈ U} ∈ 𝓝 ((1 : G), (1 : G)) :=
    (continuous_snd.div' continuous_fst).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨P, hP, Q, hQ, hdiv'⟩ := mem_nhds_prod_iff.mp hdiv
  obtain ⟨K, hK, hK1, hk⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem (inter_mem ha hv) (inter_mem hP hQ)))
  have hk' : K ⊆ (A ∩ V) ∩ (P ∩ Q) := hk.trans interior_subset
  refine ⟨⟨z, K, hK, U, hU, hcl, ?_, ?_, ?_⟩, rfl,
    mem_interior_iff_mem_nhds.mp hK1, hu.trans inter_subset_left⟩
  · exact fun p hp q hq ↦ hdiv' (a := (p, q)) ⟨(hk' hp).2.1, (hk' hq).2.2⟩
  · intro p hp q hq g hg h
    rw [eq_div_iff_mul_eq']
    exact hi (hmul g (hu hg).2 p (hk' hp).1.1) (hk' hq).1.2 (by simpa only [mul_smul] using h)
  · exact fun g hg ↦ hnss g fun n ↦ (hu (hg n)).1

end LocalBox

end TauCeti
