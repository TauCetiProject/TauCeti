/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.Invariant.Profinite
public import TauCeti.Topology.Algebra.GroupAction.Inertia
public import TauCeti.Topology.Algebra.MulAction.Discrete
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Orbit.Card
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Decomposition groups and residue extensions for profinite actions

Let a compact totally disconnected group `G` act continuously on a commutative ring `S` with the
discrete topology, with invariant ring `R` (`Algebra.IsInvariant R S G`), and let `Q` be a prime
of `S` over `P = Q ∩ R`. This is the setting of Mathlib's
`Mathlib/RingTheory/Invariant/Profinite.lean`, which covers infinite Galois extensions such as
the action of an absolute Galois group on the integral closure of a Dedekind domain. That file
proves that the decomposition group `D_Q = MulAction.stabilizer G Q` surjects onto the
automorphisms of the residue extension (`Ideal.Quotient.stabilizerHom_surjective_of_profinite`),
and Mathlib's `Ideal.Quotient.ker_stabilizerHom` identifies the kernel with the inertia group
`I_Q`. This file adds the profinite forms of the remaining finite-group statements of
`Mathlib/RingTheory/Invariant/Basic.lean` and `Mathlib/RingTheory/Invariant/Galois.lean` about
the residue extension, and the topological facts that let the surjectivity theorem be applied to
`D_Q` and its closed subgroups.

The residue extension is in general infinite (for the integral closure of `ℤ` in an algebraic
closure of `ℚ` it is an algebraic closure of `𝔽_p` over `𝔽_p`), so Mathlib's finite-group proofs,
which bound degrees by `#G`, do not apply.
Normality is proved by reduction to the finite quotients of `G` by open normal subgroups: the
residue class of `b ∈ S` already comes from the residue extension of the invariants of an open
normal subgroup fixing `b`, which is normal by Mathlib's `Ideal.Quotient.normal`.

The closedness statements need no compactness: for a continuous action on a discrete ring, each
condition `g • x ∈ Q` or `g • x - x ∈ Q` cuts out a clopen subset of `G`. For inertia only
closedness of the subgroup matters, and Tau Ceti's `AddSubgroup.isClosed_inertia`
(`TauCeti/Topology/Algebra/GroupAction/Inertia.lean`) covers a closed additive subgroup of any
topological additive group.

## Main results

* `Ideal.isClosed_stabilizer`: the decomposition group of an ideal is closed, and hence compact
  when `G` is (an instance).
* `Ideal.isClosed_inertia`: the inertia group of an ideal is closed, and hence compact when `G` is
  (an instance).
* `Ideal.Quotient.stabilizerQuotientInertiaEquivOfProfinite`: `D_Q / I_Q ≃* Aut((S ⧸ Q)/(R ⧸ P))`.
* `Ideal.Quotient.normal_of_profinite`: for `Q` maximal, `S ⧸ Q` is a normal extension of `R ⧸ P`.
* `Ideal.Quotient.isGalois_of_profinite`: if moreover `R ⧸ P` is perfect, it is Galois, so that
  `D_Q / I_Q` is its Galois group.
* `Ideal.Quotient.mem_range_algebraMap_iff_stabilizerHom_fixed_of_profinite`: in a separable
  residue extension, the residue classes fixed by the decomposition group come from `R ⧸ P`.
* `TauCeti.Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq_of_compactSpace`: two ring
  maps from `S` to a domain that agree on `R` differ by the action of an element of `G`. This is the
  form for compact groups of `TauCeti.Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq`.

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter I, §9 (decomposition and inertia
  groups and the residue extension for finite Galois extensions) and Chapter II, §9 (their
  analogues for infinite Galois extensions of valued fields).
-/

public section

open MulAction Pointwise

/-! ### Closedness of decomposition and inertia groups -/

section Closed

variable {G : Type*} [Group G] [TopologicalSpace G]

variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S]

/-- **Decomposition groups are closed.** If `G` acts continuously on a semiring `S` with the
discrete topology, then the stabilizer of any ideal `Q` of `S` is closed in `G`. -/
theorem Ideal.isClosed_stabilizer [Semiring S] [MulSemiringAction G S] [ContinuousSMul G S]
    (Q : Ideal S) : IsClosed (stabilizer G Q : Set G) := by
  -- The coercion of ideals to sets is injective and equivariant at `Q`.
  have h := TauCeti.MulAction.stabilizer_eq_of_injective (G := G) (x := Q)
    (fun I : Ideal S ↦ (I : Set S)) SetLike.coe_injective fun g ↦ Set.ext fun y ↦ by
      rw [SetLike.mem_coe, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe]
  beta_reduce at h
  rw [← h]
  exact MulAction.isClosed_stabilizer_set (isClopen_discrete _)

instance Ideal.compactSpace_stabilizer [CompactSpace G] [Semiring S] [MulSemiringAction G S]
    [ContinuousSMul G S] (Q : Ideal S) : CompactSpace (stabilizer G Q) :=
  isCompact_iff_compactSpace.mp Q.isClosed_stabilizer.isCompact

/-- **Inertia groups of ideals are closed.** If `G` acts continuously on a ring `S` with the
discrete topology, then the inertia group of any ideal `Q` of `S` is closed in `G`. -/
theorem Ideal.isClosed_inertia [Ring S] [MulAction G S] [ContinuousSMul G S]
    (Q : Ideal S) : IsClosed (Q.inertia G : Set G) :=
  AddSubgroup.isClosed_inertia (isClosed_discrete _)

instance Ideal.compactSpace_inertia [CompactSpace G] [Ring S] [MulAction G S]
    [ContinuousSMul G S] (Q : Ideal S) : CompactSpace (Q.inertia G) :=
  isCompact_iff_compactSpace.mp Q.isClosed_inertia.isCompact

end Closed

/-! ### The residue extension -/

section Residue

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (G : Type*) [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
  [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  [TopologicalSpace S] [DiscreteTopology S] [ContinuousSMul G S] [Algebra.IsInvariant R S G]
  (P : Ideal R) (Q : Ideal S) [Q.LiesOver P]

/-- **The decomposition group modulo inertia is the residue automorphism group**, for a profinite
group: `D_Q / I_Q ≃* Aut((S ⧸ Q)/(R ⧸ P))`. This is the profinite form of Mathlib's
`Ideal.Quotient.stabilizerQuotientInertiaEquiv`; no finiteness of the residue extension is
assumed. -/
noncomputable def Ideal.Quotient.stabilizerQuotientInertiaEquivOfProfinite [Q.IsPrime] :
    stabilizer G Q ⧸ Q.inertia (stabilizer G Q) ≃* ((S ⧸ Q) ≃ₐ[R ⧸ P] (S ⧸ Q)) :=
  QuotientGroup.liftEquiv (N := Q.inertia (stabilizer G Q))
    (stabilizerHom_surjective_of_profinite P Q) (ker_stabilizerHom Q P G).symm

@[simp]
theorem Ideal.Quotient.stabilizerQuotientInertiaEquivOfProfinite_mk [Q.IsPrime]
    (g : stabilizer G Q) :
    stabilizerQuotientInertiaEquivOfProfinite G P Q g = stabilizerHom Q P G g := by
  rw [stabilizerQuotientInertiaEquivOfProfinite, QuotientGroup.liftEquiv_coe]

include G in
attribute [local instance] Ideal.Quotient.field Subgroup.finiteIndex_of_finite_quotient in
/-- **The residue extension of a profinite action is normal.** For `Q` maximal over `P` (which is
then maximal as well), `S ⧸ Q` is a normal extension of `R ⧸ P`. This is the profinite form of
Mathlib's `Ideal.Quotient.normal`; the extension need not be finite. -/
theorem Ideal.Quotient.normal_of_profinite [P.IsMaximal] [Q.IsMaximal] :
    Normal (R ⧸ P) (S ⧸ Q) := by
  have := Algebra.IsInvariant.isIntegral_of_profinite (A := R) (B := S) (G := G)
  have : Algebra.IsAlgebraic (R ⧸ P) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  refine { this with splits' := fun x ↦ ?_ }
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (stabilizer_isOpen G b) (one_mem _)
  let S' := FixedPoints.subalgebra R S N.toOpenSubgroup.toSubgroup
  let Q' : Ideal S' := Q.under S'
  have : Q'.LiesOver P := ⟨by rw [Ideal.under_under, ← Ideal.LiesOver.over (P := Q) (p := P)]⟩
  have : Q'.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) Q'
    (by rw [← Ideal.LiesOver.over (P := Q') (p := P)]; infer_instance)
  have hn : Normal (R ⧸ P) (S' ⧸ Q') := normal (G ⧸ N.toOpenSubgroup.toSubgroup) P Q'
  let f : (S' ⧸ Q') →ₐ[R ⧸ P] S ⧸ Q :=
    { toRingHom := Ideal.quotientMap _ (algebraMap S' S) le_rfl
      commutes' r := by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        rw [Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.Quotient.algebraMap_mk_of_liesOver]
        exact Ideal.quotientMap_mk }
  have hx : Ideal.Quotient.mk Q b = f (Ideal.Quotient.mk Q' ⟨b, fun g ↦ hN g.property⟩) := by
    simp [f]
  rw [hx, minpoly.algHom_eq f f.injective]
  simpa [Polynomial.map_map] using (hn.splits _).map f.toRingHom

include G in
attribute [local instance] Ideal.Quotient.field in
/-- **The residue extension of a profinite action over a perfect residue field is Galois.** For
`Q` maximal over `P` with `R ⧸ P` perfect (for instance finite), `S ⧸ Q` is a Galois extension of
`R ⧸ P`, so `Ideal.Quotient.stabilizerQuotientInertiaEquivOfProfinite` identifies `D_Q / I_Q` with
its Galois group. -/
theorem Ideal.Quotient.isGalois_of_profinite [P.IsMaximal] [Q.IsMaximal] [PerfectField (R ⧸ P)] :
    IsGalois (R ⧸ P) (S ⧸ Q) :=
  have := normal_of_profinite G P Q
  have : Algebra.IsAlgebraic (R ⧸ P) (S ⧸ Q) := Normal.toIsAlgebraic
  IsGalois.mk

attribute [local instance] Ideal.Quotient.field in
/-- For a separable residue extension of a profinite action, the residue classes fixed by the
decomposition group are exactly those in the image of the base residue field. -/
theorem Ideal.Quotient.mem_range_algebraMap_iff_stabilizerHom_fixed_of_profinite
    [P.IsMaximal] [Q.IsMaximal] [Algebra.IsSeparable (R ⧸ P) (S ⧸ Q)] (x : S ⧸ Q) :
    x ∈ Set.range (algebraMap (R ⧸ P) (S ⧸ Q)) ↔
      ∀ g : stabilizer G Q, stabilizerHom Q P G g x = x := by
  have : Normal (R ⧸ P) (S ⧸ Q) := normal_of_profinite G P Q
  have : IsGalois (R ⧸ P) (S ⧸ Q) := IsGalois.mk
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  exact (stabilizerHom_surjective_of_profinite (G := G) P Q).forall

end Residue

/-! ### Ring maps with the same restriction to the invariants -/

namespace TauCeti.Algebra.IsInvariant

variable (A : Type*) {B : Type*} (G : Type*) {K : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [CommRing K] [IsDomain K] [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
  [Algebra.IsInvariant A B G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace B]
  [DiscreteTopology B] [ContinuousSMul G B]

/-- **Ring maps with the same restriction to the invariants are conjugate, for a compact group.**
Let a compact group `G`, for instance a profinite one, act continuously on `B` with the discrete
topology, with invariants `A`. Two ring maps from `B` to a domain that agree on `A` differ by the
action of an element of `G`. -/
theorem exists_comp_eq_of_comp_algebraMap_eq_of_compactSpace (f₁ f₂ : B →+* K)
    (h : f₁.comp (algebraMap A B) = f₂.comp (algebraMap A B)) :
    ∃ g : G, f₁.comp (MulSemiringAction.toRingHom G B g) = f₂ := by
  -- For each normal subgroup `N` of finite index the elements of `G` carrying `f₁` to `f₂` on the
  -- invariants of `N` form a nonempty closed set `X N`, by the case of the finite group `G ⧸ N`,
  -- and these sets are directed. Every `b : B` is invariant under some such `N`.
  let ι := {N : Subgroup G // N.Normal ∧ N.FiniteIndex}
  let X (N : ι) : Set G := {g | ∀ b ∈ FixedPoints.subalgebra A B N.val, f₁ (g • b) = f₂ b}
  have hanti {N N' : Subgroup G} (hN : N ≤ N') {b : B} (hb : b ∈ FixedPoints.subalgebra A B N') :
      b ∈ FixedPoints.subalgebra A B N :=
    FixedPoints.mem_subalgebra.mpr <| MulAction.mem_fixedPoints.mp <|
      fixedPoints_subgroup_antitone G B hN <|
        MulAction.mem_fixedPoints.mpr <| FixedPoints.mem_subalgebra.mp hb
  have : Nonempty ι := ⟨⊤, inferInstance, inferInstance⟩
  have hX : (⋂ N, X N).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed X
      (fun ⟨N, _, _⟩ ⟨N', _, _⟩ ↦ ⟨⟨N ⊓ N', inferInstance, inferInstance⟩,
        fun g hg b hb ↦ hg b (hanti inf_le_left hb),
        fun g hg b hb ↦ hg b (hanti inf_le_right hb)⟩) (fun ⟨N, _, _⟩ ↦ ?_)
      (fun N ↦ IsClosed.isCompact ?_) fun N ↦ ?_
    · obtain ⟨g, hg⟩ := exists_comp_eq_of_comp_algebraMap_eq A (G ⧸ N)
        (f₁.comp (algebraMap (FixedPoints.subalgebra A B N) B))
        (f₂.comp (algebraMap (FixedPoints.subalgebra A B N) B))
        (by rw [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, h])
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      -- the class of `g` acts on the invariants of `N` by the action of `g`, by definition
      exact ⟨g, fun b hb ↦ congr($hg ⟨b, hb⟩)⟩
    all_goals
      simp only [X, Set.ofPred_forall]
      exact isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
        (isClosed_discrete {x | f₁ x = f₂ b}).preimage (continuous_id.smul continuous_const)
  obtain ⟨g, hg⟩ := hX
  refine ⟨g, RingHom.ext fun b ↦ ?_⟩
  -- the orbit of `b` is compact and discrete, so its stabilizer has finite index
  have : Finite (MulAction.orbit G b) :=
    (continuous_id.smul continuous_const).isCompact_orbit.finite_of_discrete
  refine Set.mem_iInter.mp hg ⟨(MulAction.stabilizer G b).normalCore, inferInstance, inferInstance⟩
    b (hanti (Subgroup.normalCore_le _) ?_)
  rw [FixedPoints.mem_subalgebra]
  exact fun n ↦ MulAction.mem_stabilizer_iff.mp n.property

end TauCeti.Algebra.IsInvariant
