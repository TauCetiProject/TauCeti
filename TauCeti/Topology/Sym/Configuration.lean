/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.Topology.Sym.Incidence
import Mathlib.Topology.Homotopy.Lifting

/-!
# Ordered configurations as a principal covering of unordered ones

For a Hausdorff space `α`, the tuples `(z₁, …, zₙ)` of pairwise distinct points of `α` form the
*ordered configuration space* `PConf_n(α)`, the open subset `TauCeti.injectiveTupleOpens α n` of
`αⁿ`. The unordered tuples without repeated points form the *unordered configuration space*
`Conf_n(α)`, the open subset `TauCeti.nodupSymOpens α n` of the symmetric power `Sym α n`.

The symmetric group acts on `PConf_n(α)` on the left by relabelling the points,
`(σ • z) i = z (σ⁻¹ i)`, so that `σ • (τ • z) = (σ * τ) • z`; each permutation acts by a
homeomorphism (`Homeomorph.smul`). Forgetting the order of the points,
`TauCeti.ofFnNodup : PConf_n(α) → Conf_n(α)`, is the quotient map of this action, and it is a
covering map. The points of a configuration `z` have pairwise disjoint open neighbourhoods `Vᵢ`,
and a nontrivial permutation moves every configuration with its `i`-th point in `Vᵢ` for all `i`
out of that set of configurations. In particular `Conf_n(α)` carries the quotient topology of
`PConf_n(α)` by the symmetric group, and the action is free and simply transitive on each fibre
(`IsQuotientCoveringMap.isCancelSMul`, `IsQuotientCoveringMap.fiberEquivGroup`).

## Main declarations

* `TauCeti.instMulActionPermInjectiveTupleOpens`: the left action of the symmetric group on the
  tuples of distinct points, with `TauCeti.coe_smul_injectiveTupleOpens` computing it.
* `TauCeti.instContinuousConstSMulPermInjectiveTupleOpens`: each permutation acts continuously.
* `TauCeti.ofFnNodup_smul`: forgetting the order is invariant under the action.
* `TauCeti.ofFnNodup_eq_ofFnNodup_iff_mem_orbit`: its fibres are exactly the orbits.
* `TauCeti.isQuotientCoveringMap_ofFnNodup`: it is the quotient covering map of the action.
* `TauCeti.isCoveringMap_ofFnNodup`: it is a covering map.
* `Sym.exists_continuous_eq_ofFn`: over a simply connected space, a continuous family of unordered
  tuples without repeated points has a continuous ordering.

## References

* E. Fadell, L. Neuwirth, *Configuration spaces*, Math. Scand. **10** (1962), 111–118.
* J. S. Ellenberg, A. Venkatesh, C. Westerland, *Homological stability for Hurwitz spaces and the
  Cohen–Lenstra conjecture over function fields*, Ann. of Math. **183** (2016), 729–786, §2.1.
-/

public section

open Function Set Topology

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [T2Space α] {n : ℕ}

/-- The symmetric group acts on the left on tuples of distinct points by relabelling them:
point `i` of `σ • z` is point `σ⁻¹ i` of `z`. -/
instance instMulActionPermInjectiveTupleOpens :
    MulAction (Equiv.Perm (Fin n)) (injectiveTupleOpens α n) where
  smul σ z := ⟨(z : Fin n → α) ∘ ⇑σ⁻¹,
    mem_injectiveTupleOpens.2 ((mem_injectiveTupleOpens.1 z.property).comp σ⁻¹.injective)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Relabelling a tuple of distinct points by `σ` precomposes it with `σ⁻¹`. -/
@[simp]
theorem coe_smul_injectiveTupleOpens (σ : Equiv.Perm (Fin n)) (z : injectiveTupleOpens α n) :
    ((σ • z : injectiveTupleOpens α n) : Fin n → α) = (z : Fin n → α) ∘ ⇑σ⁻¹ :=
  (rfl)

/-- Relabelling the points by a fixed permutation is continuous on the tuples of distinct
points. -/
instance instContinuousConstSMulPermInjectiveTupleOpens :
    ContinuousConstSMul (Equiv.Perm (Fin n)) (injectiveTupleOpens α n) where
  continuous_const_smul σ := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (σ⁻¹ i)).comp continuous_subtypeVal

/-- Forgetting the order of the points is invariant under relabelling them. -/
@[simp]
theorem ofFnNodup_smul (σ : Equiv.Perm (Fin n)) (z : injectiveTupleOpens α n) :
    ofFnNodup (σ • z) = ofFnNodup z :=
  Subtype.ext <| by simp [Sym.ofFn_comp_perm]

/-- Two tuples of distinct points have the same underlying unordered tuple exactly when one is a
relabelling of the other. -/
theorem ofFnNodup_eq_ofFnNodup_iff_mem_orbit {z w : injectiveTupleOpens α n} :
    ofFnNodup z = ofFnNodup w ↔ z ∈ MulAction.orbit (Equiv.Perm (Fin n)) w := by
  refine ⟨fun h => ?_, fun ⟨σ, hσ⟩ => hσ ▸ ofFnNodup_smul σ w⟩
  obtain ⟨σ, hσ⟩ := ofFnNodup_eq_ofFnNodup_iff.1 h
  exact ⟨σ, Subtype.ext <| funext fun i => by simp [← hσ]⟩

/-- Every tuple of distinct points has a neighbourhood which each nontrivial relabelling moves off
itself: the tuples whose `i`-th point lies in `V (z i)`, for pairwise disjoint neighbourhoods
`V (z i)` of the points of `z`. -/
private theorem exists_mem_nhds_smul_inter_nonempty_eq_one (z : injectiveTupleOpens α n) :
    ∃ U ∈ 𝓝 z, ∀ σ : Equiv.Perm (Fin n), ((σ • ·) '' U ∩ U).Nonempty → σ = 1 := by
  have hz : Injective (z : Fin n → α) := mem_injectiveTupleOpens.1 z.property
  obtain ⟨V, hV, hdisj⟩ := (finite_range (z : Fin n → α)).t2_separation
  refine ⟨Subtype.val ⁻¹' univ.pi fun i => V ((z : Fin n → α) i), ?_, ?_⟩
  · exact continuous_subtypeVal.continuousAt.preimage_mem_nhds
      ((isOpen_set_pi finite_univ fun i _ => (hV _).2).mem_nhds fun i _ => (hV _).1)
  rintro σ ⟨_, ⟨w, hw, rfl⟩, hσw⟩
  refine Equiv.ext fun i => by_contra fun h => ?_
  -- the point `w i` lies both in `V (z i)` and, as point `σ i` of `σ • w`, in `V (z (σ i))`
  have h₁ : (w : Fin n → α) i ∈ V ((z : Fin n → α) (σ i)) := by
    simpa using hσw (σ i) (mem_univ _)
  exact disjoint_left.1 (hdisj (mem_range_self _) (mem_range_self _) (hz.ne h)) h₁
    (hw i (mem_univ _))

/-- **Ordered configurations are a principal covering of unordered ones.** In a Hausdorff space,
forgetting the order of `n` distinct points is the quotient map of the relabelling action of the
symmetric group, whose fibres are the orbits, and every tuple has a neighbourhood which each
nontrivial relabelling moves off itself. -/
theorem isQuotientCoveringMap_ofFnNodup :
    IsQuotientCoveringMap (ofFnNodup : injectiveTupleOpens α n → nodupSymOpens α n)
      (Equiv.Perm (Fin n)) where
  toIsQuotientMap := by
    -- read in the ambient spaces, `ofFnNodup` is the open quotient map `Sym.ofFn`
    have h : Subtype.val ∘ ofFnNodup (α := α) (n := n) = Sym.ofFn ∘ Subtype.val :=
      funext coe_ofFnNodup
    refine IsOpenQuotientMap.isQuotientMap ⟨surjective_ofFnNodup, ?_, ?_⟩
    · exact continuous_induced_rng.2 (h ▸ Sym.continuous_ofFn.comp continuous_subtypeVal)
    · refine (nodupSymOpens α n).isOpen.isOpenEmbedding_subtypeVal.isOpenMap_iff.2 ?_
      exact h ▸ Sym.isOpenMap_ofFn.comp (injectiveTupleOpens α n).isOpen.isOpenMap_subtypeVal
  toContinuousConstSMul := inferInstance
  apply_eq_iff_mem_orbit := ofFnNodup_eq_ofFnNodup_iff_mem_orbit
  disjoint := exists_mem_nhds_smul_inter_nonempty_eq_one

/-- **Ordered configurations cover unordered ones.** In a Hausdorff space, forgetting the order of
`n` distinct points is a covering map from the tuples of distinct points to the unordered tuples
without repeated points. -/
theorem isCoveringMap_ofFnNodup :
    IsCoveringMap (ofFnNodup : injectiveTupleOpens α n → nodupSymOpens α n) :=
  isQuotientCoveringMap_ofFnNodup.isCoveringMap

/-- **Ordering the points of a family of unordered tuples.** A continuous family of unordered tuples
without repeated points, over a simply connected and locally path-connected space, is given by a
continuous family of ordered tuples. -/
theorem _root_.Sym.exists_continuous_eq_ofFn {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {v : A → Sym α n} (hv : Continuous v)
    (hnd : ∀ a, (v a : Multiset α).Nodup) :
    ∃ p : A → Fin n → α, Continuous p ∧ ∀ a, v a = Sym.ofFn (p a) := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  let f : C(A, nodupSymOpens α n) := ⟨fun a => ⟨v a, mem_nodupSymOpens.2 (hnd a)⟩, hv.subtype_mk _⟩
  obtain ⟨e₀, he₀⟩ := surjective_ofFnNodup (f a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_ofFnNodup.existsUnique_continuousMap_lifts f a₀ e₀ he₀
  exact ⟨fun a => F a, continuous_subtypeVal.comp F.continuous, fun a =>
    (congrArg Subtype.val (congrFun hF a)).symm.trans (coe_ofFnNodup _)⟩

end TauCeti
