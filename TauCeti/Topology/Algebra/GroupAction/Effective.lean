/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Homeomorph.Quotient
public import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# The coarse space of the faithful quotient action

Dividing by the kernel of a permutation action preserves the actual orbit quotient with its
quotient topology. This needs no continuity assumption: the two orbit relations coincide.
If the original group acts by continuous maps, so does the quotient group. If every orbit map
`g ↦ g • x` is continuous and points are closed, the kernel of the action is a closed subgroup
(`TauCeti.isClosed_ker_toPermHom`), so that for a topological group the faithful quotient is the
quotient by a closed normal subgroup. If the original action is proper, so is the action of the
faithful quotient (`TauCeti.instProperSMulQuotientKerToPermHom`).

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Chapter 1.
-/

public section

namespace TauCeti

open _root_.MulAction

variable (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X]

/-- A faithful quotient of an action by continuous maps still acts by continuous maps. -/
instance instContinuousConstSMulQuotientKerToPermHom [ContinuousConstSMul G X] :
    ContinuousConstSMul (G ⧸ (toPermHom G X).ker) X where
  continuous_const_smul q := QuotientGroup.induction_on q fun g ↦ by
    simpa only [quotientKerToPermHom_mk_smul] using (continuous_const_smul g : Continuous (g • ·))

/-- **The kernel of an action is closed** when every orbit map `g ↦ g • x` is continuous and points
are closed: it is the intersection of the stabilizers of all points. -/
theorem isClosed_ker_toPermHom [TopologicalSpace G] [T1Space X]
    (h : ∀ x : X, Continuous fun g : G ↦ g • x) : IsClosed ((toPermHom G X).ker : Set G) := by
  rw [ker_toPermHom_eq_iInf_stabilizer, Subgroup.coe_iInf]
  exact isClosed_iInter fun x ↦ isClosed_stabilizer (h x)

/-- **The faithful quotient of a proper action is proper.** The map
`(q, x) ↦ (q • x, x)` on `(G ⧸ K) × X`, for the kernel `K` of the action, composed with the open
quotient map `G × X → (G ⧸ K) × X` is the proper map `(g, x) ↦ (g • x, x)`. -/
instance instProperSMulQuotientKerToPermHom [TopologicalSpace G] [SeparatelyContinuousMul G]
    [ProperSMul G X] : ProperSMul (G ⧸ (toPermHom G X).ker) X where
  isProperMap_smul_pair := by
    have hq : IsOpenQuotientMap
        (Prod.map (QuotientGroup.mk : G → G ⧸ (toPermHom G X).ker) (id : X → X)) :=
      QuotientGroup.isOpenQuotientMap_mk.prodMap .id
    -- On representatives the action of a coset is that of its representative.
    have hcomp : (fun p : (G ⧸ (toPermHom G X).ker) × X ↦ (p.1 • p.2, p.2)) ∘
        Prod.map QuotientGroup.mk id = fun p : G × X ↦ (p.1 • p.2, p.2) :=
      funext fun p ↦ by simp
    have hG := ProperSMul.isProperMap_smul_pair (G := G) (X := X)
    rw [← hcomp] at hG
    exact isProperMap_of_comp_of_surj hq.continuous (hq.continuous_comp_iff.1 hG.continuous) hG
      hq.surjective

/-- Effective reduction of a connected finite smooth action chart preserves its coarse topology.
More generally, every action has the same orbit topology as its faithful quotient. -/
def effectiveOrbitHomeomorph :
    orbitRel.Quotient G X ≃ₜ orbitRel.Quotient (G ⧸ (toPermHom G X).ker) X :=
  Homeomorph.Quotient.congrRight fun x y ↦ (orbitRel_quotientKerToPermHom_iff G X x y).symm

@[simp]
theorem effectiveOrbitHomeomorph_mk (x : X) :
    effectiveOrbitHomeomorph G X (Quotient.mk _ x) = Quotient.mk _ x := (rfl)

@[simp]
theorem effectiveOrbitHomeomorph_symm_mk (x : X) :
    (effectiveOrbitHomeomorph G X).symm (Quotient.mk _ x) = Quotient.mk _ x := (rfl)

@[simp]
theorem effectiveOrbitHomeomorph_toEquiv :
    (effectiveOrbitHomeomorph G X).toEquiv = effectiveOrbitEquiv G X := by
  apply Equiv.ext
  intro q
  induction q using Quotient.inductionOn with
  | h x => exact (effectiveOrbitEquiv_mk G X x).symm

end TauCeti
