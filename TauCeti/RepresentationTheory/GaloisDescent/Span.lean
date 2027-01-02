/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.RepresentationTheory.Invariants
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Algebra.GroupAction.QuotientAddGroup
import TauCeti.RepresentationTheory.GaloisDescent.FiniteIndex

/-!
# Invariant vectors span a semilinear representation

Let a finite group `G` act faithfully on a field `L` by ring automorphisms, for instance the
automorphism group of `L` over a commutative ring `k` when that group is finite. Every
semilinear representation of `G` on an `L`-vector space is spanned over `L` by its invariant
vectors. No finite-dimensionality of the vector space is required. This is the surjectivity
step in Galois descent, applied in particular to the coordinate algebra of a split torus with a
Galois action on its character lattice.

The result has no characteristic restriction and does not require the order of `G` to be
invertible in `L`.

As a consequence, if `G` permutes a family of nonzero subspaces, then nonzero vectors can be chosen
in them which `G` permutes in the same way
(`TauCeti.GaloisDescent.exists_equivariant_mem_ne_zero`). For this `G` may be infinite, as long as
the stabilizers of the indices are finite. This is how the simple root vectors of a quasi-split
reductive group are chosen.

The spanning theorem is the case `U = ⊥`, `j = id` of
`TauCeti.GaloisDescent.mem_span_invariants_of_finiteIndex`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64 (Galois descent).
-/

public section

namespace TauCeti.GaloisDescent

variable {k G L V : Type*} [CommRing k] [Group G] [Field L]
variable [MulSemiringAction G L] [FaithfulSMul G L] [Finite G]
variable [AddCommGroup V] [Module k V] [Module L V]

/-- Invariant vectors of a semilinear representation of a finite group `G` acting faithfully on
the field `L` span the representation over `L`. This applies to the automorphism group of any
extension `L / k` for which that group is finite; the extension need not be Galois. -/
theorem span_invariants_eq_top
    {ρ : Representation k G V}
    (hsemi : ∀ (g : G) (a : L) (v : V), ρ g (a • v) = (g • a) • ρ g v) :
    Submodule.span L (ρ.invariants : Set V) = ⊤ :=
  -- The case `U = ⊥`, `j = id`: faithfulness says that only `1` fixes all of `L`.
  eq_top_iff.mpr fun _ _ ↦ mem_span_invariants_of_finiteIndex (MonoidHom.id G) ⊥
    (fun g hg ↦ Subgroup.mem_bot.mpr <| eq_of_smul_eq_smul fun a ↦ by
      rw [one_smul]
      exact (mem_fixingSubgroup_iff G).mp hg a fun m ↦ by
        rw [Subgroup.smul_def, Subgroup.mem_bot.mp m.property, one_smul]) hsemi
    (fun g hg ↦ by simp_all)

section Equivariant

variable {G L V : Type*} [Group G] [Field L] [MulSemiringAction G L] [FaithfulSMul G L]
variable [AddCommGroup V] [Module L V] [DistribMulAction G V] [SMulDistribClass G L V]

/-- Let a group `G` act faithfully on a field `L`, and semilinearly on an `L`-vector space `V`. A
nonzero subspace of `V` which is stable under a finite subgroup `S` of `G` contains a nonzero vector
fixed by `S`. -/
theorem exists_mem_ne_zero_forall_smul_eq {W : Submodule L V} (hW : W ≠ ⊥)
    {S : Subgroup G} [Finite S] (hS : ∀ g ∈ S, ∀ v ∈ W, g • v ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ g ∈ S, g • v = v := by
  have hS' (g : S) : ∀ v ∈ W.toAddSubgroup, g • v ∈ W.toAddSubgroup := hS g g.property
  let _ : DistribMulAction S W := W.toAddSubgroup.restrictDistribMulAction hS'
  have hcoe (g : S) (v : W) : ((g • v : W) : V) = (g : G) • (v : V) :=
    W.toAddSubgroup.restrictDistribMulAction_coe_smul hS' g v
  have hspan := span_invariants_eq_top (L := L) (ρ := Representation.ofDistribMulAction ℤ S W)
    fun g a v ↦ Subtype.ext <| by
      simp only [Representation.ofDistribMulAction_apply_apply, hcoe, Submodule.coe_smul,
        smul_distrib_smul, Subgroup.smul_def]
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ (Representation.ofDistribMulAction ℤ S W).invariants, v ≠ 0 := by
    by_contra! h
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    exact bot_ne_top ((Submodule.span_eq_bot.mpr h).symm.trans hspan)
  refine ⟨v, v.property, by simpa using hv0, fun g hg ↦ ?_⟩
  have h := (Representation.mem_invariants _ v).mp hv ⟨g, hg⟩
  rw [Representation.ofDistribMulAction_apply_apply] at h
  rw [← hcoe ⟨g, hg⟩ v, h]

/-- **Equivariant choice of nonzero vectors.** Let a group `G` act faithfully on a field `L`, and
semilinearly on an `L`-vector space `V`. Let `W i` be nonzero subspaces of `V` which `G` permutes
through an action on the indices `i` with finite stabilizers, for instance any action of a finite
group. Then nonzero vectors `x i ∈ W i` can be chosen such that `G` permutes them in the same way.
There may be infinitely many indices. -/
theorem exists_equivariant_mem_ne_zero {ι : Type*} [MulAction G ι]
    [∀ i : ι, Finite (MulAction.stabilizer G i)] {W : ι → Submodule L V} (hW : ∀ i, W i ≠ ⊥)
    (hsmul : ∀ (g : G) i, ∀ v ∈ W i, g • v ∈ W (g • i)) :
    ∃ x : ι → V, (∀ i, x i ∈ W i) ∧ (∀ i, x i ≠ 0) ∧ ∀ (g : G) i, x (g • i) = g • x i := by
  have hrep (i : ι) : ∃ v ∈ W i, v ≠ 0 ∧ ∀ g ∈ MulAction.stabilizer G i, g • v = v :=
    exists_mem_ne_zero_forall_smul_eq (hW i) fun g hg v hv ↦ by
      simpa only [MulAction.mem_stabilizer_iff.mp hg] using hsmul g i v hv
  choose y hy hy0 hfix using hrep
  -- `s i` is the chosen representative of the orbit of `i`, and `t i` carries it to `i`.
  let s (i : ι) : ι := (Quotient.mk'' i : MulAction.orbitRel.Quotient G ι).out
  choose t ht using fun i : ι ↦ TauCeti.MulAction.exists_smul_out_eq (G := G) (y := i) rfl
  have hst (g : G) (i : ι) : s (g • i) = s i :=
    congrArg Quotient.out MulAction.orbitRel.Quotient.quotient_smul_eq
  refine ⟨fun i ↦ t i • y (s i), fun i ↦ ?_, fun i ↦ ?_, fun g i ↦ ?_⟩
  · simpa only [s, ht] using hsmul (t i) _ _ (hy (s i))
  · exact (smul_ne_zero_iff_ne _).mpr (hy0 (s i))
  · have hmem : (g * t i)⁻¹ * t (g • i) ∈ MulAction.stabilizer G (s i) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul, ht, ← hst g i, ht]
    have h := hfix (s i) _ hmem
    rw [mul_smul, inv_smul_eq_iff, mul_smul] at h
    simpa only [hst] using h

end Equivariant

end TauCeti.GaloisDescent
