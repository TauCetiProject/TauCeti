/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.McKay.Matrix
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible

/-!
# The McKay matrix and central elements

Let `G` be a finite group, `k` an algebraically closed field in which `|G|` is invertible, `V` a
representation of `G` and `M` its McKay matrix (`Representation.mcKayMatrix`), whose `(i, j)` entry
is the multiplicity of the irreducible representation `Zⱼ` in `V ⊗ Zᵢ`. An element `z` acting on
`V` as a scalar `c` acts on `V ⊗ Zᵢ` as `c a` whenever it acts on `Zᵢ` as `a`, so `Mᵢⱼ = 0` unless
`z` acts on `Zⱼ` as `c a` (`Representation.mcKayMatrix_eq_zero_of_forall_apply_eq_smul`).

By Schur's lemma a central element `z` acts on every `Zᵢ` by a nonzero scalar. If `z` acts on `V`
as a scalar other than `1`, the McKay graph therefore has no loops: `Mᵢᵢ = 0`
(`Representation.mcKayMatrix_apply_self_eq_zero`). If `z² = 1` and `z` acts on `V` as `-1`, with
`2 ≠ 0` in `k`, then `z` acts on each `Zᵢ` as `1` or as `-1`, and tensoring with `V` exchanges the
two: the McKay graph is bipartite, its edges joining the irreducible representations on which `z`
acts trivially to those on which it acts as `-1`
(`Representation.mcKayMatrix_eq_zero_of_apply_eq_one_iff`).

This applies to a finite subgroup of `SU(2)` containing `-1`, acting on `ℂ²`: there `-1` is the
central involution acting on `V` as `-1`.

## Main results

* `Representation.mcKayMatrix_eq_zero_of_forall_apply_eq_smul`: if `z` acts on `V`, `Zᵢ` and `Zⱼ`
  by scalars `c`, `a` and `b` with `b ≠ c a`, then `Mᵢⱼ = 0`.
* `Representation.mcKayMatrix_apply_self_eq_zero`: a central element acting on `V` as a scalar
  other than `1` makes the diagonal of `M` vanish.
* `Representation.mcKayMatrix_eq_zero_of_apply_eq_one_iff`: for a central involution acting on `V`
  as `-1`, `Mᵢⱼ = 0` whenever it acts trivially on both or on neither of `Zᵢ` and `Zⱼ`.

## References

* J. McKay, *Graphs, singularities, and finite groups*, Proc. Sympos. Pure Math. 37 (1980),
  183–186.
* R. Steinberg, *Finite subgroups of `SU₂`, Dynkin diagrams and affine Coxeter elements*,
  Pacific J. Math. 118 (1985), 587–598, §1.
-/

public section

open Module TauCeti TensorProduct

universe u v w

namespace Representation

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
  [Invertible (Nat.card G : k)]
variable {V : Type w} [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- **Scalar actions along the McKay graph.** If `z` acts on `V` as the scalar `c`, on the
irreducible representation `Zᵢ` as `a` and on `Zⱼ` as `b`, then the multiplicity `Mᵢⱼ` of `Zⱼ` in
`V ⊗ Zᵢ` vanishes unless `b = c a`, since `z` acts on `V ⊗ Zᵢ` as `c a`. -/
theorem mcKayMatrix_eq_zero_of_forall_apply_eq_smul {z : G} {a b c : k}
    {i j : Fin (Nat.card (ConjClasses G))} (hρ : ∀ v, ρ z v = c • v)
    (hi : ∀ x, irreducibleRepresentation k i z x = a • x)
    (hj : ∀ x, irreducibleRepresentation k j z x = b • x) (h : b ≠ c * a) :
    ρ.mcKayMatrix i j = 0 := by
  have htprod (t : V ⊗[k] (Fin (characterDegree k i) → k)) :
      ρ.tprod (irreducibleRepresentation k i) z t = (c * a) • t := by
    induction t using TensorProduct.inductionOn with
    | tmul v x => rw [tprod_apply, map_tmul, hρ, hi, smul_tmul_smul]
    | add s t hs ht => rw [map_add, hs, ht, smul_add]
  have : Subsingleton (IntertwiningMap (irreducibleRepresentation k j)
      (ρ.tprod (irreducibleRepresentation k i))) :=
    ⟨fun f g ↦ (f.eq_zero_of_forall_apply_eq_smul hj htprod h).trans
      (g.eq_zero_of_forall_apply_eq_smul hj htprod h).symm⟩
  rw [mcKayMatrix_apply, intrinsicMultiplicity_def]
  exact finrank_zero_of_subsingleton

/-- A central element acts on an irreducible representation of the character table as a nonzero
scalar: by Schur's lemma, and nonzero because the action is invertible on a nonzero space. -/
private theorem exists_ne_zero_forall_irreducibleRepresentation_apply_eq_smul {z : G}
    (hz : z ∈ Subgroup.center G) (i : Fin (Nat.card (ConjClasses G))) :
    ∃ a : k, a ≠ 0 ∧ ∀ x, irreducibleRepresentation k i z x = a • x := by
  obtain ⟨a, ha⟩ := IsIrreducible.exists_forall_apply_eq_smul_of_mem_center
    (ρ := irreducibleRepresentation k i) hz
  refine ⟨a, fun ha0 ↦ ?_, ha⟩
  have := IsIrreducible.nontrivial (inferInstance : (irreducibleRepresentation k i).IsIrreducible)
  obtain ⟨x, hx⟩ := exists_ne (0 : Fin (characterDegree k i) → k)
  refine hx ?_
  rw [← inv_self_apply (irreducibleRepresentation k i) z x, ha, ha0, zero_smul, map_zero]

/-- **The McKay graph has no loops when a central element acts as a nontrivial scalar.** If a
central element of `G` acts on `V` as a scalar `c ≠ 1`, for instance as `-1` when `2 ≠ 0` in `k`,
then the diagonal entries `Mᵢᵢ` of the McKay matrix vanish: the element acts on `Zᵢ` as a nonzero
scalar `a` and on `V ⊗ Zᵢ` as `c a ≠ a`. -/
theorem mcKayMatrix_apply_self_eq_zero {z : G} {c : k} (hz : z ∈ Subgroup.center G)
    (hρ : ∀ v, ρ z v = c • v) (hc : c ≠ 1) (i : Fin (Nat.card (ConjClasses G))) :
    ρ.mcKayMatrix i i = 0 := by
  obtain ⟨a, ha0, ha⟩ := exists_ne_zero_forall_irreducibleRepresentation_apply_eq_smul (k := k) hz i
  refine ρ.mcKayMatrix_eq_zero_of_forall_apply_eq_smul hρ ha ha fun h ↦ hc ?_
  exact (mul_left_eq_self₀.mp h.symm).resolve_right ha0

/-- If a central involution `z` acts on `Zᵢ` as the scalar `s`, then `s = ±1`, and `z` acts
trivially on `Zᵢ` exactly when `s = 1`. -/
private theorem eq_one_or_eq_neg_one_and_apply_eq_one_iff {z : G} (hz2 : z ^ 2 = 1)
    {i : Fin (Nat.card (ConjClasses G))} {s : k}
    (hs : ∀ x, irreducibleRepresentation k i z x = s • x) :
    (s = 1 ∨ s = -1) ∧ (irreducibleRepresentation k i z = 1 ↔ s = 1) := by
  have := IsIrreducible.nontrivial (inferInstance : (irreducibleRepresentation k i).IsIrreducible)
  obtain ⟨x, hx⟩ := exists_ne (0 : Fin (characterDegree k i) → k)
  refine ⟨mul_self_eq_one_iff.mp (smul_left_injective k hx ?_), fun h ↦ ?_, fun h ↦ ?_⟩
  · dsimp only
    rw [one_smul, mul_smul, ← hs, ← hs, ← mul_apply_eq_comp, ← map_mul, ← sq, hz2, map_one,
      one_apply_eq_self]
  · refine smul_left_injective k hx ?_
    dsimp only
    rw [← hs, h, one_smul, one_apply_eq_self]
  · exact LinearMap.ext fun y ↦ by rw [hs, h, one_smul, one_apply_eq_self]

/-- **The McKay graph of a central involution acting as `-1` is bipartite.** Let `z` be a central
element of `G` with `z² = 1` acting on `V` as `-1`, and let `2 ≠ 0` in `k`. Then `z` acts on each
irreducible representation `Zᵢ` as `1` or as `-1`, and `Mᵢⱼ = 0` whenever `z` acts trivially on
both or on neither of `Zᵢ` and `Zⱼ`: every edge of the McKay graph joins a vertex where `z` acts
trivially to one where it does not. -/
theorem mcKayMatrix_eq_zero_of_apply_eq_one_iff [NeZero (2 : k)] {z : G}
    (hz : z ∈ Subgroup.center G) (hz2 : z ^ 2 = 1) (hρ : ρ z = -1)
    {i j : Fin (Nat.card (ConjClasses G))}
    (h : irreducibleRepresentation k i z = 1 ↔ irreducibleRepresentation k j z = 1) :
    ρ.mcKayMatrix i j = 0 := by
  obtain ⟨a, -, ha⟩ := exists_ne_zero_forall_irreducibleRepresentation_apply_eq_smul (k := k) hz i
  obtain ⟨b, -, hb⟩ := exists_ne_zero_forall_irreducibleRepresentation_apply_eq_smul (k := k) hz j
  obtain ⟨ha1, hia⟩ := eq_one_or_eq_neg_one_and_apply_eq_one_iff hz2 ha
  obtain ⟨-, hjb⟩ := eq_one_or_eq_neg_one_and_apply_eq_one_iff hz2 hb
  rw [hia, hjb] at h
  refine ρ.mcKayMatrix_eq_zero_of_forall_apply_eq_smul (c := -1) (fun v ↦ ?_) ha hb fun hba ↦ ?_
  · rw [hρ, neg_one_smul, LinearMap.neg_apply, one_apply_eq_self]
  -- `b = -a` with `a = ±1` contradicts `a = 1 ↔ b = 1`, as `-1 ≠ 1`.
  have hne : (-1 : k) ≠ 1 := fun h1 ↦ two_ne_zero (α := k) (by linear_combination -h1)
  rcases ha1 with rfl | rfl
  · exact hne ((neg_one_mul 1).symm.trans (hba.symm.trans (h.mp rfl)))
  · exact hne (h.mpr (hba.trans (by norm_num)))

end Representation
