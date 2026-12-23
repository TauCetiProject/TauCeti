/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.Induced
public import Mathlib.GroupTheory.GroupAction.ConjAct
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# Irreducibility of representations induced from normal subgroups of finite index

Let `K` be a normal subgroup of finite index in a group `G` and `π` a topologically irreducible
unitary representation of `K` on a complex Hilbert space `V`. For `g ∈ G` let `π^g` be the conjugate
representation `k ↦ π (g⁻¹ k g)`. If for every `g ∉ K` there is no nonzero bounded intertwining map
from `π` to `π^g`, then the induced representation `ContRepresentation.induced π` of `G` is
topologically irreducible (`ContRepresentation.isTopologicallyIrreducible_induced`). This is the
sufficient half of Mackey's irreducibility criterion for a normal subgroup of finite index.

The proof computes the commutant. In the function model of the induced representation
(`ContRepresentation.inducedEval`) let `ι_b v` be the function supported on the coset `b K` with
value `v` at `b` (`ContRepresentation.inducedSingle`). For an operator `T` commuting with `G`, the
matrix entry `v ↦ (T (ι_b v)) (a)` intertwines `π` with `π^(b⁻¹ a)`. So it vanishes for
`a K ≠ b K`, and by Schur's lemma it is a scalar for `a = b`, the same for all `b` because `G` is
transitive on the cosets. Hence `T` is a scalar.

## Main statements

* `ContRepresentation.exists_eq_smul_one_of_commute_induced`: under the disjointness hypothesis the
  operators commuting with `induced π` are the scalars.
* `ContRepresentation.isTopologicallyIrreducible_induced`: Mackey's criterion.
-/

public section

noncomputable section

open QuotientGroup

namespace ContRepresentation

section Mackey

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {K : Subgroup G} [K.Normal] [Fintype (G ⧸ K)] {π : ContRepresentation ℂ K V}

omit [CompleteSpace V] in
/-- The matrix entries `v ↦ (T (ι_b v)) (a)` of an operator commuting with the induced
representation intertwine `π` with its conjugate by `b⁻¹ a`. -/
private theorem inducedEval_apply_inducedSingle_comm
    {T : (PiLp 2 fun _ : G ⧸ K ↦ V) →L[ℂ] PiLp 2 fun _ : G ⧸ K ↦ V}
    (hT : ∀ g f, T (induced π g f) = induced π g (T f)) (a b : G) (k : K) (v : V) :
    inducedEval π a (T (inducedSingle π b (π k v))) =
      π (MulAut.conjNormal (b⁻¹ * a)⁻¹ k) (inducedEval π a (T (inducedSingle π b v))) := by
  have hb : b * (k : G) = b * k * b⁻¹ * b := by group
  have ha : (b * (k : G) * b⁻¹)⁻¹ * a = a * ((MulAut.conjNormal (b⁻¹ * a)⁻¹ k)⁻¹ : K) := by
    simp only [InvMemClass.coe_inv, MulAut.conjNormal_apply]
    group
  rw [← inducedSingle_mul, hb, ← induced_inducedSingle, hT, inducedEval_induced, ha,
    inducedEval_mul, inv_inv]

/-- **The commutant of an induced representation.** Let `π` be a topologically irreducible unitary
representation of a normal subgroup `K` of finite index such that, for `g ∉ K`, the only bounded
intertwining map from `π` to its conjugate `k ↦ π (g⁻¹ k g)` is zero. Then every bounded operator
commuting with `induced π` is a scalar. -/
theorem exists_eq_smul_one_of_commute_induced (hπ : π.IsUnitary)
    (hirr : π.IsTopologicallyIrreducible)
    (hdisj : ∀ g ∉ K, ∀ S : V →L[ℂ] V,
      (∀ k v, S (π k v) = π (MulAut.conjNormal g⁻¹ k) (S v)) → S = 0)
    {T : (PiLp 2 fun _ : G ⧸ K ↦ V) →L[ℂ] PiLp 2 fun _ : G ⧸ K ↦ V}
    (hT : ∀ g f, T (induced π g f) = induced π g (T f)) : ∃ c : ℂ, T = c • 1 := by
  have hentry (a b : G) := inducedEval_apply_inducedSingle_comm hT a b
  -- the diagonal entry at the identity is a scalar `c`, by Schur's lemma
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_one hπ
    (T := inducedEval π 1 ∘L T ∘L inducedSingle π 1) fun k ↦ ContinuousLinearMap.ext fun v ↦ by
      have h1 : MulAut.conjNormal ((1 : G)⁻¹ * 1)⁻¹ k = k := by ext; simp
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, h1] using
        (hentry 1 1 k v).symm
  have hdiag (b : G) (v : V) : inducedEval π b (T (inducedSingle π b v)) = c • v := by
    have h : inducedSingle π b v = induced π b (inducedSingle π 1 v) := by simp
    rw [h, hT, inducedEval_induced, inv_mul_cancel]
    exact DFunLike.congr_fun hc v
  -- the off-diagonal entries vanish by disjointness
  have hoff {a b : G} (hab : (a : G ⧸ K) ≠ b) (v : V) :
      inducedEval π a (T (inducedSingle π b v)) = 0 :=
    DFunLike.congr_fun (hdisj (b⁻¹ * a) (fun h ↦ hab (QuotientGroup.eq.2 h).symm)
      (inducedEval π a ∘L T ∘L inducedSingle π b) fun k v ↦ hentry a b k v) v
  have hsingle (x : G ⧸ K) (v : V) :
      T (inducedSingle π x.out v) = c • inducedSingle π x.out v := by
    refine ext_inducedEval π (t := Quotient.out) out_eq' fun y ↦ ?_
    by_cases hyx : y = x
    · rw [hyx, hdiag, map_smul, inducedEval_inducedSingle_self]
    · have hne : (y.out : G ⧸ K) ≠ x.out := by rwa [out_eq', out_eq']
      rw [hoff hne, map_smul, inducedEval_inducedSingle_of_ne π hne, smul_zero]
  refine ⟨c, ContinuousLinearMap.ext fun f ↦ ?_⟩
  rw [← sum_inducedSingle_out π f]
  simp only [map_sum, hsingle, smul_apply, one_apply_eq_self]

/-- **Mackey's irreducibility criterion**, for a normal subgroup `K` of finite index: a
topologically irreducible unitary representation `π` of `K` which has no nonzero bounded
intertwining map to any of its conjugates `k ↦ π (g⁻¹ k g)`, `g ∉ K`, induces a topologically
irreducible representation. -/
theorem isTopologicallyIrreducible_induced (hπ : π.IsUnitary) (hirr : π.IsTopologicallyIrreducible)
    (hdisj : ∀ g ∉ K, ∀ S : V →L[ℂ] V,
      (∀ k v, S (π k v) = π (MulAut.conjNormal g⁻¹ k) (S v)) → S = 0) :
    (induced π).IsTopologicallyIrreducible := by
  have := hirr.nontrivial
  have : Nontrivial (PiLp 2 fun _ : G ⧸ K ↦ V) :=
    (Function.LeftInverse.injective (inducedEval_inducedSingle_self π 1)).nontrivial
  refine (isTopologicallyIrreducible_iff_forall_closed_invariant _).2
    ⟨this, fun W hW hinv ↦ ?_⟩
  have : CompleteSpace W := hW.completeSpace_coe
  -- the orthogonal projection onto `W` commutes with `G`, so it is a scalar
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_induced hπ hirr hdisj (T := W.starProjection)
    fun g f ↦ (isUnitary_induced hπ).starProjection_apply_comm hinv g f
  have hP (f) : W.starProjection f = c • f := DFunLike.congr_fun hc f
  rcases eq_or_ne c 0 with rfl | hc0
  · refine Or.inl ((Submodule.eq_bot_iff W).2 fun f hf ↦ ?_)
    rw [← W.starProjection_eq_self_iff.2 hf, hP, zero_smul]
  · refine Or.inr (Submodule.eq_top_iff'.2 fun f ↦ ?_)
    have h := W.smul_mem c⁻¹ (W.starProjection_apply_mem f)
    rwa [hP, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h

end Mackey

end ContRepresentation
