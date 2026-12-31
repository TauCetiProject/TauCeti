/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Basic

/-!
# Maps to Milnor's join from finitely many coordinates

Let `G` be a topological group and `X` a topological space. Continuous functions
`w₀, …, w_{N-1} : X → [0, ∞)` with sum `1`, together with maps `ℓ_j : X → G` continuous where `w_j`
is positive, define a continuous map from `X` to Milnor's infinite join of copies of `G`
(`TauCeti.MilnorTotalSpace.ofFinCoord`): the point `x` has weight `w_j x` and label `ℓ_j x` at the
index `j < N`, and weight zero at the other indices. If `G` acts on `X` on the right, the `w_j` are
invariant and the `ℓ_j` are equivariant, then so is this map
(`TauCeti.MilnorTotalSpace.ofFinCoord_op_smul`). This is how a principal bundle with a finite
partition of unity subordinate to trivializing open sets is classified by Milnor's universal
bundle.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §12.
-/

public section

noncomputable section

open MulOpposite Set Topology

namespace TauCeti.MilnorTotalSpace

variable {G X : Type*} [TopologicalSpace X] {N : ℕ}

variable (w : Fin N → C(X, ℝ)) (ℓ : Fin N → X → G) (hw : ∀ j x, 0 ≤ w j x)
  (hsum : ∀ x, ∑ j, w j x = 1)

section Point

variable [One G]

private def finCoordPt (x : X) : MilnorTotalSpace G :=
  ofFinsetCoord (Finset.range N) (Function.extend Fin.val (fun j ↦ w j x) 0)
    (Function.extend Fin.val (fun j ↦ ℓ j x) 1)
    (fun i hi ↦ (hw ⟨i, Finset.mem_range.1 hi⟩ x).trans_eq
      (Fin.val_injective.extend_apply (fun j ↦ w j x) 0 ⟨i, Finset.mem_range.1 hi⟩).symm)
    (by simpa [Finset.sum_range, Fin.val_injective.extend_apply] using hsum x)

private theorem weight_finCoordPt (j : Fin N) (x : X) :
    weight j (finCoordPt w ℓ hw hsum x) = w j x := by
  rw [finCoordPt, weight_ofFinsetCoord, ite_eq_left (Finset.mem_range.2 j.isLt),
    Fin.val_injective.extend_apply]

private theorem weight_finCoordPt_of_le {i : ℕ} (hi : N ≤ i) (x : X) :
    weight i (finCoordPt w ℓ hw hsum x) = 0 := by
  rw [finCoordPt, weight_ofFinsetCoord, ite_eq_right (by simpa using hi)]

private theorem label_finCoordPt {j : Fin N} {x : X} (hx : 0 < w j x) :
    label j (finCoordPt w ℓ hw hsum x) = ℓ j x := by
  rw [finCoordPt, label_ofFinsetCoord _ _ _ _ _ (Finset.mem_range.2 j.isLt)
    (by rwa [Fin.val_injective.extend_apply]), Fin.val_injective.extend_apply]

end Point

variable [Group G] [TopologicalSpace G] (hℓ : ∀ j, ContinuousOn (ℓ j) {x | 0 < w j x})

/-- **The map to Milnor's join defined by finitely many coordinates**: continuous functions
`w j : X → [0, ∞)`, `j < N`, with sum `1`, and maps `ℓ j : X → G` continuous where `w j` is
positive, define the continuous map sending `x` to the point with weight `w j x` and label `ℓ j x`
at the index `j < N`, and with weight zero at the indices at least `N`. -/
def ofFinCoord : C(X, MilnorTotalSpace G) where
  toFun := finCoordPt w ℓ hw hsum
  continuous_toFun := by
    refine continuous_iff.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> rcases lt_or_ge i N with hi | hi
    · exact (w ⟨i, hi⟩).continuous.congr fun x ↦ (weight_finCoordPt w ℓ hw hsum ⟨i, hi⟩ x).symm
    · exact continuous_const.congr fun x ↦ (weight_finCoordPt_of_le w ℓ hw hsum hi x).symm
    · have hs : {x | 0 < weight i (finCoordPt w ℓ hw hsum x)} = {x | 0 < w ⟨i, hi⟩ x} := by
        ext x
        exact iff_of_eq (congrArg (0 < ·) (weight_finCoordPt w ℓ hw hsum ⟨i, hi⟩ x))
      rw [hs]
      exact (hℓ ⟨i, hi⟩).congr fun x hx ↦ label_finCoordPt w ℓ hw hsum hx
    · simp [weight_finCoordPt_of_le w ℓ hw hsum hi]

/-- The weight of `ofFinCoord w ℓ` at an index `j < N` is `w j`. -/
@[simp]
theorem weight_ofFinCoord (j : Fin N) (x : X) :
    weight j (ofFinCoord w ℓ hw hsum hℓ x) = w j x :=
  weight_finCoordPt w ℓ hw hsum j x

/-- The weights of `ofFinCoord w ℓ` vanish at the indices at least `N`. -/
theorem weight_ofFinCoord_of_le {i : ℕ} (hi : N ≤ i) (x : X) :
    weight i (ofFinCoord w ℓ hw hsum hℓ x) = 0 :=
  weight_finCoordPt_of_le w ℓ hw hsum hi x

/-- The label of `ofFinCoord w ℓ` at an index `j < N` is `ℓ j` where the weight is positive. -/
@[simp]
theorem label_ofFinCoord {j : Fin N} {x : X} (hx : 0 < w j x) :
    label j (ofFinCoord w ℓ hw hsum hℓ x) = ℓ j x :=
  label_finCoordPt w ℓ hw hsum hx

/-- **Equivariant coordinates define an equivariant map to Milnor's join**: if the weights are
invariant under a right action of `G` on `X`, and the labels are equivariant where the weights are
positive, then the map `ofFinCoord w ℓ` is equivariant. -/
theorem ofFinCoord_op_smul [SMul Gᵐᵒᵖ X] (hwG : ∀ j (g : G) x, w j (op g • x) = w j x)
    (hℓG : ∀ j (g : G) x, 0 < w j x → ℓ j (op g • x) = ℓ j x * g) (g : G) (x : X) :
    ofFinCoord w ℓ hw hsum hℓ (op g • x) = op g • ofFinCoord w ℓ hw hsum hℓ x := by
  refine ext_coord (fun i ↦ ?_) fun i hi ↦ ?_ <;> rcases lt_or_ge i N with h | h
  · rw [weight_smul]
    exact (weight_ofFinCoord w ℓ hw hsum hℓ ⟨i, h⟩ _).trans
      ((hwG _ g x).trans (weight_ofFinCoord w ℓ hw hsum hℓ ⟨i, h⟩ x).symm)
  · rw [weight_smul, weight_ofFinCoord_of_le w ℓ hw hsum hℓ h,
      weight_ofFinCoord_of_le w ℓ hw hsum hℓ h]
  · have hx : 0 < w ⟨i, h⟩ (op g • x) :=
      (mem_coordSet_iff.1 hi).trans_eq (weight_ofFinCoord w ℓ hw hsum hℓ ⟨i, h⟩ _)
    have hx' : 0 < w ⟨i, h⟩ x := by rwa [← hwG _ g]
    rw [label_op_smul g (mem_coordSet_iff.2
      (hx'.trans_eq (weight_ofFinCoord w ℓ hw hsum hℓ ⟨i, h⟩ x).symm))]
    exact (label_ofFinCoord w ℓ hw hsum hℓ hx).trans ((hℓG _ g x hx').trans
      (congrArg (· * g) (label_ofFinCoord w ℓ hw hsum hℓ hx').symm))
  · rw [mem_coordSet_iff, weight_ofFinCoord_of_le w ℓ hw hsum hℓ h] at hi
    exact (lt_irrefl 0 hi).elim

end TauCeti.MilnorTotalSpace
