/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.LastColumn

/-!
# The topology of the group of upper-unitriangular matrices

Over a ring whose points are closed, upper-unitriangular matrices are a closed subset of the
general linear group. Their diagonal entries equal one and their entries below the diagonal
vanish. Continuity of ring operations is not required.

Over a topological ring, splitting off the last column of an upper-unitriangular matrix of size
`n + 1` is a homeomorphism with the product of the upper-unitriangular matrices of size `n` and the
columns of length `n`.

## Main results

* `TauCeti.isClosed_upperUnitriangularGroup`: the closedness instance.
* `Continuous.leftCornerGL`: the left corner matrix `[[a, y], [0, 1]]` is continuous in `a`, `y`.
* `TauCeti.UpperUnitriangularGroup.continuous_adjacentChar`: continuity of adjacent characters.
* `TauCeti.UpperUnitriangularGroup.lastColumnHomeomorph`: splitting off the last column.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, first edition, Birkhäuser (1996), §VI.4,
  Example, pp.311–312, for the upper-unitriangular factor of the matrix Iwasawa decomposition.
-/

public section

open Matrix

namespace TauCeti

section Closed

variable (ι R : Type*) [Fintype ι] [LinearOrder ι] [Ring R] [TopologicalSpace R] [T1Space R]

/-- The upper-unitriangular matrices are closed in the general linear group. -/
instance isClosed_upperUnitriangularGroup :
    IsClosed (upperUnitriangularGroup ι R : Set (GL ι R)) := by
  have heq : (upperUnitriangularGroup ι R : Set (GL ι R)) =
      Units.val ⁻¹' ({M : Matrix ι ι R | ∀ i j, j < i → M i j = 0} ∩ {M | ∀ i, M i i = 1}) := by
    ext g
    exact (UpperUnitriangularGroup.mem_iff (g := g)).trans (Matrix.isUpperUnitriangular_def _)
  rw [heq]
  refine IsClosed.preimage Units.continuous_val (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (continuous_id.matrix_elem i j)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦
      isClosed_singleton.preimage (continuous_id.matrix_elem i i)

end Closed

section LastColumn

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ}

/-- The left corner matrix `L(a, y) = [[a, y], [0, 1]]` depends continuously on `a` and `y`. -/
@[fun_prop]
theorem _root_.Continuous.leftCornerGL {X : Type*} [TopologicalSpace X] {f : X → GL (Fin n) R}
    {g : X → Fin n → R} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ TauCeti.leftCornerGL (f x) (g x) := by
  have h {f : X → GL (Fin n) R} {g : X → Fin n → R} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun p ↦
        (TauCeti.leftCornerGL (f p) (g p) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
    have hf' := Units.continuous_val.comp hf
    refine continuous_matrix fun i j ↦ ?_
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [coe_leftCornerGL_last_last, coe_leftCornerGL_last_castSucc,
        coe_leftCornerGL_castSucc_last, coe_leftCornerGL_castSucc_castSucc]
    · fun_prop
    · fun_prop
    · fun_prop
    · exact hf'.matrix_elem _ _
  refine Units.continuous_iff.2 ⟨h hf hg, ?_⟩
  simp only [leftCornerGL_inv]
  exact h hf.inv ((Units.continuous_val.comp hf.inv).matrix_mulVec hg).neg

namespace UpperUnitriangularGroup

/-- The adjacent character `u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)` attached to a continuous additive character `ψ` is
continuous. -/
theorem continuous_adjacentChar {M : Type*} [Monoid M] [TopologicalSpace M] {ψ : AddChar R M}
    (hψ : Continuous ψ) (a : Fin n → R) : Continuous (adjacentChar ψ a) := by
  have hc : Continuous fun u : upperUnitriangularGroup (Fin (n + 1)) R ↦
      ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
    Units.continuous_val.comp continuous_subtypeVal
  exact (hψ.comp (continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (hc.matrix_elem i.castSucc i.succ))).congr
      fun u ↦ (adjacentChar_apply ψ a u).symm

/-- **Splitting off the last column** is a homeomorphism: `(v, y) ↦ L(v, y) = [[v, y], [0, 1]]`
identifies `Uₙ(R) × Rⁿ` with `Uₙ₊₁(R)` as topological spaces. -/
noncomputable def lastColumnHomeomorph : upperUnitriangularGroup (Fin n) R × (Fin n → R) ≃ₜ
    upperUnitriangularGroup (Fin (n + 1)) R where
  toEquiv := lastColumnEquiv
  continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    ((continuous_subtypeVal.comp continuous_fst).leftCornerGL continuous_snd).congr
      fun p ↦ (coe_lastColumnEquiv p).symm
  continuous_invFun := by
    have hc : Continuous fun u : upperUnitriangularGroup (Fin (n + 1)) R ↦
        ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
      Units.continuous_val.comp continuous_subtypeVal
    -- the entries of `v`, `y` and `v⁻¹` are entries of `u = L(v, y)` and `u⁻¹`
    have hv (u : upperUnitriangularGroup (Fin (n + 1)) R) (i j : Fin n) :
        (((lastColumnEquiv.symm u).1 : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
          ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc
            j.castSucc := by
      obtain ⟨p, rfl⟩ := lastColumnEquiv.surjective u
      simp
    have hy (u : upperUnitriangularGroup (Fin (n + 1)) R) (i : Fin n) :
        (lastColumnEquiv.symm u).2 i =
          ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc
            (Fin.last n) := by
      obtain ⟨p, rfl⟩ := lastColumnEquiv.surjective u
      simp
    have hi (u : upperUnitriangularGroup (Fin (n + 1)) R) (i j : Fin n) :
        ((((lastColumnEquiv.symm u).1 : GL (Fin n) R)⁻¹ : GL (Fin n) R) :
            Matrix (Fin n) (Fin n) R) i j =
          (((u⁻¹ : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc := by
      obtain ⟨p, rfl⟩ := lastColumnEquiv.surjective u
      simp
    refine .prodMk (.subtype_mk (Units.continuous_iff.2 ⟨continuous_matrix fun i j ↦ ?_,
      continuous_matrix fun i j ↦ ?_⟩) _) (continuous_pi fun i ↦ ?_)
    · exact (hc.matrix_elem _ _).congr fun u ↦ (hv u i j).symm
    · exact ((hc.comp continuous_inv).matrix_elem _ _).congr fun u ↦ (hi u i j).symm
    · exact (hc.matrix_elem _ _).congr fun u ↦ (hy u i).symm

/-- The homeomorphism `lastColumnHomeomorph` is the bijection `lastColumnEquiv`. -/
@[simp]
theorem coe_lastColumnHomeomorph :
    ⇑(lastColumnHomeomorph (R := R) (n := n)) = lastColumnEquiv :=
  (rfl)

end UpperUnitriangularGroup

end LastColumn

end TauCeti
