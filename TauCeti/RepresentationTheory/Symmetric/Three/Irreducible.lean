/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.Intertwining

/-!
# The irreducible representations of `S₃` in characteristic other than `3`

Over any field in which `3` is invertible, the irreducible representations of
`S₃ = Equiv.Perm (Fin 3)` are the trivial representation, the sign representation and the standard
representation. The field need not be algebraically closed, nor contain a primitive cube root of
unity, and the representation is not assumed to be finite-dimensional.

If the transposition `(1 2)` fixes a nonzero vector, the orbit of this vector gives a nonzero map
from the three-point permutation representation, which is the sum of the trivial and the standard
representation since `3` is invertible. Otherwise `(1 2)` acts as `-1`, because `ρ (1 2) v + v` is
always fixed; then so do its conjugates, and the representation is the sign.

In characteristic `2` the sign is trivial, and two representations remain
(`Representation.IsIrreducible.nonempty_equiv_trivial_or_standard_perm_fin_three`). In
characteristic `3` the standard representation is reducible, and the irreducible ones are given by
`Representation.IsIrreducible.nonempty_equiv_trivial_or_sign_perm_fin_three`.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, §1.3 and §2.3.
-/

public section

namespace Representation

open TauCeti

universe u v

variable {k : Type u} {V : Type v} [Field k] [AddCommGroup V] [Module k V]

/-- A nonzero vector fixed by the stabilizer of the point `0` gives a nonzero intertwining map from
the three-point permutation representation. -/
private theorem exists_nonzero_permutation_intertwiner
    (ρ : Representation k (Equiv.Perm (Fin 3)) V) {v : V} (hv : v ≠ 0)
    (hfix : ∀ g ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3), ρ g v = v) :
    ∃ f : IntertwiningMap (ofMulAction k (Equiv.Perm (Fin 3)) (Fin 3)) ρ, f ≠ 0 := by
  classical
  let w (i : Fin 3) := ρ (Equiv.swap 0 i) v
  have hw (g : Equiv.Perm (Fin 3)) (i : Fin 3) : w (g i) = ρ g (w i) := by
    let h := (Equiv.swap 0 (g i))⁻¹ * g * Equiv.swap 0 i
    have hh : h ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
      simp [h, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def,
        Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hf : ρ h v = v := hfix h hh
    have he : g * Equiv.swap 0 i = Equiv.swap 0 (g i) * h := by simp [h, mul_assoc]
    calc
      w (g i) = ρ (Equiv.swap 0 (g i)) (ρ h v) := by rw [hf]
      _ = ρ g (w i) := by simp only [w, ← mul_apply_eq_comp, ← map_mul, ← he]
  let L := (MonoidAlgebra.basis (Fin 3) k).constr k w
  have hL (i : Fin 3) (c : k) : L (MonoidAlgebra.single i c) = c • w i := by
    have he : MonoidAlgebra.single i c = c • MonoidAlgebra.basis (Fin 3) k i := by
      simp [MonoidAlgebra.basis_apply]
    rw [he, map_smul]
    exact congrArg (c • ·) ((MonoidAlgebra.basis (Fin 3) k).constr_basis k w i)
  let f : IntertwiningMap (ofMulAction k (Equiv.Perm (Fin 3)) (Fin 3)) ρ :=
    L.intertwiningMap_of_isIntertwiningMap _ _ fun g x ↦ by
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | single i c => simp [ofMulAction_single, hL, Equiv.Perm.smul_def, hw]
  refine ⟨f, fun hf ↦ hv ?_⟩
  have he := DFunLike.congr_fun hf (MonoidAlgebra.single 0 1)
  simpa [f, hL, w, ← Equiv.Perm.one_def] using he

/-- If the transposition `(1 2)` acts as `-1`, then every permutation acts by its sign. -/
private theorem apply_eq_sign_smul_one {ρ : Representation k (Equiv.Perm (Fin 3)) V}
    (h : ρ (Equiv.swap 1 2) = -1) (g : Equiv.Perm (Fin 3)) :
    ρ g = (signLinearCharacter k (Fin 3) g : k) • (1 : Module.End k V) := by
  have hconj : ∀ g : Equiv.Perm (Fin 3), Equiv.Perm.sign g = -1 →
      ∃ x, g = x * Equiv.swap 1 2 * x⁻¹ := by decide
  have hodd (g : Equiv.Perm (Fin 3)) (hg : Equiv.Perm.sign g = -1) : ρ g = -1 := by
    obtain ⟨x, rfl⟩ := hconj g hg
    rw [map_mul, map_mul, h, mul_neg_one, neg_mul, ← map_mul, mul_inv_cancel, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hg | hg
  · have h' := hodd (g * Equiv.swap 1 2) (by simp [hg])
    rw [map_mul, h, mul_neg_one, neg_inj] at h'
    simp [h', hg]
  · simp [hodd g hg, hg]

/-- **The irreducible representations of `S₃` over a field of characteristic other than `3`** are
the trivial, the sign and the standard representation. In characteristic `2` the first two
coincide. -/
theorem IsIrreducible.nonempty_equiv_trivial_or_sign_or_standard_perm_fin_three
    (hthree : (3 : k) ≠ 0) {ρ : Representation k (Equiv.Perm (Fin 3)) V} (hρ : ρ.IsIrreducible) :
    Nonempty (ρ.Equiv (trivial k (Equiv.Perm (Fin 3)) k)) ∨
      Nonempty (ρ.Equiv (ofLinearCharacter (signLinearCharacter k (Fin 3)))) ∨
        Nonempty (ρ.Equiv (standardRepresentation k (Fin 3))) := by
  by_cases hfix : ∃ v ≠ 0, ρ (Equiv.swap 1 2) v = v
  · obtain ⟨v, hv, hv'⟩ := hfix
    have hstd : (augmentationSubrepresentation k (Equiv.Perm (Fin 3))
        (Fin 3)).toRepresentation.IsIrreducible := by
      simpa only [toRepresentation_augmentationSubrepresentation] using
        isIrreducible_standardRepresentation_fin_three hthree
    obtain ⟨f, hf⟩ := exists_nonzero_permutation_intertwiner ρ hv fun g hg ↦ by
      rcases (mem_stabilizer_perm_fin_three_iff 0 g).mp hg with rfl | rfl
      · simp
      · exact hv'
    let e := ofMulActionEquivProdAugmentation k (Equiv.Perm (Fin 3)) (Fin 3)
      (isUnit_iff_ne_zero.mpr (by simpa using hthree))
    let F := f.comp e.symm.toIntertwiningMap
    let a := F.comp (IntertwiningMap.inl k _ _)
    let b := F.comp (IntertwiningMap.inr k _ _)
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      apply hf
      -- Composing the zero intertwining map with either inclusion is definitionally zero,
      -- so `h.1` and `h.2` give the two equalities required by `prod_ext`.
      have hF : F = 0 := IntertwiningMap.prod_ext
        h.1 h.2
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      have hz := DFunLike.congr_fun hF (e x)
      simpa [F] using hz
    rcases hab with ha | hb
    · exact Or.inl ((IsIrreducible.nonempty_equiv_of_ne_zero a ha).map (·.symm))
    · simpa only [toRepresentation_augmentationSubrepresentation] using
        Or.inr (Or.inr ((IsIrreducible.nonempty_equiv_of_ne_zero b hb).map (·.symm)))
  · refine .inr (.inl ((hρ.nonempty_equiv_ofLinearCharacter_iff _).mpr
      (apply_eq_sign_smul_one (LinearMap.ext fun v ↦ ?_))))
    -- The vector `ρ (1 2) v + v` is fixed by `(1 2)`, so it is zero.
    refine eq_neg_of_add_eq_zero_left (by_contra fun hv ↦ hfix ⟨_, hv, ?_⟩)
    rw [map_add, ← mul_apply_eq_comp, ← map_mul, Equiv.swap_mul_self, map_one, one_apply_eq_self,
      add_comm]

end Representation
