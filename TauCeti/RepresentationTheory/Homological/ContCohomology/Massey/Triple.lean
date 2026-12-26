/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Heisenberg
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Massey.DefiningSystem

/-!
# Definedness of continuous triple Massey products

For three continuous `1`-cocycles with trivial coefficients, the only choices in a defining
system are its `(0,2)` and `(1,3)` entries. `DefiningSystem.heisenbergCochainsEquiv` identifies
these with independent Heisenberg cochains for the two adjacent pairs. By
`explicitCup11_eq_zero_iff`, this gives `masseyDefined_three_iff_explicitCup11_eq_zero`: the
triple product is defined precisely when both adjacent cup products vanish in `H²`.

This test does not require the value of the system to vanish. In Kraines' sign convention,
the value is the negative of the sum of the two cross terms (`DefiningSystem.value_three`).

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), Introduction and proof of Theorem 7.5.
-/

public section

namespace TauCeti.ContCohomology

variable {Γ R : Type*} [TopologicalSpace Γ] [Ring R] [TopologicalSpace R]
  {χ : Fin 3 → Γ → R}

namespace DefiningSystem

/-- The value of a triple defining system with second superdiagonal `u, v` is the cochain
`-(χ₀ ∪ v + u ∪ χ₂)`. -/
theorem value_three [Mul Γ] (D : DefiningSystem Γ R 3 χ) (g h : Γ) :
    D.value (g, h) = -(χ 0 g * D.entry 1 3 h + D.entry 0 2 g * χ 2 h) := by
  have h01 : D.entry 0 1 = χ 0 := D.entry_castSucc_succ 0
  have h23 : D.entry 2 (Fin.last 3) = χ 2 := D.entry_castSucc_succ 2
  have hI : Finset.Ioo (0 : Fin 4) (Fin.last 3) = {1, 2} := by decide
  rw [value_apply, hI, Finset.sum_pair (by decide), h01, h23, show Fin.last 3 = 3 by decide]

variable [Group Γ] [IsTopologicalAddGroup R] [DistribMulAction Γ R]
  (htriv : ∀ (g : Γ) (r : R), g • r = r) (hχ : ∀ i, χ i ∈ Z1 Γ R)

include htriv in
private theorem secondSuperdiagonal (D : DefiningSystem Γ R 3 χ) (i : Fin 2) :
    IsHeisenbergCochain AddMonoidHom.mul ⟨_, hχ i.castSucc⟩ ⟨_, hχ i.succ⟩
      (D.entry i.castSucc.castSucc i.succ.succ) where
  continuous := D.continuous_entry _ _
  apply_mul g h := by
    have hI : Finset.Ioo i.castSucc.castSucc i.succ.succ = {i.castSucc.succ} := by
      fin_cases i <;> decide
    rw [D.entry_mul _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide), hI,
      Finset.sum_singleton, D.entry_castSucc_succ, Fin.succ_castSucc, D.entry_castSucc_succ]
    simp only [htriv, AddMonoidHom.mul_apply]

include htriv in
private def ofHeisenbergCochains {u v : Γ → R}
    (hu : IsHeisenbergCochain AddMonoidHom.mul ⟨_, hχ 0⟩ ⟨_, hχ 1⟩ u)
    (hv : IsHeisenbergCochain AddMonoidHom.mul ⟨_, hχ 1⟩ ⟨_, hχ 2⟩ v) :
    DefiningSystem Γ R 3 χ where
  entry := ![![0, χ 0, u, 0], ![0, 0, χ 1, v], ![0, 0, 0, χ 2], ![0, 0, 0, 0]]
  continuous_entry i j := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Matrix.cons_val] <;>
      first | exact continuous_const | exact hu.continuous | exact hv.continuous
            | exact (mem_Z1_iff.mp (hχ 0)).1 | exact (mem_Z1_iff.mp (hχ 1)).1
            | exact (mem_Z1_iff.mp (hχ 2)).1
  entry_castSucc_succ i := by fin_cases i <;> simp
  entry_mul i j hij hcorner g h := by
    have cases : i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 2 ∨ i = 1 ∧ j = 3 ∨
        i = 2 ∧ j = 3 := by revert i j; decide
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Matrix.cons_val]
    · rw [show Finset.Ioo (0 : Fin 4) 1 = ∅ by decide, Finset.sum_empty, add_zero]
      exact map_mul_of_smul_eq_self_of_mem_Z1 (hχ 0) (htriv g) h
    · simp only [show Finset.Ioo (0 : Fin 4) 2 = {1} by decide, Finset.sum_singleton,
        Matrix.cons_val]
      exact hu.apply_mul_of_smul_eq_self htriv htriv g h
    · rw [show Finset.Ioo (1 : Fin 4) 2 = ∅ by decide, Finset.sum_empty, add_zero]
      exact map_mul_of_smul_eq_self_of_mem_Z1 (hχ 1) (htriv g) h
    · simp only [show Finset.Ioo (1 : Fin 4) 3 = {2} by decide, Finset.sum_singleton,
        Matrix.cons_val]
      exact hv.apply_mul_of_smul_eq_self htriv htriv g h
    · rw [show Finset.Ioo (2 : Fin 4) 3 = ∅ by decide, Finset.sum_empty, add_zero]
      exact map_mul_of_smul_eq_self_of_mem_Z1 (hχ 2) (htriv g) h
  entry_eq_zero i j hij := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Matrix.cons_val] <;>
      exact absurd hij (by decide)

/-- A defining system for a triple of continuous cocycles with trivial coefficients amounts
to a choice of one Heisenberg cochain for each adjacent pair. -/
def heisenbergCochainsEquiv : DefiningSystem Γ R 3 χ ≃
    {u : Γ → R // IsHeisenbergCochain AddMonoidHom.mul ⟨_, hχ 0⟩ ⟨_, hχ 1⟩ u} ×
    {v : Γ → R // IsHeisenbergCochain AddMonoidHom.mul ⟨_, hχ 1⟩ ⟨_, hχ 2⟩ v} where
  toFun D := (⟨_, secondSuperdiagonal htriv hχ D 0⟩, ⟨_, secondSuperdiagonal htriv hχ D 1⟩)
  invFun p := ofHeisenbergCochains htriv hχ p.1.property p.2.property
  left_inv D := by
    apply DefiningSystem.ext
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ofHeisenbergCochains, Fin.reduceFinMk, Fin.reduceCastSucc, Fin.reduceSucc,
        Matrix.cons_val] <;>
      first | exact (D.entry_eq_zero _ _ (by decide)).symm
            | exact (D.entry_castSucc_succ 0).symm | exact (D.entry_castSucc_succ 1).symm
            | exact (D.entry_castSucc_succ 2).symm
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [ofHeisenbergCochains]

@[simp]
theorem heisenbergCochainsEquiv_apply_fst_coe (D : DefiningSystem Γ R 3 χ) :
    (heisenbergCochainsEquiv htriv hχ D).1.val = D.entry 0 2 := by
  simp [heisenbergCochainsEquiv]

@[simp]
theorem heisenbergCochainsEquiv_apply_snd_coe (D : DefiningSystem Γ R 3 χ) :
    (heisenbergCochainsEquiv htriv hχ D).2.val = D.entry 1 3 := by
  simp [heisenbergCochainsEquiv]

variable (p : {u : Γ → R // IsHeisenbergCochain AddMonoidHom.mul ⟨_, hχ 0⟩ ⟨_, hχ 1⟩ u} ×
    {v : Γ → R // IsHeisenbergCochain AddMonoidHom.mul ⟨_, hχ 1⟩ ⟨_, hχ 2⟩ v})

@[simp]
theorem heisenbergCochainsEquiv_symm_apply_entry_zero_two :
    ((heisenbergCochainsEquiv htriv hχ).symm p).entry 0 2 = p.1.val := by
  rw [← heisenbergCochainsEquiv_apply_fst_coe htriv hχ, Equiv.apply_symm_apply]

@[simp]
theorem heisenbergCochainsEquiv_symm_apply_entry_one_three :
    ((heisenbergCochainsEquiv htriv hχ).symm p).entry 1 3 = p.2.val := by
  rw [← heisenbergCochainsEquiv_apply_snd_coe htriv hχ, Equiv.apply_symm_apply]

end DefiningSystem

/-- A continuous triple Massey product with trivial coefficients is defined if and only if
both adjacent cup products vanish in `H²`. -/
theorem masseyDefined_three_iff_explicitCup11_eq_zero [Group Γ] [ContinuousMul Γ]
    [IsTopologicalRing R] [DistribMulAction Γ R] [ContinuousSMul Γ R]
    (htriv : ∀ (g : Γ) (r : R), g • r = r) (hχ : ∀ i, χ i ∈ Z1 Γ R) :
    MasseyDefined χ ↔
      explicitCup11 Γ R R R AddMonoidHom.mul continuous_mul (by simp only [htriv, implies_true])
        (H1pi Γ R ⟨_, hχ 0⟩) (H1pi Γ R ⟨_, hχ 1⟩) = 0 ∧
      explicitCup11 Γ R R R AddMonoidHom.mul continuous_mul (by simp only [htriv, implies_true])
        (H1pi Γ R ⟨_, hχ 1⟩) (H1pi Γ R ⟨_, hχ 2⟩) = 0 := by
  rw [masseyDefined_iff, (DefiningSystem.heisenbergCochainsEquiv htriv hχ).nonempty_congr,
    nonempty_prod, nonempty_subtype, nonempty_subtype]
  exact and_congr (explicitCup11_eq_zero_iff _ _ _ _).symm (explicitCup11_eq_zero_iff _ _ _ _).symm

end TauCeti.ContCohomology
