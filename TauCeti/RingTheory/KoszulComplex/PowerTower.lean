/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Basic

/-!
# The tower of Koszul complexes on powers

For a finite family `x`, level `n` of `TauCeti.koszulComplex.powerTower` uses the powers
`xᵢ^(n+1)`. The map from level `m` to level `n ≤ m` scales the generators by `xᵢ^(m-n)`.
On zeroth homology these maps are the usual quotient maps
(`TauCeti.koszulComplex.homologyZeroEquivSpan_powerTower_transitionOfLE`).
Higher homology need not vanish for a nonregular sequence.
The cohomological indexing puts the generators in degree `-1` for derived completion.

## References

* [Stacks Project, Tag 0920](https://stacks.math.columbia.edu/tag/0920)
-/

public noncomputable section

open CategoryTheory Opposite HomologicalComplex ComplexShape

namespace TauCeti.koszulComplex

universe u v

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] (x : ι → R)

/-- Scaling by the missing powers intertwines the two linear forms. -/
theorem linearCombination_pow_comp_mulLeft {S : Type*} [CommSemiring S] (y : ι → S)
    {n m : ℕ} (h : n ≤ m) :
    Fintype.linearCombination S (y ^ (n + 1)) ∘ₗ LinearMap.mulLeft S (y ^ (m - n)) =
      Fintype.linearCombination S (y ^ (m + 1)) := by
  have he : m - n + (n + 1) = m + 1 := by omega
  ext v
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.mulLeft_apply,
    Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm _ (v i), mul_assoc, ← pow_add, he]

/-- The strict inverse system of Koszul complexes on successive positive powers of `x`.
The object formula is exposed so that the transition components accept exterior powers. -/
@[expose] def powerTower : ComplexTower.{max u v} R (.down ℕ) where
  obj n := koszulComplex (Fintype.linearCombination R (x ^ (n.unop + 1)))
  map {m n} f := map (LinearMap.mulLeft R (x ^ (m.unop - n.unop)))
    (linearCombination_pow_comp_mulLeft x (leOfHom f.unop))
  map_id n := by
    simp only [Nat.sub_self, pow_zero, LinearMap.mulLeft_one]
    exact map_id
  map_comp {l m n} f g := by
    rw [← map_comp]
    have h := leOfHom f.unop
    have k := leOfHom g.unop
    have he : m.unop - n.unop + (l.unop - m.unop) = l.unop - n.unop := by omega
    congr 1
    rw [← LinearMap.mulLeft_mul, ← pow_add, he]

@[simp]
theorem powerTower_obj (n : ℕᵒᵖ) :
    (powerTower x).obj n = koszulComplex (Fintype.linearCombination R (x ^ (n.unop + 1))) :=
  (rfl)

/-- The transition chain map is induced by coordinatewise multiplication. -/
theorem powerTower_map {m n : ℕᵒᵖ} (f : m ⟶ n) :
    (powerTower x).map f = map (LinearMap.mulLeft R (x ^ (m.unop - n.unop)))
      (linearCombination_pow_comp_mulLeft x (leOfHom f.unop)) :=
  (rfl)

/-- Each component is the exterior power of coordinatewise multiplication. -/
@[simp]
theorem powerTower_map_f {m n : ℕᵒᵖ} (f : m ⟶ n) (k : ℕ) :
    ((powerTower x).map f).f k =
      ModuleCat.ofHom (exteriorPower.map k (LinearMap.mulLeft R (x ^ (m.unop - n.unop)))) := by
  rw [powerTower_map, map_f]

/-- The transitions fix scalars. -/
@[simp↓]
theorem powerTower_map_f_zero {m n : ℕᵒᵖ} (f : m ⟶ n) :
    ((powerTower x).map f).f 0 = 𝟙 (ModuleCat.of R (⋀[R]^0 (ι → R))) := by
  rw [powerTower_map_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (exteriorPower.zeroEquiv R (ι → R)).injective
    (LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality _) z)

/-- From level `m` to level `n`, each generator is scaled by the corresponding
`(m - n)`-th power. -/
@[simp↓]
theorem oneEquiv_powerTower_transitionOfLE {n m : ℕ} (h : n ≤ m) (z : ⋀[R]^1 (ι → R)) :
    exteriorPower.oneEquiv R (ι → R) (((powerTower x).term 1).transitionOfLE h z) =
      x ^ (m - n) * exteriorPower.oneEquiv R (ι → R) z := by
  rw [ModuleTower.transitionOfLE_def, Functor.comp_map, eval_map, powerTower_map_f]
  exact LinearMap.congr_fun
    (exteriorPower.oneEquiv_naturality (LinearMap.mulLeft R (x ^ (m - n)))) z

/-- The generators at level `n+1` map to `xᵢ eᵢ` at level `n`. -/
@[simp↓]
theorem oneEquiv_powerTower_transition (n : ℕ) (z : ⋀[R]^1 (ι → R)) :
    exteriorPower.oneEquiv R (ι → R) (((powerTower x).term 1).transition n z) =
      x * exteriorPower.oneEquiv R (ι → R) z := by
  rw [← ModuleTower.transitionOfLE_succ, oneEquiv_powerTower_transitionOfLE,
    show n.succ - n = 1 by omega, pow_one]

/-- The Koszul power tower in nonpositive cohomological degrees. -/
abbrev cochainPowerTower : ComplexTower.{max u v} R (.up ℤ) :=
  powerTower x ⋙ embeddingDownNat.extendFunctor _

/-- Reindexing identifies the whole cohomology tower with the homological one,
including all transition maps. -/
def cochainPowerTowerHomologyIso (k : ℕ) :
    (cochainPowerTower x).homology (-(k : ℤ)) ≅ (powerTower x).homology k :=
  Functor.isoWhiskerLeft (powerTower x)
    (embeddingDownNat.extendFunctorCompHomologyFunctorIso _ (j := k) (by simp))

@[simp]
theorem cochainPowerTowerHomologyIso_hom_app (k : ℕ) (n : ℕᵒᵖ) :
    (cochainPowerTowerHomologyIso x k).hom.app n =
      (((powerTower x).obj n).extendHomologyIso embeddingDownNat
        (j := k) (j' := -(k : ℤ)) (by simp)).hom := by
  simp [cochainPowerTowerHomologyIso]

@[simp]
theorem cochainPowerTowerHomologyIso_inv_app (k : ℕ) (n : ℕᵒᵖ) :
    (cochainPowerTowerHomologyIso x k).inv.app n =
      (((powerTower x).obj n).extendHomologyIso embeddingDownNat
        (j := k) (j' := -(k : ℤ)) (by simp)).inv := by
  simp [cochainPowerTowerHomologyIso]

-- Match both transition formulas before simplification rewrites the tower objects.
/-- On zeroth homology the transition from `m` to `n` is reduction modulo the
`(n+1)`-st powers of the entries. -/
@[simp↓]
theorem homologyZeroEquivSpan_powerTower_transitionOfLE {n m : ℕ} (h : n ≤ m)
    (z : ((powerTower x).obj (op m)).homology 0) :
    homologyZeroEquivSpan (x ^ (n + 1))
        (((powerTower x).homology 0).transitionOfLE h z) =
      Ideal.Quotient.factor (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
        Ideal.mem_of_dvd _ (pow_dvd_pow (x i) (Nat.succ_le_succ h))
          (Ideal.subset_span (s := Set.range (x ^ (n + 1))) ⟨i, rfl⟩)))
        (homologyZeroEquivSpan (x ^ (m + 1)) z) := by
  rw [ModuleTower.transitionOfLE_def, Functor.comp_map, homologyFunctor_map]
  rw [powerTower_map]
  apply homologyZeroEquivSpan_homologyMap_map

/-- A single step on zeroth homology reduces modulo the preceding powers. -/
@[simp↓]
theorem homologyZeroEquivSpan_powerTower_transition (n : ℕ)
    (z : ((powerTower x).obj (op (n + 1))).homology 0) :
    homologyZeroEquivSpan (x ^ (n + 1)) (((powerTower x).homology 0).transition n z) =
      Ideal.Quotient.factor (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
        Ideal.mem_of_dvd _ (pow_dvd_pow (x i) (Nat.le_succ (n + 1)))
          (Ideal.subset_span (s := Set.range (x ^ (n + 1))) ⟨i, rfl⟩)))
        (homologyZeroEquivSpan (x ^ (n + 2)) z) := by
  rw [← ModuleTower.transitionOfLE_succ]
  exact homologyZeroEquivSpan_powerTower_transitionOfLE x (Nat.le_succ n) z

end TauCeti.koszulComplex
