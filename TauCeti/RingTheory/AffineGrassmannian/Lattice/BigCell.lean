/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded.BaseChange
public import TauCeti.RingTheory.LaurentSeries.PrincipalPart
import TauCeti.Algebra.Algebra.Quasiregular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Pi

/-!
# The big cell of the loop Grassmannian of `GL_ι`

Let `A` be a commutative ring and `ι` a finite type. The *negative loop group*
`L⁻⁻GL_ι(A)` (`TauCeti.LaurentSeries.negativeLoopSubgroup A ι`) consists of the matrices
`g ∈ GL_ι(A⸨X⸩)` such that `g - 1` and `g⁻¹ - 1` have their entries in the principal parts
`X⁻¹ A[X⁻¹]` (`TauCeti.LaurentSeries.principalPartSubmodule A A 0`). Equivalently, `g` and `g⁻¹`
have entries in `A[X⁻¹]` and `g` reduces to `1` at `X⁻¹ = 0`, so that `L⁻⁻GL_ι(A)` is the kernel of
`GL_ι(A[X⁻¹]) → GL_ι(A)`. Its only element in the image of `GL_ι(A⟦X⟧)` is `1`
(`TauCeti.LaurentSeries.negativeLoopSubgroup_inf_range_map_eq_bot`).

The *big cell* (`TauCeti.ProjectiveLattice.bigCell A ι`) is the set of lattices `Λ ⊆ A⸨X⸩^ι`
(finite projective `A⟦X⟧`-lattices, the `A`-points of the loop Grassmannian of `GL_ι`) that are
complementary, as `A`-modules, to `X⁻¹ A[X⁻¹]^ι`
(`TauCeti.LaurentSeries.piPrincipalPartSubmodule A ι 0`). The main theorem,
`TauCeti.ProjectiveLattice.mem_bigCell_iff_exists`, identifies these with the lattices
`g A⟦X⟧^ι` for `g ∈ L⁻⁻GL_ι(A)`, and `g` is unique
(`TauCeti.ProjectiveLattice.smul_standard_injOn`). So the big cell is the orbit of the standard
lattice under the negative loop group, and `g ↦ g A⟦X⟧^ι` is a bijection from the group onto it
(`TauCeti.ProjectiveLattice.negativeLoopSubgroupEquivBigCell`).

For the converse direction, write each basis vector as `eᵢ = λᵢ + νᵢ` with `λᵢ ∈ Λ` and
`νᵢ ∈ X⁻¹ A[X⁻¹]^ι`, and let `g` be the matrix with columns `λᵢ`, so that `g - 1` has entries in
`X⁻¹ A[X⁻¹]`. Removing terms one exponent at a time shows that every vector of `Λ` with no terms
at or above `Xᵐ` lies in `g A⟦X⟧^ι`; the vectors `Xᴺ eᵢ` of `Λ`, for a pole bound `N` of `Λ`
(`TauCeti.ProjectiveLattice.exists_isBounded`), then give a right inverse `X⁻ᴺ W` of `g`, and
`Λ = g A⟦X⟧^ι`. Finally `g⁻¹` preserves `X⁻¹ A[X⁻¹]^ι` because `Λ` meets it only in `0`. The
coefficient ring is arbitrary; nonreduced rings are allowed.

## Main declarations

* `TauCeti.LaurentSeries.negativeLoopSubgroup A ι`: the negative loop group `L⁻⁻GL_ι(A)`, defined
  over any ring `A`.
* `TauCeti.LaurentSeries.map_mem_negativeLoopSubgroup`: it is natural in `A`.
* `TauCeti.ProjectiveLattice.bigCell A ι`: the lattices complementary to `X⁻¹ A[X⁻¹]^ι`.
* `TauCeti.ProjectiveLattice.mem_bigCell_iff_exists`: the big cell is the orbit
  `L⁻⁻GL_ι(A) · A⟦X⟧^ι`.
* `TauCeti.ProjectiveLattice.negativeLoopSubgroupEquivBigCell`: `g ↦ g A⟦X⟧^ι` is a bijection
  from the negative loop group onto the big cell.
* `TauCeti.ProjectiveLattice.baseChange_mem_bigCell`: base change along `A → B` preserves the big
  cell.

## References

* A. Pressley, G. Segal, *Loop groups*, Chapter 8 (the big cell and the Birkhoff factorization).
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

open scoped LaurentSeries Matrix PowerSeries
open HahnSeries

namespace TauCeti.LaurentSeries

section Ring

variable {A : Type*} [Ring A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `M - 1` and `N - 1` have entries in `X⁻¹ A[X⁻¹]`, so does `M N - 1`. -/
private theorem mul_sub_one_mem {M N : Matrix ι ι A⸨X⸩}
    (hM : ∀ i j, (M - 1) i j ∈ principalPartSubmodule A A 0)
    (hN : ∀ i j, (N - 1) i j ∈ principalPartSubmodule A A 0) (i j : ι) :
    (M * N - 1) i j ∈ principalPartSubmodule A A 0 := by
  rw [mul_sub_one_eq_add_add_mul, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
  refine add_mem (add_mem (hM i j) (hN i j)) (Submodule.sum_mem _ fun k _ ↦ ?_)
  exact principalPartSubmodule_monotone (by norm_num)
    (mul_mem_principalPartSubmodule (hM i k) (hN k j))

variable (A ι) in
/-- The negative loop group `L⁻⁻GL_ι(A)`: the matrices `g ∈ GL_ι(A⸨X⸩)` such that `g - 1` and
`g⁻¹ - 1` have entries in `X⁻¹ A[X⁻¹]`. These are the elements of `GL_ι(A[X⁻¹])` that reduce to
`1` at `X⁻¹ = 0`. -/
def negativeLoopSubgroup : Subgroup (GL ι A⸨X⸩) where
  carrier := {g | (∀ i j, ((g : Matrix ι ι A⸨X⸩) - 1) i j ∈ principalPartSubmodule A A 0) ∧
    ∀ i j, ((↑g⁻¹ : Matrix ι ι A⸨X⸩) - 1) i j ∈ principalPartSubmodule A A 0}
  one_mem' := by simp
  mul_mem' {g h} hg hh := ⟨by rw [Units.val_mul]; exact mul_sub_one_mem hg.1 hh.1,
    by rw [mul_inv_rev, Units.val_mul]; exact mul_sub_one_mem hh.2 hg.2⟩
  inv_mem' {g} hg := ⟨hg.2, by simpa using hg.1⟩

theorem mem_negativeLoopSubgroup_iff {g : GL ι A⸨X⸩} :
    g ∈ negativeLoopSubgroup A ι ↔
      (∀ i j, ((g : Matrix ι ι A⸨X⸩) - 1) i j ∈ principalPartSubmodule A A 0) ∧
        ∀ i j, ((↑g⁻¹ : Matrix ι ι A⸨X⸩) - 1) i j ∈ principalPartSubmodule A A 0 :=
  Iff.rfl

omit [Fintype ι] in
/-- A matrix `M` such that `M - 1` has entries in `X⁻¹ A[X⁻¹]` has entries in `A[X⁻¹]`. -/
private theorem mem_principalPartSubmodule_one_of_sub_one_mem {M : Matrix ι ι A⸨X⸩}
    (hM : ∀ i j, (M - 1) i j ∈ principalPartSubmodule A A 0) (i j : ι) :
    M i j ∈ principalPartSubmodule A A (0 + 1) := by
  rw [← sub_add_cancel (M i j) ((1 : Matrix ι ι A⸨X⸩) i j), zero_add, ← Matrix.sub_apply]
  refine add_mem (principalPartSubmodule_monotone zero_le_one (hM i j)) ?_
  rw [Matrix.one_apply]
  split_ifs
  exacts [one_mem_principalPartSubmodule zero_lt_one, zero_mem _]

/-- A matrix `M` such that `M - 1` has entries in `X⁻¹ A[X⁻¹]` preserves `P_a(A)^ι`. -/
private theorem mulVec_mem_of_sub_one_mem {M : Matrix ι ι A⸨X⸩}
    (hM : ∀ i j, (M - 1) i j ∈ principalPartSubmodule A A 0) {a : ℤ} {v : ι → A⸨X⸩}
    (hv : v ∈ piPrincipalPartSubmodule A ι a) : M *ᵥ v ∈ piPrincipalPartSubmodule A ι a := by
  simpa only [zero_add] using
    mulVec_mem_piPrincipalPartSubmodule (mem_principalPartSubmodule_one_of_sub_one_mem hM) hv

/-- An element of the negative loop group preserves `P_a(A)^ι`. -/
theorem mulVec_mem_piPrincipalPartSubmodule_of_mem_negativeLoopSubgroup {g : GL ι A⸨X⸩}
    (hg : g ∈ negativeLoopSubgroup A ι) {a : ℤ} {v : ι → A⸨X⸩}
    (hv : v ∈ piPrincipalPartSubmodule A ι a) :
    (g : Matrix ι ι A⸨X⸩) *ᵥ v ∈ piPrincipalPartSubmodule A ι a :=
  mulVec_mem_of_sub_one_mem hg.1 hv

end Ring

section CommRing

variable {A : Type*} [CommRing A] {ι : Type*}

/-- The vectors `Xᵃ A⟦X⟧^ι` and the vectors `P_a(A)^ι` with terms below `a` are complements. -/
theorem isCompl_piLattice_piPrincipalPartSubmodule (a : ℤ) :
    IsCompl ((piLattice A ι a).restrictScalars A) (piPrincipalPartSubmodule A ι a) := by
  have h : (piLattice A ι a).restrictScalars A = Submodule.pi Set.univ fun _ ↦ lattice A A a := by
    ext
    simp only [Submodule.restrictScalars_mem, mem_piLattice_iff, Submodule.mem_pi, Set.mem_univ,
      true_imp_iff]
  exact h ▸ Submodule.isCompl_pi_univ_iff.mpr fun _ ↦ isCompl_lattice_principalPartSubmodule a

variable [Fintype ι] [DecidableEq ι]

/-- The only element of the negative loop group in the image of `GL_ι(A⟦X⟧) → GL_ι(A⸨X⸩)` is
`1`. -/
theorem negativeLoopSubgroup_inf_range_map_eq_bot :
    negativeLoopSubgroup A ι ⊓ (Matrix.GeneralLinearGroup.map (algebraMap A⟦X⟧ A⸨X⸩)).range =
      ⊥ := by
  refine eq_bot_iff.mpr fun g ⟨hg, ⟨g', hg'⟩⟩ ↦ Subgroup.mem_bot.mpr <| Units.ext <| Matrix.ext
    fun i j ↦ sub_eq_zero.mp ?_
  refine Submodule.disjoint_def.mp (disjoint_lattice_principalPartSubmodule 0) _ ?_
    (Matrix.sub_apply (A := (g : Matrix ι ι A⸨X⸩)) .. ▸ hg.1 i j)
  rw [← hg', Matrix.GeneralLinearGroup.map_apply, Units.val_one, Matrix.one_apply]
  refine sub_mem (mem_lattice_zero_iff.mpr
    ⟨(g' : Matrix ι ι A⟦X⟧) i j, by simp [_root_.LaurentSeries.coe_algebraMap]⟩) ?_
  split_ifs
  exacts [mem_lattice_zero_iff.mpr ⟨1, by simp⟩, zero_mem _]

/-- A ring homomorphism `A → B` maps the negative loop group of `A` into that of `B`. -/
theorem map_mem_negativeLoopSubgroup {B : Type*} [CommRing B] (f : A →+* B) {g : GL ι A⸨X⸩}
    (hg : g ∈ negativeLoopSubgroup A ι) :
    Matrix.GeneralLinearGroup.map (mapRingHom f) g ∈ negativeLoopSubgroup B ι := by
  have key {M : GL ι A⸨X⸩}
      (hM : ∀ i j, ((M : Matrix ι ι A⸨X⸩) - 1) i j ∈ principalPartSubmodule A A 0) (i j : ι) :
      (((Matrix.GeneralLinearGroup.map (mapRingHom f) M : GL ι B⸨X⸩) : Matrix ι ι B⸨X⸩) - 1) i j ∈
        principalPartSubmodule B B 0 := by
    have h1 : (1 : Matrix ι ι B⸨X⸩) i j = mapRingHom f ((1 : Matrix ι ι A⸨X⸩) i j) := by
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [Matrix.sub_apply, Matrix.GeneralLinearGroup.map_apply, h1, ← map_sub, ← Matrix.sub_apply]
    exact mapRingHom_mem_principalPartSubmodule f (hM i j)
  exact ⟨key hg.1, by simpa only [← map_inv] using key hg.2⟩

end CommRing

end TauCeti.LaurentSeries

namespace TauCeti.ProjectiveLattice

open TauCeti.LaurentSeries

variable {A : Type*} [CommRing A] {ι : Type*}

variable (A ι) in
/-- The big cell of the loop Grassmannian of `GL_ι`: the lattices `Λ ⊆ A⸨X⸩^ι` complementary, as
`A`-submodules, to the principal parts `X⁻¹ A[X⁻¹]^ι`. -/
def bigCell : Set (ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)) :=
  {Λ | IsCompl (Λ.toSubmodule.restrictScalars A) (piPrincipalPartSubmodule A ι 0)}

theorem mem_bigCell_iff {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)} :
    Λ ∈ bigCell A ι ↔ IsCompl (Λ.toSubmodule.restrictScalars A) (piPrincipalPartSubmodule A ι 0) :=
  Iff.rfl

/-- A lattice lies in the big cell exactly when it meets `P_0(A)^ι` only in `0` and every vector
is the sum of a vector of the lattice and one of `P_0(A)^ι`. -/
theorem mem_bigCell_iff_forall {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)} :
    Λ ∈ bigCell A ι ↔ (∀ y ∈ Λ, y ∈ piPrincipalPartSubmodule A ι 0 → y = 0) ∧
      ∀ v, ∃ y ∈ Λ, ∃ n ∈ piPrincipalPartSubmodule A ι 0, y + n = v := by
  rw [mem_bigCell_iff, isCompl_iff, Submodule.disjoint_def, codisjoint_iff,
    Submodule.eq_top_iff']
  simp only [Submodule.restrictScalars_mem, mem_toSubmodule, Submodule.mem_sup]

/-- The standard lattice `A⟦X⟧^ι` lies in the big cell. -/
theorem standard_mem_bigCell [Finite ι] : standard A⟦X⟧ A⸨X⸩ ι ∈ bigCell A ι := by
  rw [mem_bigCell_iff, toSubmodule_standard_eq_piLattice_zero]
  exact isCompl_piLattice_piPrincipalPartSubmodule 0

variable [Fintype ι] [DecidableEq ι]

/-- The negative loop group preserves the big cell. -/
theorem smul_mem_bigCell {g : GL ι A⸨X⸩} (hg : g ∈ negativeLoopSubgroup A ι)
    {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)} (hΛ : Λ ∈ bigCell A ι) : g • Λ ∈ bigCell A ι := by
  obtain ⟨hdisj, hdec⟩ := mem_bigCell_iff_forall.mp hΛ
  refine mem_bigCell_iff_forall.mpr ⟨fun y hy hyN ↦ ?_, fun v ↦ ?_⟩
  · -- `g⁻¹ y` lies in `Λ` and in `P_0(A)^ι`.
    rw [← Matrix.GeneralLinearGroup.mulVec_inv_mulVec g y, hdisj _ (mem_GL_smul.mp hy)
      (mulVec_mem_piPrincipalPartSubmodule_of_mem_negativeLoopSubgroup (inv_mem hg) hyN),
      Matrix.mulVec_zero]
  · -- Split `g⁻¹ v = p + n` and apply `g`.
    obtain ⟨p, hp, n, hn, hpn⟩ := hdec ((↑g⁻¹ : Matrix ι ι A⸨X⸩) *ᵥ v)
    refine ⟨(g : Matrix ι ι A⸨X⸩) *ᵥ p, ?_, (g : Matrix ι ι A⸨X⸩) *ᵥ n,
      mulVec_mem_piPrincipalPartSubmodule_of_mem_negativeLoopSubgroup hg hn, ?_⟩
    · rwa [mem_GL_smul, Matrix.GeneralLinearGroup.inv_mulVec_mulVec]
    · rw [← Matrix.mulVec_add, hpn, Matrix.GeneralLinearGroup.mulVec_inv_mulVec]

/-- Translates of the standard lattice by the negative loop group lie in the big cell. -/
theorem smul_standard_mem_bigCell {g : GL ι A⸨X⸩} (hg : g ∈ negativeLoopSubgroup A ι) :
    g • standard A⟦X⟧ A⸨X⸩ ι ∈ bigCell A ι :=
  smul_mem_bigCell hg standard_mem_bigCell

section Converse

variable {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)} {M : Matrix ι ι A⸨X⸩}

/-- If every vector is the sum of a vector of `Λ` and one of `P_0(A)^ι`, then some matrix `M`, with
`M - 1` having entries in `X⁻¹ A[X⁻¹]`, sends `A⟦X⟧^ι` into `Λ`: its columns are the components
`λᵢ ∈ Λ` of the splittings `eᵢ = λᵢ + νᵢ` of the basis vectors. -/
private theorem exists_sub_one_mem_and_mulVec_mem
    (hΛ : ∀ v, ∃ y ∈ Λ, ∃ n ∈ piPrincipalPartSubmodule A ι 0, y + n = v) :
    ∃ M : Matrix ι ι A⸨X⸩, (∀ i j, (M - 1) i j ∈ principalPartSubmodule A A 0) ∧
      ∀ w ∈ piLattice A ι 0, M *ᵥ w ∈ Λ := by
  choose lam hlam nu hnu hlamnu using fun i ↦ hΛ (Pi.single i 1)
  refine ⟨Matrix.of fun j i ↦ lam i j, fun j i ↦ ?_, fun w hw ↦ ?_⟩
  · have h1 : (1 : Matrix ι ι A⸨X⸩) j i = (lam i + nu i) j := by
      rw [hlamnu, Matrix.one_apply, Pi.single_apply]
    rw [Matrix.sub_apply, Matrix.of_apply, h1, Pi.add_apply, sub_add_cancel_left]
    exact neg_mem (mem_piPrincipalPartSubmodule_iff.mp (hnu i) j)
  · have h : (piLattice A ι 0).map ((Matrix.of fun j i ↦ lam i j).mulVecLin.restrictScalars A⟦X⟧) ≤
        Λ.toSubmodule := by
      rw [← toSubmodule_standard_eq_piLattice_zero, toSubmodule_standard_eq_span,
        Submodule.map_span_le]
      rintro _ ⟨i, rfl⟩
      rw [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      have hcol : (Matrix.of fun j i ↦ lam i j).col i = lam i := by
        ext j
        rw [Matrix.col_apply, Matrix.of_apply]
      exact mem_toSubmodule.mpr (hcol ▸ hlam i)
    exact h (Submodule.mem_map_of_mem hw)

/-- Let `Λ` meet `P_0(A)^ι` only in `0`, and let `M` send `A⟦X⟧^ι` into `Λ`, with `M - 1` having
entries in `X⁻¹ A[X⁻¹]`. Then every vector of `Λ` with no terms at or above `Xᵐ` is `M w` for some
`w ∈ A⟦X⟧^ι`. The terms `c Xᵐ⁻¹` are removed one exponent at a time, using that `M (c Xᵐ⁻¹)` is
`c Xᵐ⁻¹` up to terms below `Xᵐ⁻¹`. -/
private theorem exists_mulVec_eq_of_mem_piPrincipalPartSubmodule
    (hM : ∀ i j, (M - 1) i j ∈ principalPartSubmodule A A 0)
    (hMΛ : ∀ w ∈ piLattice A ι 0, M *ᵥ w ∈ Λ)
    (hΛ : ∀ y ∈ Λ, y ∈ piPrincipalPartSubmodule A ι 0 → y = 0) (m : ℕ) {y : ι → A⸨X⸩}
    (hy : y ∈ Λ) (hym : y ∈ piPrincipalPartSubmodule A ι m) :
    ∃ w ∈ piLattice A ι 0, M *ᵥ w = y := by
  induction m generalizing y with
  | zero => exact ⟨0, zero_mem _, by rw [Matrix.mulVec_zero, hΛ y hy (by simpa using hym)]⟩
  | succ m ih =>
    -- Subtract `M w₀`, where `w₀` collects the terms of `y` at `Xᵐ`.
    let w₀ : ι → A⸨X⸩ := fun k ↦ single (m : ℤ) ((y k).coeff m)
    have hw₀ : w₀ ∈ piLattice A ι 0 :=
      mem_piLattice_iff.mpr fun k ↦ single_mem_lattice (by omega) _
    have hw₀' : w₀ ∈ piPrincipalPartSubmodule A ι (m + 1) :=
      mem_piPrincipalPartSubmodule_iff.mpr fun k ↦
        single_mem_principalPartSubmodule_iff.mpr (Or.inr (by omega))
    have hyw : y - w₀ ∈ piPrincipalPartSubmodule A ι m := by
      refine mem_piPrincipalPartSubmodule_iff.mpr fun k ↦
        mem_principalPartSubmodule_iff.mpr fun n hn ↦ ?_
      rcases hn.lt_or_eq with hn | rfl
      · rw [Pi.sub_apply, coeff_sub, coeff_single_of_ne hn.ne',
          coeff_eq_zero_of_mem_principalPartSubmodule (mem_piPrincipalPartSubmodule_iff.mp hym k)
            (by push_cast; omega), sub_zero]
      · simp [w₀]
    have hMw : (M - 1) *ᵥ w₀ ∈ piPrincipalPartSubmodule A ι m := by
      have h := mulVec_mem_piPrincipalPartSubmodule (a := -1) (by simpa using hM) hw₀'
      rwa [show (-1 : ℤ) + (m + 1) = m by ring] at h
    obtain ⟨w, hw, hw'⟩ := ih (sub_mem hy (hMΛ w₀ hw₀)) (by
      rw [← sub_add_cancel M 1, Matrix.add_mulVec, Matrix.one_mulVec, sub_add_eq_sub_sub_swap]
      exact sub_mem hyw hMw)
    exact ⟨w + w₀, add_mem hw hw₀, by rw [Matrix.mulVec_add, hw', sub_add_cancel]⟩

/-- In the situation of `exists_mulVec_eq_of_mem_piPrincipalPartSubmodule`, if `Xᴺ A⟦X⟧^ι ⊆ Λ`, then
`M` has a right inverse with entries in `X⁻ᴺ A⟦X⟧`: it is `X⁻ᴺ W`, where `M` sends the columns of
`W` in `A⟦X⟧^ι` to the vectors `Xᴺ eᵢ` of `Λ`. -/
private theorem exists_mul_eq_one (hM : ∀ i j, (M - 1) i j ∈ principalPartSubmodule A A 0)
    (hMΛ : ∀ w ∈ piLattice A ι 0, M *ᵥ w ∈ Λ)
    (hΛ : ∀ y ∈ Λ, y ∈ piPrincipalPartSubmodule A ι 0 → y = 0) {N : ℕ}
    (hN : piLattice A ι N ≤ Λ.toSubmodule) :
    ∃ M' : Matrix ι ι A⸨X⸩, M * M' = 1 ∧ ∀ i j, M' i j ∈ lattice A A (-N) := by
  have hXN (i : ι) : ∃ w ∈ piLattice A ι 0, M *ᵥ w = Pi.single i (single (N : ℤ) 1) := by
    refine exists_mulVec_eq_of_mem_piPrincipalPartSubmodule hM hMΛ hΛ (N + 1)
      (mem_toSubmodule.mp (hN (mem_piLattice_iff.mpr fun j ↦ ?_)))
      (mem_piPrincipalPartSubmodule_iff.mpr fun j ↦ ?_)
    · rw [Pi.single_apply]
      split_ifs
      exacts [single_mem_lattice le_rfl 1, zero_mem _]
    · rw [Pi.single_apply]
      split_ifs
      exacts [single_mem_principalPartSubmodule_iff.mpr (Or.inr (by omega)), zero_mem _]
  choose w hw hwX using hXN
  refine ⟨single (-(N : ℤ)) (1 : A) • Matrix.of fun j i ↦ w i j, ?_, fun j i ↦ ?_⟩
  · ext j i
    have h := congrFun (hwX i) j
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct] at h
    simp only [Matrix.of_apply, h, Pi.single_apply, Matrix.one_apply]
    split_ifs <;> simp [single_mul_single]
  · rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    simpa only [add_zero] using mul_mem_lattice (single_mem_lattice (le_refl (-(N : ℤ))) (1 : A))
      (mem_piLattice_iff.mp (hw i) j)

/-- If `g` sends `A⟦X⟧^ι` into `Λ`, with `g - 1` having entries in `X⁻¹ A[X⁻¹]`, and `Λ` meets
`P_0(A)^ι` only in `0`, then `g⁻¹ - 1` also has entries in `X⁻¹ A[X⁻¹]`. Indeed `g⁻¹` preserves
`P_0(A)^ι`: if `g⁻¹ n = p + q` with `p ∈ A⟦X⟧^ι` and `q ∈ P_0(A)^ι`, then `g p ∈ Λ ∩ P_0(A)^ι`
vanishes. -/
private theorem inv_sub_one_mem {g : GL ι A⸨X⸩}
    (hg : ∀ i j, ((g : Matrix ι ι A⸨X⸩) - 1) i j ∈ principalPartSubmodule A A 0)
    (hgΛ : ∀ w ∈ piLattice A ι 0, (g : Matrix ι ι A⸨X⸩) *ᵥ w ∈ Λ)
    (hΛ : ∀ y ∈ Λ, y ∈ piPrincipalPartSubmodule A ι 0 → y = 0) (i j : ι) :
    ((↑g⁻¹ : Matrix ι ι A⸨X⸩) - 1) i j ∈ principalPartSubmodule A A 0 := by
  have hginvN (n : ι → A⸨X⸩) (hn : n ∈ piPrincipalPartSubmodule A ι 0) :
      (↑g⁻¹ : Matrix ι ι A⸨X⸩) *ᵥ n ∈ piPrincipalPartSubmodule A ι 0 := by
    obtain ⟨p, q, hp, hq, hpq⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
      (isCompl_piLattice_piPrincipalPartSubmodule 0).codisjoint ((↑g⁻¹ : Matrix ι ι A⸨X⸩) *ᵥ n)
    have hgq := mulVec_mem_of_sub_one_mem hg hq
    have hgp : (g : Matrix ι ι A⸨X⸩) *ᵥ p = 0 := by
      refine hΛ _ (hgΛ p hp) ?_
      rw [eq_sub_of_add_eq (by
          rw [← Matrix.mulVec_add, hpq, Matrix.GeneralLinearGroup.mulVec_inv_mulVec] :
        (g : Matrix ι ι A⸨X⸩) *ᵥ p + (g : Matrix ι ι A⸨X⸩) *ᵥ q = n)]
      exact sub_mem hn hgq
    have hp0 : p = 0 := by
      rw [← Matrix.GeneralLinearGroup.inv_mulVec_mulVec g p, hgp, Matrix.mulVec_zero]
    rwa [← hpq, hp0, zero_add]
  -- The `j`-th column of `g⁻¹ - 1 = -g⁻¹ (g - 1)` is `-g⁻¹` applied to that of `g - 1`.
  have h : (↑g⁻¹ : Matrix ι ι A⸨X⸩) - 1 =
      -((↑g⁻¹ : Matrix ι ι A⸨X⸩) * ((g : Matrix ι ι A⸨X⸩) - 1)) := by
    rw [mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, neg_sub]
  have hcol : ((g : Matrix ι ι A⸨X⸩) - 1) *ᵥ Pi.single j 1 ∈ piPrincipalPartSubmodule A ι 0 := by
    rw [Matrix.mulVec_single_one]
    exact mem_piPrincipalPartSubmodule_iff.mpr fun k ↦ by simpa only [Matrix.col_apply] using hg k j
  have hj := neg_mem (hginvN _ hcol)
  rw [Matrix.mulVec_mulVec, ← Matrix.neg_mulVec, ← h, Matrix.mulVec_single_one] at hj
  simpa only [Matrix.col_apply] using mem_piPrincipalPartSubmodule_iff.mp hj i

/-- In the situation of `exists_mulVec_eq_of_mem_piPrincipalPartSubmodule`, for an invertible `g`,
if `Xᴺ A⟦X⟧^ι ⊆ Λ` and `g⁻¹` has entries in `X⁻ᴺ A⟦X⟧`, then `Λ = g A⟦X⟧^ι`: a vector `y ∈ Λ` is its
truncation below `Xᴺ`, which lies in `g A⟦X⟧^ι`, plus a vector of `Xᴺ A⟦X⟧^ι`, which `g⁻¹` sends
into `A⟦X⟧^ι`. -/
private theorem smul_standard_eq {g : GL ι A⸨X⸩}
    (hg : ∀ i j, ((g : Matrix ι ι A⸨X⸩) - 1) i j ∈ principalPartSubmodule A A 0)
    (hgΛ : ∀ w ∈ piLattice A ι 0, (g : Matrix ι ι A⸨X⸩) *ᵥ w ∈ Λ)
    (hΛ : ∀ y ∈ Λ, y ∈ piPrincipalPartSubmodule A ι 0 → y = 0) {N : ℕ}
    (hN : piLattice A ι N ≤ Λ.toSubmodule)
    (hinv : ∀ i j, (↑g⁻¹ : Matrix ι ι A⸨X⸩) i j ∈ lattice A A (-N)) :
    g • standard A⟦X⟧ A⸨X⸩ ι = Λ := by
  refine ext fun y ↦ ?_
  rw [mem_GL_smul, ← mem_toSubmodule, toSubmodule_standard_eq_piLattice_zero]
  refine ⟨fun hy ↦ Matrix.GeneralLinearGroup.mulVec_inv_mulVec g y ▸ hgΛ _ hy,
    fun hy ↦ ?_⟩
  -- Split `y` into its truncation `t` below `Xᴺ` and the rest `y - t ∈ Xᴺ A⟦X⟧^ι ⊆ Λ`.
  let t : ι → A⸨X⸩ := fun j ↦ truncLT (N : ℤ) (y j)
  have hr : y - t ∈ piLattice A ι N :=
    mem_piLattice_iff.mpr fun j ↦ sub_truncLT_mem_lattice (N : ℤ) (y j)
  obtain ⟨wt, hwt, hwt'⟩ : ∃ wt ∈ piLattice A ι 0, (g : Matrix ι ι A⸨X⸩) *ᵥ wt = t :=
    exists_mulVec_eq_of_mem_piPrincipalPartSubmodule hg hgΛ hΛ N
      (by simpa using sub_mem hy (mem_toSubmodule.mp (hN hr)))
      (mem_piPrincipalPartSubmodule_iff.mpr fun j ↦
        truncLT_mem_principalPartSubmodule (N : ℤ) (y j))
  rw [← sub_add_cancel y t, Matrix.mulVec_add]
  refine add_mem ?_ (by rwa [← hwt', Matrix.GeneralLinearGroup.inv_mulVec_mulVec])
  have h := mulVec_mem_piLattice hinv hr
  rwa [neg_add_cancel] at h

/-- **Lattices of the big cell are negative loop translates.** Every lattice of the big cell is
`g A⟦X⟧^ι` for some `g` in the negative loop group. -/
theorem exists_mem_negativeLoopSubgroup_smul_standard_eq (hΛ : Λ ∈ bigCell A ι) :
    ∃ g ∈ negativeLoopSubgroup A ι, g • standard A⟦X⟧ A⸨X⸩ ι = Λ := by
  obtain ⟨hdisj, hdec⟩ := mem_bigCell_iff_forall.mp hΛ
  obtain ⟨M, hM, hMΛ⟩ := exists_sub_one_mem_and_mulVec_mem hdec
  obtain ⟨N, hN⟩ := Λ.exists_isBounded
  obtain ⟨M', hMM', hM'⟩ := exists_mul_eq_one hM hMΛ hdisj (isBounded_iff.mp hN).1
  let g : GL ι A⸨X⸩ := ⟨M, M', hMM', mul_eq_one_comm.mp hMM'⟩
  exact ⟨g, ⟨hM, inv_sub_one_mem (g := g) hM hMΛ hdisj⟩,
    smul_standard_eq (g := g) hM hMΛ hdisj (isBounded_iff.mp hN).1
      (by simpa only [g, Units.inv_mk] using hM')⟩

end Converse

/-- **The big cell.** A lattice `Λ ⊆ A⸨X⸩^ι` is complementary to `X⁻¹ A[X⁻¹]^ι` exactly when it is
`g A⟦X⟧^ι` for some `g` in the negative loop group. -/
theorem mem_bigCell_iff_exists {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)} :
    Λ ∈ bigCell A ι ↔ ∃ g ∈ negativeLoopSubgroup A ι, g • standard A⟦X⟧ A⸨X⸩ ι = Λ :=
  ⟨exists_mem_negativeLoopSubgroup_smul_standard_eq, by
    rintro ⟨g, hg, rfl⟩
    exact smul_standard_mem_bigCell hg⟩

/-- Distinct elements of the negative loop group move the standard lattice to distinct lattices. -/
theorem smul_standard_injOn :
    Set.InjOn (fun g : GL ι A⸨X⸩ ↦ g • standard A⟦X⟧ A⸨X⸩ ι) (negativeLoopSubgroup A ι) := by
  intro g hg g' hg' h
  have h' : g⁻¹ * g' ∈ negativeLoopSubgroup A ι ⊓
      (Matrix.GeneralLinearGroup.map (algebraMap A⟦X⟧ A⸨X⸩)).range :=
    ⟨(negativeLoopSubgroup A ι).mul_mem ((negativeLoopSubgroup A ι).inv_mem hg) hg',
      smul_standard_eq_smul_standard_iff.mp h⟩
  rwa [negativeLoopSubgroup_inf_range_map_eq_bot, Subgroup.mem_bot, inv_mul_eq_one] at h'

variable (A ι) in
/-- The bijection `g ↦ g A⟦X⟧^ι` from the negative loop group onto the big cell. -/
noncomputable def negativeLoopSubgroupEquivBigCell : negativeLoopSubgroup A ι ≃ bigCell A ι :=
  Equiv.ofBijective
    (fun g ↦ ⟨(g : GL ι A⸨X⸩) • standard A⟦X⟧ A⸨X⸩ ι, smul_standard_mem_bigCell g.property⟩)
    ⟨fun g g' h ↦
      Subtype.ext (smul_standard_injOn g.property g'.property (congrArg Subtype.val h)),
      fun Λ ↦
        let ⟨g, hg, h⟩ := exists_mem_negativeLoopSubgroup_smul_standard_eq Λ.property
        ⟨⟨g, hg⟩, Subtype.ext h⟩⟩

@[simp]
theorem coe_negativeLoopSubgroupEquivBigCell_apply (g : negativeLoopSubgroup A ι) :
    (negativeLoopSubgroupEquivBigCell A ι g : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)) =
      (g : GL ι A⸨X⸩) • standard A⟦X⟧ A⸨X⸩ ι :=
  (rfl)

/-- The inverse bijection sends a lattice `Λ` of the big cell to the `g` with `g A⟦X⟧^ι = Λ`. -/
@[simp]
theorem negativeLoopSubgroupEquivBigCell_symm_smul_standard (Λ : bigCell A ι) :
    ((negativeLoopSubgroupEquivBigCell A ι).symm Λ : GL ι A⸨X⸩) • standard A⟦X⟧ A⸨X⸩ ι = Λ := by
  rw [← coe_negativeLoopSubgroupEquivBigCell_apply, Equiv.apply_symm_apply]

section BaseChange

attribute [local instance] instAlgebraPowerSeries instAlgebraLaurentSeries
  instIsScalarTowerPowerSeriesLaurentSeries
  instIsLocalizationPowerSeriesAlgebraMapSubmonoidPowersXLaurentSeries

omit [Fintype ι] [DecidableEq ι] in
/-- Extension of the coefficient ring preserves the big cell. -/
theorem baseChange_mem_bigCell [Finite ι] {B : Type*} [CommRing B] [Algebra A B]
    {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)} (hΛ : Λ ∈ bigCell A ι) :
    Λ.baseChange B⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
      (.finitePow ι (.linearMap A⸨X⸩ B⸨X⸩)) ∈ bigCell B ι := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨g, hg, rfl⟩ := mem_bigCell_iff_exists.mp hΛ
  rw [baseChange_GL_smul, baseChange_standard, algebraMap_coefficientAlgebra]
  exact smul_standard_mem_bigCell (map_mem_negativeLoopSubgroup _ hg)

end BaseChange

end TauCeti.ProjectiveLattice
