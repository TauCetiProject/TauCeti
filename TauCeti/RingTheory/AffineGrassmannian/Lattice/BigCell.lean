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
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Submodule.Transversality
import TauCeti.RingTheory.FittingIdeal.IsoLocus
import TauCeti.RingTheory.TensorProduct.BaseChange.Quotient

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

The big cell is also open: for a lattice `Λ` over `A` there is an ideal of `A` that extends to the
unit ideal of an `A`-algebra `B` exactly when the base change of `Λ` to `B` lies in the big cell. If
`X^N A⟦X⟧^ι ⊆ Λ ⊆ X⁻ᴺ A⟦X⟧^ι`, then `Λ` lies in the big cell exactly when the map from the free
module of the coefficients at the exponents in `[-N, 0)` to `X⁻ᴺ A⟦X⟧^ι ⧸ Λ` is bijective. This is
a map of finite projective modules that commutes with base change, so its isomorphism locus is cut
out by an ideal (`LinearMap.isoIdeal`).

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
* `TauCeti.ProjectiveLattice.exists_ideal_forall_baseChange_mem_bigCell_iff`: the big cell is open.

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

section Open

/-- The inclusion of the exponents in `[-N, 0)` into those in `[-N, N)`. -/
private abbrev negativeInclusion (N : ℕ) : Finset.Ico (-N : ℤ) 0 → Finset.Ico (-N : ℤ) N :=
  Subtype.map id fun _ hm ↦ Finset.Ico_subset_Ico_right (by omega) hm

private theorem negativeInclusion_injective (N : ℕ) : Function.Injective (negativeInclusion N) :=
  Subtype.map_injective _ Function.injective_id

variable (A ι) in
/-- Extension by zero of the coefficients at the exponents in `[-N, 0)` to those in `[-N, N)`. -/
private noncomputable abbrev extendNegative (N : ℕ) :
    (ι → Finset.Ico (-N : ℤ) 0 → A) →ₗ[A] (ι → Finset.Ico (-N : ℤ) N → A) :=
  (Function.ExtendByZero.linearMap A A (negativeInclusion N)).compLeft ι

private theorem extendNegative_injective (N : ℕ) : Function.Injective (extendNegative A ι N) :=
  (Function.extend_injective (negativeInclusion_injective N) 0).comp_left

/-- The jets of the vectors of `X ^ (-N) A⟦X⟧^ι` that lie in `X⁻¹ A[X⁻¹]^ι` are the extensions by
zero of their negative coefficients. -/
private theorem piLatticeQuotientEquiv_mk_eq_extendNegative {N : ℕ} (v : piLattice A ι (-N : ℤ))
    (hv : (v : ι → A⸨X⸩) ∈ piPrincipalPartSubmodule A ι 0) :
    piLatticeQuotientEquiv A ι (-N : ℤ) N (Submodule.Quotient.mk v) =
      extendNegative A ι N fun i m ↦ (v.val i).coeff m := by
  ext i m
  rw [piLatticeQuotientEquiv_mk, LinearMap.compLeft_apply, Function.comp_apply,
    Function.ExtendByZero.linearMap_apply]
  by_cases h : ∃ a, negativeInclusion N a = m
  · obtain ⟨a, rfl⟩ := h
    rw [(negativeInclusion_injective N).extend_apply, Subtype.map_coe, id]
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply]
    refine coeff_eq_zero_of_mem_principalPartSubmodule
      (mem_piPrincipalPartSubmodule_iff.1 hv i) (not_lt.1 fun hm ↦ h ⟨⟨m, ?_⟩, rfl⟩)
    exact Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 m.property).1, hm⟩

/-- Every family of negative coefficients is that of a vector of `X⁻¹ A[X⁻¹]^ι`. -/
private theorem exists_piLatticeQuotientEquiv_mk_eq_extendNegative (N : ℕ)
    (w : ι → Finset.Ico (-N : ℤ) 0 → A) :
    ∃ v : piLattice A ι (-N : ℤ), (v : ι → A⸨X⸩) ∈ piPrincipalPartSubmodule A ι 0 ∧
      piLatticeQuotientEquiv A ι (-N : ℤ) N (Submodule.Quotient.mk v) = extendNegative A ι N w := by
  obtain ⟨q, hq⟩ := (piLatticeQuotientEquiv A ι (-N : ℤ) N).surjective (extendNegative A ι N w)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hP : (fun i ↦ truncLT 0 (x.val i)) ∈ piPrincipalPartSubmodule A ι 0 :=
    mem_piPrincipalPartSubmodule_iff.2 fun i ↦ truncLT_mem_principalPartSubmodule 0 _
  have hL : (fun i ↦ truncLT 0 (x.val i)) ∈ piLattice A ι (-N : ℤ) :=
    mem_piLattice_iff.2 fun i ↦ mem_lattice_iff.2 fun n hn ↦ by
      rw [coeff_truncLT_of_lt (hn.trans_le (by omega)),
        mem_lattice_iff.1 (mem_piLattice_iff.1 x.property i) n hn]
  refine ⟨⟨_, hL⟩, hP, ?_⟩
  rw [piLatticeQuotientEquiv_mk_eq_extendNegative _ hP]
  congr 1
  ext i m
  have hm := Finset.mem_Ico.1 m.property
  have := congrFun (congrFun hq i) (negativeInclusion N m)
  rw [piLatticeQuotientEquiv_mk, LinearMap.compLeft_apply, Function.comp_apply,
    Function.ExtendByZero.linearMap_apply, (negativeInclusion_injective N).extend_apply] at this
  rw [coeff_truncLT_of_lt hm.2, ← this, Subtype.map_coe, id]

private theorem piPrincipalPartSubmodule_neg_le (N : ℕ) :
    piPrincipalPartSubmodule A ι (-N : ℤ) ≤ piPrincipalPartSubmodule A ι 0 :=
  Submodule.pi_mono fun _ _ ↦ principalPartSubmodule_monotone (by omega)

variable (A ι) in
/-- The coefficients at the exponents in `[-N, 0)` of a vector of `X⁻¹ A[X⁻¹]^ι`. -/
private def negativeCoeff (N : ℕ) :
    piPrincipalPartSubmodule A ι 0 →ₗ[A] ι → Finset.Ico (-N : ℤ) 0 → A where
  toFun v i m := (v.val i).coeff m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem negativeCoeff_apply (N : ℕ) (v : piPrincipalPartSubmodule A ι 0) :
    negativeCoeff A ι N v = fun i (m : Finset.Ico (-N : ℤ) 0) ↦ (v.val i).coeff m :=
  rfl

private theorem negativeCoeff_surjective (N : ℕ) : Function.Surjective (negativeCoeff A ι N) := by
  intro w
  obtain ⟨v, hv, hvw⟩ := exists_piLatticeQuotientEquiv_mk_eq_extendNegative N w
  exact ⟨⟨v, hv⟩, extendNegative_injective N
    ((piLatticeQuotientEquiv_mk_eq_extendNegative v hv).symm.trans hvw)⟩

variable (A ι) in
private theorem ker_negativeCoeff (N : ℕ) : LinearMap.ker (negativeCoeff A ι N) =
    (piPrincipalPartSubmodule A ι (-N : ℤ)).comap (piPrincipalPartSubmodule A ι 0).subtype := by
  ext v
  rw [LinearMap.mem_ker, negativeCoeff_apply, Submodule.mem_comap, Submodule.subtype_apply,
    mem_piPrincipalPartSubmodule_iff]
  refine ⟨fun h i ↦ mem_principalPartSubmodule_iff.2 fun n hn ↦ ?_, fun h ↦ funext₂ fun i m ↦
    coeff_eq_zero_of_mem_principalPartSubmodule (h i) (Finset.mem_Ico.1 m.property).1⟩
  by_cases hn' : n < 0
  · exact congrFun (congrFun h i) ⟨n, Finset.mem_Ico.2 ⟨hn, hn'⟩⟩
  · exact coeff_eq_zero_of_mem_principalPartSubmodule
      (mem_piPrincipalPartSubmodule_iff.1 v.property i) (not_lt.1 hn')

variable [Finite ι] {N : ℕ} {Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)}

/-- The coefficients at the exponents in `[-N, N)` of the vectors of a lattice bounded by `N`. -/
private noncomputable def coeffSubmodule (hΛ : Λ.IsBounded N) :
    Submodule A (ι → Finset.Ico (-N : ℤ) N → A) :=
  (boundedEquiv A ι N ⟨Λ, hΛ⟩).val.map (piLatticeQuotientEquiv A ι (-N : ℤ) N).toLinearMap

private theorem piLatticeQuotientEquiv_mk_mem_coeffSubmodule_iff (hΛ : Λ.IsBounded N)
    (v : piLattice A ι (-N : ℤ)) :
    piLatticeQuotientEquiv A ι (-N : ℤ) N (Submodule.Quotient.mk v) ∈ coeffSubmodule hΛ ↔
      (v : ι → A⸨X⸩) ∈ Λ := by
  rw [coeffSubmodule, ← LinearEquiv.coe_toLinearMap, Submodule.mem_map_equiv,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, mk_mem_boundedEquiv_apply_iff]

/-- The class modulo the coefficients of the lattice of the coefficients of a vector of
`X ^ (-N) A⟦X⟧^ι`. Its kernel is the lattice. -/
private noncomputable def coeffClass (hΛ : Λ.IsBounded N) :
    (piLattice A ι (-N : ℤ)).restrictScalars A →ₗ[A]
      (ι → Finset.Ico (-N : ℤ) N → A) ⧸ coeffSubmodule hΛ :=
  (coeffSubmodule hΛ).mkQ ∘ₗ (piLatticeQuotientEquiv A ι (-N : ℤ) N).toLinearMap ∘ₗ
    { toFun v := Submodule.Quotient.mk ⟨v.val, v.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

private theorem coeffClass_apply (hΛ : Λ.IsBounded N) (v : piLattice A ι (-N : ℤ)) :
    coeffClass hΛ ⟨v.val, v.property⟩ =
      Submodule.Quotient.mk (piLatticeQuotientEquiv A ι (-N : ℤ) N (Submodule.Quotient.mk v)) :=
  rfl

private theorem coeffClass_surjective (hΛ : Λ.IsBounded N) :
    Function.Surjective (coeffClass hΛ) := by
  intro q
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨q, rfl⟩ := (piLatticeQuotientEquiv A ι (-N : ℤ) N).surjective f
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨_, coeffClass_apply hΛ v⟩

private theorem ker_coeffClass (hΛ : Λ.IsBounded N) :
    LinearMap.ker (coeffClass hΛ) = (Λ.toSubmodule.restrictScalars A).comap
      ((piLattice A ι (-N : ℤ)).restrictScalars A).subtype := by
  ext ⟨v, hv⟩
  rw [LinearMap.mem_ker, coeffClass_apply hΛ ⟨v, hv⟩, Submodule.Quotient.mk_eq_zero,
    piLatticeQuotientEquiv_mk_mem_coeffSubmodule_iff, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.restrictScalars_mem, mem_toSubmodule]

/-- The projection of a vector `y` of `X⁻¹ A[X⁻¹]^ι` to `X ^ (-N) A⟦X⟧^ι` has the same coefficients
as `y` at the exponents in `[-N, 0)`, and no others. -/
private theorem coeffClass_projectionOnto (hΛ : Λ.IsBounded N)
    (hc : IsCompl ((piLattice A ι (-N : ℤ)).restrictScalars A)
      (piPrincipalPartSubmodule A ι (-N : ℤ))) (y : piPrincipalPartSubmodule A ι 0) :
    coeffClass hΛ (Submodule.projectionOnto _ _ hc y) =
      (coeffSubmodule hΛ).mkQ (extendNegative A ι N (negativeCoeff A ι N y)) := by
  have hy := Submodule.projection_add_projection_eq_self hc (y : ι → A⸨X⸩)
  have hz := Submodule.projection_mem_of_le hc (piPrincipalPartSubmodule_neg_le N) y.property
  rw [← Submodule.coe_projectionOnto_apply] at hy hz
  refine (coeffClass_apply hΛ _).trans (congrArg _ ?_)
  refine (piLatticeQuotientEquiv_mk_eq_extendNegative _ hz).trans (congrArg _ ?_)
  funext i m
  have h0 := coeff_eq_zero_of_mem_principalPartSubmodule (mem_piPrincipalPartSubmodule_iff.1
    (Submodule.projection_apply_mem hc.symm (y : ι → A⸨X⸩)) i) (Finset.mem_Ico.1 m.property).1
  have h1 := congrArg (fun v : ι → A⸨X⸩ ↦ (v i).coeff (m : ℤ)) hy
  simpa only [Pi.add_apply, HahnSeries.coeff_add, h0, add_zero, negativeCoeff_apply] using h1

/-- A lattice bounded by `N` lies in the big cell exactly when the negative coefficients map
isomorphically to the quotient of the coefficients at the exponents in `[-N, N)` by those of the
lattice. -/
private theorem mem_bigCell_iff_bijective (hΛ : Λ.IsBounded N) :
    Λ ∈ bigCell A ι ↔
      Function.Bijective ((coeffSubmodule hΛ).mkQ ∘ₗ extendNegative A ι N) := by
  have hle : Λ.toSubmodule.restrictScalars A ≤ (piLattice A ι (-N : ℤ)).restrictScalars A :=
    (isBounded_iff.1 hΛ).2
  have hc := isCompl_piLattice_piPrincipalPartSubmodule (A := A) (ι := ι) (-N : ℤ)
  -- By transversality the big cell is the locus where `P_0 / P_{-N} → X ^ (-N) A⟦X⟧^ι / Λ` is
  -- bijective. The source is the module of negative coefficients, and the target that of classes.
  rw [mem_bigCell_iff, ← Submodule.bijective_subquotientProjection_iff hle
    (piPrincipalPartSubmodule_neg_le N) hc]
  let e₁ := (Submodule.quotEquivOfEq _ _ (ker_negativeCoeff A ι N).symm).trans
    ((negativeCoeff A ι N).quotKerEquivOfSurjective (negativeCoeff_surjective N))
  let e₂ := (Submodule.quotEquivOfEq _ _ (ker_coeffClass hΛ).symm).trans
    ((coeffClass hΛ).quotKerEquivOfSurjective (coeffClass_surjective hΛ))
  have hsq : ((coeffSubmodule hΛ).mkQ ∘ₗ extendNegative A ι N) ∘ e₁ =
      e₂ ∘ Submodule.subquotientProjection hc := by
    funext z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    simp only [Function.comp_apply, e₁, e₂, LinearEquiv.trans_apply,
      Submodule.subquotientProjection_mk, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    exact (coeffClass_projectionOnto hΛ hc y).symm
  rw [← e₁.bijective.of_comp_iff, hsq, e₂.bijective.of_comp_iff']

attribute [local instance] instAlgebraPowerSeries instAlgebraLaurentSeries
  instIsScalarTowerPowerSeriesLaurentSeries
  instIsLocalizationPowerSeriesAlgebraMapSubmonoidPowersXLaurentSeries

/-- **The big cell is open.** Every lattice `Λ` over `A` has an ideal `I` of `A` such that the base
change of `Λ` along `A → B` lies in the big cell exactly when `I` extends to the unit ideal of `B`,
that is, exactly when `Spec B → Spec A` factors through the open complement of `V(I)`. -/
theorem exists_ideal_forall_baseChange_mem_bigCell_iff
    (Λ : ProjectiveLattice A⟦X⟧ A⸨X⸩ (ι → A⸨X⸩)) :
    ∃ I : Ideal A, ∀ (B : Type*) [CommRing B] [Algebra A B],
      Λ.baseChange B⟦X⟧ (Submonoid.powers (PowerSeries.X : A⟦X⟧))
          (.finitePow ι (.linearMap A⸨X⸩ B⸨X⸩)) ∈ bigCell B ι ↔
        I.map (algebraMap A B) = ⊤ := by
  obtain ⟨N, hΛ⟩ := Λ.exists_isBounded
  have : Module.Projective A ((ι → Finset.Ico (-N : ℤ) N → A) ⧸ coeffSubmodule hΛ) :=
    have := (boundedEquiv A ι N ⟨Λ, hΛ⟩).property.2
    .of_equiv (Submodule.Quotient.equiv _ _ (piLatticeQuotientEquiv A ι (-N : ℤ) N) rfl)
  -- By `mem_bigCell_iff_bijective` the lattice lies in the big cell exactly when this map of finite
  -- projective modules is bijective. It remains to see that the map commutes with base change.
  refine ⟨((coeffSubmodule hΛ).mkQ ∘ₗ extendNegative A ι N).isoIdeal, fun B _ _ ↦ ?_⟩
  have hbc (κ : Type) [Finite κ] :
      IsBaseChange B (((Algebra.linearMap A B).compLeft κ).compLeft ι) :=
    .finitePow ι (.finitePow κ (.linearMap A B))
  -- The coefficients of the lattice over `B` are spanned by those of `Λ`.
  have hspan : coeffSubmodule hΛ.baseChange = Submodule.span B
      (((Algebra.linearMap A B).compLeft (Finset.Ico (-N : ℤ) N)).compLeft ι ''
        coeffSubmodule hΛ) := by
    rw [coeffSubmodule, boundedEquiv_baseChange ⟨Λ, hΛ⟩, Submodule.map_span, coeffSubmodule,
      Submodule.map_coe, Set.image_image, Set.image_image]
    congr 1
    refine Set.image_congr fun q _ ↦ ?_
    ext i m
    simp
  -- So the quotient over `B` is the base change of the quotient over `A`, through this map.
  let g : ((ι → Finset.Ico (-N : ℤ) N → A) ⧸ coeffSubmodule hΛ) →ₗ[A]
      (ι → Finset.Ico (-N : ℤ) N → B) ⧸ coeffSubmodule (hΛ.baseChange (A := B)) :=
    (coeffSubmodule hΛ).liftQ ((Submodule.mkQ _).restrictScalars A ∘ₗ
      ((Algebra.linearMap A B).compLeft (Finset.Ico (-N : ℤ) N)).compLeft ι) fun f hf ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hspan]
        exact Submodule.subset_span ⟨f, hf, rfl⟩
  rw [mem_bigCell_iff_bijective hΛ.baseChange]
  refine (hbc (Finset.Ico (-N : ℤ) 0)).bijective_iff_map_isoIdeal_eq_top
    ((hbc (Finset.Ico (-N : ℤ) N)).quotient hspan (g := g) fun _ ↦ rfl) fun w ↦ ?_
  refine congrArg (Submodule.Quotient.mk (p := coeffSubmodule (hΛ.baseChange (A := B)))) ?_
  ext i m
  simp [Function.apply_extend (algebraMap A B), Function.comp_def, Pi.zero_def,
    funext (LinearMap.compLeft_apply _ _ _)]

end Open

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
