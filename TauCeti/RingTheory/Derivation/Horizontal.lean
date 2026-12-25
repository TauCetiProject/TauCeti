/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.RingTheory.Derivation.CyclicVector
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Horizontal sections of differential modules

Let `(V, D)` be a differential module over a commutative differential ring `(F, f ↦ f′)`
(`TauCeti.IsDifferentialModuleMap F D`). A vector `v` is *horizontal* when `D v = 0`. If a ring
`K` acts on `V` through constants of `F`, that is through elements with `c′ = 0`, then the
horizontal vectors form a `K`-submodule `TauCeti.IsDifferentialModuleMap.horizontal`, the
kernel of `D`. For a connection `∂ + A` on `V = ℂ((t))ⁿ` over `F = ℂ((t))` with `K = ℂ` these
are the horizontal sections, or the solutions of the system `y′ = -A y`.

The main result, for a differential field `F`, is that the horizontal kernel is
finite-dimensional: when every constant of `F` comes from `K` (Mathlib's
`Differential.ContainConstants K F`), a family of horizontal vectors that is linearly
independent over `K` is linearly independent over `F`
(`TauCeti.IsDifferentialModuleMap.linearIndependent_of_map_eq_zero`). Hence the `K`-rank of the
horizontal kernel is at most the `F`-rank of `V`
(`TauCeti.IsDifferentialModuleMap.rank_horizontal_le`), and if `V` is finite-dimensional over
`F` then so is the horizontal kernel over a field `K`, of dimension at most `dim_F V`.

The proof is the classical minimal-relation argument. Take an `F`-linear relation
`∑ fᵢ vᵢ = 0` among horizontal vectors, normalized so that one coefficient is `1`. Applying `D`
kills every `vᵢ`, so `∑ fᵢ′ vᵢ = 0` is a shorter relation, which vanishes by induction. So all
`fᵢ` are constants, hence come from `K`, and the relation is a `K`-linear relation.

Neither hypothesis on `K` can be dropped. If `F` has constants outside `K`, for instance
`K = ℚ` and `F = ℚ(√2)(t)` with `∂ = d/dt`, then `1` and `√2` in `V = F` are horizontal for
`D = ∂`, independent over `ℚ`, but not over `F`. If some `c ∈ K` acts through an element with
`c′ ≠ 0`, then `D (c • v) = c′ • v ≠ 0` for every nonzero horizontal `v`, so a nonzero kernel of
`D` is not a `K`-submodule.

In rank one, `V = F` and `D f = f′ + a f`: a nonzero horizontal vector exists exactly when `a`
is the logarithmic derivative `u′ / u` of a unit, and `u⁻¹` is one
(`TauCeti.exists_ne_zero_deriv_add_mul_eq_zero_iff` in `LogDeriv.lean`). Since this `D` makes
`F` a differential module of dimension one, the dimension bound leaves room for at most a line
of solutions over `K`.

## Main definitions

* `TauCeti.IsDifferentialModuleMap.horizontal hD K hK`: the kernel of `D`, as a `K`-submodule
  of `V`.

## Main results

* `TauCeti.IsDifferentialModuleMap.linearIndependent_of_map_eq_zero`: horizontal vectors that
  are independent over `K` are independent over `F`.
* `TauCeti.IsDifferentialModuleMap.linearIndependent_iff_of_map_eq_zero`: for horizontal
  vectors, independence over `F` and over `K` agree.
* `TauCeti.IsDifferentialModuleMap.rank_horizontal_le`,
  `TauCeti.IsDifferentialModuleMap.finrank_horizontal_le`: the horizontal kernel has rank at
  most `dim_F V`.
* `TauCeti.IsDifferentialModuleMap.finiteDimensional_horizontal`: the horizontal kernel of a
  finite-dimensional differential module is finite-dimensional over `K`.
* `TauCeti.IsDifferentialModuleMap.horizontal_eq_ker`: for a `K`-linear operator `D`, the horizontal
  kernel is `LinearMap.ker D`. The two bounds are restated for it as
  `TauCeti.IsDifferentialModuleMap.finiteDimensional_ker` and
  `TauCeti.IsDifferentialModuleMap.finrank_ker_le`.
* `TauCeti.IsDifferentialModuleMap.finrank_ker_eq_iff_exists_basis`: the kernel of `D` has dimension
  `dim_F V` exactly when `V` has a basis of horizontal vectors.

## References

* M. van der Put, M. F. Singer, *Galois Theory of Linear Differential Equations*, Grundlehren
  der mathematischen Wissenschaften 328, Springer, 2003, Lemma 1.7.
-/

public section

open Module
open scoped Differential

namespace TauCeti

namespace IsDifferentialModuleMap

section CommRing

variable {F V : Type*} [CommRing F] [Differential F] [AddCommGroup V] [Module F V] {D : V →+ V}
  (hD : IsDifferentialModuleMap F D) (K : Type*) [CommRing K] [Algebra K F] [Module K V]
  [IsScalarTower K F V]

/-- The horizontal vectors of a differential module, the kernel of `D`, as a module over a ring
`K` acting through constants of `F`. -/
def horizontal (hK : ∀ c : K, (algebraMap K F c)′ = 0) : Submodule K V where
  carrier := {v | D v = 0}
  add_mem' {v w} hv hw := by
    simp only [Set.mem_ofPred_eq] at hv hw ⊢
    rw [map_add, hv, hw, add_zero]
  zero_mem' := map_zero D
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rw [← algebraMap_smul F c v, hD.leibniz, hK, hv, zero_smul, smul_zero, add_zero]

variable {K} (hK : ∀ c : K, (algebraMap K F c)′ = 0)

/-- A vector is horizontal exactly when `D` kills it. -/
@[simp]
theorem mem_horizontal {v : V} : v ∈ hD.horizontal K hK ↔ D v = 0 :=
  Iff.rfl

/-- The horizontal kernel has the kernel of `D` as underlying additive subgroup. -/
@[simp]
theorem toAddSubgroup_horizontal : (hD.horizontal K hK).toAddSubgroup = D.ker := by
  ext v
  simp

/-- When `D` is `K`-linear, the horizontal kernel is its kernel as a linear map. -/
theorem horizontal_eq_ker {D : V →ₗ[K] V} (hD : IsDifferentialModuleMap F D.toAddMonoidHom) :
    hD.horizontal K hK = LinearMap.ker D := by
  ext v
  simp

omit hD in
/-- If the operator of a differential module on which `F` acts faithfully is `K`-linear, then `K`
acts through constants of `F`. -/
theorem deriv_algebraMap_eq_zero [FaithfulSMul F V] {D : V →ₗ[K] V}
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) (c : K) : (algebraMap K F c)′ = 0 :=
  FaithfulSMul.eq_of_smul_eq_smul (α := V) fun v ↦ by
    have h := hD.leibniz (algebraMap K F c) v
    simp only [algebraMap_smul, LinearMap.toAddMonoidHom_coe, map_smul, right_eq_add] at h
    rw [h, zero_smul]

end CommRing

section Field

variable {F V : Type*} [Field F] [Differential F] [AddCommGroup V] [Module F V] {D : V →+ V}
  (hD : IsDifferentialModuleMap F D) (K : Type*) [CommRing K] [Algebra K F] [Module K V]
  [IsScalarTower K F V]

include hD

/-- **Horizontal vectors independent over `K` are independent over `F`.** If every
constant of `F` comes from `K`, then a family of vectors killed by `D` that is linearly
independent over `K` is linearly independent over `F`. -/
theorem linearIndependent_of_map_eq_zero [Differential.ContainConstants K F] {ι : Type*}
    {v : ι → V} (hv : ∀ i, D (v i) = 0) (hli : LinearIndependent K v) :
    LinearIndependent F v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro g hg i hi
  by_contra hgi
  -- Normalize the relation so that the coefficient at `i` is `1`.
  set h : ι → F := fun j ↦ (g i)⁻¹ * g j with h_def
  have hh : ∑ j ∈ s, h j • v j = 0 := by
    simp only [h_def, mul_smul, ← Finset.smul_sum, hg, smul_zero]
  have hhi : h i = 1 := inv_mul_cancel₀ hgi
  -- Differentiating gives a relation supported on `s.erase i`, which vanishes by induction.
  have hderiv : ∑ j ∈ s.erase i, (h j)′ • v j = 0 := by
    have := congrArg D hh
    simp only [map_sum, hD.leibniz, hv, smul_zero, add_zero, map_zero] at this
    rwa [← Finset.sum_erase_add _ _ hi, hhi, Derivation.map_one_eq_zero, zero_smul,
      add_zero] at this
  have hconst : ∀ j ∈ s, (h j)′ = 0 := by
    intro j hj
    by_cases hji : j = i
    · rw [hji, hhi, Derivation.map_one_eq_zero]
    · exact ih (s.erase i) (Finset.erase_ssubset hi) _ hderiv j (Finset.mem_erase.2 ⟨hji, hj⟩)
  -- So the coefficients are constants, hence come from `K`, and the relation is `K`-linear.
  have hK : ∀ j, ∃ c : K, j ∈ s → algebraMap K F c = h j := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨c, hc⟩ := mem_range_of_deriv_eq_zero K (hconst j hj)
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose c hc using hK
  have hcs : ∑ j ∈ s, c j • v j = 0 := by
    rw [← hh]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← hc j hj, algebraMap_smul]
  have hci := linearIndependent_iff'.1 hli s c hcs i hi
  rw [← hc i hi, hci, map_zero] at hhi
  exact zero_ne_one hhi

/-- For a family of horizontal vectors, linear independence over `F` and over `K` agree, when
`K` maps injectively to `F` and every constant of `F` lies in its image. -/
theorem linearIndependent_iff_of_map_eq_zero [Differential.ContainConstants K F]
    [FaithfulSMul K F] {ι : Type*} {v : ι → V} (hv : ∀ i, D (v i) = 0) :
    LinearIndependent F v ↔ LinearIndependent K v :=
  ⟨fun h ↦ h.restrict_scalars' K, hD.linearIndependent_of_map_eq_zero K hv⟩

variable {K} (hK : ∀ c : K, (algebraMap K F c)′ = 0)

/-- **The horizontal kernel is small**: its rank over `K` is at most the rank of `V` over
`F`. -/
theorem rank_horizontal_le [Differential.ContainConstants K F] :
    Module.rank K (hD.horizontal K hK) ≤ Module.rank F V := by
  rw [Module.rank_def]
  refine ciSup_le' fun s ↦ ?_
  have hs : LinearIndependent K (fun x : s.val ↦ (x : hD.horizontal K hK)) :=
    s.property.linearIndependent
  have hF : LinearIndependent F (fun x : s.val ↦ ((x : hD.horizontal K hK) : V)) :=
    hD.linearIndependent_of_map_eq_zero K (fun x ↦ (x : hD.horizontal K hK).property)
      (hs.map' _ (Submodule.ker_subtype _))
  exact hF.cardinal_le_rank

/-- **Dimension bound for the horizontal kernel**: the dimension of the horizontal kernel over
`K` is at most the dimension of `V` over `F`. See `finiteDimensional_horizontal` for finiteness. -/
theorem finrank_horizontal_le [Differential.ContainConstants K F] [FiniteDimensional F V] :
    finrank K (hD.horizontal K hK) ≤ finrank F V :=
  finrank_le_of_rank_le ((hD.rank_horizontal_le hK).trans_eq (finrank_eq_rank F V).symm)

/-- **Finiteness of the horizontal kernel**: the horizontal kernel of a finite-dimensional
differential module is finite-dimensional over a field `K` whose image contains every constant
of `F`. -/
theorem finiteDimensional_horizontal {K : Type*} [Field K] [Algebra K F] [Module K V]
    [IsScalarTower K F V] [Differential.ContainConstants K F] [FiniteDimensional F V]
    (hK : ∀ c : K, (algebraMap K F c)′ = 0) : FiniteDimensional K (hD.horizontal K hK) :=
  rank_lt_aleph0_iff.1 <| (hD.rank_horizontal_le hK).trans_lt (rank_lt_aleph0 F V)

end Field

section LinearMap

variable {F K V : Type*} [Field F] [Differential F] [AddCommGroup V] [Module F V]

/-- The kernel of a `K`-linear operator `D` on a finite-dimensional differential module has rank
over `K` at most the dimension of `V` over `F`, when every constant of `F` comes from `K`. -/
theorem finrank_ker_le [CommRing K] [Algebra K F] [Module K V] [IsScalarTower K F V]
    [Differential.ContainConstants K F] [FiniteDimensional F V] {D : V →ₗ[K] V}
    (hD : IsDifferentialModuleMap F D.toAddMonoidHom) :
    finrank K (LinearMap.ker D) ≤ finrank F V := by
  cases subsingleton_or_nontrivial V
  · have : Nontrivial K := (algebraMap K F).domain_nontrivial
    simp [finrank_zero_of_subsingleton]
  · exact hD.horizontal_eq_ker hD.deriv_algebraMap_eq_zero ▸ hD.finrank_horizontal_le _

variable [Field K] [Algebra K F] [Module K V] [IsScalarTower K F V]
  [Differential.ContainConstants K F] [FiniteDimensional F V] {D : V →ₗ[K] V}
  (hD : IsDifferentialModuleMap F D.toAddMonoidHom)

include hD

/-- The kernel of a `K`-linear operator `D` on a finite-dimensional differential module is
finite-dimensional over `K`, when every constant of `F` comes from `K`. -/
theorem finiteDimensional_ker : FiniteDimensional K (LinearMap.ker D) := by
  cases subsingleton_or_nontrivial V
  · infer_instance
  · exact hD.horizontal_eq_ker hD.deriv_algebraMap_eq_zero ▸ hD.finiteDimensional_horizontal _

/-- **Trivial differential modules.** The kernel of `D` has the largest possible dimension `dim_F V`
over `K` exactly when `V` has a basis over `F` of horizontal vectors. -/
theorem finrank_ker_eq_iff_exists_basis :
    finrank K (LinearMap.ker D) = finrank F V ↔
      ∃ b : Basis (Fin (finrank F V)) F V, ∀ i, D (b i) = 0 := by
  have := hD.finiteDimensional_ker
  constructor
  · intro h
    let b := finBasisOfFinrankEq K (LinearMap.ker D) h
    have hli := hD.linearIndependent_of_map_eq_zero K (v := fun i ↦ (b i : V))
      (fun i ↦ LinearMap.mem_ker.1 (b i).property)
      (b.linearIndependent.map' _ (LinearMap.ker D).ker_subtype)
    exact ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli (Fintype.card_fin _), by simp⟩
  · rintro ⟨b, hb⟩
    have hli : LinearIndependent K fun i ↦ (⟨b i, hb i⟩ : LinearMap.ker D) :=
      .of_comp (LinearMap.ker D).subtype (b.linearIndependent.restrict_scalars' K)
    exact hD.finrank_ker_le.antisymm (by simpa using hli.fintype_card_le_finrank)

end LinearMap

end IsDifferentialModuleMap

end TauCeti
