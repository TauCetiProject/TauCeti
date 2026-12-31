/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CongruenceSubgroup
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Instances.Matrix

/-!
# Congruence levels over the integral finite adeles

For a Dedekind domain `R` with fraction field `K` (for instance the ring of integers of a number
field), write `Ô = ∏_v 𝒪_v` for the integral finite adeles and `NÔ` for the completion
`IsDedekindDomain.FiniteAdeleRing.completedIdeal K N` of an integral ideal `N`. This file defines
the congruence levels of `GL_n(𝔸_f)`:

* for a finite index type `ι` of size `n`, the principal level `K(N) ⊆ GL_n(𝔸_f)`, the image under
  `IsDedekindDomain.FiniteAdeleRing.integralGL` of the kernel of reduction
  `GL_n(Ô) → GL_n(Ô ⧸ NÔ)`, that is, `{g ∈ GL_n(Ô) : g ≡ 1 mod NÔ}`; for `GL₂` it is the image
  along `TauCeti.GeneralLinear.pointsContinuousMulEquiv` and `Ô ⊆ 𝔸_f` of Tau Ceti's congruence
  subgroup of level `NÔ` of the `Ô`-points of `GL₂`
  (`IsDedekindDomain.FiniteAdeleRing.principalLevel_fin_two_eq_map_congruenceSubgroup`);
* `K₀(N) = {g ∈ GL₂(Ô) : c ∈ NÔ}` and `K₁(N) = {g ∈ GL₂(Ô) : c ∈ NÔ, d - 1 ∈ NÔ}`, where
  `g = [[a, b], [c, d]]`, the images of the levels `TauCeti.GL2K0 (NÔ)` and `TauCeti.GL2K1 (NÔ)`
  of `GL₂(Ô)`.

No generator of `N` is chosen, so nonprincipal ideals are allowed. Membership is expressed
entrywise: integral entries, integral inverse entries and the congruence conditions. The levels
satisfy `K(N) ≤ K₁(N) ≤ K₀(N)`, are monotone in `N`, are open for `N ≠ ⊥`, and are compact when
the residue fields of `R` are finite, as images of subgroups of `GL_n(Ô)` (of `GL₂(Ô)` for
`K₀(N)` and `K₁(N)`) cut out by closed conditions on the entries (`NÔ` is closed in `Ô`). In that
case every element of `GL_n(𝔸_f)` commensurates `K(N)`.

For a family `w` of places with finite range, a matrix of `GL_n(Ô)` reduces to `1` in the residue
field of every `w i` (`IsDedekindDomain.FiniteAdeleRing.integralGLResiduePi`) exactly when it lies
in `K(N)` for the product `N` of the distinct places `w i`. In particular the matrices reducing to
`1` at finitely many given places form an open subgroup of `GL_n(𝔸_f)`.

## Main declarations

* `IsDedekindDomain.FiniteAdeleRing.principalLevel`, `level1`, `level0`: the levels `K(N)` of
  `GL_n(𝔸_f)` and `K₁(N)`, `K₀(N)` of `GL₂(𝔸_f)`, images of subgroups of `GL_n(Ô)` under the
  inclusion
  `IsDedekindDomain.FiniteAdeleRing.integralGL` of
  `TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL`, with entrywise membership
  criteria `mem_principalLevel_iff`, `mem_level1_iff` and `mem_level0_iff`, all instances of
  `mem_map_integralGL_iff`.
* `IsDedekindDomain.FiniteAdeleRing.level0Equiv K N`: the isomorphism of `K₀(NÔ) ≤ GL₂(Ô)`, the
  integral matrices with lower-left entry in `NÔ`, with `K₀(N)`.
* `IsDedekindDomain.FiniteAdeleRing.exists_apply_sub_one_eq_mul_of_mem_principalLevel`: for
  `N ⊆ c R`, the entries of `g - 1`, `g ∈ K(N)`, are multiples of `c` in `𝒪_v` at every place `v`.
* `IsDedekindDomain.FiniteAdeleRing.mem_principalLevel_iff_forall_places` and
  `mem_principalLevel_iff_at_places`: local membership tests for the principal level, with the
  congruence test needed only at places where the inverse of the generating idele is not integral.
* `IsDedekindDomain.FiniteAdeleRing.principalLevel_le_level1`, `level1_le_level0` and the
  monotonicity lemmas `principalLevel_mono`, `level1_mono`, `level0_mono`.
* `IsDedekindDomain.FiniteAdeleRing.level0_le_range_integralGL`, `level1_le_range_integralGL`:
  `K₀(N)` and `K₁(N)` lie in `GL₂(Ô)`; `map_proj_mem_range_of_mem_level0` and
  `map_proj_mem_range_of_mem_level1`: their components at a place `v` lie in `GL₂(𝒪_v)`.
* `IsDedekindDomain.FiniteAdeleRing.principalLevel_bot`: `K(0) = {1}`.
* `IsDedekindDomain.FiniteAdeleRing.inverseTranspose_mem_principalLevel_iff`: `K(N)` is stable
  under the inverse transpose `g ↦ (gᵀ)⁻¹`.
* `IsDedekindDomain.FiniteAdeleRing.integralGL_mem_normalizer_principalLevel` and
  `conj_mem_principalLevel_iff`: `GL_n(Ô)` normalizes `K(N)`.
* `IsDedekindDomain.FiniteAdeleRing.map_algebraMap_mem_principalLevel`: the image of a matrix of
  `GL₂(R)` congruent to `1` modulo `N` lies in `K(N)`; for `N ≠ ⊥`, or for
  every `N` when `R` is not a field, `map_algebraMap_mem_principalLevel_iff`,
  `map_algebraMap_mem_level1_iff` and `map_algebraMap_mem_level0_iff` give the congruence
  conditions on the entries for the three levels.
* `IsDedekindDomain.FiniteAdeleRing.map_algebraMap_mem_range_integralGL`: the diagonal image of
  `GL_n(R)` lies in `GL_n(Ô)`; `IsDedekindDomain.FiniteAdeleRing.map_mapGL_mem_range_integralGL` is
  the case of `SL_n(R)`, embedded through `GL_n(K)`.
* `IsDedekindDomain.FiniteAdeleRing.neg_one_mem_principalLevel_of_two_mem`: if `2 ∈ N`, then
  `-1 ∈ K(N)`.
* `IsDedekindDomain.FiniteAdeleRing.upperRightHom_mem_level1`,
  `upperRightHom_mem_principalLevel_iff` and `upperRightHom_algebraMap_mem_principalLevel_iff`:
  the unipotent matrices `[[1, b], [0, 1]]` in `K₁(N)` and `K(N)`.
* `IsDedekindDomain.FiniteAdeleRing.ker_integralGLResiduePi`,
  `map_ker_integralGLResiduePi`: for finitely many distinct places, reduction to `1` at each of
  them is congruence to `1` modulo their product, so these matrices form the principal level of
  the product; `isOpen_map_ker_integralGLResiduePi`: they form an open subgroup of `GL_n(𝔸_f)`.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_principalLevel` (for `N ≠ ⊥`),
  `isCompact_principalLevel` (for every `N`) and their analogues for `K₀(N)` and `K₁(N)`.
* `IsDedekindDomain.FiniteAdeleRing.commensurator_principalLevel_eq_top`: with finite residue
  fields, `GL_n(𝔸_f)` commensurates `K(N)` for every `N`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §4, p. 42.
* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.7, p. 8.
* The placewise criteria follow `New.Filling.mem_unitaryLevel_iff` in
  `grh/src/New/Spanning/MainTerm/FillingLevel.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
* The openness of the matrices reducing to `1` at finitely many places is the step "`K(M)` is open"
  in the proof of `New.Filling.exists_besselU_approx` in
  `grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean` of the same revision.
-/

public section
noncomputable section

open Topology

namespace IsDedekindDomain.FiniteAdeleRing

open TauCeti TauCeti.GeneralLinear

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (ι : Type*) [Fintype ι]
  [DecidableEq ι]

/-! ### The levels -/

/-- The **principal congruence level** `K(N) ⊆ GL_n(𝔸_f)` of a finite index type `ι` of size `n`:
the image under `integralGL` of the kernel of reduction `GL_n(Ô) → GL_n(Ô ⧸ NÔ)`, that is,
`{g ∈ GL_n(Ô) : g - 1 ∈ M_n(NÔ)}`. -/
def principalLevel (N : Ideal R) : Subgroup (GL ι 𝔸ᶠ[R, K]) :=
  (Matrix.GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk (completedIdeal K N))).ker.map
    (integralGL K ι)

/-- The **level `K₁(N)`** of `GL₂(𝔸_f)`: the matrices `[[a, b], [c, d]] ∈ GL₂(Ô)` with
`c ∈ NÔ` and `d - 1 ∈ NÔ`. -/
def level1 (N : Ideal R) : Subgroup (GL (Fin 2) 𝔸ᶠ[R, K]) :=
  (GL2K1 (completedIdeal K N)).map (integralGL K (Fin 2))

/-- The **level `K₀(N)`** of `GL₂(𝔸_f)`: the matrices `[[a, b], [c, d]] ∈ GL₂(Ô)` with
`c ∈ NÔ`. -/
def level0 (N : Ideal R) : Subgroup (GL (Fin 2) 𝔸ᶠ[R, K]) :=
  (GL2K0 (completedIdeal K N)).map (integralGL K (Fin 2))

/-- `K(N)` is the image of the kernel of reduction `GL_n(Ô) → GL_n(Ô ⧸ NÔ)`. -/
theorem principalLevel_eq_map_ker (N : Ideal R) :
    principalLevel K ι N =
      (Matrix.GeneralLinearGroup.map (n := ι)
        (Ideal.Quotient.mk (completedIdeal K N))).ker.map (integralGL K ι) :=
  (rfl)

/-- For `GL₂`, `K(N)` is the image along `TauCeti.GeneralLinear.pointsContinuousMulEquiv` and
`Ô ⊆ 𝔸_f` of the congruence subgroup of level `NÔ` of the `Ô`-points of `GL₂`. -/
theorem principalLevel_fin_two_eq_map_congruenceSubgroup (N : Ideal R) :
    principalLevel K (Fin 2) N =
      (HopfAlgebra.congruenceSubgroup R (coordinateHopfAlgebra R 2) (completedIdeal K N)).map
        ((integralGL K (Fin 2)).comp
          (pointsContinuousMulEquiv (k := R) (R := integralAdeles R K) 2 :
            WithConv (coordinateHopfAlgebra R 2 →ₐ[R] integralAdeles R K) ≃*
              GL (Fin 2) (integralAdeles R K)).toMonoidHom) := by
  rw [principalLevel_eq_map_ker, coe_pointsContinuousMulEquiv, ← Subgroup.map_map,
    ← map_congruenceSubgroup (R := R)]

/-- `GL_n(Ô)` normalizes `K(N)`, the image of a normal subgroup of `GL_n(Ô)`. -/
theorem integralGL_mem_normalizer_principalLevel (N : Ideal R) (k : GL ι (integralAdeles R K)) :
    integralGL K ι k ∈ Subgroup.normalizer (principalLevel K ι N : Set (GL ι 𝔸ᶠ[R, K])) := by
  rw [principalLevel_eq_map_ker]
  refine Subgroup.le_normalizer_map _ (Subgroup.mem_map_of_mem _ ?_)
  rw [Subgroup.normalizer_eq_top]
  exact Subgroup.mem_top k

/-- **`K(N)` is stable under conjugation by `GL_n(Ô)`.** -/
theorem conj_mem_principalLevel_iff {N : Ideal R} (k : GL ι (integralAdeles R K))
    {x : GL ι 𝔸ᶠ[R, K]} :
    (integralGL K ι k)⁻¹ * x * integralGL K ι k ∈ principalLevel K ι N ↔
      x ∈ principalLevel K ι N :=
  (Subgroup.mem_normalizer_iff''.1 (integralGL_mem_normalizer_principalLevel K ι N k) x).symm

/-- `K₁(N)` is the image of `K₁(NÔ) ≤ GL₂(Ô)`. -/
theorem level1_def (N : Ideal R) :
    level1 K N = (GL2K1 (completedIdeal K N)).map (integralGL K (Fin 2)) :=
  (rfl)

/-- `K₀(N)` is the image of `K₀(NÔ) ≤ GL₂(Ô)`. -/
theorem level0_def (N : Ideal R) :
    level0 K N = (GL2K0 (completedIdeal K N)).map (integralGL K (Fin 2)) :=
  (rfl)

/-- `K₀(N)` as the group of integral matrices with lower-left entry in `NÔ`. -/
def level0Equiv (N : Ideal R) : GL2K0 (completedIdeal K N) ≃* level0 K N :=
  ((GL2K0 _).equivMapOfInjective _ (integralGL_injective K (Fin 2))).trans
    (MulEquiv.subgroupCongr (level0_def K N).symm)

/-- The matrix underlying `level0Equiv K N g` is the image of `g` in `GL₂(𝔸_f)`. -/
@[simp]
theorem coe_level0Equiv (N : Ideal R) (g : GL2K0 (completedIdeal K N)) :
    (level0Equiv K N g : GL (Fin 2) 𝔸ᶠ[R, K]) = integralGL K (Fin 2) g :=
  (rfl)

variable {K ι}

/-- Entrywise membership in `K(N)`: integral entries, integral inverse entries, and every entry of
`g - 1` in `NÔ`. -/
theorem mem_principalLevel_iff {N : Ideal R} {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι N ↔
      ∃ (hg : ∀ i j, (g : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K),
        (∀ i j, (↑g⁻¹ : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K) ∧
          ∀ i j, (⟨_, hg i j⟩ - (1 : Matrix ι ι (integralAdeles R K)) i j :
            integralAdeles R K) ∈ completedIdeal K N := by
  rw [principalLevel_eq_map_ker, mem_map_integralGL_iff ι
    (P := fun M ↦ ∀ i j, M i j - (1 : Matrix ι ι _) i j ∈ completedIdeal K N)
    fun _ ↦ Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff _]
  simp only [Matrix.of_apply]

/-- **The congruence of an element of `K(N)` at one place.** If `N ⊆ c R`, then at every finite
place `v` each entry of `g - 1`, for `g ∈ K(N)`, is `c` times an element of `𝒪_v`. -/
theorem exists_apply_sub_one_eq_mul_of_mem_principalLevel {N : Ideal R} {c : R}
    (hN : N ≤ Ideal.span {c}) {g : GL ι 𝔸ᶠ[R, K]} (hg : g ∈ principalLevel K ι N)
    (v : HeightOneSpectrum R) (i j : ι) :
    ∃ a : v.adicCompletionIntegers K, (g : Matrix ι ι 𝔸ᶠ[R, K]) i j v -
      (1 : Matrix ι ι (v.adicCompletion K)) i j = algebraMap R (v.adicCompletion K) c * a := by
  obtain ⟨hint, -, h⟩ := mem_principalLevel_iff.mp hg
  obtain ⟨a, ha⟩ := exists_apply_eq_mul_of_mem_completedIdeal hN (h i j) v
  refine ⟨a, ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · simpa using ha
  · simpa [hij] using ha

/-- The principal level `K(N)` is stable under the inverse transpose `g ↦ (gᵀ)⁻¹`. -/
@[simp]
theorem inverseTranspose_mem_principalLevel_iff {N : Ideal R} {g : GL ι 𝔸ᶠ[R, K]} :
    Matrix.GeneralLinearGroup.inverseTranspose g ∈ principalLevel K ι N ↔
      g ∈ principalLevel K ι N := by
  have key {g : GL ι 𝔸ᶠ[R, K]} (hg : g ∈ principalLevel K ι N) :
      Matrix.GeneralLinearGroup.inverseTranspose g ∈ principalLevel K ι N := by
    rw [principalLevel_eq_map_ker, Subgroup.mem_map] at hg ⊢
    obtain ⟨h, hker, rfl⟩ := hg
    refine ⟨Matrix.GeneralLinearGroup.inverseTranspose h, ?_, ?_⟩
    · simp only [MonoidHom.mem_ker, Matrix.GeneralLinearGroup.map_eq_unitsMap,
        RingHom.map_inverseTranspose] at hker ⊢
      rw [hker, map_one]
    · simp [integralGL_def, Matrix.GeneralLinearGroup.map_eq_unitsMap]
  exact ⟨fun hg ↦ Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose g ▸ key hg, key⟩

section

open Matrix
open scoped nonZeroDivisors

/-- At every finite place, a matrix of the principal level and its inverse are integral, and
its difference from the identity is divisible by the component of a generating finite idele.
Conversely, these local conditions imply membership in the principal level. -/
theorem mem_principalLevel_iff_forall_places {N : Ideal R} {t : 𝔸ᶠ[R, K]ˣ}
    (ht : (toFractionalIdeal t : FractionalIdeal R⁰ K) = N) {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι N ↔ ∀ (v : HeightOneSpectrum R) (i j : ι),
      (g.val i j) v ∈ v.adicCompletionIntegers K ∧
      (g⁻¹.val i j) v ∈ v.adicCompletionIntegers K ∧
      ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) * ((g.val i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j) v) ∈
        v.adicCompletionIntegers K := by
  have hN : N ≠ ⊥ := by
    intro h
    exact (toFractionalIdeal t).ne_zero (by simp [ht, h])
  have ht' : toFractionalIdeal t = FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩ :=
    Units.ext (by simpa only [FractionalIdeal.coe_mk0] using ht)
  have hentry (i j : ι) (h : g.val i j ∈ integralAdeles R K) :
      (⟨_, h⟩ - (1 : Matrix ι ι (integralAdeles R K)) i j : integralAdeles R K) ∈
        completedIdeal K N ↔ ∀ v : HeightOneSpectrum R,
        ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) * ((g.val i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j) v) ∈
          v.adicCompletionIntegers K := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hN, mem_finiteAdelicIdeal_iff t ht',
      mem_integralAdeles]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, mul_apply]
  rw [mem_principalLevel_iff]
  constructor
  · rintro ⟨h, hinv, hcong⟩ v i j
    exact ⟨(mem_integralAdeles.mp (h i j)) v, (mem_integralAdeles.mp (hinv i j)) v,
      (hentry i j (h i j)).mp (hcong i j) v⟩
  · intro h
    refine ⟨fun i j ↦ mem_integralAdeles.mpr fun v ↦ (h v i j).1,
      fun i j ↦ mem_integralAdeles.mpr fun v ↦ (h v i j).2.1, fun i j ↦ ?_⟩
    exact (hentry i j _).mpr fun v ↦ (h v i j).2.2

/-- If `t⁻¹` is integral outside `S`, membership in the principal level of the ideal represented
by `t` is equivalent to `g` and `g⁻¹` being integral at every finite place and `g ≡ 1` modulo
the local component of `t` at every place in `S`. -/
theorem mem_principalLevel_iff_at_places {N : Ideal R} {t : 𝔸ᶠ[R, K]ˣ}
    (ht : (toFractionalIdeal t : FractionalIdeal R⁰ K) = N) {S : Set (HeightOneSpectrum R)}
    (hS : ∀ v ∉ S, ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) ∈ v.adicCompletionIntegers K)
    {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ principalLevel K ι N ↔
      (∀ v ∉ S, ∀ i j : ι, (g.val i j) v ∈ v.adicCompletionIntegers K ∧
        (g⁻¹.val i j) v ∈ v.adicCompletionIntegers K) ∧
      (∀ v ∈ S, ∀ i j : ι, (g.val i j) v ∈ v.adicCompletionIntegers K ∧
        (g⁻¹.val i j) v ∈ v.adicCompletionIntegers K ∧
        ((t⁻¹ : 𝔸ᶠ[R, K]ˣ).val v) * ((g.val i j - (1 : Matrix ι ι 𝔸ᶠ[R, K]) i j) v) ∈
          v.adicCompletionIntegers K) := by
  rw [mem_principalLevel_iff_forall_places ht]
  constructor
  · exact fun h ↦ ⟨fun v _ i j ↦ ⟨(h v i j).1, (h v i j).2.1⟩, fun v _ ↦ h v⟩
  · rintro ⟨hoff, hon⟩ v i j
    by_cases hv : v ∈ S
    · exact hon v hv i j
    obtain ⟨hg, hginv⟩ := hoff v hv i j
    refine ⟨hg, hginv, mul_mem (hS v hv) ?_⟩
    rw [sub_apply]
    refine sub_mem hg ?_
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

end

/-- Entrywise membership in `K₁(N)`: integral entries, integral inverse entries, `c ∈ NÔ` and
`d - 1 ∈ NÔ`. -/
theorem mem_level1_iff {N : Ideal R} {g : GL (Fin 2) 𝔸ᶠ[R, K]} :
    g ∈ level1 K N ↔
      ∃ (hg : ∀ i j, (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K),
        (∀ i j, (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K) ∧
          (⟨_, hg 1 0⟩ : integralAdeles R K) ∈ completedIdeal K N ∧
            (⟨_, hg 1 1⟩ - 1 : integralAdeles R K) ∈ completedIdeal K N := by
  rw [level1_def, mem_map_integralGL_iff (Fin 2)
    (P := fun M ↦ M 1 0 ∈ completedIdeal K N ∧ M 1 1 - 1 ∈ completedIdeal K N)
    fun _ ↦ GL2K1.mem_iff]
  simp only [Matrix.of_apply]

/-- Entrywise membership in `K₀(N)`: integral entries, integral inverse entries and `c ∈ NÔ`. -/
theorem mem_level0_iff {N : Ideal R} {g : GL (Fin 2) 𝔸ᶠ[R, K]} :
    g ∈ level0 K N ↔
      ∃ (hg : ∀ i j, (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K),
        (∀ i j, (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K) ∧
          (⟨_, hg 1 0⟩ : integralAdeles R K) ∈ completedIdeal K N := by
  rw [level0_def, mem_map_integralGL_iff (Fin 2) (P := fun M ↦ M 1 0 ∈ completedIdeal K N)
    fun _ ↦ GL2K0.mem_iff]
  simp only [Matrix.of_apply]

/-- The entries of the diagonal image in `GL_n(𝔸_f)` of a matrix of `GL_n(R)` are integral. -/
private theorem map_algebraMap_apply_mem_integralAdeles (g : GL ι R) (i j : ι) :
    (Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g : Matrix ι ι 𝔸ᶠ[R, K])
      i j ∈ integralAdeles R K := by
  rw [Matrix.GeneralLinearGroup.map_apply]
  exact (integralAdeles R K).algebraMap_mem _

/-- The entries of the inverse of the diagonal image in `GL_n(𝔸_f)` of a matrix of `GL_n(R)` are
integral. -/
private theorem map_algebraMap_inv_apply_mem_integralAdeles (g : GL ι R) (i j : ι) :
    (↑(Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g)⁻¹ :
      Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K := by
  rw [← map_inv]
  exact map_algebraMap_apply_mem_integralAdeles (K := K) g⁻¹ i j

/-- The diagonal image in `GL_n(𝔸_f)` of a matrix of `GL_n(R)` congruent to `1` modulo `N` lies in
the principal level `K(N)`. -/
theorem map_algebraMap_mem_principalLevel {N : Ideal R} {g : GL ι R}
    (hg : ∀ i j, (g : Matrix ι ι R) i j - (1 : Matrix ι ι R) i j ∈ N) :
    Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g ∈ principalLevel K ι N := by
  rw [mem_principalLevel_iff]
  refine ⟨map_algebraMap_apply_mem_integralAdeles g, map_algebraMap_inv_apply_mem_integralAdeles g,
    fun i j ↦ ?_⟩
  convert algebraMap_mem_completedIdeal (K := K) (hg i j) using 1
  by_cases hij : i = j <;> ext <;> simp [Matrix.one_apply, hij]

/-- If `2 ∈ N`, the principal level `K(N)` contains `-1`, which is congruent to `1` modulo `2`. -/
theorem neg_one_mem_principalLevel_of_two_mem {N : Ideal R} (h2 : (2 : R) ∈ N) :
    (-1 : GL ι 𝔸ᶠ[R, K]) ∈ principalLevel K ι N := by
  have hmem := map_algebraMap_mem_principalLevel (K := K) (N := N) (g := (-1 : GL ι R))
    fun i j ↦ by
      rcases eq_or_ne i j with rfl | hij
      · simpa [sub_eq_add_neg, ← two_mul, mul_comm] using N.mul_mem_left (-1) h2
      · simp [hij]
  rwa [Matrix.GeneralLinearGroup.map_neg, map_one] at hmem

/-- An entry of the diagonal image of a matrix of `GL_n(R)`, read in `Ô`, is the image of the
entry. -/
private theorem mk_map_algebraMap_apply (g : GL ι R) (i j : ι) :
    (⟨_, map_algebraMap_apply_mem_integralAdeles (K := K) g i j⟩ : integralAdeles R K) =
      algebraMap R (integralAdeles R K) ((g : Matrix ι ι R) i j) :=
  Subtype.ext (by simp [Matrix.GeneralLinearGroup.map_apply])

/-- If `N ≠ ⊥` or `R` is not a field, the diagonal image in `GL_n(𝔸_f)` of a matrix of `GL_n(R)`
lies in the principal level `K(N)` exactly when the matrix is congruent to `1` modulo `N`. -/
theorem map_algebraMap_mem_principalLevel_iff {N : Ideal R} (hN : N ≠ ⊥ ∨ ¬ IsField R)
    {g : GL ι R} :
    Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g ∈ principalLevel K ι N ↔
      ∀ i j, (g : Matrix ι ι R) i j - (1 : Matrix ι ι R) i j ∈ N := by
  refine ⟨fun hg i j ↦ ?_, map_algebraMap_mem_principalLevel⟩
  obtain ⟨_, _, h⟩ := mem_principalLevel_iff.mp hg
  rw [← algebraMap_mem_completedIdeal_iff (K := K) hN, map_sub]
  convert h i j using 2
  · exact (mk_map_algebraMap_apply (K := K) g i j).symm
  · rw [← Matrix.map_one (algebraMap R (integralAdeles R K)) (map_zero _) (map_one _),
      Matrix.map_apply]

/-- If `N ≠ ⊥` or `R` is not a field, the diagonal image in `GL₂(𝔸_f)` of
`[[a, b], [c, d]] ∈ GL₂(R)` lies in `K₁(N)` exactly when `c ∈ N` and `d - 1 ∈ N`. -/
theorem map_algebraMap_mem_level1_iff {N : Ideal R} (hN : N ≠ ⊥ ∨ ¬ IsField R)
    {g : GL (Fin 2) R} :
    Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g ∈ level1 K N ↔
      (g : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ N ∧ (g : Matrix (Fin 2) (Fin 2) R) 1 1 - 1 ∈ N := by
  rw [mem_level1_iff, ← algebraMap_mem_completedIdeal_iff (K := K) hN,
    ← algebraMap_mem_completedIdeal_iff (K := K) hN, map_sub, map_one]
  refine ⟨fun ⟨_, _, h₀, h₁⟩ ↦ ⟨h₀, h₁⟩, fun ⟨h₀, h₁⟩ ↦
    ⟨map_algebraMap_apply_mem_integralAdeles (K := K) g,
      map_algebraMap_inv_apply_mem_integralAdeles (K := K) g, ?_, ?_⟩⟩
  · rwa [mk_map_algebraMap_apply]
  · rwa [mk_map_algebraMap_apply]

/-- If `N ≠ ⊥` or `R` is not a field, the diagonal image in `GL₂(𝔸_f)` of
`[[a, b], [c, d]] ∈ GL₂(R)` lies in `K₀(N)` exactly when `c ∈ N`. -/
theorem map_algebraMap_mem_level0_iff {N : Ideal R} (hN : N ≠ ⊥ ∨ ¬ IsField R)
    {g : GL (Fin 2) R} :
    Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g ∈ level0 K N ↔
      (g : Matrix (Fin 2) (Fin 2) R) 1 0 ∈ N := by
  rw [mem_level0_iff, ← algebraMap_mem_completedIdeal_iff (K := K) hN]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨map_algebraMap_apply_mem_integralAdeles (K := K) g,
    map_algebraMap_inv_apply_mem_integralAdeles (K := K) g, ?_⟩⟩
  rwa [mk_map_algebraMap_apply]

variable (K ι)

/-- `K(N) ≤ K₁(N)`. -/
theorem principalLevel_le_level1 (N : Ideal R) : principalLevel K (Fin 2) N ≤ level1 K N := by
  rw [principalLevel_eq_map_ker, level1]
  exact Subgroup.map_mono (GL2K1.ker_map_le _)

/-- `K₁(N) ≤ K₀(N)`. -/
theorem level1_le_level0 (N : Ideal R) : level1 K N ≤ level0 K N :=
  Subgroup.map_mono (GL2K1.le_GL2K0 _)

/-- `K(M) ≤ K(N)` whenever `M ⊆ N`. -/
theorem principalLevel_mono : Monotone (principalLevel K ι (R := R)) :=
  fun _ _ h ↦ Subgroup.map_mono
    (Matrix.GeneralLinearGroup.ker_map_quotientMk_mono (completedIdeal_mono K h))

/-- `K₁(M) ≤ K₁(N)` whenever `M ⊆ N`. -/
theorem level1_mono : Monotone (level1 K (R := R)) :=
  fun _ _ h ↦ Subgroup.map_mono (GL2K1_mono (completedIdeal_mono K h))

/-- `K₀(M) ≤ K₀(N)` whenever `M ⊆ N`. -/
theorem level0_mono : Monotone (level0 K (R := R)) :=
  fun _ _ h ↦ Subgroup.map_mono (GL2K0_mono (completedIdeal_mono K h))

/-- For `N = R`, `K₀(N)` is `GL₂(Ô)`. -/
@[simp]
theorem level0_top : level0 K (⊤ : Ideal R) = (integralGL K (Fin 2)).range := by
  rw [level0, completedIdeal_top, GL2K0_top, ← MonoidHom.range_eq_map]

/-- `K₀(N)` lies in `GL₂(Ô)`. -/
theorem level0_le_range_integralGL (N : Ideal R) : level0 K N ≤ (integralGL K (Fin 2)).range :=
  (level0_mono K le_top).trans_eq (level0_top K)

/-- `K₁(N)` lies in `GL₂(Ô)`. -/
theorem level1_le_range_integralGL (N : Ideal R) : level1 K N ≤ (integralGL K (Fin 2)).range :=
  (level1_le_level0 K N).trans (level0_le_range_integralGL K N)

variable {K} in
/-- The component at `v` of an element of `K₀(N)` lies in `GL₂(𝒪_v)`. -/
theorem map_proj_mem_range_of_mem_level0 {N : Ideal R} {g : GL (Fin 2) 𝔸ᶠ[R, K]}
    (hg : g ∈ level0 K N) (v : HeightOneSpectrum R) :
    Matrix.GeneralLinearGroup.map (proj K v) g ∈
      (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range :=
  mem_range_integralGL_iff_forall_place.mp (level0_le_range_integralGL K N hg) v

variable {K} in
/-- The component at `v` of an element of `K₁(N)` lies in `GL₂(𝒪_v)`. -/
theorem map_proj_mem_range_of_mem_level1 {N : Ideal R} {g : GL (Fin 2) 𝔸ᶠ[R, K]}
    (hg : g ∈ level1 K N) (v : HeightOneSpectrum R) :
    Matrix.GeneralLinearGroup.map (proj K v) g ∈
      (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range :=
  map_proj_mem_range_of_mem_level0 (level1_le_level0 K N hg) v

/-- For `N = R`, `K₁(N)` is `GL₂(Ô)`. -/
@[simp]
theorem level1_top : level1 K (⊤ : Ideal R) = (integralGL K (Fin 2)).range := by
  rw [level1, completedIdeal_top, GL2K1_top, ← MonoidHom.range_eq_map]

/-- For `N = R`, `K(N)` is `GL_n(Ô)`. -/
@[simp]
theorem principalLevel_top : principalLevel K ι (⊤ : Ideal R) = (integralGL K ι).range := by
  rw [principalLevel_eq_map_ker, MonoidHom.range_eq_map]
  refine congrArg _ (eq_top_iff.2 fun g _ ↦ ?_)
  rw [Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff, completedIdeal_top]
  exact fun _ _ ↦ Submodule.mem_top

variable {ι} in
/-- The diagonal image in `GL_n(𝔸_f)` of a matrix of `GL_n(R)` lies in `GL_n(Ô)`. -/
theorem map_algebraMap_mem_range_integralGL (g : GL ι R) :
    Matrix.GeneralLinearGroup.map (algebraMap R 𝔸ᶠ[R, K]) g ∈
      (integralGL K ι (R := R)).range := by
  rw [← principalLevel_top]
  exact map_algebraMap_mem_principalLevel fun _ _ ↦ Submodule.mem_top

variable {ι} in
/-- The diagonal image in `GL_n(𝔸_f)` of a matrix of `SL_n(R)` lies in `GL_n(Ô)`. -/
theorem map_mapGL_mem_range_integralGL (g : Matrix.SpecialLinearGroup ι R) :
    Matrix.GeneralLinearGroup.map (algebraMap K 𝔸ᶠ[R, K]) (Matrix.SpecialLinearGroup.mapGL K g) ∈
      (integralGL K ι (R := R)).range := by
  rw [Matrix.SpecialLinearGroup.map_mapGL, Matrix.SpecialLinearGroup.mapGL_eq_map_toGL]
  exact map_algebraMap_mem_range_integralGL K g.toGL

/-- At the zero ideal the principal level is trivial: `K(0) = {1}`. -/
@[simp]
theorem principalLevel_bot : principalLevel K ι (⊥ : Ideal R) = ⊥ := by
  rw [principalLevel_eq_map_ker, (MonoidHom.ker_eq_bot_iff _).mpr
    (Matrix.GeneralLinearGroup.map_injective ((RingHom.injective_iff_ker_eq_bot _).mpr
      (Ideal.mk_ker.trans (completedIdeal_bot K)))), Subgroup.map_bot]

/-- **Reduction at finitely many places.** For a family `w` of places with finite range, a matrix
of `GL_n(Ô)` reduces to `1` at every `w i` exactly when it is congruent to `1` modulo `NÔ`, where
`N` is the product of the distinct places `w i`. -/
theorem ker_integralGLResiduePi {σ : Type*} (w : σ → HeightOneSpectrum R)
    (hw : (Set.range w).Finite) :
    (integralGLResiduePi K ι w).ker =
      (Matrix.GeneralLinearGroup.map (n := ι)
        (Ideal.Quotient.mk (completedIdeal K (∏ v ∈ hw.toFinset, v.asIdeal)))).ker := by
  ext g
  have h (i : σ) : integralGLResiduePi K ι w g i = 1 ↔ ∀ a b, IsLocalRing.residue _
      (integralProj K (w i) ((g : Matrix ι ι _) a b - (1 : Matrix ι ι (integralAdeles R K)) a b)) =
        0 := by
    rw [integralGLResiduePi_apply, ← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp,
      ← MonoidHom.mem_ker, Matrix.GeneralLinearGroup.mem_ker_map_iff]
    simp only [RingHom.mem_ker, RingHom.comp_apply, Matrix.sub_apply]
  rw [Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff, MonoidHom.mem_ker, funext_iff]
  simp only [Pi.one_apply, h, mem_completedIdeal_prod_asIdeal_iff, hw.mem_toFinset,
    Set.forall_mem_range]
  exact ⟨fun h j k i ↦ h i j k, fun h i j k ↦ h j k i⟩

/-- For a family `w` of places with finite range, the matrices of `GL_n(Ô)` that reduce to `1` at
every `w i` form the principal level `K(N)` of the product `N` of the distinct places `w i`. -/
theorem map_ker_integralGLResiduePi {σ : Type*} (w : σ → HeightOneSpectrum R)
    (hw : (Set.range w).Finite) :
    (integralGLResiduePi K ι w).ker.map (integralGL K ι) =
      principalLevel K ι (∏ v ∈ hw.toFinset, v.asIdeal) := by
  rw [ker_integralGLResiduePi K ι w hw, principalLevel_eq_map_ker]

variable {K ι}

open Matrix.GeneralLinearGroup in
/-- The unipotent matrix `[[1, b], [0, 1]]` with integral `b` is the image of the unipotent
matrix of `GL₂(Ô)` with entry `b`: the case `Ô ⊆ 𝔸_f` of
`Matrix.GeneralLinearGroup.map_upperRightHom`. -/
theorem integralGL_upperRightHom (b : integralAdeles R K) :
    integralGL K (Fin 2) (upperRightHom b) = upperRightHom (b : 𝔸ᶠ[R, K]) := by
  rw [integralGL_def]
  exact map_upperRightHom _ b

open Matrix.GeneralLinearGroup in
/-- The unipotent matrix `[[1, b], [0, 1]]` lies in `K₁(N)` for every integral `b` and every
ideal `N`. -/
theorem upperRightHom_mem_level1 {b : 𝔸ᶠ[R, K]} (hb : b ∈ integralAdeles R K) (N : Ideal R) :
    upperRightHom b ∈ level1 K N := by
  rw [← integralGL_upperRightHom ⟨b, hb⟩]
  exact Subgroup.mem_map_of_mem _ (GL2K1.mem_iff.mpr (by simp))

open Matrix.GeneralLinearGroup in
/-- For integral `b`, the unipotent matrix `[[1, b], [0, 1]]` lies in `K(N)` exactly when
`b ∈ NÔ`. -/
theorem upperRightHom_mem_principalLevel_iff {b : 𝔸ᶠ[R, K]} (hb : b ∈ integralAdeles R K)
    {N : Ideal R} :
    upperRightHom b ∈ principalLevel K (Fin 2) N ↔
      (⟨b, hb⟩ : integralAdeles R K) ∈ completedIdeal K N := by
  rw [principalLevel_eq_map_ker, ← integralGL_upperRightHom ⟨b, hb⟩,
    Subgroup.mem_map_iff_mem (integralGL_injective K (Fin 2)), mem_ker_map_quotientMk_iff]
  refine ⟨fun h ↦ by simpa using h 0 1, fun h i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [h]

open Matrix.GeneralLinearGroup in
/-- If `N ≠ ⊥` or `R` is not a field, then for `r ∈ R` the unipotent matrix `[[1, r], [0, 1]]`
lies in `K(N)` exactly when `r ∈ N`. -/
theorem upperRightHom_algebraMap_mem_principalLevel_iff {N : Ideal R} (hN : N ≠ ⊥ ∨ ¬ IsField R)
    {r : R} :
    upperRightHom (algebraMap R 𝔸ᶠ[R, K] r) ∈ principalLevel K (Fin 2) N ↔ r ∈ N := by
  rw [upperRightHom_mem_principalLevel_iff ((integralAdeles R K).algebraMap_mem r)]
  exact algebraMap_mem_completedIdeal_iff hN

variable (K ι)

/-! ### Topology -/

/-- For `N ≠ ⊥`, `K(N)` is open in `GL_n(𝔸_f)`: it is the image under the open embedding
`integralGL` of the kernel of reduction modulo the open ideal `NÔ`, a neighbourhood of `1` in
`GL_n(Ô)`. -/
theorem isOpen_principalLevel {N : Ideal R} (hN : N ≠ ⊥) :
    IsOpen (principalLevel K ι N : Set (GL ι 𝔸ᶠ[R, K])) := by
  rw [principalLevel_eq_map_ker, Subgroup.coe_map]
  exact (isOpenEmbedding_integralGL K ι).isOpenMap _ (Subgroup.isOpen_of_mem_nhds _
    ((hasBasis_nhds_one_ker_map_quotientMk ι (hasBasis_nhds_zero_completedIdeal K)).mem_of_mem hN))

/-- For `N ≠ ⊥`, `K₁(N)` is open in `GL₂(𝔸_f)`. -/
theorem isOpen_level1 {N : Ideal R} (hN : N ≠ ⊥) :
    IsOpen (level1 K N : Set (GL (Fin 2) 𝔸ᶠ[R, K])) :=
  Subgroup.isOpen_mono (principalLevel_le_level1 K N) (isOpen_principalLevel K (Fin 2) hN)

/-- For `N ≠ ⊥`, `K₀(N)` is open in `GL₂(𝔸_f)`. -/
theorem isOpen_level0 {N : Ideal R} (hN : N ≠ ⊥) :
    IsOpen (level0 K N : Set (GL (Fin 2) 𝔸ᶠ[R, K])) :=
  Subgroup.isOpen_mono (level1_le_level0 K N) (isOpen_level1 K hN)

/-- For a family `w` of places with finite range, the matrices of `GL_n(Ô)` that reduce to `1` at
every `w i` form an open subgroup of `GL_n(𝔸_f)`. -/
theorem isOpen_map_ker_integralGLResiduePi {σ : Type*} (w : σ → HeightOneSpectrum R)
    (hw : (Set.range w).Finite) :
    IsOpen ((integralGLResiduePi K ι w).ker.map (integralGL K ι) : Set (GL ι 𝔸ᶠ[R, K])) := by
  rw [map_ker_integralGLResiduePi K ι w hw]
  refine isOpen_principalLevel K ι ?_
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  exact fun v _ ↦ by simpa [Ideal.zero_eq_bot] using v.ne_bot

variable [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]

/-- With finite residue fields, `K(N)` is compact: it is the image of the kernel of reduction
modulo `NÔ`, a closed subgroup of the compact group `GL_n(Ô)` as `NÔ` is closed. -/
theorem isCompact_principalLevel (N : Ideal R) :
    IsCompact (principalLevel K ι N : Set (GL ι 𝔸ᶠ[R, K])) := by
  -- The kernel of reduction is cut out by the closed conditions `g i j - δ i j ∈ NÔ`.
  have h : ((Matrix.GeneralLinearGroup.map (n := ι)
      (Ideal.Quotient.mk (completedIdeal K N))).ker : Set (GL ι (integralAdeles R K))) =
        ⋂ (i) (j), {g : GL ι (integralAdeles R K) | (g : Matrix ι ι _) i j -
          (1 : Matrix ι ι (integralAdeles R K)) i j ∈ completedIdeal K N} := by
    ext g
    simp only [SetLike.mem_coe, Matrix.GeneralLinearGroup.mem_ker_map_quotientMk_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [principalLevel_eq_map_ker, Subgroup.coe_map, h]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ (isClosed_completedIdeal K N).preimage
    ((Units.continuous_val.matrix_elem i j).sub continuous_const)).isCompact.image
      (continuous_integralGL K ι)

/-- With finite residue fields, `K₁(N)` is compact: it is the image of the subgroup of `GL₂(Ô)`
cut out by the closed conditions `c ∈ NÔ` and `d - 1 ∈ NÔ`. -/
theorem isCompact_level1 (N : Ideal R) :
    IsCompact (level1 K N : Set (GL (Fin 2) 𝔸ᶠ[R, K])) := by
  have h : (GL2K1 (completedIdeal K N) : Set (GL (Fin 2) (integralAdeles R K))) =
      {g : GL (Fin 2) (integralAdeles R K) | (g : Matrix (Fin 2) (Fin 2) _) 1 0 ∈
          completedIdeal K N} ∩
        {g : GL (Fin 2) (integralAdeles R K) | (g : Matrix (Fin 2) (Fin 2) _) 1 1 - 1 ∈
          completedIdeal K N} :=
    Set.ext fun _ ↦ GL2K1.mem_iff
  rw [level1, Subgroup.coe_map, h]
  exact (((isClosed_completedIdeal K N).preimage (Units.continuous_val.matrix_elem 1 0)).inter
    ((isClosed_completedIdeal K N).preimage ((Units.continuous_val.matrix_elem 1 1).sub
      continuous_const))).isCompact.image (continuous_integralGL K (Fin 2))

/-- With finite residue fields, `K₀(N)` is compact: it is the image of the subgroup of `GL₂(Ô)`
cut out by the closed condition `c ∈ NÔ`. -/
theorem isCompact_level0 (N : Ideal R) :
    IsCompact (level0 K N : Set (GL (Fin 2) 𝔸ᶠ[R, K])) := by
  have h : (GL2K0 (completedIdeal K N) : Set (GL (Fin 2) (integralAdeles R K))) =
      {g : GL (Fin 2) (integralAdeles R K) | (g : Matrix (Fin 2) (Fin 2) _) 1 0 ∈
        completedIdeal K N} :=
    Set.ext fun _ ↦ GL2K0.mem_iff
  rw [level0, Subgroup.coe_map, h]
  exact ((isClosed_completedIdeal K N).preimage
    (Units.continuous_val.matrix_elem 1 0)).isCompact.image (continuous_integralGL K (Fin 2))

open Subgroup.Commensurable in
/-- **`GL_n(𝔸_f)` commensurates the principal level**: with finite residue fields, every element of
`GL_n(𝔸_f)` commensurates `K(N)`, for every ideal `N`. For `N ≠ ⊥` the level is compact and open,
and `K(0)` is trivial. -/
@[simp]
theorem commensurator_principalLevel_eq_top (N : Ideal R) :
    commensurator (principalLevel K ι N) = ⊤ := by
  rcases eq_or_ne N ⊥ with rfl | hN
  · rw [principalLevel_bot]
    exact eq_top_iff.mpr fun g _ ↦ by
      simpa only [commensurator_mem_iff, Subgroup.smul_bot] using .refl ⊥
  · exact commensurator_eq_top_of_isCompact_of_isOpen (isCompact_principalLevel K ι N)
      (isOpen_principalLevel K ι hN)

end IsDedekindDomain.FiniteAdeleRing
