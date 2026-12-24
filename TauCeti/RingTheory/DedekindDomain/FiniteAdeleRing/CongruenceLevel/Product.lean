/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Local.Level
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Mixed `K₀`/`K₁` product levels of `GL₂` over the finite adeles

Let `R` be a Dedekind domain with fraction field `K`, for instance the ring of integers of a
number field, and for a finite place `v` write `𝒪_v ⊆ K_v` for the completions and `𝔭_v` for the
maximal ideal of `𝒪_v`. The local levels `K₀(𝔭_vᵉ)` and `K₁(𝔭_vᵉ)` of `GL₂(K_v)` are
`IsDedekindDomain.FiniteAdeleRing.localLevel0` and `localLevel1`.

The levels `K₀(N)`, `K₁(N)` and the mixed levels between them, at which automorphic forms on
`GL₂` are commonly studied, are products of these (the principal level `K(N)` is not): given
finitely supported depths `n` and a set `T` of places, the **mixed level**
`IsDedekindDomain.FiniteAdeleRing.mixedLevel K n T` consists of the `g ∈ GL₂(𝔸_f)` whose
component at every finite place `v` lies in `K₁(𝔭_vⁿᵛ)` if `v ∈ T` and in `K₀(𝔭_vⁿᵛ)` otherwise.
Outside the support of `n` that factor is `GL₂(𝒪_v)`, so `T` only matters on the support
(`IsDedekindDomain.FiniteAdeleRing.mixedLevel_congr`). This is
the matrix form, for these local factors, of the product `∏_v U_v` that
`TauCeti.AdelicPoints.productLevel` forms in the finite adelic points of an affine group; it is
stated for matrices because the uniform levels it is compared with below are.

Writing `N = ∏_v vⁿᵛ` and `M = ∏_{v ∈ T} vⁿᵛ`, the mixed level is `K₀(N) ∩ K₁(M)` for the
uniform levels `IsDedekindDomain.FiniteAdeleRing.level0` and `level1` of `GL₂(𝔸_f)`
(`IsDedekindDomain.FiniteAdeleRing.mixedLevel_eq_level0_inf_level1`). In particular it is
`K₀(N)` when `T` is empty and `K₁(N)` when `T` contains every place; it is open, and compact when
the residue fields are finite. The comparison rests on the place-by-place description of the
completed ideal `NÔ`
(`IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_finsuppProd_iff`).

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.mixedLevel K n T`: the product of `K₁(𝔭_vⁿᵛ)` over `v ∈ T`
  and of `K₀(𝔭_vⁿᵛ)` over `v ∉ T`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_mixedLevel_iff`: membership place by place, and
  `mem_mixedLevel_iff_valued`: the matrix description, `g ∈ GL₂(Ô)` with the valuation bounds
  on the lower row at every place.
* `IsDedekindDomain.FiniteAdeleRing.mixedLevel_eq_level0_inf_level1`, `mixedLevel_empty`,
  `mixedLevel_univ`, `mixedLevel_zero`: comparison with the uniform levels.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL_mem_mixedLevel_iff`: a matrix placed at a
  single place `v` (`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL`) lies in the mixed
  level exactly when it lies in the local factor at `v`;
  `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL_map_proj_mem_mixedLevel`: the component at
  `v` of an element of the mixed level, placed at `v`, lies in it;
  `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL_diagonal_mem_mixedLevel`: so does
  `diag(u, 1)` placed at `v`, for a unit `u` of `𝒪_v`.
* `IsDedekindDomain.FiniteAdeleRing.mixedLevel_le_mixedLevel`: increasing the depths or the
  set of `K₁` places shrinks the level.
* `IsDedekindDomain.FiniteAdeleRing.mixedLevel_congr`: only the `K₁` places in the support of
  the depths matter.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_mixedLevel`, `isCompact_mixedLevel`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic forms on `GL(2)`*, Lecture Notes in Math. 114,
  §2, for the compact subgroups of `GL₂` over a local field.
* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.7, p. 8, for product levels.
-/

public section
noncomputable section

open TauCeti IsLocalRing Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable (K) in
open scoped Classical in
/-- The **mixed level** of `GL₂(𝔸_f)` with depths `n` and `K₁` places `T`: the matrices whose
component at every finite place `v` lies in `K₁(𝔭_vⁿᵛ)` if `v ∈ T` and in `K₀(𝔭_vⁿᵛ)` otherwise.
Away from the support of `n` the local factor is `GL₂(𝒪_v)`. -/
def mixedLevel (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R)) :
    Subgroup (GL (Fin 2) 𝔸ᶠ[R, K]) :=
  ⨅ v, (if v ∈ T then localLevel1 K v (n v) else localLevel0 K v (n v)).comap
    (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K))

variable (K) in
/-- The mixed level is the intersection over all places `v` of the preimages, under the
projection to `GL₂(K_v)`, of `K₁(𝔭_vⁿᵛ)` if `v ∈ T` and of `K₀(𝔭_vⁿᵛ)` otherwise. -/
theorem mixedLevel_def (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R))
    [DecidablePred (· ∈ T)] :
    mixedLevel K n T =
      ⨅ v, (if v ∈ T then localLevel1 K v (n v) else localLevel0 K v (n v)).comap
        (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K)) := by
  rw [mixedLevel]
  congr!

/-- **Membership in a mixed level, place by place**: every component lies in `K₀(𝔭_vⁿᵛ)`, and
in `K₁(𝔭_vⁿᵛ)` at the places of `T`. -/
theorem mem_mixedLevel_iff {n : HeightOneSpectrum R →₀ ℕ} {T : Set (HeightOneSpectrum R)}
    {g : GL (Fin 2) 𝔸ᶠ[R, K]} :
    g ∈ mixedLevel K n T ↔ ∀ v : HeightOneSpectrum R,
      GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K) g ∈
          localLevel0 K v (n v) ∧
        (v ∈ T → GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K) g ∈
          localLevel1 K v (n v)) := by
  classical
  simp only [mixedLevel, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine forall_congr' fun v ↦ ?_
  split_ifs with hv
  · exact ⟨fun h ↦ ⟨localLevel1_le_localLevel0 K v _ h, fun _ ↦ h⟩, fun h ↦ h.2 hv⟩
  · exact ⟨fun h ↦ ⟨h, fun h' ↦ (hv h').elim⟩, And.left⟩

/-- **The matrix description of a mixed level**: `g ∈ GL₂(Ô)`, and at every finite place `v`
the lower left entry of `g` has `v`-adic valuation at most `exp (-n v)`, as does its lower right
entry minus `1` when `v ∈ T`. -/
theorem mem_mixedLevel_iff_valued {n : HeightOneSpectrum R →₀ ℕ}
    {T : Set (HeightOneSpectrum R)} {g : GL (Fin 2) 𝔸ᶠ[R, K]} :
    g ∈ mixedLevel K n T ↔ g ∈ (integralGL K (Fin 2)).range ∧ ∀ v : HeightOneSpectrum R,
      Valued.v ((g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) 1 0 v) ≤ WithZero.exp (-(n v : ℤ)) ∧
        (v ∈ T → Valued.v ((g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) 1 1 v - 1) ≤
          WithZero.exp (-(n v : ℤ))) := by
  simp only [mem_mixedLevel_iff, mem_localLevel0_iff, mem_localLevel1_iff,
    mem_range_integralGL_iff_forall_place, apply_eq_map_proj_apply g]
  exact ⟨fun h ↦ ⟨fun v ↦ (h v).1.1, fun v ↦ ⟨(h v).1.2, fun hv ↦ ((h v).2 hv).2.2⟩⟩,
    fun h v ↦ ⟨⟨h.1 v, (h.2 v).1⟩, fun hv ↦ ⟨h.1 v, (h.2 v).1, (h.2 v).2 hv⟩⟩⟩

/-- **A mixed level is the intersection of two uniform levels**: with `N = ∏_v vⁿᵛ` and
`M = ∏_{v ∈ T} vⁿᵛ`, the mixed level with depths `n` and `K₁` places `T` is `K₀(N) ∩ K₁(M)`. -/
theorem mixedLevel_eq_level0_inf_level1 (n : HeightOneSpectrum R →₀ ℕ)
    (T : Set (HeightOneSpectrum R)) [DecidablePred (· ∈ T)] :
    mixedLevel K n T = level0 K (n.prod fun v e ↦ v.asIdeal ^ e) ⊓
      level1 K ((n.filter (· ∈ T)).prod fun v e ↦ v.asIdeal ^ e) := by
  ext g
  simp only [Subgroup.mem_inf, mem_level0_iff, mem_level1_iff, mem_completedIdeal_finsuppProd_iff,
    mem_mixedLevel_iff_valued, mem_range_integralGL_iff]
  constructor
  · rintro ⟨⟨hg, hg'⟩, h⟩
    -- the entries are integral, so the bounds at depth `0` hold automatically
    have hint (i j : Fin 2) (v : HeightOneSpectrum R) :
        Valued.v ((g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) i j v) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers R K v).1 (mem_integralAdeles.1 (hg i j) v)
    refine ⟨⟨hg, hg', fun v ↦ (h v).1⟩, ⟨hg, hg', fun v ↦ ?_, fun v ↦ ?_⟩⟩ <;>
      rw [Finsupp.filter_apply] <;> split_ifs with hv
    · exact (h v).1
    · simpa using hint 1 0 v
    · simpa using (h v).2 hv
    · simpa using (Valuation.map_sub _ _ _).trans <| max_le (hint 1 1 v) (by simp)
  · rintro ⟨⟨hg, hg', h0⟩, _, -, -, h1⟩
    refine ⟨⟨hg, hg'⟩, fun v ↦ ⟨h0 v, fun hv ↦ ?_⟩⟩
    simpa [Finsupp.filter_apply_pos _ _ hv] using h1 v

variable (K) in
/-- With no `K₁` places, the mixed level is `K₀(∏_v vⁿᵛ)`. -/
theorem mixedLevel_empty (n : HeightOneSpectrum R →₀ ℕ) :
    mixedLevel K n ∅ = level0 K (n.prod fun v e ↦ v.asIdeal ^ e) := by
  classical
  rw [mixedLevel_eq_level0_inf_level1,
    (Finsupp.filter_eq_zero_iff _ _).2 fun _ hv ↦ (Set.notMem_empty _ hv).elim,
    Finsupp.prod_zero_index, Ideal.one_eq_top, level1_top, inf_eq_left, level0_def]
  exact Subgroup.map_le_range _ _

variable (K) in
/-- With `K₁` at every place, the mixed level is `K₁(∏_v vⁿᵛ)`. -/
theorem mixedLevel_univ (n : HeightOneSpectrum R →₀ ℕ) :
    mixedLevel K n Set.univ = level1 K (n.prod fun v e ↦ v.asIdeal ^ e) := by
  classical
  rw [mixedLevel_eq_level0_inf_level1,
    (Finsupp.filter_eq_self_iff _ _).2 fun _ _ ↦ Set.mem_univ _, inf_eq_right]
  exact level1_le_level0 K _

variable (K) in
/-- At depth zero everywhere, the mixed level is `GL₂(Ô)`. -/
@[simp]
theorem mixedLevel_zero (T : Set (HeightOneSpectrum R)) :
    mixedLevel K 0 T = (integralGL K (Fin 2)).range := by
  ext g
  rw [mem_range_integralGL_iff_forall_place, mem_mixedLevel_iff]
  simp only [FunLike.coe_zero, Pi.zero_apply, localLevel0_zero, localLevel1_zero]
  exact forall_congr' fun _ ↦ and_iff_left_of_imp fun h _ ↦ h

/-- **Increasing the depths or the set of `K₁` places shrinks the mixed level.** -/
theorem mixedLevel_le_mixedLevel {n n' : HeightOneSpectrum R →₀ ℕ}
    {T T' : Set (HeightOneSpectrum R)} (hn : n ≤ n') (hT : T ⊆ T') :
    mixedLevel K n' T' ≤ mixedLevel K n T := fun _ hg ↦
  mem_mixedLevel_iff.2 fun v ↦ ⟨localLevel0_antitone K v (hn v) (mem_mixedLevel_iff.1 hg v).1,
    fun hv ↦ localLevel1_antitone K v (hn v) ((mem_mixedLevel_iff.1 hg v).2 (hT hv))⟩

/-- **Only the `K₁` places in the support of the depths matter**: sets of `K₁` places that agree
on the support of `n` give the same mixed level, since off the support both local factors are
`GL₂(𝒪_v)`. -/
theorem mixedLevel_congr {n : HeightOneSpectrum R →₀ ℕ} {T T' : Set (HeightOneSpectrum R)}
    (h : ∀ v ∈ n.support, v ∈ T ↔ v ∈ T') : mixedLevel K n T = mixedLevel K n T' := by
  ext g
  simp only [mem_mixedLevel_iff]
  refine forall_congr' fun v ↦ and_congr_right fun h0 ↦ ?_
  by_cases hv : v ∈ n.support
  · rw [h v hv]
  · rw [Finsupp.notMem_support_iff.1 hv, localLevel0_zero] at h0
    simp only [Finsupp.notMem_support_iff.1 hv, localLevel1_zero, h0, implies_true]

/-- **The matrix placed at a single place `v` lies in the mixed level exactly when it lies in the
local factor at `v`**: in `K₀(𝔭_vⁿᵛ)`, and in `K₁(𝔭_vⁿᵛ)` if `v ∈ T`. -/
@[simp]
theorem ofAdicCompletionGL_mem_mixedLevel_iff {n : HeightOneSpectrum R →₀ ℕ}
    {T : Set (HeightOneSpectrum R)} {v : HeightOneSpectrum R}
    {g : GL (Fin 2) (v.adicCompletion K)} :
    ofAdicCompletionGL K v g ∈ mixedLevel K n T ↔
      g ∈ localLevel0 K v (n v) ∧ (v ∈ T → g ∈ localLevel1 K v (n v)) := by
  rw [mem_mixedLevel_iff]
  refine ⟨fun h ↦ by simpa using h v, fun h u ↦ ?_⟩
  obtain rfl | hu := eq_or_ne u v
  · simpa using h
  · simp only [map_proj_ofAdicCompletionGL_of_ne hu]
    exact ⟨one_mem _, fun _ ↦ one_mem _⟩

/-- **A mixed level contains the component at `v` of each of its elements, placed at `v`**: for
`g` in the mixed level, the matrix with component `g_v` at `v` and `1` elsewhere is in it too. -/
theorem ofAdicCompletionGL_map_proj_mem_mixedLevel {n : HeightOneSpectrum R →₀ ℕ}
    {T : Set (HeightOneSpectrum R)} {g : GL (Fin 2) 𝔸ᶠ[R, K]} (hg : g ∈ mixedLevel K n T)
    (v : HeightOneSpectrum R) :
    ofAdicCompletionGL K v
      (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K) g) ∈
        mixedLevel K n T :=
  ofAdicCompletionGL_mem_mixedLevel_iff.2 (mem_mixedLevel_iff.1 hg v)

/-- For a unit `u` of `𝒪_v`, the matrix `diag(u, 1)` placed at `v` lies in every mixed level: its
lower left entry is `0` and its lower right entry is `1`. -/
theorem ofAdicCompletionGL_diagonal_mem_mixedLevel {v : HeightOneSpectrum R}
    (u : (v.adicCompletionIntegers K)ˣ) (n : HeightOneSpectrum R →₀ ℕ)
    (T : Set (HeightOneSpectrum R)) :
    ofAdicCompletionGL K v (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype
      (GeneralLinearGroup.diagonal ![u, 1])) ∈ mixedLevel K n T := by
  have h : GeneralLinearGroup.diagonal ![u, 1] ∈
      GL2K1 (maximalIdeal (v.adicCompletionIntegers K) ^ n v) :=
    GL2K1.mem_iff.2 ⟨by simp, by simp⟩
  rw [ofAdicCompletionGL_mem_mixedLevel_iff]
  exact ⟨localLevel1_le_localLevel0 K v _ (map_subtype_mem_localLevel1_iff.2 h),
    fun _ ↦ map_subtype_mem_localLevel1_iff.2 h⟩

variable (K)

/-- A mixed level is open in `GL₂(𝔸_f)`. -/
theorem isOpen_mixedLevel (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R)) :
    IsOpen (mixedLevel K n T : Set (GL (Fin 2) 𝔸ᶠ[R, K])) := by
  classical
  -- `∏_v vᵐᵛ` is a nonzero ideal for all finitely supported exponents `m`
  have hne (m : HeightOneSpectrum R →₀ ℕ) : (m.prod fun v e ↦ v.asIdeal ^ e) ≠ ⊥ := by
    rw [← Submodule.zero_eq_bot]
    exact Finsupp.prod_ne_zero_iff.2 fun v _ ↦ pow_ne_zero _ v.ne_bot
  rw [mixedLevel_eq_level0_inf_level1, Subgroup.coe_inf]
  exact (isOpen_level0 K (hne n)).inter (isOpen_level1 K (hne _))

/-- With finite residue fields, a mixed level is compact. -/
theorem isCompact_mixedLevel [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R)) :
    IsCompact (mixedLevel K n T : Set (GL (Fin 2) 𝔸ᶠ[R, K])) := by
  classical
  refine (isCompact_level0 K (n.prod fun v e ↦ v.asIdeal ^ e)).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_mixedLevel K n T)) ?_
  rw [mixedLevel_eq_level0_inf_level1]
  exact inf_le_left

end IsDedekindDomain.FiniteAdeleRing
