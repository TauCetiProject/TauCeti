/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Product levels of `GL₂` over the finite adeles

Let `R` be a Dedekind domain with fraction field `K`, for instance the ring of integers of a
number field, and for a finite place `v` write `𝒪_v ⊆ K_v` for the completions and `𝔭_v` for the
maximal ideal of `𝒪_v`. The local congruence levels of `GL₂(K_v)` at depth `e` are

* `K₀(𝔭_vᵉ) = {[[a, b], [c, d]] ∈ GL₂(𝒪_v) : c ∈ 𝔭_vᵉ}` and
* `K₁(𝔭_vᵉ) = {[[a, b], [c, d]] ∈ GL₂(𝒪_v) : c ∈ 𝔭_vᵉ, d - 1 ∈ 𝔭_vᵉ}`,

the images of `TauCeti.GL2K0` and `TauCeti.GL2K1` over `𝒪_v`; at depth `0` both are `GL₂(𝒪_v)`.

The finite levels at which automorphic forms on `GL₂` are studied are products of these: given
finitely supported depths `n` and a set `T` of places, the **product level**
`IsDedekindDomain.FiniteAdeleRing.productLevel K n T` consists of the `g ∈ GL₂(𝔸_f)` whose
component at every finite place `v` lies in `K₁(𝔭_vⁿᵛ)` if `v ∈ T` and in `K₀(𝔭_vⁿᵛ)` otherwise.
Outside the support of `n` that factor is `GL₂(𝒪_v)`, so `T` only matters on the support. This is
the matrix form, for these local factors, of the product `∏_v U_v` that
`TauCeti.AdelicPoints.productLevel` forms in the finite adelic points of an affine group; it is
stated for matrices because the uniform levels it is compared with below are.

Writing `N = ∏_v vⁿᵛ` and `M = ∏_{v ∈ T} vⁿᵛ`, the product level is `K₀(N) ∩ K₁(M)` for the
uniform levels `IsDedekindDomain.FiniteAdeleRing.level0` and `level1` of `GL₂(𝔸_f)`
(`IsDedekindDomain.FiniteAdeleRing.productLevel_eq_level0_inf_level1`). In particular it is
`K₀(N)` when `T` is empty and `K₁(N)` when `T` contains every place; it is open, and compact when
the residue fields are finite. The comparison rests on the place-by-place description of the
completed ideal `NÔ`
(`IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_finsuppProd_iff`).

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.localLevel0 K v e`, `localLevel1 K v e`: the local levels
  `K₀(𝔭_vᵉ)` and `K₁(𝔭_vᵉ)` of `GL₂(K_v)`.
* `IsDedekindDomain.FiniteAdeleRing.productLevel K n T`: the product of `K₁(𝔭_vⁿᵛ)` over `v ∈ T`
  and of `K₀(𝔭_vⁿᵛ)` over `v ∉ T`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_localLevel0_iff`, `mem_localLevel1_iff`: entry
  conditions on the local levels, read through the `v`-adic valuation.
* `IsDedekindDomain.FiniteAdeleRing.mem_productLevel_iff`: membership place by place, and
  `mem_productLevel_iff_valued`: the matrix description, `g ∈ GL₂(Ô)` with the valuation bounds
  on the lower row at every place.
* `IsDedekindDomain.FiniteAdeleRing.productLevel_eq_level0_inf_level1`, `productLevel_empty`,
  `productLevel_univ`, `productLevel_zero`: comparison with the uniform levels.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL_mem_productLevel_iff`: a matrix placed at a
  single place `v` (`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL`) lies in the product
  level exactly when it lies in the local factor at `v`.
* `IsDedekindDomain.FiniteAdeleRing.productLevel_le_productLevel`: increasing the depths or the
  set of `K₁` places shrinks the level.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_productLevel`, `isCompact_productLevel`,
  `isOpen_localLevel0`, `isOpen_localLevel1`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic forms on `GL(2)`*, Lecture Notes in Math. 114,
  §2, for the compact subgroups of `GL₂` over a local field.
* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.7, p. 8,
  for product levels.
-/

public section
noncomputable section

open TauCeti IsLocalRing Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-! ### The local levels -/

/-- The **local level `K₀(𝔭_vᵉ)`** of `GL₂(K_v)`: the matrices `[[a, b], [c, d]] ∈ GL₂(𝒪_v)` with
`c ∈ 𝔭_vᵉ`, the image of `TauCeti.GL2K0` over `𝒪_v`. -/
def localLevel0 (v : HeightOneSpectrum R) (e : ℕ) :
    Subgroup (GL (Fin 2) (v.adicCompletion K)) :=
  (GL2K0 (maximalIdeal (v.adicCompletionIntegers K) ^ e)).map
    (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)

/-- The **local level `K₁(𝔭_vᵉ)`** of `GL₂(K_v)`: the matrices `[[a, b], [c, d]] ∈ GL₂(𝒪_v)` with
`c ∈ 𝔭_vᵉ` and `d - 1 ∈ 𝔭_vᵉ`, the image of `TauCeti.GL2K1` over `𝒪_v`. -/
def localLevel1 (v : HeightOneSpectrum R) (e : ℕ) :
    Subgroup (GL (Fin 2) (v.adicCompletion K)) :=
  (GL2K1 (maximalIdeal (v.adicCompletionIntegers K) ^ e)).map
    (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)

variable {K}

/-- An integral matrix lies in `K₀(𝔭_vᵉ) ⊆ GL₂(K_v)` exactly when it lies in `K₀(𝔭_vᵉ)` over
`𝒪_v`. -/
@[simp]
theorem map_subtype_mem_localLevel0_iff {v : HeightOneSpectrum R} {e : ℕ}
    {g : GL (Fin 2) (v.adicCompletionIntegers K)} :
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g ∈ localLevel0 K v e ↔
      g ∈ GL2K0 (maximalIdeal (v.adicCompletionIntegers K) ^ e) :=
  Subgroup.mem_map_iff_mem (GeneralLinearGroup.map_injective Subtype.val_injective)

/-- An integral matrix lies in `K₁(𝔭_vᵉ) ⊆ GL₂(K_v)` exactly when it lies in `K₁(𝔭_vᵉ)` over
`𝒪_v`. -/
@[simp]
theorem map_subtype_mem_localLevel1_iff {v : HeightOneSpectrum R} {e : ℕ}
    {g : GL (Fin 2) (v.adicCompletionIntegers K)} :
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g ∈ localLevel1 K v e ↔
      g ∈ GL2K1 (maximalIdeal (v.adicCompletionIntegers K) ^ e) :=
  Subgroup.mem_map_iff_mem (GeneralLinearGroup.map_injective Subtype.val_injective)

/-- **Entry conditions for `K₀(𝔭_vᵉ)`**: `g ∈ GL₂(𝒪_v)` and its lower left entry has valuation at
most `exp (-e)`. -/
theorem mem_localLevel0_iff {v : HeightOneSpectrum R} {e : ℕ}
    {g : GL (Fin 2) (v.adicCompletion K)} :
    g ∈ localLevel0 K v e ↔
      g ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range ∧
        Valued.v ((g : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 0) ≤
          WithZero.exp (-(e : ℤ)) := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, rfl⟩, by simpa using v.mem_maximalIdeal_pow_iff.1 (GL2K0.mem_iff.1 hh)⟩
  · rintro ⟨⟨h, rfl⟩, hc⟩
    exact ⟨h, GL2K0.mem_iff.2 (v.mem_maximalIdeal_pow_iff.2 (by simpa using hc)), rfl⟩

/-- **Entry conditions for `K₁(𝔭_vᵉ)`**: `g ∈ GL₂(𝒪_v)`, and its lower left entry and its lower
right entry minus `1` have valuation at most `exp (-e)`. -/
theorem mem_localLevel1_iff {v : HeightOneSpectrum R} {e : ℕ}
    {g : GL (Fin 2) (v.adicCompletion K)} :
    g ∈ localLevel1 K v e ↔
      g ∈ (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range ∧
        Valued.v ((g : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 0) ≤
          WithZero.exp (-(e : ℤ)) ∧
        Valued.v ((g : Matrix (Fin 2) (Fin 2) (v.adicCompletion K)) 1 1 - 1) ≤
          WithZero.exp (-(e : ℤ)) := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨hc, hd⟩ := GL2K1.mem_iff.1 hh
    exact ⟨⟨h, rfl⟩, by simpa using v.mem_maximalIdeal_pow_iff.1 hc,
      by simpa using v.mem_maximalIdeal_pow_iff.1 hd⟩
  · rintro ⟨⟨h, rfl⟩, hc, hd⟩
    exact ⟨h, GL2K1.mem_iff.2 ⟨v.mem_maximalIdeal_pow_iff.2 (by simpa using hc),
      v.mem_maximalIdeal_pow_iff.2 (by simpa using hd)⟩, rfl⟩

variable (K) in
/-- `K₁(𝔭_vᵉ) ⊆ K₀(𝔭_vᵉ)`. -/
theorem localLevel1_le_localLevel0 (v : HeightOneSpectrum R) (e : ℕ) :
    localLevel1 K v e ≤ localLevel0 K v e :=
  Subgroup.map_mono (GL2K1.le_GL2K0 _)

variable (K) in
/-- `K₀(𝔭_vᵉ)` shrinks as the depth `e` grows. -/
theorem localLevel0_antitone (v : HeightOneSpectrum R) : Antitone (localLevel0 K v) :=
  fun _ _ he ↦ Subgroup.map_mono (GL2K0_mono (Ideal.pow_le_pow_right he))

variable (K) in
/-- `K₁(𝔭_vᵉ)` shrinks as the depth `e` grows. -/
theorem localLevel1_antitone (v : HeightOneSpectrum R) : Antitone (localLevel1 K v) :=
  fun _ _ he ↦ Subgroup.map_mono (GL2K1_mono (Ideal.pow_le_pow_right he))

variable (K) in
/-- At depth zero, `K₀(𝔭_v⁰)` is `GL₂(𝒪_v)`. -/
@[simp]
theorem localLevel0_zero (v : HeightOneSpectrum R) :
    localLevel0 K v 0 = (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range := by
  rw [localLevel0, pow_zero, Ideal.one_eq_top, GL2K0_top, ← MonoidHom.range_eq_map]

variable (K) in
/-- At depth zero, `K₁(𝔭_v⁰)` is `GL₂(𝒪_v)`. -/
@[simp]
theorem localLevel1_zero (v : HeightOneSpectrum R) :
    localLevel1 K v 0 = (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range := by
  rw [localLevel1, pow_zero, Ideal.one_eq_top, GL2K1_top, ← MonoidHom.range_eq_map]

/-! ### The product levels -/

variable (K) in
open scoped Classical in
/-- The **product level** of `GL₂(𝔸_f)` with depths `n` and `K₁` places `T`: the matrices whose
component at every finite place `v` lies in `K₁(𝔭_vⁿᵛ)` if `v ∈ T` and in `K₀(𝔭_vⁿᵛ)` otherwise.
Away from the support of `n` the local factor is `GL₂(𝒪_v)`. -/
def productLevel (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R)) :
    Subgroup (GL (Fin 2) 𝔸ᶠ[R, K]) :=
  ⨅ v, (if v ∈ T then localLevel1 K v (n v) else localLevel0 K v (n v)).comap
    (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K))

/-- **Membership in a product level, place by place**: every component lies in `K₀(𝔭_vⁿᵛ)`, and
in `K₁(𝔭_vⁿᵛ)` at the places of `T`. -/
theorem mem_productLevel_iff {n : HeightOneSpectrum R →₀ ℕ} {T : Set (HeightOneSpectrum R)}
    {g : GL (Fin 2) 𝔸ᶠ[R, K]} :
    g ∈ productLevel K n T ↔ ∀ v : HeightOneSpectrum R,
      GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K) g ∈
          localLevel0 K v (n v) ∧
        (v ∈ T → GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K) g ∈
          localLevel1 K v (n v)) := by
  classical
  simp only [productLevel, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine forall_congr' fun v ↦ ?_
  split_ifs with hv
  · exact ⟨fun h ↦ ⟨localLevel1_le_localLevel0 K v _ h, fun _ ↦ h⟩, fun h ↦ h.2 hv⟩
  · exact ⟨fun h ↦ ⟨h, fun h' ↦ (hv h').elim⟩, And.left⟩

/-- **The matrix description of a product level**: `g ∈ GL₂(Ô)`, and at every finite place `v`
the lower left entry of `g` has `v`-adic valuation at most `exp (-n v)`, as does its lower right
entry minus `1` when `v ∈ T`. -/
theorem mem_productLevel_iff_valued {n : HeightOneSpectrum R →₀ ℕ}
    {T : Set (HeightOneSpectrum R)} {g : GL (Fin 2) 𝔸ᶠ[R, K]} :
    g ∈ productLevel K n T ↔ g ∈ (integralGL K (Fin 2)).range ∧ ∀ v : HeightOneSpectrum R,
      Valued.v ((g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) 1 0 v) ≤ WithZero.exp (-(n v : ℤ)) ∧
        (v ∈ T → Valued.v ((g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[R, K]) 1 1 v - 1) ≤
          WithZero.exp (-(n v : ℤ))) := by
  simp only [mem_productLevel_iff, mem_localLevel0_iff, mem_localLevel1_iff,
    mem_range_integralGL_iff_forall_place, apply_eq_map_proj_apply g]
  exact ⟨fun h ↦ ⟨fun v ↦ (h v).1.1, fun v ↦ ⟨(h v).1.2, fun hv ↦ ((h v).2 hv).2.2⟩⟩,
    fun h v ↦ ⟨⟨h.1 v, (h.2 v).1⟩, fun hv ↦ ⟨h.1 v, (h.2 v).1, (h.2 v).2 hv⟩⟩⟩

/-- **A product level is the intersection of two uniform levels**: with `N = ∏_v vⁿᵛ` and
`M = ∏_{v ∈ T} vⁿᵛ`, the product level with depths `n` and `K₁` places `T` is `K₀(N) ∩ K₁(M)`. -/
theorem productLevel_eq_level0_inf_level1 (n : HeightOneSpectrum R →₀ ℕ)
    (T : Set (HeightOneSpectrum R)) [DecidablePred (· ∈ T)] :
    productLevel K n T = level0 K (n.prod fun v e ↦ v.asIdeal ^ e) ⊓
      level1 K ((n.filter (· ∈ T)).prod fun v e ↦ v.asIdeal ^ e) := by
  ext g
  simp only [Subgroup.mem_inf, mem_level0_iff, mem_level1_iff, mem_completedIdeal_finsuppProd_iff,
    mem_productLevel_iff_valued, mem_range_integralGL_iff]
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
/-- With no `K₁` places, the product level is `K₀(∏_v vⁿᵛ)`. -/
theorem productLevel_empty (n : HeightOneSpectrum R →₀ ℕ) :
    productLevel K n ∅ = level0 K (n.prod fun v e ↦ v.asIdeal ^ e) := by
  classical
  rw [productLevel_eq_level0_inf_level1,
    (Finsupp.filter_eq_zero_iff _ _).2 fun _ hv ↦ (Set.notMem_empty _ hv).elim,
    Finsupp.prod_zero_index, Ideal.one_eq_top, level1_top, inf_eq_left, level0_def]
  exact Subgroup.map_le_range _ _

variable (K) in
/-- With `K₁` at every place, the product level is `K₁(∏_v vⁿᵛ)`. -/
theorem productLevel_univ (n : HeightOneSpectrum R →₀ ℕ) :
    productLevel K n Set.univ = level1 K (n.prod fun v e ↦ v.asIdeal ^ e) := by
  classical
  rw [productLevel_eq_level0_inf_level1,
    (Finsupp.filter_eq_self_iff _ _).2 fun _ _ ↦ Set.mem_univ _, inf_eq_right]
  exact level1_le_level0 K _

variable (K) in
/-- At depth zero everywhere, the product level is `GL₂(Ô)`. -/
@[simp]
theorem productLevel_zero (T : Set (HeightOneSpectrum R)) :
    productLevel K 0 T = (integralGL K (Fin 2)).range := by
  ext g
  rw [mem_range_integralGL_iff_forall_place, mem_productLevel_iff]
  simp only [FunLike.coe_zero, Pi.zero_apply, localLevel0_zero, localLevel1_zero]
  exact forall_congr' fun _ ↦ and_iff_left_of_imp fun h _ ↦ h

/-- **Increasing the depths or the set of `K₁` places shrinks the product level.** -/
theorem productLevel_le_productLevel {n n' : HeightOneSpectrum R →₀ ℕ}
    {T T' : Set (HeightOneSpectrum R)} (hn : n ≤ n') (hT : T ⊆ T') :
    productLevel K n' T' ≤ productLevel K n T := fun _ hg ↦
  mem_productLevel_iff.2 fun v ↦ ⟨localLevel0_antitone K v (hn v) (mem_productLevel_iff.1 hg v).1,
    fun hv ↦ localLevel1_antitone K v (hn v) ((mem_productLevel_iff.1 hg v).2 (hT hv))⟩

/-- **The matrix placed at a single place `v` lies in the product level exactly when it lies in the
local factor at `v`**: in `K₀(𝔭_vⁿᵛ)`, and in `K₁(𝔭_vⁿᵛ)` if `v ∈ T`. -/
theorem ofAdicCompletionGL_mem_productLevel_iff {n : HeightOneSpectrum R →₀ ℕ}
    {T : Set (HeightOneSpectrum R)} {v : HeightOneSpectrum R}
    {g : GL (Fin 2) (v.adicCompletion K)} :
    ofAdicCompletionGL K v g ∈ productLevel K n T ↔
      g ∈ localLevel0 K v (n v) ∧ (v ∈ T → g ∈ localLevel1 K v (n v)) := by
  rw [mem_productLevel_iff]
  refine ⟨fun h ↦ by simpa using h v, fun h u ↦ ?_⟩
  obtain rfl | hu := eq_or_ne u v
  · simpa using h
  · simp only [map_proj_ofAdicCompletionGL_of_ne hu]
    exact ⟨one_mem _, fun _ ↦ one_mem _⟩

variable (K)

/-- A product level is open in `GL₂(𝔸_f)`. -/
theorem isOpen_productLevel (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R)) :
    IsOpen (productLevel K n T : Set (GL (Fin 2) 𝔸ᶠ[R, K])) := by
  classical
  -- `∏_v vᵐᵛ` is a nonzero ideal for all finitely supported exponents `m`
  have hne (m : HeightOneSpectrum R →₀ ℕ) : (m.prod fun v e ↦ v.asIdeal ^ e) ≠ ⊥ :=
    Finset.prod_ne_zero_iff.2 fun v _ ↦ pow_ne_zero _ v.ne_bot
  rw [productLevel_eq_level0_inf_level1, Subgroup.coe_inf]
  exact (isOpen_level0 K (hne n)).inter (isOpen_level1 K (hne _))

/-- The local level `K₀(𝔭_vᵉ)` is open in `GL₂(K_v)`: it is the preimage of the product level
`K₀(𝔭_vᵉ)` at `v` under the continuous map placing a matrix at `v`. -/
theorem isOpen_localLevel0 (v : HeightOneSpectrum R) (e : ℕ) :
    IsOpen (localLevel0 K v e : Set (GL (Fin 2) (v.adicCompletion K))) := by
  have h : (localLevel0 K v e : Set (GL (Fin 2) (v.adicCompletion K))) =
      ofAdicCompletionGL K v ⁻¹' productLevel K (Finsupp.single v e) ∅ := by
    ext g
    simp [ofAdicCompletionGL_mem_productLevel_iff]
  rw [h]
  exact (isOpen_productLevel K _ _).preimage (continuous_ofAdicCompletionGL v)

/-- The local level `K₁(𝔭_vᵉ)` is open in `GL₂(K_v)`: it is the preimage of the product level
`K₁(𝔭_vᵉ)` at `v` under the continuous map placing a matrix at `v`. -/
theorem isOpen_localLevel1 (v : HeightOneSpectrum R) (e : ℕ) :
    IsOpen (localLevel1 K v e : Set (GL (Fin 2) (v.adicCompletion K))) := by
  have h : (localLevel1 K v e : Set (GL (Fin 2) (v.adicCompletion K))) =
      ofAdicCompletionGL K v ⁻¹' productLevel K (Finsupp.single v e) Set.univ := by
    ext g
    simpa [ofAdicCompletionGL_mem_productLevel_iff] using
      fun hg ↦ localLevel1_le_localLevel0 K v e hg
  rw [h]
  exact (isOpen_productLevel K _ _).preimage (continuous_ofAdicCompletionGL v)

/-- With finite residue fields, a product level is compact. -/
theorem isCompact_productLevel [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
    (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R)) :
    IsCompact (productLevel K n T : Set (GL (Fin 2) 𝔸ᶠ[R, K])) := by
  classical
  refine (isCompact_level0 K (n.prod fun v e ↦ v.asIdeal ^ e)).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_productLevel K n T)) ?_
  rw [productLevel_eq_level0_inf_level1]
  exact inf_le_left

end IsDedekindDomain.FiniteAdeleRing
