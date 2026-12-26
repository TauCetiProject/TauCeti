/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Product
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Local.Factor
import TauCeti.Topology.Algebra.Algebra.Basic

/-!
# Integral factors of mixed GL₂ levels

For the finitely supported depths `n` and set of K₁ places `T` of `mixedLevel`,
`mixedLevelFactor` is the prescribed subgroup of GL₂ over the local integers.
Its image in GL₂ over the completion is the corresponding local level.
Outside the support of `n` the integral factor is the whole integral group.

* `map_proj_mixedLevel` identifies the entire image at each place, using extension by identity.
* `mixedLevel_le_iff` detects inclusion on the integral local groups.
* `map_pi_mixedLevelFactor` realizes every allowed family of integral matrices.
* `mixedLevel_insert_eq_iff_of_depth_one` detects when K₀ and K₁ coincide at depth one.

For the compact subgroup convention see Jacquet and Langlands, *Automorphic Forms on GL(2)*,
§2, p. 12.
-/

public section
noncomputable section

open Matrix TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R))

open scoped Classical in
/-- The integral local factor of the mixed level, with K₁ at the places of `T`. -/
def mixedLevelFactor (v : HeightOneSpectrum R) :
    Subgroup (GL (Fin 2) (v.adicCompletionIntegers K)) :=
  if v ∈ T then GL2K1 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v)
  else GL2K0 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v)

/-- The local prescription in terms of the two integral congruence subgroups. -/
theorem mixedLevelFactor_def [DecidablePred (· ∈ T)] (v : HeightOneSpectrum R) :
    mixedLevelFactor K n T v =
      if v ∈ T then GL2K1 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v)
      else GL2K0 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v) := by
  rw [mixedLevelFactor]
  congr!

variable {n T} {v : HeightOneSpectrum R}

/-- At a K₁ place we impose both last-row congruences. -/
@[simp]
theorem mixedLevelFactor_eq_GL2K1 (hv : v ∈ T) :
    mixedLevelFactor K n T v =
      GL2K1 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v) := by
  classical
  rw [mixedLevelFactor_def, ite_eq_left hv]

/-- At a K₀ place only the lower-left congruence is imposed. -/
@[simp]
theorem mixedLevelFactor_eq_GL2K0 (hv : v ∉ T) :
    mixedLevelFactor K n T v =
      GL2K0 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v) := by
  classical
  rw [mixedLevelFactor_def, ite_eq_right hv]

/-- At a place in `T`, the image of the integral factor is the local K₁ level. -/
theorem map_mixedLevelFactor_eq_localLevel1 (hv : v ∈ T) :
    (mixedLevelFactor K n T v).map (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) =
      localLevel1 K v (n v) := by
  rw [mixedLevelFactor_eq_GL2K1 K hv, localLevel1_def]

/-- Outside `T`, the image of the integral factor is the local K₀ level. -/
theorem map_mixedLevelFactor_eq_localLevel0 (hv : v ∉ T) :
    (mixedLevelFactor K n T v).map (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) =
      localLevel0 K v (n v) := by
  rw [mixedLevelFactor_eq_GL2K0 K hv, localLevel0_def]

/-- A depth of zero imposes no congruence, for either choice of level. -/
@[simp]
theorem mixedLevelFactor_of_depth_zero (hv : n v = 0) :
    mixedLevelFactor K n T v = ⊤ := by
  classical
  simp [mixedLevelFactor_def, hv, Ideal.one_eq_top]

variable {K}

/-- The lower-left entry satisfies the depth condition everywhere, and the lower-right
entry is congruent to one at the K₁ places. -/
theorem mem_mixedLevelFactor_iff {g : GL (Fin 2) (v.adicCompletionIntegers K)} :
    g ∈ mixedLevelFactor K n T v ↔
      g 1 0 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v ∧
      (v ∈ T → g 1 1 - 1 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v) := by
  by_cases hv : v ∈ T <;> simp [hv]

variable (K n T) in
/-- The mixed level is the intersection of the preimages of its integral factors
viewed in the local matrix groups. -/
theorem mixedLevel_eq_iInf :
    mixedLevel K n T = ⨅ v : HeightOneSpectrum R,
      ((mixedLevelFactor K n T v).map
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)).comap
          (GeneralLinearGroup.map (proj K v : 𝔸ᶠ[R, K] →+* v.adicCompletion K)) := by
  classical
  rw [mixedLevel_def]
  refine iInf_congr fun v ↦ ?_
  split_ifs with hv
  · rw [map_mixedLevelFactor_eq_localLevel1 K hv]
  · rw [map_mixedLevelFactor_eq_localLevel0 K hv]

/-- Membership in the adelic level is tested in the images of the integral factors. -/
theorem mem_mixedLevel_iff_forall_map {g : GL (Fin 2) 𝔸ᶠ[R, K]} :
    g ∈ mixedLevel K n T ↔ ∀ v : HeightOneSpectrum R,
      GeneralLinearGroup.map (proj K v) g ∈ (mixedLevelFactor K n T v).map
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) := by
  simp only [mixedLevel_eq_iInf, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- An integral matrix lies in the mixed level exactly when its integral projections
belong to the prescribed factors. -/
@[simp]
theorem integralGL_mem_mixedLevel_iff {g : GL (Fin 2) (integralAdeles R K)} :
    integralGL K (Fin 2) g ∈ mixedLevel K n T ↔
      ∀ v, GeneralLinearGroup.map (integralProj K v) g ∈ mixedLevelFactor K n T v := by
  rw [mem_mixedLevel_iff_forall_map]
  exact forall_congr' fun v ↦ by
    rw [← map_subtype_map_integralProj, Subgroup.mem_map_iff_mem
      (GeneralLinearGroup.map_injective (ValuationSubring.subtype_injective _))]

variable (K n T)

/-- Pulling the mixed level back along extension by identity at `v` gives the image
of its integral factor in GL₂ over the completion. -/
theorem comap_ofAdicCompletionGL_mixedLevel (v : HeightOneSpectrum R) :
    (mixedLevel K n T).comap (ofAdicCompletionGL K v) =
      (mixedLevelFactor K n T v).map
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) := by
  rw [mixedLevel_eq_iInf, comap_ofAdicCompletionGL_iInf]

/-- Projection of the mixed level onto a single place gives its full local factor. -/
theorem map_proj_mixedLevel (v : HeightOneSpectrum R) :
    (mixedLevel K n T).map (GeneralLinearGroup.map (proj K v)) =
      (mixedLevelFactor K n T v).map
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun g hg ↦
    mem_mixedLevel_iff_forall_map.mp hg v) fun g hg ↦ ?_
  refine Subgroup.mem_map.mpr ⟨ofAdicCompletionGL K v g, ?_, map_proj_ofAdicCompletionGL_self v g⟩
  rwa [← Subgroup.mem_comap, comap_ofAdicCompletionGL_mixedLevel]

variable {n T} {m : HeightOneSpectrum R →₀ ℕ} {U : Set (HeightOneSpectrum R)}

/-- Inclusion of mixed levels is equivalent to inclusion of all their integral factors. -/
theorem mixedLevel_le_iff :
    mixedLevel K n T ≤ mixedLevel K m U ↔
      ∀ v, mixedLevelFactor K n T v ≤ mixedLevelFactor K m U v := by
  constructor
  · intro h v
    have hv := Subgroup.map_mono
      (f := GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K)) h
    rwa [map_proj_mixedLevel, map_proj_mixedLevel, Subgroup.map_le_map_iff_of_injective
      (GeneralLinearGroup.map_injective (ValuationSubring.subtype_injective _))] at hv
  · intro h g hg
    exact mem_mixedLevel_iff_forall_map.mpr fun v ↦
      Subgroup.map_mono (h v) (mem_mixedLevel_iff_forall_map.mp hg v)

variable (n T)

/-! ### Assembly and extension by identity -/

/-- The mixed level is exactly the image of the direct product of its integral factors
under the assembly map for integral matrices. -/
theorem map_pi_mixedLevelFactor :
    (Subgroup.pi Set.univ (mixedLevelFactor K n T)).map (ofLocalIntegralGL K (Fin 2)) =
      mixedLevel K n T := by
  ext g
  rw [Subgroup.mem_map, mem_mixedLevel_iff_forall_map]
  constructor
  · rintro ⟨k, hk, rfl⟩ v
    rw [map_proj_ofLocalIntegralGL]
    exact Subgroup.mem_map_of_mem _ ((Subgroup.mem_pi _).mp hk v (Set.mem_univ v))
  · intro h
    simp only [Subgroup.mem_map] at h
    choose k hk he using h
    refine ⟨k, (Subgroup.mem_pi _).mpr fun v _ ↦ hk v, generalLinearGroup_ext fun v ↦ ?_⟩
    rw [AlgHom.toRingHom_eq_coe, ContinuousAlgHom.toAlgHom_toRingHom,
      map_proj_ofLocalIntegralGL, he v]

variable {K n T}

-- Match the integral embedding before simplification pushes it through a transvection.
/-- For an integral local matrix, extension by identity preserves and reflects membership
in the corresponding factor. -/
@[simp↓]
theorem ofAdicCompletionGL_map_mem_mixedLevel_iff
    {g : GL (Fin 2) (v.adicCompletionIntegers K)} :
    ofAdicCompletionGL K v (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g) ∈
      mixedLevel K n T ↔ g ∈ mixedLevelFactor K n T v := by
  rw [← Subgroup.mem_comap, comap_ofAdicCompletionGL_mixedLevel,
    Subgroup.mem_map_iff_mem (GeneralLinearGroup.map_injective Subtype.val_injective)]

/-! ### Elementary matrices and scalar units -/

/-- Every upper transvection is allowed, irrespective of depth and type. -/
@[simp]
theorem upper_transvectionUnit_mem_mixedLevelFactor (b : v.adicCompletionIntegers K) :
    transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) b ∈ mixedLevelFactor K n T v := by
  simp [mem_mixedLevelFactor_iff, Matrix.transvection]

/-- For lower transvections one must test the parameter itself at every level place. -/
@[simp]
theorem lower_transvectionUnit_mem_mixedLevelFactor_iff {c : v.adicCompletionIntegers K} :
    transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) c ∈ mixedLevelFactor K n T v ↔
      c ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v := by
  simp [mem_mixedLevelFactor_iff, Matrix.transvection]

/-- Diagonal unit changes in the first entry preserve either level. -/
@[simp]
theorem diagonal_mem_mixedLevelFactor (u : (v.adicCompletionIntegers K)ˣ) :
    GeneralLinearGroup.diagonal ![u, 1] ∈ mixedLevelFactor K n T v := by
  simp [mem_mixedLevelFactor_iff]

/-- Scalar units are unrestricted at K₀ places but must reduce to one at K₁ places. -/
@[simp]
theorem scalar_mem_mixedLevelFactor_iff {u : (v.adicCompletionIntegers K)ˣ} :
    GeneralLinearGroup.scalar (Fin 2) u ∈ mixedLevelFactor K n T v ↔
      (v ∈ T → (u : v.adicCompletionIntegers K) - 1 ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v) := by
  simp [mem_mixedLevelFactor_iff, Matrix.scalar_apply]

variable (n T)

/-- The extended upper transvection with parameter one distinguishes every mixed level
from a principal congruence condition at any positive depth. -/
theorem mixedLevel_not_le_principalLevel_asIdeal_pow (v : HeightOneSpectrum R)
    {r : ℕ} (hr : 0 < r) :
    ¬ mixedLevel K n T ≤ principalLevel K (Fin 2) (v.asIdeal ^ r) := by
  intro h
  have hu := h (ofAdicCompletionGL_map_mem_mixedLevel_iff.mpr
    (upper_transvectionUnit_mem_mixedLevelFactor (v := v) (1 : v.adicCompletionIntegers K)))
  rw [ofAdicCompletionGL_map_mem_principalLevel_asIdeal_pow_iff,
    GeneralLinearGroup.mem_ker_map_quotientMk_iff] at hu
  exact hr.ne' (by simpa using hu 0 1)

variable (K) {n T}

/-- The lower transvection with parameter one detects every nonzero depth. -/
theorem mixedLevel_eq_range_integralGL_iff :
    mixedLevel K n T = (integralGL K (Fin 2)).range ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ hn ▸ mixedLevel_zero K T⟩
  have htop : mixedLevel K 0 T ≤ mixedLevel K n T := by simp [h]
  ext v
  have hloc := (mixedLevel_le_iff K).mp htop v
  have hg : transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (1 : v.adicCompletionIntegers K) ∈
      mixedLevelFactor K n T v := hloc (by simp)
  simpa using lower_transvectionUnit_mem_mixedLevelFactor_iff.mp hg

/-- At a K₀ place of depth one, adding the K₁ condition leaves the adelic subgroup
unchanged exactly when the residue field has order two. -/
theorem mixedLevel_insert_eq_iff_of_depth_one (h₁ : v ∉ T) (hn : n v = 1) :
    mixedLevel K n (insert v T) = mixedLevel K n T ↔ Ideal.absNorm v.asIdeal = 2 := by
  have hle : mixedLevel K n (insert v T) ≤ mixedLevel K n T :=
    mixedLevel_le_mixedLevel le_rfl (Set.subset_insert _ _)
  rw [le_antisymm_iff, and_iff_right hle, mixedLevel_le_iff]
  have hv : mixedLevelFactor K n T v ≤ mixedLevelFactor K n (insert v T) v ↔
      Ideal.absNorm v.asIdeal = 2 := by
    rw [mixedLevelFactor_eq_GL2K0 K h₁, mixedLevelFactor_eq_GL2K1 K
      (Set.mem_insert _ _), hn, pow_one, ← Subgroup.relIndex_eq_one,
      GL2K1.relIndex_GL2K0_eq_card_units]
    -- The quotient as written has no group-with-zero instance for Nat.card_units.
    -- Present it as the residue field to use its field instance.
    change Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ = 1 ↔ _
    rw [Nat.card_units, v.natCard_residueField_adicCompletionIntegers_eq_absNorm]
    omega
  refine ⟨fun h ↦ hv.mp (h v), fun h w ↦ ?_⟩
  by_cases hw : w = v
  · subst w
    exact hv.mpr h
  · intro g hg
    simpa only [mem_mixedLevelFactor_iff, Set.mem_insert_iff, hw, false_or] using hg

end IsDedekindDomain.FiniteAdeleRing
