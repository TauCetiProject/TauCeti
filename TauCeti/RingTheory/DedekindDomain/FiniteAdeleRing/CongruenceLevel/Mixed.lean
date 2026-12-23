/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ProductLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal.PrimePower

/-!
# Mixed K₀ and K₁ levels of GL₂ over the finite adeles

Choose finite sets of places `S₀`, `S₁` and depths `n v`. The intersection `mixedLevel` of
two global congruence levels has local factor `mixedLevelFactor` at each place. This is
K₁ on `S₁`, K₀ on the rest of `S₀`, and the full integral group elsewhere. Allowing overlap
lets us strengthen a K₀ condition to K₁ by adding a place to `S₁`.

* `mem_mixedLevel_iff` describes the subgroup in terms of its local factors.
* `map_proj_mixedLevel` identifies the entire image at each place, using extension by identity.
* `mixedLevel_le_iff` detects inclusion on the integral local groups.
* `comap_mixedLevel_pointsMulEquiv` identifies the subgroup with the product level on points.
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
  (S₀ S₁ : Finset (HeightOneSpectrum R)) (n : HeightOneSpectrum R → ℕ)

/-- The intersection of the global K₀ and K₁ levels with the indicated prime-power moduli. -/
def mixedLevel : Subgroup (GL (Fin 2) 𝔸ᶠ[R, K]) :=
  level0 K (∏ v ∈ S₀, v.asIdeal ^ n v) ⊓ level1 K (∏ v ∈ S₁, v.asIdeal ^ n v)

open scoped Classical in
/-- The integral local factor of the mixed level. K₁ implies K₀ at a common place. -/
def mixedLevelFactor (v : HeightOneSpectrum R) :
    Subgroup (GL (Fin 2) (v.adicCompletionIntegers K)) :=
  if v ∈ S₁ then GL2K1 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v)
  else if v ∈ S₀ then GL2K0 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v)
  else ⊤

/-- The global description by two product ideals. -/
theorem mixedLevel_def :
    mixedLevel K S₀ S₁ n =
      level0 K (∏ v ∈ S₀, v.asIdeal ^ n v) ⊓ level1 K (∏ v ∈ S₁, v.asIdeal ^ n v) :=
  (rfl)

open scoped Classical in
/-- The three cases of the local prescription, in order of precedence. -/
theorem mixedLevelFactor_def (v : HeightOneSpectrum R) :
    mixedLevelFactor K S₀ S₁ n v =
      if v ∈ S₁ then GL2K1 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v)
      else if v ∈ S₀ then GL2K0 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v)
      else ⊤ :=
  (rfl)

variable {S₀ S₁ n} {v : HeightOneSpectrum R}

/-- At a K₁ place we impose both last-row congruences. -/
@[simp]
theorem mixedLevelFactor_eq_GL2K1 (hv : v ∈ S₁) :
    mixedLevelFactor K S₀ S₁ n v =
      GL2K1 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v) := by
  simp [mixedLevelFactor_def, hv]

/-- At a K₀ place outside the K₁ set only the lower-left congruence is imposed. -/
@[simp]
theorem mixedLevelFactor_eq_GL2K0 (hv : v ∈ S₀) (hv' : v ∉ S₁) :
    mixedLevelFactor K S₀ S₁ n v =
      GL2K0 (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v) := by
  simp [mixedLevelFactor_def, hv, hv']

/-- Outside the specified places the local factor is the whole integral group. -/
@[simp]
theorem mixedLevelFactor_of_notMem (h₀ : v ∉ S₀) (h₁ : v ∉ S₁) :
    mixedLevelFactor K S₀ S₁ n v = ⊤ := by
  simp [mixedLevelFactor_def, h₀, h₁]

/-- A depth of zero imposes no congruence, for either choice of level. -/
@[simp]
theorem mixedLevelFactor_of_depth_zero (hv : n v = 0) :
    mixedLevelFactor K S₀ S₁ n v = ⊤ := by
  simp [mixedLevelFactor_def, hv, Ideal.one_eq_top]

variable {K}

/-- Local membership tests the lower-left entry on both sets and the lower-right entry
only on the K₁ set. -/
theorem mem_mixedLevelFactor_iff {g : GL (Fin 2) (v.adicCompletionIntegers K)} :
    g ∈ mixedLevelFactor K S₀ S₁ n v ↔
      (v ∈ S₀ ∨ v ∈ S₁ → g 1 0 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v) ∧
      (v ∈ S₁ → g 1 1 - 1 ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v) := by
  by_cases h₁ : v ∈ S₁
  · simp [h₁]
  · by_cases h₀ : v ∈ S₀ <;> simp [h₀, h₁]

/-- An integral matrix satisfies the two global congruences exactly when all its integral
projections belong to the specified local groups. -/
theorem integralGL_mem_mixedLevel_iff {g : GL (Fin 2) (integralAdeles R K)} :
    integralGL K (Fin 2) g ∈ mixedLevel K S₀ S₁ n ↔
      ∀ v, GeneralLinearGroup.map (integralProj K v) g ∈ mixedLevelFactor K S₀ S₁ n v := by
  simp only [mixedLevel_def, Subgroup.mem_inf, level0_def, level1_def,
    Subgroup.mem_map_iff_mem (integralGL_injective K (Fin 2)), GL2K0.mem_iff, GL2K1.mem_iff,
    mem_completedIdeal_prod_asIdeal_pow_iff, mem_mixedLevelFactor_iff,
    GeneralLinearGroup.map_apply, map_sub, map_one, or_imp, forall_and, and_assoc]

/-- The mixed level consists of integral matrices at every finite place, with the chosen
entry conditions at the specified places. -/
theorem mem_mixedLevel_iff {g : GL (Fin 2) 𝔸ᶠ[R, K]} :
    g ∈ mixedLevel K S₀ S₁ n ↔ ∀ v : HeightOneSpectrum R,
      GeneralLinearGroup.map (proj K v) g ∈ (mixedLevelFactor K S₀ S₁ n v).map
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) := by
  by_cases hg : g ∈ (integralGL K (Fin 2)).range
  · obtain ⟨k, rfl⟩ := hg
    rw [integralGL_mem_mixedLevel_iff]
    exact forall_congr' fun v ↦ by
      rw [← map_subtype_map_integralProj, Subgroup.mem_map_iff_mem
        (GeneralLinearGroup.map_injective (ValuationSubring.subtype_injective _))]
  · refine iff_of_false (fun h ↦ hg ?_) (fun h ↦ hg ?_)
    · rw [mixedLevel_def, Subgroup.mem_inf, level0_def] at h
      exact Subgroup.map_le_range _ _ h.1
    · refine mem_range_integralGL_iff_forall_place.mpr fun v ↦ ?_
      exact Subgroup.map_le_range _ _ (h v)

/-- Extending a local matrix by identity tests just the factor at its own place. -/
@[simp]
theorem ofAdicCompletionGL_mem_mixedLevel_iff {g : GL (Fin 2) (v.adicCompletion K)} :
    ofAdicCompletionGL K v g ∈ mixedLevel K S₀ S₁ n ↔
      g ∈ (mixedLevelFactor K S₀ S₁ n v).map
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) := by
  rw [mem_mixedLevel_iff]
  refine ⟨fun h ↦ by simpa using h v, fun h w ↦ ?_⟩
  by_cases hw : w = v
  · subst w
    simpa using h
  · rw [map_proj_ofAdicCompletionGL_of_ne hw]
    exact Subgroup.one_mem _

variable (K S₀ S₁ n)

/-- Projection of the mixed level onto a single place gives its full local factor. -/
theorem map_proj_mixedLevel (v : HeightOneSpectrum R) :
    (mixedLevel K S₀ S₁ n).map (GeneralLinearGroup.map (proj K v)) =
      (mixedLevelFactor K S₀ S₁ n v).map
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun g hg ↦
    mem_mixedLevel_iff.mp hg v) fun g hg ↦ ?_
  exact ⟨ofAdicCompletionGL K v g, ofAdicCompletionGL_mem_mixedLevel_iff.mpr hg,
    map_proj_ofAdicCompletionGL_self v g⟩

variable {S₀ S₁ n} {T₀ T₁ : Finset (HeightOneSpectrum R)} {m : HeightOneSpectrum R → ℕ}

/-- Inclusion of mixed levels is equivalent to inclusion of all their integral factors. -/
theorem mixedLevel_le_iff :
    mixedLevel K S₀ S₁ n ≤ mixedLevel K T₀ T₁ m ↔
      ∀ v, mixedLevelFactor K S₀ S₁ n v ≤ mixedLevelFactor K T₀ T₁ m v := by
  constructor
  · intro h v
    have hv := Subgroup.map_mono
      (f := GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K)) h
    rwa [map_proj_mixedLevel, map_proj_mixedLevel, Subgroup.map_le_map_iff_of_injective
      (GeneralLinearGroup.map_injective (ValuationSubring.subtype_injective _))] at hv
  · intro h g hg
    exact mem_mixedLevel_iff.mpr fun v ↦ Subgroup.map_mono (h v) (mem_mixedLevel_iff.mp hg v)

/-- Increasing depths on the original support, adding places and upgrading K₀ to K₁ all
shrink the mixed level. Depths elsewhere need not be comparable. -/
theorem mixedLevel_le (h₀ : ∀ v ∈ S₀, v ∈ T₀ ∨ v ∈ T₁) (h₁ : S₁ ⊆ T₁)
    (hn : ∀ v, v ∈ S₀ ∨ v ∈ S₁ → n v ≤ m v) :
    mixedLevel K T₀ T₁ m ≤ mixedLevel K S₀ S₁ n := by
  refine (mixedLevel_le_iff K).mpr fun v g hg ↦ ?_
  rw [mem_mixedLevelFactor_iff] at hg ⊢
  exact ⟨fun hv ↦ Ideal.pow_le_pow_right (hn v hv)
    (hg.1 (hv.elim (h₀ v) fun h ↦ Or.inr (h₁ h))),
    fun hv ↦ Ideal.pow_le_pow_right (hn v (.inr hv)) (hg.2 (h₁ hv))⟩

/-- With only K₀ conditions the mixed level is the global K₀ of the product modulus. -/
@[simp]
theorem mixedLevel_empty_right (S₀ : Finset (HeightOneSpectrum R)) (n : HeightOneSpectrum R → ℕ) :
    mixedLevel K S₀ ∅ n = level0 K (∏ v ∈ S₀, v.asIdeal ^ n v) := by
  rw [mixedLevel_def, Finset.prod_empty, Ideal.one_eq_top, inf_eq_left]
  rw [level1_top, ← level0_top]
  exact level0_mono K le_top

/-- With only K₁ conditions the mixed level is the global K₁ of the product modulus. -/
@[simp]
theorem mixedLevel_empty_left (S₁ : Finset (HeightOneSpectrum R)) (n : HeightOneSpectrum R → ℕ) :
    mixedLevel K ∅ S₁ n = level1 K (∏ v ∈ S₁, v.asIdeal ^ n v) := by
  rw [mixedLevel_def, Finset.prod_empty, Ideal.one_eq_top, inf_eq_right]
  exact (level1_le_level0 K _).trans (level0_mono K le_top)

variable (S₀ S₁ n)

/-- Every mixed level is open since its two moduli are nonzero. -/
theorem isOpen_mixedLevel : IsOpen (mixedLevel K S₀ S₁ n : Set (GL (Fin 2) 𝔸ᶠ[R, K])) := by
  have h (S : Finset (HeightOneSpectrum R)) : (∏ v ∈ S, v.asIdeal ^ n v) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
    exact fun v _ ↦ pow_ne_zero _ (Ideal.zero_eq_bot (R := R) ▸ v.ne_bot)
  rw [mixedLevel_def, Subgroup.coe_inf]
  exact (isOpen_level0 K (h S₀)).inter (isOpen_level1 K (h S₁))

/-- Mixed levels are compact when the residue fields are finite. -/
theorem isCompact_mixedLevel [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] :
    IsCompact (mixedLevel K S₀ S₁ n : Set (GL (Fin 2) 𝔸ᶠ[R, K])) := by
  rw [mixedLevel_def, Subgroup.coe_inf]
  exact (isCompact_level0 K _).inter (isCompact_level1 K _)

open TauCeti.GeneralLinear TauCeti.AdelicPoints

/-- Under the identification of GL₂-points with matrices, the mixed level pulls back to
the product of the prescribed local subgroups. This is the product level identified with
the subgroup of the restricted product by
`TauCeti.IntegralModel.SIntegerModel.comap_integralSubgroupOf_level`. -/
theorem comap_mixedLevel_pointsMulEquiv :
    (mixedLevel K S₀ S₁ n).comap (pointsMulEquiv (R := K) 2).toMonoidHom =
      productLevel (R := R) (K := K) (H := coordinateHopfAlgebra K 2) fun v ↦
        ((mixedLevelFactor K S₀ S₁ n v).map
          (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)).comap
            (pointsMulEquiv (R := K) 2).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    mem_mixedLevel_iff, mem_productLevel, finiteLocalProjection_def, pointsMulEquiv_mapValue]
  rfl

/-! ### Assembly and extension by identity -/

/-- The mixed level is exactly the image of the direct product of its integral factors
under the assembly map for integral matrices. -/
theorem map_pi_mixedLevelFactor :
    (Subgroup.pi Set.univ (mixedLevelFactor K S₀ S₁ n)).map (ofLocalIntegralGL K (Fin 2)) =
      mixedLevel K S₀ S₁ n := by
  ext g
  rw [Subgroup.mem_map, mem_mixedLevel_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩ v
    rw [map_proj_ofLocalIntegralGL]
    exact Subgroup.mem_map_of_mem _ ((Subgroup.mem_pi _).mp hk v (Set.mem_univ v))
  · intro h
    simp only [Subgroup.mem_map] at h
    choose k hk he using h
    refine ⟨k, (Subgroup.mem_pi _).mpr fun v _ ↦ hk v, generalLinearGroup_ext fun v ↦ ?_⟩
    exact (map_proj_ofLocalIntegralGL k v).trans (he v)

variable {K S₀ S₁ n}

/-- For an integral local matrix, extension by identity preserves and reflects membership
in the corresponding factor. -/
theorem ofAdicCompletionGL_map_mem_mixedLevel_iff
    {g : GL (Fin 2) (v.adicCompletionIntegers K)} :
    ofAdicCompletionGL K v (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g) ∈
      mixedLevel K S₀ S₁ n ↔ g ∈ mixedLevelFactor K S₀ S₁ n v := by
  rw [ofAdicCompletionGL_mem_mixedLevel_iff, Subgroup.mem_map_iff_mem
    (GeneralLinearGroup.map_injective (ValuationSubring.subtype_injective _))]

/-- At a single prime power the principal level instead tests the reduction of the entire
local matrix. This criterion works in every rank, including at depth zero. -/
theorem ofAdicCompletionGL_map_mem_principalLevel_asIdeal_pow_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : GL ι (v.adicCompletionIntegers K)} {r : ℕ} :
    ofAdicCompletionGL K v (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g) ∈
      principalLevel K ι (v.asIdeal ^ r) ↔
      g ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ r))).ker := by
  have h : ofAdicCompletionGL K v (GeneralLinearGroup.map
      (v.adicCompletionIntegers K).subtype g) ∈ (integralGL K ι).range := by
    refine mem_range_integralGL_iff_forall_place.mpr fun w ↦ ?_
    by_cases hw : w = v
    · subst w
      rw [map_proj_ofAdicCompletionGL_self]
      exact ⟨g, rfl⟩
    · rw [map_proj_ofAdicCompletionGL_of_ne hw]
      exact Subgroup.one_mem _
  obtain ⟨k, hk⟩ := h
  have hv : GeneralLinearGroup.map (integralProj K v) k = g := by
    apply GeneralLinearGroup.map_injective (ValuationSubring.subtype_injective
      (v.adicCompletionIntegers K))
    rw [map_subtype_map_integralProj, hk, map_proj_ofAdicCompletionGL_self]
  rw [← hk, principalLevel_eq_map_ker, Subgroup.mem_map_iff_mem (integralGL_injective K ι)]
  simp only [GeneralLinearGroup.mem_ker_map_quotientMk_iff, mem_completedIdeal_asIdeal_pow_iff,
    map_sub, ← GeneralLinearGroup.map_apply, hv, Matrix.one_apply, apply_ite (integralProj K v),
    map_one, map_zero]

/-! ### Elementary matrices and scalar units -/

/-- Every upper transvection is allowed, irrespective of depth and type. -/
@[simp]
theorem upper_transvectionUnit_mem_mixedLevelFactor (b : v.adicCompletionIntegers K) :
    transvectionUnit (zero_ne_one : (0 : Fin 2) ≠ 1) b ∈ mixedLevelFactor K S₀ S₁ n v := by
  simp [mem_mixedLevelFactor_iff, Matrix.transvection]

/-- For lower transvections one must test the parameter itself at every level place. -/
@[simp]
theorem lower_transvectionUnit_mem_mixedLevelFactor_iff {c : v.adicCompletionIntegers K} :
    transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) c ∈ mixedLevelFactor K S₀ S₁ n v ↔
      (v ∈ S₀ ∨ v ∈ S₁ → c ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v) := by
  simp [mem_mixedLevelFactor_iff, Matrix.transvection]

/-- Diagonal unit changes in the first entry preserve either level. -/
@[simp]
theorem diagonal_mem_mixedLevelFactor (u : (v.adicCompletionIntegers K)ˣ) :
    GeneralLinearGroup.diagonal ![u, 1] ∈ mixedLevelFactor K S₀ S₁ n v := by
  simp [mem_mixedLevelFactor_iff]

/-- Scalar units are unrestricted at K₀ places but must reduce to one at K₁ places. -/
@[simp]
theorem scalar_mem_mixedLevelFactor_iff {u : (v.adicCompletionIntegers K)ˣ} :
    GeneralLinearGroup.scalar (Fin 2) u ∈ mixedLevelFactor K S₀ S₁ n v ↔
      (v ∈ S₁ → (u : v.adicCompletionIntegers K) - 1 ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n v) := by
  simp [mem_mixedLevelFactor_iff, Matrix.scalar_apply]

variable (S₀ S₁ n)

/-- The extended upper transvection with parameter one distinguishes every mixed level
from a principal congruence condition at any positive depth. -/
theorem mixedLevel_not_le_principalLevel_asIdeal_pow (v : HeightOneSpectrum R)
    {r : ℕ} (hr : 0 < r) :
    ¬ mixedLevel K S₀ S₁ n ≤ principalLevel K (Fin 2) (v.asIdeal ^ r) := by
  intro h
  have hu := h (ofAdicCompletionGL_map_mem_mixedLevel_iff.mpr
    (upper_transvectionUnit_mem_mixedLevelFactor (v := v) (1 : v.adicCompletionIntegers K)))
  rw [ofAdicCompletionGL_map_mem_principalLevel_asIdeal_pow_iff,
    GeneralLinearGroup.mem_ker_map_quotientMk_iff] at hu
  exact hr.ne' (by simpa using hu 0 1)

variable (K) {S₀ S₁ n}

/-- Full integral level occurs exactly at zero depth on the support. The lower
transvection with parameter one detects any positive depth. Both empty sets give full level. -/
theorem mixedLevel_eq_range_integralGL_iff :
    mixedLevel K S₀ S₁ n = (integralGL K (Fin 2)).range ↔
      ∀ v, v ∈ S₀ ∨ v ∈ S₁ → n v = 0 := by
  constructor
  · intro h v hv
    have htop : mixedLevel K ∅ ∅ n ≤ mixedLevel K S₀ S₁ n := by simp [h]
    have hloc := (mixedLevel_le_iff K).mp htop v
    have hg : transvectionUnit (one_ne_zero : (1 : Fin 2) ≠ 0) (1 : v.adicCompletionIntegers K) ∈
        mixedLevelFactor K S₀ S₁ n v := hloc (by simp)
    simpa using lower_transvectionUnit_mem_mixedLevelFactor_iff.mp hg hv
  · intro hn
    rw [mixedLevel_def, Finset.prod_eq_one (fun v hv ↦ by rw [hn v (.inl hv), pow_zero]),
      Finset.prod_eq_one (fun v hv ↦ by rw [hn v (.inr hv), pow_zero]),
      Ideal.one_eq_top, level0_top, level1_top, inf_idem]

variable [DecidableEq (HeightOneSpectrum R)] in
/-- At a K₀ place of depth one, adding the K₁ condition leaves the adelic subgroup
unchanged exactly when the residue field has order two. -/
theorem mixedLevel_insert_eq_iff_of_depth_one (h₀ : v ∈ S₀) (h₁ : v ∉ S₁) (hn : n v = 1) :
    mixedLevel K S₀ (insert v S₁) n = mixedLevel K S₀ S₁ n ↔
      Ideal.absNorm v.asIdeal = 2 := by
  have hle : mixedLevel K S₀ (insert v S₁) n ≤ mixedLevel K S₀ S₁ n :=
    mixedLevel_le K (fun _ hw ↦ .inl hw) (Finset.subset_insert _ _) (fun _ _ ↦ le_rfl)
  rw [le_antisymm_iff, and_iff_right hle, mixedLevel_le_iff]
  have hv : mixedLevelFactor K S₀ S₁ n v ≤ mixedLevelFactor K S₀ (insert v S₁) n v ↔
      Ideal.absNorm v.asIdeal = 2 := by
    rw [mixedLevelFactor_eq_GL2K0 K h₀ h₁, mixedLevelFactor_eq_GL2K1 K
      (Finset.mem_insert_self _ _), hn, pow_one, ← Subgroup.relIndex_eq_one,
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
    simpa only [mem_mixedLevelFactor_iff, Finset.mem_insert, hw, false_or] using hg

end IsDedekindDomain.FiniteAdeleRing
