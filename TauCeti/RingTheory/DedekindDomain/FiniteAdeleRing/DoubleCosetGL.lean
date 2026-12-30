/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.GroupTheory.DoubleCoset.Finite
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.StrongApproximation
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Double cosets of rational matrices in `GLₙ` of the finite adeles

Let `R` be a Dedekind domain with fraction field `K`, let `𝔸_f` be its ring of finite adeles and
`Ô ⊆ 𝔸_f` the subring of integral adeles. Let `Γ` be a subgroup of `GLₙ(K)` that contains `SLₙ(K)`,
and `U` an open subgroup of `GLₙ(𝔸_f)`. By strong approximation for `SLₙ` the determinant classifies
the double cosets of `Γ` and `U`: for `n ≥ 1` it induces a bijection

`Γ\GLₙ(𝔸_f)/U ≃ 𝔸_f^×/(det Γ · det U)`.

For `Γ = GLₙ(K)` and `U = GLₙ(Ô)` the right hand side is the class group of `R`, so the class number
of `GLₙ` is that of `R`. In particular `GLₙ(𝔸_f) = GLₙ(K) GLₙ(Ô)` when `R` is a principal ideal
domain, for instance for `ℤ` and `ℚ`. If the class group and the residue fields of `R` are finite,
then `GLₙ(K)\GLₙ(𝔸_f)/U` is finite for every open subgroup `U`.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.doubleCosetEquivDet`: the bijection
  `Γ\GLₙ(𝔸_f)/U ≃ 𝔸_f^×/(det Γ · det U)`.
* `IsDedekindDomain.FiniteAdeleRing.doubleCosetEquivClassGroup`: the bijection
  `GLₙ(K)\GLₙ(𝔸_f)/GLₙ(Ô) ≃ Cl(R)`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.doubleCosetMk_eq_mk_iff_det`: two matrices lie in the same
  double coset exactly when their determinants agree modulo `det Γ · det U`.
* `IsDedekindDomain.FiniteAdeleRing.exists_mem_map_mul_eq`: `GLₙ(𝔸_f) = Γ U` as soon as
  `𝔸_f^× = det Γ · det U`.
* `IsDedekindDomain.FiniteAdeleRing.exists_map_mul_integralGL_eq`: `GLₙ(𝔸_f) = GLₙ(K) GLₙ(Ô)` over a
  principal ideal domain.
* `IsDedekindDomain.FiniteAdeleRing.finite_doubleCosetQuotient_range_map`: finiteness of
  `GLₙ(K)\GLₙ(𝔸_f)/U`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§2.1–2.2 and Theorem 5.1.
* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57, for the classification by the determinant.
-/

public section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Classification by the determinant -/

section Determinant

variable {Γ : Subgroup (GL ι K)} {U : Subgroup (GL ι (FiniteAdeleRing R K))}

/-- **The determinant classifies double cosets.** Let `Γ` be a subgroup of `GLₙ(K)` containing
`SLₙ(K)` and `U` an open subgroup of `GLₙ(𝔸_f)`. Two elements of `GLₙ(𝔸_f)` lie in the same double
coset of `Γ` and `U` exactly when their determinants agree modulo `det Γ · det U`. -/
theorem doubleCosetMk_eq_mk_iff_det
    (hΓ : (SpecialLinearGroup.toGL : SpecialLinearGroup ι K →* GL ι K).range ≤ Γ)
    (hU : IsOpen (U : Set (GL ι (FiniteAdeleRing R K)))) {g h : GL ι (FiniteAdeleRing R K)} :
    DoubleCoset.mk (Γ.map (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)))) U g =
        DoubleCoset.mk (Γ.map (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)))) U h ↔
      (GeneralLinearGroup.det g)⁻¹ * GeneralLinearGroup.det h ∈
        (Γ.map GeneralLinearGroup.det).map (unitEmbedding R K) ⊔
          U.map GeneralLinearGroup.det := by
  have hdet (γ : GL ι K) : GeneralLinearGroup.det
      (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) γ) =
        unitEmbedding R K (GeneralLinearGroup.det γ) := GeneralLinearGroup.map_det _ γ
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, u, hu, rfl⟩
    -- `(det g)⁻¹ det(γ g u) = det γ · det u`.
    rw [map_mul, map_mul, mul_right_comm _ (GeneralLinearGroup.det g),
      mul_comm (GeneralLinearGroup.det g)⁻¹, mul_inv_cancel_right, hdet]
    exact Subgroup.mul_mem_sup (Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ hγ))
      (Subgroup.mem_map_of_mem _ hu)
  · intro hgh
    obtain ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, _, ⟨u, hu, rfl⟩, hγu⟩ := Subgroup.mem_sup.1 hgh
    -- `γ g u` and `h` have the same determinant.
    obtain ⟨σ, w, hw, hσw⟩ := exists_specialLinearGroup_mul_mul_eq hU
      (g := GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) γ * g * u) (h := h) <| by
        rw [map_mul, map_mul, hdet, mul_right_comm _ (GeneralLinearGroup.det g), hγu,
          mul_comm _ (GeneralLinearGroup.det g), mul_inv_cancel_left]
    refine ⟨_, Subgroup.mem_map_of_mem _ (mul_mem (hΓ ⟨σ, rfl⟩) hγ), u * w, mul_mem hu hw, ?_⟩
    rw [← hσw, map_mul]
    simp only [mul_assoc]

/-- **`GLₙ(𝔸_f) = Γ U`** for a subgroup `Γ` of `GLₙ(K)` containing `SLₙ(K)` and an open subgroup `U`
of `GLₙ(𝔸_f)`, as soon as `𝔸_f^× = det Γ · det U`. -/
theorem exists_mem_map_mul_eq
    (hΓ : (SpecialLinearGroup.toGL : SpecialLinearGroup ι K →* GL ι K).range ≤ Γ)
    (hU : IsOpen (U : Set (GL ι (FiniteAdeleRing R K))))
    (h : (Γ.map GeneralLinearGroup.det).map (unitEmbedding R K) ⊔
      U.map GeneralLinearGroup.det = ⊤) (g : GL ι (FiniteAdeleRing R K)) :
    ∃ γ ∈ Γ, ∃ u ∈ U,
      GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) γ * u = g := by
  obtain ⟨_, ⟨γ, hγ, rfl⟩, u, hu, hg⟩ := DoubleCoset.eq.1
    ((doubleCosetMk_eq_mk_iff_det hΓ hU (g := 1) (h := g)).2 (h ▸ Subgroup.mem_top _))
  exact ⟨γ, hγ, u, hu, by rw [hg, mul_one]⟩

/-- **The double cosets are indexed by the finite ideles modulo determinants.** For a subgroup `Γ`
of `GLₙ(K)` containing `SLₙ(K)` and an open subgroup `U` of `GLₙ(𝔸_f)`, `n ≥ 1`, the determinant
induces a bijection from `Γ\GLₙ(𝔸_f)/U` to `𝔸_f^×/(det Γ · det U)`. -/
noncomputable def doubleCosetEquivDet [Nonempty ι]
    (hΓ : (SpecialLinearGroup.toGL : SpecialLinearGroup ι K →* GL ι K).range ≤ Γ)
    (hU : IsOpen (U : Set (GL ι (FiniteAdeleRing R K)))) :
    DoubleCoset.Quotient
        (Γ.map (GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K))) :
          Set (GL ι (FiniteAdeleRing R K))) U ≃
      (FiniteAdeleRing R K)ˣ ⧸ ((Γ.map GeneralLinearGroup.det).map (unitEmbedding R K) ⊔
        U.map GeneralLinearGroup.det) :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ (GeneralLinearGroup.det g : _ ⧸ (_ ⊔ U.map _)))
      fun _ _ h ↦ QuotientGroup.eq.2 ((doubleCosetMk_eq_mk_iff_det hΓ hU).1
        (DoubleCoset.eq''.2 h))) <| by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      exact (doubleCosetMk_eq_mk_iff_det hΓ hU).2 (QuotientGroup.eq.1 hgh)
    · rintro ⟨x⟩
      obtain ⟨g, rfl⟩ := GeneralLinearGroup.det_surjective (n := ι) x
      exact ⟨DoubleCoset.mk _ U g, rfl⟩

/-- The bijection `doubleCosetEquivDet` sends the double coset of `g` to the class of `det g`. Not
a `simp` lemma: `simp` rewrites the carrier of the image of `Γ` in the type of the double cosets. -/
theorem doubleCosetEquivDet_mk [Nonempty ι]
    (hΓ : (SpecialLinearGroup.toGL : SpecialLinearGroup ι K →* GL ι K).range ≤ Γ)
    (hU : IsOpen (U : Set (GL ι (FiniteAdeleRing R K)))) (g : GL ι (FiniteAdeleRing R K)) :
    doubleCosetEquivDet hΓ hU (DoubleCoset.mk _ U g) = (GeneralLinearGroup.det g : _ ⧸ _) :=
  (rfl)

end Determinant

/-! ### The class number of `GLₙ` -/

section ClassNumber

variable (R K ι)

/-- For `n ≥ 1`, `det GLₙ(K) · det GLₙ(Ô)` is generated by `Ô^×` and the principal finite ideles. -/
private theorem map_det_top_sup_map_det_range_integralGL [Nonempty ι] :
    ((⊤ : Subgroup (GL ι K)).map GeneralLinearGroup.det).map (unitEmbedding R K) ⊔
        (integralGL K ι (R := R)).range.map GeneralLinearGroup.det =
      integralUnits R K ⊔ (unitEmbedding R K).range := by
  rw [Subgroup.map_top_of_surjective _ GeneralLinearGroup.det_surjective,
    ← MonoidHom.range_eq_map, map_det_range_integralGL, sup_comm]

/-- **The class number of `GLₙ` is the class number of `R`.** For `n ≥ 1`, sending `g` to the ideal
class of `det g` is a bijection from `GLₙ(K)\GLₙ(𝔸_f)/GLₙ(Ô)` to the class group of `R`. -/
noncomputable def doubleCosetEquivClassGroup [Nonempty ι] :
    DoubleCoset.Quotient
        ((GeneralLinearGroup.map (n := ι) (algebraMap K (FiniteAdeleRing R K))).range :
          Set (GL ι (FiniteAdeleRing R K))) (integralGL K ι (R := R)).range ≃ ClassGroup R :=
  (DoubleCoset.quotientCongr _ _ (MulEquiv.refl _)
    (by simp [MonoidHom.range_eq_map]) (by simp)).trans <|
    (doubleCosetEquivDet le_top (isOpen_range_integralGL K ι)).trans <|
      (QuotientGroup.quotientMulEquivOfEq
        (map_det_top_sup_map_det_range_integralGL R K ι)).toEquiv.trans
        (quotientEquivClassGroup R K).toEquiv

variable {R K ι}

/-- The bijection `doubleCosetEquivClassGroup` sends the double coset of `g` to the ideal class of
the finite idele `det g`. Not a `simp` lemma: `simp` rewrites the carriers of the two ranges in the
type of the double cosets. -/
theorem doubleCosetEquivClassGroup_mk [Nonempty ι] (g : GL ι (FiniteAdeleRing R K)) :
    doubleCosetEquivClassGroup R K ι (DoubleCoset.mk _ _ g) =
      toClassGroup R K (GeneralLinearGroup.det g) := by
  rw [doubleCosetEquivClassGroup, Equiv.trans_apply, DoubleCoset.quotientCongr_apply_mk,
    Equiv.trans_apply, MulEquiv.refl_apply, doubleCosetEquivDet_mk, Equiv.trans_apply]
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, QuotientGroup.quotientMulEquivOfEq_mk,
    quotientEquivClassGroup_mk]

variable (R K ι)

/-- **The class number of `GLₙ` is the class number of `R`**, for `n ≥ 1`. -/
theorem card_doubleCosetQuotient_range_integralGL [Nonempty ι] :
    Nat.card (DoubleCoset.Quotient
        ((GeneralLinearGroup.map (n := ι) (algebraMap K (FiniteAdeleRing R K))).range :
          Set (GL ι (FiniteAdeleRing R K))) (integralGL K ι (R := R)).range) =
      Nat.card (ClassGroup R) :=
  Nat.card_congr (doubleCosetEquivClassGroup R K ι)

variable {R K ι}

/-- **`GLₙ(𝔸_f) = GLₙ(K) GLₙ(Ô)`** when the class group of `R` is trivial, for instance when `R` is
a principal ideal domain. -/
theorem exists_map_mul_integralGL_eq [Subsingleton (ClassGroup R)]
    (g : GL ι (FiniteAdeleRing R K)) :
    ∃ (γ : GL ι K) (u : GL ι (integralAdeles R K)),
      GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) γ * integralGL K ι u = g := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, 1, Subsingleton.elim _ _⟩
  obtain ⟨γ, -, _, ⟨u, rfl⟩, h⟩ := exists_mem_map_mul_eq (Γ := ⊤) le_top
    (isOpen_range_integralGL K ι (R := R)) (by
      rw [map_det_top_sup_map_det_range_integralGL, ← ker_toClassGroup]
      exact MonoidHom.ker_eq_top_iff.2 (MonoidHom.ext fun _ ↦ Subsingleton.elim _ _)) g
  exact ⟨γ, u, h⟩

/-- **Finiteness of the class number of `GLₙ`, at every level.** If the class group of `R` is finite
and every local integer ring is compact, for instance if `R` is the ring of integers of a number
field, then `GLₙ(K)\GLₙ(𝔸_f)/U` is finite for every open subgroup `U` of `GLₙ(𝔸_f)`. -/
theorem finite_doubleCosetQuotient_range_map [Finite (ClassGroup R)]
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    {U : Subgroup (GL ι (FiniteAdeleRing R K))}
    (hU : IsOpen (U : Set (GL ι (FiniteAdeleRing R K)))) :
    Finite (DoubleCoset.Quotient
      ((GeneralLinearGroup.map (n := ι) (algebraMap K (FiniteAdeleRing R K))).range :
        Set (GL ι (FiniteAdeleRing R K))) U) := by
  cases isEmpty_or_nonempty ι
  · exact Quotient.finite _
  have := Finite.of_equiv _ (doubleCosetEquivClassGroup R K ι).symm
  -- The open subgroup `U` has finite relative index in the compact group `GLₙ(Ô)`.
  have := Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact hU
    (isCompact_range_integralGL K ι (R := R))
  exact Subgroup.finite_doubleCosetQuotient_of_isFiniteRelIndex _ U (integralGL K ι).range

end ClassNumber

end IsDedekindDomain.FiniteAdeleRing
