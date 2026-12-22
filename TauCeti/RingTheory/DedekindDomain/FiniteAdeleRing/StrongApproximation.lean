/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Elementary
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.NhdsBasis
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Strong approximation for `SLₙ` over the finite adeles

Let `R` be a Dedekind domain with fraction field `K` and let `𝔸_f` be its ring of finite adeles.
The rational points `SLₙ(K)` are dense in `SLₙ(𝔸_f)`, so `SLₙ(𝔸_f) = SLₙ(K) U` for every open
subgroup `U`. Over a number field this is strong approximation for `SLₙ` with respect to the
archimedean places.

The proof uses transvections. Since `K` is dense in `𝔸_f`, the closure of `SLₙ(K)` contains every
transvection with entries in `𝔸_f`, hence the elementary subgroup `Eₙ(𝔸_f)`. Over each completion
`K_v`, which is a field, `Eₙ(K_v) = SLₙ(K_v)`; so for every finite set `T` of places and every
`g ∈ SLₙ(𝔸_f)` there is an element of `Eₙ(𝔸_f)` with the components of `g` at the places of `T`
and component `1` elsewhere. For `T` large enough it lies in a given neighbourhood of `g`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.exists_mem_elementary_forall_map_proj_eq`: an element of
  `Eₙ(𝔸_f)` with prescribed components at finitely many places and `1` elsewhere.
* `IsDedekindDomain.FiniteAdeleRing.denseRange_specialLinearGroup_map`: `SLₙ(K)` is dense in
  `SLₙ(𝔸_f)`.
* `IsDedekindDomain.FiniteAdeleRing.exists_specialLinearGroup_map_mul_eq`: `SLₙ(𝔸_f) = SLₙ(K) U`
  for every open subgroup `U`.
* `IsDedekindDomain.FiniteAdeleRing.exists_specialLinearGroup_mul_mul_eq`: for an open subgroup `U`
  of `GLₙ(𝔸_f)`, two elements with the same determinant differ by an element of `SLₙ(K)` on the
  left and one of `U` on the right.

## References

* A. S. Rapinchuk, *On strong approximation for algebraic groups*, MSRI Publications 61 (2014),
  arXiv:1207.4425, §2.1 and Theorem 2.3.
-/

public section

open Matrix Matrix.SpecialLinearGroup Topology

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An element of `Eₙ(𝔸_f)` with a prescribed component at one place and `1` elsewhere. -/
private theorem exists_mem_elementary_map_proj_eq (v : HeightOneSpectrum R)
    (s : SpecialLinearGroup ι (v.adicCompletion K)) :
    ∃ h ∈ elementary ι (FiniteAdeleRing R K),
      map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) h = s ∧
        ∀ w ≠ v, map (proj K w : FiniteAdeleRing R K →+* w.adicCompletion K) h = 1 := by
  have hs : s ∈ elementary ι (v.adicCompletion K) :=
    elementary_eq_top_of_field ι (v.adicCompletion K) ▸ Subgroup.mem_top s
  rw [elementary_def] at hs
  induction hs using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨⟨i, j, hij, c⟩, rfl⟩ := hx
    refine ⟨transvection hij (single K v c), transvection_mem_elementary hij _, ?_, fun w hw ↦ ?_⟩
    · rw [map_transvection, RingHom.coe_coe, proj_apply, single_apply_self,
        TransvectionStruct.toSpecialLinearGroup_mk]
    · rw [map_transvection, RingHom.coe_coe, proj_apply, single_apply_of_ne hw,
        transvection_coeff_zero]
  | one => exact ⟨1, one_mem _, map_one _, fun _ _ ↦ map_one _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, ha₁, ha₂⟩ := hx
    obtain ⟨b, hb, hb₁, hb₂⟩ := hy
    exact ⟨a * b, mul_mem ha hb, by rw [map_mul, ha₁, hb₁],
      fun w hw ↦ by rw [map_mul, ha₂ w hw, hb₂ w hw, one_mul]⟩
  | inv x _ hx =>
    obtain ⟨a, ha, ha₁, ha₂⟩ := hx
    exact ⟨a⁻¹, inv_mem ha, by rw [map_inv, ha₁], fun w hw ↦ by rw [map_inv, ha₂ w hw, inv_one]⟩

/-- For `g ∈ SLₙ(𝔸_f)` and a finite set `T` of places there is an element of the elementary
subgroup `Eₙ(𝔸_f)` whose components are those of `g` at the places of `T` and `1` elsewhere. -/
theorem exists_mem_elementary_forall_map_proj_eq (T : Finset (HeightOneSpectrum R))
    (g : SpecialLinearGroup ι (FiniteAdeleRing R K)) :
    ∃ h ∈ elementary ι (FiniteAdeleRing R K),
      (∀ v ∈ T, map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) h =
        map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) g) ∧
      ∀ v ∉ T, map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) h = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp, fun _ _ ↦ map_one _⟩
  | insert v T hv ih =>
    obtain ⟨h, hh, h₁, h₂⟩ := ih
    obtain ⟨k, hk, k₁, k₂⟩ := exists_mem_elementary_map_proj_eq v
      (map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) g)
    refine ⟨k * h, mul_mem hk hh, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [map_mul, k₁, h₂ w hv, mul_one]
      · rw [map_mul, k₂ w fun h ↦ hv (h ▸ hw), h₁ w hw, one_mul]
    · rw [Finset.mem_insert, not_or] at hw
      rw [map_mul, k₂ w hw.1, h₂ w hw.2, one_mul]

/-- For `g ∈ SLₙ(𝔸_f)` and `N ≠ 0` there is `h ∈ Eₙ(𝔸_f)` with `h⁻¹g` in the principal level
`K(N)`. -/
private theorem exists_mem_elementary_inv_mul_mem_principalLevel {N : Ideal R} (hN : N ≠ ⊥)
    (g : SpecialLinearGroup ι (FiniteAdeleRing R K)) :
    ∃ h ∈ elementary ι (FiniteAdeleRing R K), toGL (h⁻¹ * g) ∈ principalLevel K ι N := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (R := R) (K := K)
    (FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
  -- Almost everywhere `g`, `g⁻¹` and `t⁻¹` are integral.
  have hfin : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite,
      (∀ i j, (g i j) v ∈ v.adicCompletionIntegers K) ∧
      (∀ i j, (g⁻¹ i j) v ∈ v.adicCompletionIntegers K) ∧
        ((t⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) v ∈ v.adicCompletionIntegers K :=
    (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ (g i j).property).and <|
      (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ (g⁻¹ i j).property).and
        (t⁻¹).val.property
  obtain ⟨h, hh, h₁, h₂⟩ :=
    exists_mem_elementary_forall_map_proj_eq (Filter.eventually_cofinite.1 hfin).toFinset g
  refine ⟨h, hh, (mem_principalLevel_iff_forall_places
    (by rw [ht, FractionalIdeal.coe_mk0])).2 fun v i j ↦ ?_⟩
  -- The components of `h⁻¹g` are `1` at the exceptional places, and those of `g` elsewhere.
  have hentry (x y : SpecialLinearGroup ι (FiniteAdeleRing R K))
      (hxy : map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) x =
        map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) y) (i j : ι) :
      (x i j) v = (y i j) v := by
    simpa using congrArg (fun s : SpecialLinearGroup ι (v.adicCompletion K) ↦ s i j) hxy
  have hone (i j : ι) : ((1 : Matrix ι ι (FiniteAdeleRing R K)) i j) v ∈
      v.adicCompletionIntegers K := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [← map_inv, sub_apply]
  simp only [coe_GL_coe_matrix]
  by_cases hv : v ∈ (Filter.eventually_cofinite.1 hfin).toFinset
  · have hx : map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) (h⁻¹ * g) =
        map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K)
          (1 : SpecialLinearGroup ι (FiniteAdeleRing R K)) := by
      rw [map_mul, map_inv, h₁ v hv, inv_mul_cancel, map_one]
    have hx' : map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) (h⁻¹ * g)⁻¹ =
        map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K)
          (1 : SpecialLinearGroup ι (FiniteAdeleRing R K)) := by
      rw [map_inv, hx, map_one, inv_one]
    rw [hentry _ _ hx, hentry _ _ hx']
    refine ⟨hone i j, hone i j, ?_⟩
    rw [coe_one, sub_self, mul_zero]
    exact zero_mem _
  · have hx : map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) (h⁻¹ * g) =
        map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) g := by
      rw [map_mul, map_inv, h₂ v hv, inv_one, one_mul]
    have hx' : map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) (h⁻¹ * g)⁻¹ =
        map (proj K v : FiniteAdeleRing R K →+* v.adicCompletion K) g⁻¹ := by
      rw [map_inv, hx, map_inv]
    rw [hentry _ _ hx, hentry _ _ hx']
    obtain ⟨hg, hg', ht'⟩ := by
      simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hv
    exact ⟨hg i j, hg' i j, mul_mem ht' (sub_mem (hg i j) (hone i j))⟩

variable (R K ι) in
/-- **Strong approximation for `SLₙ`**: the rational points `SLₙ(K)` are dense in `SLₙ(𝔸_f)`. -/
theorem denseRange_specialLinearGroup_map :
    DenseRange (map (n := ι) (algebraMap K (FiniteAdeleRing R K))) := by
  let C := (map (n := ι) (algebraMap K (FiniteAdeleRing R K))).range.topologicalClosure
  -- The closure of `SLₙ(K)` contains the transvections, because `K` is dense in `𝔸_f`.
  have hE : elementary ι (FiniteAdeleRing R K) ≤ C := by
    refine elementary_le_iff.2 fun i j hij c ↦ ?_
    have hcont : Continuous fun c : FiniteAdeleRing R K ↦ transvection hij c := by
      refine Continuous.subtype_mk (continuous_const.add ?_) _
      exact continuous_id.matrix_single i j
    refine map_mem_closure hcont (denseRange_algebraMap R K c) ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨transvection hij a, map_transvection _ hij a⟩
  intro g
  -- `DenseRange` asks for `g` in the closure of the range, which is the carrier of `C`.
  change g ∈ C
  have hC : IsClosed (C : Set (SpecialLinearGroup ι (FiniteAdeleRing R K))) :=
    Subgroup.isClosed_topologicalClosure _
  rw [← SetLike.mem_coe, ← hC.closure_eq, mem_closure_iff_nhds]
  intro V hV
  -- A neighbourhood of `g` contains `g x⁻¹` for all `x` in some principal level.
  have hV' : (fun x : SpecialLinearGroup ι (FiniteAdeleRing R K) ↦ g * x⁻¹) ⁻¹' V ∈ 𝓝 1 :=
    (continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds (by simpa using hV)
  rw [isInducing_toGL.nhds_eq_comap, map_one] at hV'
  obtain ⟨N, hN, hNV⟩ := ((hasBasis_nhds_one_principalLevel K ι).comap toGL).mem_iff.1 hV'
  obtain ⟨h, hh, hhN⟩ := exists_mem_elementary_inv_mul_mem_principalLevel hN g
  exact ⟨h, by simpa using hNV hhN, hE hh⟩

/-- **`SLₙ(𝔸_f) = SLₙ(K) U`** for every open subgroup `U` of `SLₙ(𝔸_f)`. -/
theorem exists_specialLinearGroup_map_mul_eq
    {U : Subgroup (SpecialLinearGroup ι (FiniteAdeleRing R K))}
    (hU : IsOpen (U : Set (SpecialLinearGroup ι (FiniteAdeleRing R K))))
    (g : SpecialLinearGroup ι (FiniteAdeleRing R K)) :
    ∃ γ : SpecialLinearGroup ι K, ∃ u ∈ U, map (algebraMap K (FiniteAdeleRing R K)) γ * u = g := by
  obtain ⟨γ, hγ⟩ := (denseRange_specialLinearGroup_map R K ι).exists_mem_open
    (hU.preimage (continuous_inv.mul (continuous_const (y := g)))) ⟨g, by simp⟩
  exact ⟨γ, _, hγ, mul_inv_cancel_left _ _⟩

/-- **Strong approximation in a double coset.** For an open subgroup `U` of `GLₙ(𝔸_f)`, two elements
of `GLₙ(𝔸_f)` with the same determinant differ by an element of `SLₙ(K)` on the left and one of `U`
on the right. -/
theorem exists_specialLinearGroup_mul_mul_eq {U : Subgroup (GL ι (FiniteAdeleRing R K))}
    (hU : IsOpen (U : Set (GL ι (FiniteAdeleRing R K)))) {g h : GL ι (FiniteAdeleRing R K)}
    (hgh : GeneralLinearGroup.det g = GeneralLinearGroup.det h) :
    ∃ γ : SpecialLinearGroup ι K, ∃ u ∈ U,
      GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing R K)) (toGL γ) * g * u = h := by
  -- `h g⁻¹` has determinant `1`; approximate it modulo the open subgroup `gUg⁻¹`.
  obtain ⟨s, hs⟩ : h * g⁻¹ ∈
      (toGL : SpecialLinearGroup ι (FiniteAdeleRing R K) →* GL ι (FiniteAdeleRing R K)).range := by
    rw [range_toGL_eq_ker_det, MonoidHom.mem_ker, map_mul, map_inv, hgh, mul_inv_cancel]
  have hV : IsOpen ((U.map (MulAut.conj g).toMonoidHom).comap
      (toGL : SpecialLinearGroup ι (FiniteAdeleRing R K) →* GL ι (FiniteAdeleRing R K)) :
        Set (SpecialLinearGroup ι (FiniteAdeleRing R K))) :=
    ((Subgroup.isOpen_map_conj_iff g).2 hU).preimage continuous_toGL
  obtain ⟨γ, v, hv, hγv⟩ := exists_specialLinearGroup_map_mul_eq hV s
  obtain ⟨u, hu, huv⟩ := Subgroup.mem_comap.1 hv
  refine ⟨γ, u, hu, ?_⟩
  rw [← mul_left_inj g⁻¹, ← hs, ← hγv, map_mul, ← huv, ← toGL_map]
  simp [mul_assoc]

end IsDedekindDomain.FiniteAdeleRing
