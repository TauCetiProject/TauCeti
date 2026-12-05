/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.RingTheory.Discriminant.Regular
public import TauCeti.RingTheory.IntegralOrder.Basic
public import TauCeti.RingTheory.IntegralOrder.ClassIndex
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.MeasureTheory.Group.GeometryOfNumbers
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.Trace.Regular.Opposite

/-!
# The regular norm body of a rational algebra

In real coordinates for a rational basis, consider the open sublevel set of the absolute
regular norm. Its bounded symmetric convex subsets can be used in Minkowski's theorem,
even when the norm region itself is unbounded or nonconvex. The supremum of their volumes
becomes independent of the rational basis after multiplication by the square root of the
absolute regular discriminant. This normalization is used in estimates for the class
index of orders in division algebras.

Minkowski's theorem in the norm region, `Module.Basis.exists_mem_span_abs_norm_mul_volume_le`,
produces lattice vectors of small regular norm. Right multiplication by such a vector `μ` embeds an
order `O` into a stable lattice with index `|N(μ)|` times a covolume ratio, because right
multiplication has the regular norm as determinant. This bounds the class index in rank one,
`TauCeti.IntegralOrder.IsOrder.classIndex_one_le`, by `2 ^ m * √|disc O| / p(D)` for a division
algebra `D` of dimension `m` with normalized norm-body volume `p(D)`. Consequently the class index
is finite in every rank, `TauCeti.IntegralOrder.IsOrder.classIndex_ne_top`.

## References

* D. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, §2, pp. 8–10, and
  §3, pp. 13–14, for the rank-one Minkowski bound.
-/

public section

open MeasureTheory Module Set
open scoped ENNReal Pointwise TensorProduct

namespace Module.Basis

variable {ι D : Type*} [Fintype ι] [Ring D] [Algebra ℚ D]

/-- The open region where the absolute regular norm is less than one, in the real
coordinates induced by a rational basis. -/
noncomputable def regularNormRegion (b : Basis ι ℚ D) : Set (ι → ℝ) :=
  {x | |Algebra.norm ℝ ((b.baseChange ℝ).equivFun.symm x)| < 1}

/-- Membership in the norm region is the strict absolute regular-norm inequality. -/
@[simp]
theorem mem_regularNormRegion (b : Basis ι ℚ D) (x : ι → ℝ) :
    x ∈ b.regularNormRegion ↔ |Algebra.norm ℝ ((b.baseChange ℝ).equivFun.symm x)| < 1 :=
  Iff.rfl

/-- The supremum of the volumes of bounded, symmetric convex bodies with nonempty interior
in the regular norm region, measured in the given coordinates. -/
noncomputable def regularNormBodyVolume (b : Basis ι ℚ D) : ℝ≥0∞ :=
  ⨆ s : {s : Set (ι → ℝ) // Bornology.IsBounded s ∧ Convex ℝ s ∧
    (interior s).Nonempty ∧ (∀ x ∈ s, -x ∈ s) ∧ s ⊆ b.regularNormRegion}, volume s.val

/-- Every admissible body gives a lower bound on the norm-body volume. -/
theorem volume_le_regularNormBodyVolume (b : Basis ι ℚ D) {s : Set (ι → ℝ)}
    (hb : Bornology.IsBounded s) (hc : Convex ℝ s) (hi : (interior s).Nonempty)
    (hs : ∀ x ∈ s, -x ∈ s) (hn : s ⊆ b.regularNormRegion) :
    volume s ≤ b.regularNormBodyVolume :=
  le_iSup_of_le ⟨s, hb, hc, hi, hs, hn⟩ le_rfl

/-- A bound on the volumes of all admissible bodies bounds their supremum. -/
theorem regularNormBodyVolume_le_iff (b : Basis ι ℚ D) {v : ℝ≥0∞} :
    b.regularNormBodyVolume ≤ v ↔
      ∀ s : Set (ι → ℝ), Bornology.IsBounded s → Convex ℝ s →
        (interior s).Nonempty → (∀ x ∈ s, -x ∈ s) →
        s ⊆ b.regularNormRegion → volume s ≤ v := by
  simp only [regularNormBodyVolume, iSup_le_iff, Subtype.forall, and_imp]

omit [Fintype ι] in
/-- The regular norm is continuous in the real coordinates induced by a rational basis. -/
theorem continuous_norm_baseChange_equivFun_symm [Finite ι] (b : Basis ι ℚ D) :
    Continuous fun x : ι → ℝ => Algebra.norm ℝ ((b.baseChange ℝ).equivFun.symm x) := by
  classical
  have := Fintype.ofFinite ι
  let c := b.baseChange ℝ
  let f := (LinearMap.toMatrix c c).comp
    ((Algebra.lmul ℝ (ℝ ⊗[ℚ] D)).toLinearMap.comp c.equivFun.symm.toLinearMap)
  simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply,
    Algebra.norm_apply, LinearMap.det_toMatrix] using f.continuous_of_finiteDimensional.matrix_det

/-- The regular norm region is open in the real coordinate space. -/
theorem isOpen_regularNormRegion (b : Basis ι ℚ D) : IsOpen b.regularNormRegion :=
  isOpen_lt b.continuous_norm_baseChange_equivFun_symm.abs continuous_const

/-- The closure of the regular norm region lies in the closed region where the absolute regular
norm is at most one. -/
theorem closure_regularNormRegion_subset (b : Basis ι ℚ D) :
    closure b.regularNormRegion ⊆
      {x | |Algebra.norm ℝ ((b.baseChange ℝ).equivFun.symm x)| ≤ 1} :=
  closure_lt_subset_le b.continuous_norm_baseChange_equivFun_symm.abs continuous_const

/-- The norm-body volume is positive for every rational basis of a nontrivial algebra. -/
theorem regularNormBodyVolume_pos [Nontrivial D] (b : Basis ι ℚ D) :
    0 < b.regularNormBodyVolume := by
  classical
  have := Module.Finite.of_basis b
  have hzero : (0 : ι → ℝ) ∈ b.regularNormRegion := by
    have : Nontrivial (ℝ ⊗[ℚ] D) :=
      (Algebra.TensorProduct.includeRight_injective (B := D) (algebraMap ℚ ℝ).injective).nontrivial
    simp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp b.isOpen_regularNormRegion (0 : ι → ℝ) hzero
  have hpos : 0 < volume (Metric.ball (0 : ι → ℝ) r) :=
    Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.2 hr)
  refine hpos.trans_le (b.volume_le_regularNormBodyVolume Metric.isBounded_ball
    (convex_ball 0 r) ?_ ?_ hball)
  · rw [Metric.isOpen_ball.interior_eq]
    exact Metric.nonempty_ball.2 hr
  · intro x hx
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hx

/-- Minkowski's theorem applied to a scaled copy of an admissible body, in coordinates. -/
private theorem exists_int_abs_norm_mul_volume_le [Nontrivial D] (b : Basis ι ℚ D)
    {s : Set (ι → ℝ)} (hb : Bornology.IsBounded s) (hc : Convex ℝ s) (hi : (interior s).Nonempty)
    (hs : ∀ x ∈ s, -x ∈ s) (hn : s ⊆ b.regularNormRegion) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ |Algebra.norm ℝ ((b.baseChange ℝ).equivFun.symm fun i => (z i : ℝ))| *
      (volume s).toReal ≤ 2 ^ Fintype.card ι := by
  have := b.index_nonempty
  set n := Fintype.card ι
  have hfin : volume s ≠ ⊤ := hb.measure_lt_top.ne
  have hv : 0 < (volume s).toReal :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ hi).ne' hfin
  -- Scale `s` by `t` so that its volume becomes `2 ^ n`, and apply Minkowski to its closure.
  set t : ℝ := (2 ^ n / (volume s).toReal) ^ ((n : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have htn : t ^ n = 2 ^ n / (volume s).toReal :=
    Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero
  have hsymm : ∀ x ∈ closure (t • s), -x ∈ closure (t • s) := by
    intro x hx
    refine map_mem_closure continuous_neg hx ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hs y hy, smul_neg t y⟩
  have hvol : 2 ^ n ≤ volume (closure (t • s)) := by
    calc (2 : ℝ≥0∞) ^ n = ENNReal.ofReal |t ^ finrank ℝ (ι → ℝ)| * volume s := by
          rw [finrank_fintype_fun_eq_card, abs_of_pos (pow_pos ht n), ← ENNReal.ofReal_toReal hfin,
            htn, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hv.ne',
            ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      _ = volume (t • s) := (Measure.addHaar_smul volume t s).symm
      _ ≤ volume (closure (t • s)) := measure_mono subset_closure
  obtain ⟨z, hz, hzs⟩ := exists_ne_zero_int_vec_mem_of_two_pow_le_volume hsymm (hc.smul t).closure
    (hb.smul₀ t).isCompact_closure hvol
  have hzs' : t⁻¹ • (fun i => (z i : ℝ)) ∈ closure s := by
    refine map_mem_closure (continuous_const_smul t⁻¹) hzs ?_
    rintro _ ⟨y, hy, rfl⟩
    simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using hy
  have hle : |Algebra.norm ℝ ((b.baseChange ℝ).equivFun.symm (t⁻¹ • fun i => (z i : ℝ)))| ≤ 1 :=
    b.closure_regularNormRegion_subset (closure_mono hn hzs')
  rw [norm_baseChange_equivFun_symm_smul, abs_mul, abs_pow, abs_inv,
    abs_of_pos ht, inv_pow, inv_mul_le_iff₀ (pow_pos ht n), mul_one, htn,
    le_div_iff₀ hv] at hle
  exact ⟨z, hz, hle⟩

/-- **Minkowski's theorem in the norm region.** A bounded symmetric convex body `s` with nonempty
interior in the norm region of `b` yields a nonzero element of the `ℤ`-span of `b` whose absolute
regular norm is at most `2 ^ Fintype.card ι / volume s`. -/
theorem exists_mem_span_abs_norm_mul_volume_le [Nontrivial D] (b : Basis ι ℚ D)
    {s : Set (ι → ℝ)} (hb : Bornology.IsBounded s) (hc : Convex ℝ s) (hi : (interior s).Nonempty)
    (hs : ∀ x ∈ s, -x ∈ s) (hn : s ⊆ b.regularNormRegion) :
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧
      |(Algebra.norm ℚ x : ℝ)| * (volume s).toReal ≤ 2 ^ Fintype.card ι := by
  classical
  obtain ⟨z, hz, hle⟩ := b.exists_int_abs_norm_mul_volume_le hb hc hi hs hn
  -- The integer vector `z` is the coordinate vector of an element of the `ℤ`-span of `b`.
  let x := b.equivFun.symm (fun i => (z i : ℚ))
  have hcoord (i : ι) : b.repr x i = (z i : ℚ) := congrFun (b.equivFun.apply_symm_apply _) i
  have hreal : (b.baseChange ℝ).equivFun.symm (fun i => (z i : ℝ)) = 1 ⊗ₜ[ℚ] x := by
    rw [LinearEquiv.symm_apply_eq]
    funext i
    simp [hcoord]
  refine ⟨x, ?_, ?_, ?_⟩
  · simp only [x, Basis.equivFun_symm_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hx
    apply hz
    funext i
    simpa [hx] using (hcoord i).symm
  · simpa only [hreal, TauCeti.Algebra.norm_baseChange_tmul, eq_ratCast] using hle

private theorem mul_regularNormBodyVolume_le_of_image {κ : Type*} [Fintype κ]
    (b : Basis ι ℚ D) (c : Basis κ ℚ D) (e : (ι → ℝ) ≃L[ℝ] (κ → ℝ)) (d : ℝ≥0∞)
    (hr : ∀ x ∈ b.regularNormRegion, e x ∈ c.regularNormRegion)
    (hv : ∀ s : Set (ι → ℝ), volume (e '' s) = d * volume s) :
    d * b.regularNormBodyVolume ≤ c.regularNormBodyVolume := by
  rw [regularNormBodyVolume, ENNReal.mul_iSup, iSup_le_iff]
  rintro ⟨s, hb, hc, hi, hs, hn⟩
  rw [← hv]
  refine c.volume_le_regularNormBodyVolume
    (e.toContinuousLinearMap.lipschitzWith.isBounded_image hb)
    (hc.linear_image e.toLinearEquiv.toLinearMap) ?_ ?_ ?_
  · exact (e.toHomeomorph.image_interior s) ▸ hi.image e
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hs x hx, map_neg e x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hr x (hn hx)

private theorem det_mul_regularNormBodyVolume_le [DecidableEq ι] (b c : Basis ι ℚ D) :
    ENNReal.ofReal |((b.toMatrix c).det : ℝ)| * c.regularNormBodyVolume ≤
      b.regularNormBodyVolume := by
  let e := ((c.baseChange ℝ).equivFun.symm.trans (b.baseChange ℝ).equivFun).toContinuousLinearEquiv
  have he : LinearMap.det e.toLinearEquiv.toLinearMap = ((b.toMatrix c).det : ℝ) := by
    simpa [e, LinearEquiv.coe_det, Basis.det_apply,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det] using
      (c.baseChange ℝ).det_equivFun_symm_trans_equivFun (b.baseChange ℝ)
  refine c.mul_regularNormBodyVolume_le_of_image b e _ ?_ ?_
  · intro x hx
    simpa only [mem_regularNormRegion, e, LinearEquiv.coe_toContinuousLinearEquiv',
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using hx
  · intro s
    rw [Measure.addHaar_image_continuousLinearEquiv, he]

/-- The volume in coordinates `b` equals the volume in coordinates `c` multiplied by the absolute
determinant of `b.toMatrix c`, whose columns are the vectors of `c` in coordinates `b`. -/
theorem regularNormBodyVolume_eq_det_mul [DecidableEq ι] (b c : Basis ι ℚ D) :
    b.regularNormBodyVolume = ENNReal.ofReal |((b.toMatrix c).det : ℝ)| *
      c.regularNormBodyVolume := by
  refine le_antisymm ?_ (det_mul_regularNormBodyVolume_le b c)
  have hd : ((b.toMatrix c).det : ℝ) * ((c.toMatrix b).det : ℝ) = 1 := by
    exact_mod_cast (by rw [← Matrix.det_mul, Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self,
      Matrix.det_one] : (b.toMatrix c).det * (c.toMatrix b).det = 1)
  have hscale : ENNReal.ofReal |((b.toMatrix c).det : ℝ)| *
      ENNReal.ofReal |((c.toMatrix b).det : ℝ)| = 1 := by
    simpa only [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), abs_one, ENNReal.ofReal_one] using
      congrArg (fun d : ℝ => ENNReal.ofReal |d|) hd
  have h : ENNReal.ofReal |((b.toMatrix c).det : ℝ)| *
      (ENNReal.ofReal |((c.toMatrix b).det : ℝ)| * b.regularNormBodyVolume) ≤
      ENNReal.ofReal |((b.toMatrix c).det : ℝ)| * c.regularNormBodyVolume := by
    gcongr
    exact det_mul_regularNormBodyVolume_le c b
  simpa only [← mul_assoc, hscale, one_mul] using h

private theorem regularNormBodyVolume_le_reindex {κ : Type*} [Fintype κ]
    (b : Basis ι ℚ D) (σ : ι ≃ κ) :
    b.regularNormBodyVolume ≤ (b.reindex σ).regularNormBodyVolume := by
  let e := ContinuousLinearEquiv.piCongrLeft (R := ℝ) (fun _ : κ => ℝ) σ
  have hvol := volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) σ
  rw [← one_mul b.regularNormBodyVolume]
  refine b.mul_regularNormBodyVolume_le_of_image (b.reindex σ) e 1 ?_ ?_
  · intro x hx
    have hcoord : ((b.reindex σ).baseChange ℝ).equivFun.symm (e x) =
        (b.baseChange ℝ).equivFun.symm x := by
      rw [Basis.baseChange_reindex, LinearEquiv.symm_apply_eq]
      funext j
      calc
        e x j = x (σ.symm j) := by
          simp [e, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
        _ = _ := by
          rw [Basis.equivFun_apply, Basis.repr_reindex_apply]
          exact (congrFun ((b.baseChange ℝ).equivFun.apply_symm_apply x) (σ.symm j)).symm
    simpa only [mem_regularNormRegion, hcoord] using hx
  · intro s
    rw [one_mul]
    let eₘ := MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) σ
    rw [← hvol.map_eq, eₘ.map_apply]
    congr 1
    exact eₘ.toEquiv.preimage_image s

/-- Permuting or renaming the basis indices preserves the coordinate volume. -/
@[simp]
theorem regularNormBodyVolume_reindex {κ : Type*} [Fintype κ]
    (b : Basis ι ℚ D) (σ : ι ≃ κ) :
    (b.reindex σ).regularNormBodyVolume = b.regularNormBodyVolume := by
  refine le_antisymm ?_ (regularNormBodyVolume_le_reindex b σ)
  have he : (b.reindex σ).reindex σ.symm = b := by
    ext i
    simp
  simpa only [he] using regularNormBodyVolume_le_reindex (b.reindex σ) σ.symm

/-- Multiplying by the square root of the absolute regular discriminant cancels the
change in coordinate volume. -/
theorem sqrt_regularDiscr_mul_regularNormBodyVolume_eq [DecidableEq ι] (b c : Basis ι ℚ D) :
    ENNReal.ofReal (Real.sqrt |(Algebra.regularDiscr ℚ b : ℝ)|) * b.regularNormBodyVolume =
      ENNReal.ofReal (Real.sqrt |(Algebra.regularDiscr ℚ c : ℝ)|) * c.regularNormBodyVolume := by
  classical
  have hd : (Algebra.regularDiscr ℚ c : ℝ) =
      ((b.toMatrix c).det : ℝ) ^ 2 * (Algebra.regularDiscr ℚ b : ℝ) := by
    exact_mod_cast Algebra.regularDiscr_eq_det_toMatrix_sq_mul b c
  have hsqrt : Real.sqrt |(Algebra.regularDiscr ℚ c : ℝ)| =
      |((b.toMatrix c).det : ℝ)| * Real.sqrt |(Algebra.regularDiscr ℚ b : ℝ)| := by
    simp only [hd, abs_mul, abs_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [regularNormBodyVolume_eq_det_mul b c, hsqrt, ENNReal.ofReal_mul (abs_nonneg _),
    mul_left_comm, mul_assoc]

/-- Transporting the basis by an algebra equivalence preserves its norm region. -/
@[simp]
theorem regularNormRegion_map {E : Type*} [Ring E] [Algebra ℚ E]
    (b : Basis ι ℚ D) (e : D ≃ₐ[ℚ] E) :
    (b.map e.toLinearEquiv).regularNormRegion = b.regularNormRegion := by
  classical
  have he (y : D) : e.toLinearEquiv.symm (e y) = y := e.toLinearEquiv.symm_apply_apply y
  ext x
  simp only [mem_regularNormRegion, norm_baseChange_equivFun_symm, Basis.map_apply,
    AlgEquiv.toLinearEquiv_apply, ← map_mul e, Basis.map_repr, LinearEquiv.trans_apply, he]

/-- Transporting the basis by an algebra equivalence preserves its coordinate volume. -/
@[simp]
theorem regularNormBodyVolume_map {E : Type*} [Ring E] [Algebra ℚ E]
    (b : Basis ι ℚ D) (e : D ≃ₐ[ℚ] E) :
    (b.map e.toLinearEquiv).regularNormBodyVolume = b.regularNormBodyVolume := by
  unfold regularNormBodyVolume
  rw [regularNormRegion_map]

end Module.Basis

namespace Module.Basis

variable {ι D : Type*} [DivisionRing D] [Algebra ℚ D]

/-- If every structure constant of `b` is an integer, the coordinate volume supremum is at most
`2 ^ Fintype.card ι`. -/
theorem regularNormBodyVolume_le_two_pow [Fintype ι] (b : Basis ι ℚ D)
    (h : ∀ i j k, ∃ z : ℤ, (z : ℚ) = b.repr (b k * b j) i) :
    b.regularNormBodyVolume ≤ 2 ^ Fintype.card ι := by
  classical
  refine (b.regularNormBodyVolume_le_iff).2 fun s _ hc _ hs hn => ?_
  by_contra! hvol
  let c := Pi.basisFun ℝ ι
  have hfund := ZSpan.isAddFundamentalDomain' c volume
  have hmeasure : volume (ZSpan.fundamentalDomain c) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have hlarge : volume (ZSpan.fundamentalDomain c) * 2 ^ finrank ℝ (ι → ℝ) < volume s := by
    simpa [hmeasure, Module.finrank_pi] using hvol
  have : Countable (Submodule.span ℤ (range c)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range c)))
  obtain ⟨y, hy, hys⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    hfund hs hc hlarge
  have hyint (i : ι) : ∃ z : ℤ, (z : ℝ) = (y : ι → ℝ) i := by
    obtain ⟨z, hz⟩ := (c.mem_span_iff_repr_mem ℤ (y : ι → ℝ)).mp y.property i
    exact ⟨z, by simpa [c] using hz⟩
  choose z hz using hyint
  have hz' : z ≠ 0 := by
    intro he
    apply hy
    apply Subtype.ext
    simp [← funext hz, he, Pi.zero_def]
  exact (not_lt_of_ge (b.one_le_abs_norm_baseChange_intCast h z hz'))
    (by simpa only [funext hz, mem_regularNormRegion] using hn hys)

/-- The volume supremum is finite for every rational basis of a division algebra. -/
theorem regularNormBodyVolume_ne_top [Fintype ι] (b : Basis ι ℚ D) :
    b.regularNormBodyVolume ≠ ⊤ := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun t : ι × ι × ι => b.repr (b t.2.2 * b t.2.1) t.1)
  have hd0 : (d : ℤ) ≠ 0 := nonZeroDivisors.ne_zero d.property
  let u := Units.mk0 ((d : ℤ) : ℚ) (Int.cast_ne_zero.mpr hd0)
  let c := b.unitsSMul (fun _ => u)
  have hc (i j k : ι) : ∃ z : ℤ, (z : ℚ) = c.repr (c k * c j) i := by
    obtain ⟨z, hz⟩ := hd (i, j, k)
    refine ⟨z, ?_⟩
    have hz' : (z : ℚ) = (u : ℚ) * b.repr (b k * b j) i := by
      simpa [Algebra.smul_def, u] using hz
    rw [hz']
    simp only [c, Basis.unitsSMul_apply, Basis.repr_unitsSMul, Units.smul_def, smul_mul_assoc,
      mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, Units.mul_inv_cancel_left]
  rw [b.regularNormBodyVolume_eq_det_mul c]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (c.regularNormBodyVolume_le_two_pow hc))

end Module.Basis

namespace TauCeti

open Module

variable (D : Type*) [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]

/-- Masser–Wüstholz's volume invariant of a rational division algebra. The discriminant
factor normalizes the supremal volume of a symmetric convex body in the norm region. -/
noncomputable def regularNormBodyInvariant : ℝ :=
  let b := Module.finBasis ℚ D
  Real.sqrt |(Algebra.regularDiscr ℚ b : ℝ)| * b.regularNormBodyVolume.toReal

variable {D}

/-- The normalized volume can be evaluated in any rational basis. -/
theorem _root_.Module.Basis.regularNormBodyInvariant_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ D) :
    regularNormBodyInvariant D =
      Real.sqrt |(Algebra.regularDiscr ℚ b : ℝ)| * b.regularNormBodyVolume.toReal := by
  let σ := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  unfold regularNormBodyInvariant
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Basis.regularNormBodyVolume_reindex, Basis.coe_reindex, Algebra.regularDiscr_reindex] using
    congrArg ENNReal.toReal
      ((Module.finBasis ℚ D).sqrt_regularDiscr_mul_regularNormBodyVolume_eq (b.reindex σ))

/-- The normalized volume is strictly positive. -/
theorem regularNormBodyInvariant_pos : 0 < regularNormBodyInvariant D := by
  let b := Module.finBasis ℚ D
  have hb : Algebra.regularDiscr ℚ b ≠ 0 := by
    rw [Algebra.regularDiscr_eq_det_toMatrix_regularTraceForm,
      ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
    exact nondegenerate_regularTraceForm
  rw [b.regularNormBodyInvariant_eq]
  exact mul_pos (Real.sqrt_pos.2 (abs_pos.2 (Rat.cast_ne_zero.mpr hb)))
    (ENNReal.toReal_pos b.regularNormBodyVolume_pos.ne' b.regularNormBodyVolume_ne_top)

/-- Isomorphic rational division algebras have the same normalized norm-body volume. -/
theorem _root_.AlgEquiv.regularNormBodyInvariant_congr {E : Type*} [DivisionRing E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] (e : D ≃ₐ[ℚ] E) :
    regularNormBodyInvariant D = regularNormBodyInvariant E := by
  let b := Module.finBasis ℚ D
  have hdiscr : Algebra.regularDiscr ℚ (b.map e.toLinearEquiv) = Algebra.regularDiscr ℚ b := by
    rw [Basis.coe_map, Algebra.regularDiscr_def, Algebra.regularDiscr_def]
    congr 1
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply, AlgEquiv.toLinearEquiv_apply]
    exact Algebra.regularTraceForm_algHom_apply e.toAlgHom e.injective
      e.toLinearEquiv.finrank_eq (b i) (b j)
  rw [b.regularNormBodyInvariant_eq, (b.map e.toLinearEquiv).regularNormBodyInvariant_eq,
    hdiscr, Basis.regularNormBodyVolume_map]

namespace IntegralOrder.IsOrder

/-- Minkowski's theorem bounds the normalized norm-body volume in terms of the regular
discriminant of any full order. -/
theorem regularNormBodyInvariant_le {O : Subalgebra ℤ D} (hO : IsOrder ℚ O)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ O) :
    regularNormBodyInvariant D ≤
      2 ^ finrank ℚ D * Real.sqrt |(Algebra.regularDiscr ℤ b : ℝ)| := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hspan : Submodule.span ℚ (Set.range O.val) = ⊤ := by simpa using hO.span_eq_top
  let c := b.ofFractionRingOfSpan O.val.toLinearMap Subtype.val_injective hspan
  have hcoord (i : ι) : c i = O.val (b i) :=
    Basis.ofFractionRingOfSpan_apply b O.val.toLinearMap Subtype.val_injective hspan i
  have hdiscr : (Algebra.regularDiscr ℚ c : ℝ) = (Algebra.regularDiscr ℤ b : ℝ) := by
    have hval : O.val ∘ b = c := funext fun i => (hcoord i).symm
    rw [← hval, ← Algebra.algebraMap_regularDiscr O.val Subtype.val_injective hspan]
    norm_cast
  have hc (i j k : ι) : ∃ z : ℤ, (z : ℚ) = c.repr (c k * c j) i := by
    refine ⟨b.repr (b k * b j) i, ?_⟩
    have hmul : c k * c j = O.val (b k * b j) := by rw [hcoord, hcoord, map_mul]
    rw [hmul]
    exact (Basis.ofFractionRingOfSpan_repr_apply b O.val.toLinearMap Subtype.val_injective
      hspan (b k * b j) i).symm
  have hv : c.regularNormBodyVolume.toReal ≤ 2 ^ finrank ℚ D := by
    have h := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (c.regularNormBodyVolume_le_two_pow hc)
    simpa [finrank_eq_card_basis c, ENNReal.toReal_pow] using h
  rw [c.regularNormBodyInvariant_eq, hdiscr, mul_comm]
  gcongr

omit [Algebra ℚ D] [FiniteDimensional ℚ D] in
/-- The additive group generated by the products `b i * μ` of a `ℤ`-basis of `O` with `μ` is the
set of products `o * μ` with `o ∈ O`. -/
private theorem mem_closure_range_mul_iff {O : Subalgebra ℤ D} {ι : Type*} [Finite ι]
    (b : Basis ι ℤ O) {μ x : D} :
    x ∈ AddSubgroup.closure (Set.range fun i => (b i : D) * μ) ↔ ∃ o : O, (o : D) * μ = x := by
  have := Fintype.ofFinite ι
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨∑ i, n i • b i, by simp [Finset.sum_mul, mul_assoc]⟩
  · rintro ⟨o, rfl⟩
    refine ⟨b.repr o, ?_⟩
    conv_rhs => rw [← b.sum_repr o]
    simp [Finset.sum_mul, mul_assoc]

/-- Right multiplication by a nonzero vector `μ` of a stable lattice `M ⊆ D` embeds `O` into `M`
with additive index `|N(μ)| * |cM.det c|`, where `c` is the rational basis given by a `ℤ`-basis of
`O` and `cM` is a rational basis generating `M`. -/
private theorem exists_index_eq_abs_norm_mul {O : Subalgebra ℤ D} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ O) (c : Basis ι ℚ D) (hc : ∀ i, c i = b i)
    (M : Submodule O D) (cM : Basis ι ℚ D)
    (hcM : M.toAddSubgroup = AddSubgroup.closure (Set.range cM)) {μ : D} (hμ : μ ∈ M)
    (hμ0 : μ ≠ 0) :
    ∃ f : (Fin 1 → O) →ₗ[O] M, Function.Injective f ∧
      ((LinearMap.range f).toAddSubgroup.index : ℚ) = |Algebra.norm ℚ μ| * |cM.det c| := by
  have hinj : Function.Injective (LinearMap.mulRight ℚ μ) := mul_left_injective₀ hμ0
  let e := LinearEquiv.ofInjectiveEndo _ hinj
  let c' := c.map e
  have hc' (i : ι) : c' i = (b i : D) * μ := by simp [c', e, hc]
  let g : (Fin 1 → O) →ₗ[O] D :=
    LinearMap.toSpanSingleton O D μ ∘ₗ (LinearEquiv.funUnique (Fin 1) O O).toLinearMap
  have hg (y : Fin 1 → O) : g y = (y 0 : D) * μ := by simp [g, Subalgebra.smul_def]
  let f : (Fin 1 → O) →ₗ[O] M := g.codRestrict M fun y => by
    simpa only [hg, Subalgebra.smul_def, smul_eq_mul] using M.smul_mem (y 0) hμ
  have hf : Function.Injective f := by
    intro y y' h
    have h' : (y 0 : D) * μ = (y' 0 : D) * μ := by
      simpa only [f, hg, LinearMap.codRestrict_apply] using congrArg Subtype.val h
    funext i
    rw [Subsingleton.elim i 0]
    exact Subtype.ext (mul_right_cancel₀ hμ0 h')
  -- The image of `f` is the additive group generated by the vectors `b i * μ`.
  let P := AddSubgroup.closure (Set.range c')
  have hP (x : D) : x ∈ P ↔ ∃ o : O, (o : D) * μ = x := by
    simp only [P, funext hc', mem_closure_range_mul_iff b]
  have hle : P ≤ M.toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, hc']
    simpa only [Subalgebra.smul_def, smul_eq_mul] using M.smul_mem (b i) hμ
  have hrange : (LinearMap.range f).toAddSubgroup = P.comap M.subtype.toAddMonoidHom := by
    ext x
    simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, AddSubgroup.mem_comap,
      LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply, hP]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y 0, (hg y).symm⟩
    · rintro ⟨o, ho⟩
      exact ⟨fun _ => o, Subtype.ext (by simpa [f, hg] using ho)⟩
  refine ⟨f, hf, ?_⟩
  rw [hrange, AddSubgroup.index_comap, ← LinearMap.range_toAddSubgroup, Submodule.range_subtype,
    AddSubgroup.relIndex_eq_abs_det P M.toAddSubgroup hle c' cM rfl hcM, Basis.coe_map,
    ← LinearEquiv.coe_toLinearMap, Basis.det_comp, abs_mul]
  congr 2
  exact Algebra.det_mulRight nondegenerate_regularTraceForm μ

/-- Each admissible body `s` for a rational basis `cM` generating a stable lattice `M` gives an
embedding of `O` into `M` of index at most `2 ^ n * |cM.det c| / volume s`. -/
private theorem exists_index_mul_volume_le {O : Subalgebra ℤ D} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ O) (c : Basis ι ℚ D) (hc : ∀ i, c i = b i)
    (M : Submodule O D) (cM : Basis ι ℚ D)
    (hcM : M.toAddSubgroup = AddSubgroup.closure (Set.range cM)) {s : Set (ι → ℝ)}
    (hb : Bornology.IsBounded s) (hcv : Convex ℝ s) (hi : (interior s).Nonempty)
    (hs : ∀ x ∈ s, -x ∈ s) (hr : s ⊆ cM.regularNormRegion) :
    ∃ f : (Fin 1 → O) →ₗ[O] M, Function.Injective f ∧
      (LinearMap.range f).toAddSubgroup.index ≠ 0 ∧
      ((LinearMap.range f).toAddSubgroup.index : ℝ) * (volume s).toReal ≤
        2 ^ Fintype.card ι * |(cM.det c : ℝ)| := by
  obtain ⟨μ, hμ, hμ0, hle⟩ := cM.exists_mem_span_abs_norm_mul_volume_le hb hcv hi hs hr
  have hμM : μ ∈ M := by
    rw [← Submodule.mem_toAddSubgroup, hcM, ← Submodule.span_int_eq_addSubgroupClosure]
    exact hμ
  obtain ⟨f, hf, hidx⟩ := exists_index_eq_abs_norm_mul b c hc M cM hcM hμM hμ0
  have hidx' : ((LinearMap.range f).toAddSubgroup.index : ℝ) =
      |(Algebra.norm ℚ μ : ℝ)| * |(cM.det c : ℝ)| := by
    simpa using congrArg (fun q : ℚ => (q : ℝ)) hidx
  refine ⟨f, hf, fun h => ?_, ?_⟩
  · rw [h, Nat.cast_zero, eq_comm, mul_eq_zero, abs_eq_zero, abs_eq_zero, Rat.cast_eq_zero,
      Rat.cast_eq_zero] at hidx'
    exact hidx'.elim ((Algebra.norm_ne_zero_iff_of_basis cM).2 hμ0) (cM.isUnit_det c).ne_zero
  · rw [hidx', mul_right_comm]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- The least free index of a stable lattice `M` generated by a rational basis `cM`, multiplied
by the coordinate norm-body volume of `cM`, is at most `2 ^ n * |cM.det c|`. -/
private theorem exists_freeClassIndex_eq_mul_le {O : Subalgebra ℤ D} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ O) (c : Basis ι ℚ D) (hc : ∀ i, c i = b i)
    (M : Submodule O D) (cM : Basis ι ℚ D)
    (hcM : M.toAddSubgroup = AddSubgroup.closure (Set.range cM)) :
    ∃ k : ℕ, Module.freeClassIndex O 1 M = k ∧
      (k : ℝ) * cM.regularNormBodyVolume.toReal ≤ 2 ^ Fintype.card ι * |(cM.det c : ℝ)| := by
  -- The least free index is attained, since some admissible body exists.
  obtain ⟨⟨s₀, hb₀, hc₀, hi₀, hs₀, hr₀⟩, -⟩ := lt_iSup_iff.1 cM.regularNormBodyVolume_pos
  obtain ⟨f₀, hf₀, hi₀, -⟩ := exists_index_mul_volume_le b c hc M cM hcM hb₀ hc₀ hi₀ hs₀ hr₀
  obtain ⟨f, -, hi, hk⟩ := Module.exists_index_eq_freeClassIndex ⟨f₀, hf₀, hi₀⟩
  set k := (LinearMap.range f).toAddSubgroup.index
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hi)
  -- Every admissible body has volume at most `2 ^ n * |cM.det c| / k`.
  have hP : cM.regularNormBodyVolume ≤
      ENNReal.ofReal (2 ^ Fintype.card ι * |(cM.det c : ℝ)| / k) := by
    refine cM.regularNormBodyVolume_le_iff.2 fun s hb hcv hi hs hr => ?_
    obtain ⟨g, hg, hgi, hle⟩ := exists_index_mul_volume_le b c hc M cM hcM hb hcv hi hs hr
    have hkg : (k : ℝ) ≤ (LinearMap.range g).toAddSubgroup.index := by
      exact_mod_cast hk ▸ Module.freeClassIndex_le g hg hgi
    rw [← ENNReal.ofReal_toReal hb.measure_lt_top.ne]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hkpos).2 ((mul_comm _ _).trans_le ?_))
    exact (mul_le_mul_of_nonneg_right hkg ENNReal.toReal_nonneg).trans hle
  refine ⟨k, hk.symm, ?_⟩
  rw [← le_div_iff₀' hkpos]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hP

/-- Minkowski's bound for the least free index of a full stable lattice `M ⊆ D`, in terms of the
regular discriminant of the order and the normalized norm-body volume. -/
private theorem freeClassIndex_le_floor {O : Subalgebra ℤ D} (hO : IsOrder ℚ O) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ O) (M : Submodule O D)
    [(M.restrictScalars ℤ).IsFullLattice ℚ] :
    Module.freeClassIndex O 1 M ≤
      ⌊2 ^ finrank ℚ D * Real.sqrt |(Algebra.regularDiscr ℤ b : ℝ)| /
        regularNormBodyInvariant D⌋₊ := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have hspan : Submodule.span ℚ (Set.range O.val) = ⊤ := by simpa using hO.span_eq_top
  let c := b.ofFractionRingOfSpan O.val.toLinearMap Subtype.val_injective hspan
  have hc (i : ι) : c i = b i :=
    Basis.ofFractionRingOfSpan_apply b O.val.toLinearMap Subtype.val_injective hspan i
  -- A rational basis `cM` generating `M`, indexed like `c`.
  have := Submodule.IsLattice.free ℚ (M.restrictScalars ℤ)
  have := Submodule.IsLattice.finite ℚ (M.restrictScalars ℤ)
  let b₀ := Module.Free.chooseBasis ℤ (M.restrictScalars ℤ)
  let bM := b₀.reindex ((b₀.extendOfIsFullLattice ℚ).indexEquiv c)
  let cM := bM.extendOfIsFullLattice ℚ
  obtain ⟨k, hk, hle⟩ := exists_freeClassIndex_eq_mul_le b c hc M cM
    bM.toAddSubgroup_eq_closure_range_extendOfIsFullLattice
  -- Compare the discriminants of `b` and `cM`.
  have hdisc : Real.sqrt |(Algebra.regularDiscr ℤ b : ℝ)| =
      |(cM.det c : ℝ)| * Real.sqrt |(Algebra.regularDiscr ℚ cM : ℝ)| := by
    have h₁ := Algebra.algebraMap_regularDiscr O.val Subtype.val_injective hspan b
    rw [show O.val ∘ b = c from funext fun i => (hc i).symm,
      Algebra.regularDiscr_eq_det_toMatrix_sq_mul cM c, algebraMap_int_eq, eq_intCast,
      ← Basis.det_apply] at h₁
    have h : (Algebra.regularDiscr ℤ b : ℝ) =
        (cM.det c : ℝ) ^ 2 * (Algebra.regularDiscr ℚ cM : ℝ) := by
      exact_mod_cast h₁
    simp only [h, abs_mul, abs_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [hk, Nat.cast_le]
  refine Nat.le_floor ((le_div_iff₀ regularNormBodyInvariant_pos).2 ?_)
  rw [cM.regularNormBodyInvariant_eq, hdisc, finrank_eq_card_basis c]
  calc (k : ℝ) * (Real.sqrt |(Algebra.regularDiscr ℚ cM : ℝ)| * cM.regularNormBodyVolume.toReal)
      = Real.sqrt |(Algebra.regularDiscr ℚ cM : ℝ)| *
          ((k : ℝ) * cM.regularNormBodyVolume.toReal) := by ring
    _ ≤ Real.sqrt |(Algebra.regularDiscr ℚ cM : ℝ)| *
          (2 ^ Fintype.card ι * |(cM.det c : ℝ)|) := by gcongr
    _ = _ := by ring

variable {O : Subalgebra ℤ D}

/-- **Minkowski's bound for the class index in rank one.** For a full order `O` in a rational
division algebra `D` of dimension `m`, every full stable lattice in `D` contains a sublattice
`O * μ` of index at most `2 ^ m * √|disc O| / p(D)`, where `p(D)` is the normalized norm-body
volume. -/
theorem classIndex_one_le (hO : IsOrder ℚ O) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ O) :
    O.classIndex 1 ≤ ⌊2 ^ finrank ℚ D * Real.sqrt |(Algebra.regularDiscr ℤ b : ℝ)| /
      regularNormBodyInvariant D⌋₊ := by
  refine (O.classIndex_le_iff 1).2 fun M hM => ?_
  let e := LinearEquiv.funUnique (Fin 1) O D
  have : ((M.map e.toLinearMap).restrictScalars ℤ).IsFullLattice ℚ := by
    have h : (M.map e.toLinearMap).restrictScalars ℤ = (M.restrictScalars ℤ).map
        ((LinearEquiv.funUnique (Fin 1) ℚ D).toLinearMap.restrictScalars ℤ) := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
        LinearMap.restrictScalars_apply, e, LinearEquiv.funUnique_apply]
    rw [h]
    exact (Submodule.isFullLattice_map_iff _ _).2 hM
  rw [Module.freeClassIndex_equiv (e.submoduleMap M)]
  exact freeClassIndex_le_floor hO b _

/-- The class index of a full order in a rational division algebra is finite in every rank. -/
theorem classIndex_ne_top (hO : IsOrder ℚ O) (e : ℕ) : O.classIndex e ≠ ⊤ := by
  have := hO.finite
  have : O.toSubmodule.IsFullLattice ℚ := isOrder_iff_isFullLattice.1 hO
  have : Module.Free ℤ O := Submodule.IsLattice.free ℚ O.toSubmodule
  let b := Module.Free.chooseBasis ℤ O
  refine ne_top_of_le_ne_top ?_ (O.classIndex_le_classIndex_one_pow e)
  exact WithTop.pow_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hO.classIndex_one_le b))

end IntegralOrder.IsOrder

end TauCeti
