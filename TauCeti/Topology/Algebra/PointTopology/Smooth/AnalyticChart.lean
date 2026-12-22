/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import TauCeti.RingTheory.Extension.Presentation.Submersive
public import TauCeti.Topology.Algebra.PointTopology.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import TauCeti.Analysis.MvPolynomial.Implicit
import TauCeti.LinearAlgebra.Matrix.MaximalMinor
import TauCeti.RingTheory.Kaehler.Section
import TauCeti.Topology.Algebra.PointTopology.Localization
import TauCeti.Topology.Algebra.PointTopology.Presentation

/-!
# Analytic charts on the points of an algebra

Let `K` be a nontrivially normed field and `A` a `K`-algebra. A chart `e` of the space of points
`A →ₐ[K] K`, with its evaluation topology and values in a normed space, is *analytic* if

* its inverse is analytic: `w ↦ (e.symm w) a` is analytic on the target for every `a ∈ A`;
* it is itself analytic: near every point of the source it is an analytic function of the values of
  a point at finitely many elements of `A`.

Both conditions refer to the evaluations alone, so no atlas has to be chosen. A map into the source
is analytic in the coordinates of `e` exactly when all its evaluations are analytic
(`TauCeti.PointTopology.IsAnalyticChart.analyticAt_comp_iff`). Hence any two analytic charts are
compatible: the change of coordinates between them is analytic
(`TauCeti.PointTopology.IsAnalyticChart.analyticAt_symm_trans`).

If `K` is complete and `A` is smooth, every point has an analytic chart, with as many coordinates as
the dimension of the cotangent space at the point (`Algebra.Smooth.exists_isAnalyticChart`). On a
submersive presentation the coordinates are evaluations at the free variables
(`Algebra.SubmersivePresentation.exists_isAnalyticChart`). There is no hypothesis on the
characteristic of `K`.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §4, p. 11.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

open Filter MvPolynomial Topology
open scoped Matrix

namespace TauCeti.PointTopology

variable {K A E E' F : Type*} [NontriviallyNormedField K] [CommRing A] [Algebra K A]
  [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup E'] [NormedSpace K E']
  [NormedAddCommGroup F] [NormedSpace K F]

/-- A family of points is continuous at `z` if all its evaluations are analytic at `z`. -/
theorem continuousAt_of_forall_analyticAt {f : F → A →ₐ[K] K} {z : F}
    (hf : ∀ a, AnalyticAt K (fun z ↦ f z a) z) : ContinuousAt f z :=
  isEmbedding_coeFn.isInducing.continuousAt_iff.2 <|
    continuousAt_pi.2 fun a ↦ (hf a).continuousAt

/-- A chart `e` of the points `A →ₐ[K] K` is **analytic** if every evaluation is analytic in its
coordinates, and its coordinates are locally analytic functions of finitely many evaluations. -/
structure IsAnalyticChart (e : OpenPartialHomeomorph (A →ₐ[K] K) E) : Prop where
  /-- Every evaluation is analytic in the coordinates of the chart. -/
  analyticAt_symm_apply {w : E} (hw : w ∈ e.target) (a : A) :
    AnalyticAt K (fun w ↦ e.symm w a) w
  /-- Near every point of the source, the chart is an analytic function of finitely many
  evaluations. -/
  exists_eventually_eq {x : A →ₐ[K] K} (hx : x ∈ e.source) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → A) (Φ : (ι → K) → E),
      AnalyticAt K Φ (fun i ↦ x (a i)) ∧ ∀ᶠ y in 𝓝 x, e y = Φ fun i ↦ y (a i)

namespace IsAnalyticChart

variable {e : OpenPartialHomeomorph (A →ₐ[K] K) E} {e' : OpenPartialHomeomorph (A →ₐ[K] K) E'}

/-- A family of points with analytic evaluations is analytic in the coordinates of an analytic
chart. -/
theorem analyticAt_comp (he : IsAnalyticChart e) {f : F → A →ₐ[K] K} {z : F}
    (hz : f z ∈ e.source) (hf : ∀ a, AnalyticAt K (fun z ↦ f z a) z) :
    AnalyticAt K (fun z ↦ e (f z)) z := by
  obtain ⟨ι, _, a, Φ, hΦ, heΦ⟩ := he.exists_eventually_eq hz
  exact (hΦ.comp (f := fun z i ↦ f z (a i)) (AnalyticAt.pi fun i ↦ hf (a i))).congr
    (EventuallyEq.symm ((continuousAt_of_forall_analyticAt hf).eventually heΦ))

/-- **Analyticity is tested on evaluations.** A continuous family of points is analytic in the
coordinates of an analytic chart if and only if all its evaluations are analytic. -/
theorem analyticAt_comp_iff (he : IsAnalyticChart e) {f : F → A →ₐ[K] K} {z : F}
    (hz : f z ∈ e.source) (hc : ContinuousAt f z) :
    AnalyticAt K (fun z ↦ e (f z)) z ↔ ∀ a, AnalyticAt K (fun z ↦ f z a) z := by
  refine ⟨fun h a ↦ ?_, he.analyticAt_comp hz⟩
  refine (AnalyticAt.comp (g := fun w ↦ e.symm w a) (f := fun z ↦ e (f z))
    (he.analyticAt_symm_apply (e.map_source hz) a) h).congr ?_
  filter_upwards [hc (e.open_source.mem_nhds hz)] with y hy
  simp [e.left_inv hy]

/-- **Analytic charts are compatible**: the change of coordinates between two of them is
analytic. -/
theorem analyticAt_symm_trans (he : IsAnalyticChart e) (he' : IsAnalyticChart e') {w : E}
    (hw : w ∈ (e.symm.trans e').source) : AnalyticAt K (e.symm.trans e') w := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
  exact he'.analyticAt_comp hw.2 (he.analyticAt_symm_apply hw.1)

/-- An analytic chart on the points of a localization `B = A[1/g]` is an analytic chart on the
points of `A`, along the open embedding of points. -/
theorem liftOpenEmbedding_localization {B : Type*} [CommRing B] [Algebra K B] [Algebra A B]
    [IsScalarTower K A B] (g : A) [IsLocalization.Away g B]
    {e : OpenPartialHomeomorph (B →ₐ[K] K) E} (he : IsAnalyticChart e)
    (hj : IsOpenEmbedding fun y : B →ₐ[K] K ↦ y.comp (IsScalarTower.toAlgHom K A B)) :
    IsAnalyticChart (e.liftOpenEmbedding hj) where
  analyticAt_symm_apply hw a := he.analyticAt_symm_apply hw (algebraMap A B a)
  exists_eventually_eq := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ι, _, b, Φ, hΦ, heΦ⟩ := he.exists_eventually_eq hx
    choose m a hma using fun i ↦ IsLocalization.Away.surj g (b i)
    have hg (y : B →ₐ[K] K) : y (algebraMap A B g) ≠ 0 :=
      ((IsLocalization.Away.algebraMap_isUnit g).map y).ne_zero
    -- a point takes at `b i = a i / g ^ m i` the quotient of its values
    have hb (y : B →ₐ[K] K) (i : ι) :
        y (b i) = y (algebraMap A B (a i)) / y (algebraMap A B g) ^ m i := by
      rw [eq_div_iff (pow_ne_zero _ (hg y)), ← map_pow, ← map_mul, hma]
    refine ⟨Option ι, inferInstance, fun i ↦ i.elim g a,
      fun z ↦ Φ fun i ↦ z (some i) / z none ^ m i, ?_, ?_⟩
    · have hp (o : Option ι) (z : Option ι → K) : AnalyticAt K (fun z ↦ z o) z :=
        (ContinuousLinearMap.proj (R := K) (φ := fun _ : Option ι ↦ K) o).analyticAt z
      refine AnalyticAt.comp (g := Φ) (f := fun (z : Option ι → K) i ↦ z (some i) / z none ^ m i)
        ?_ (AnalyticAt.pi fun i ↦ (hp (some i) _).div ((hp none _).pow _) (pow_ne_zero _ (hg x)))
      simpa [hb] using hΦ
    · rw [← hj.map_nhds_eq, eventually_map]
      filter_upwards [heΦ] with y hy
      rw [OpenPartialHomeomorph.liftOpenEmbedding_apply, hy]
      simp [hb]
end IsAnalyticChart

section Smooth

variable [CompleteSpace K]

/-- **Smooth local parameters are an analytic chart.** At every point of a submersive presentation,
the variables outside `Set.range P.map`, listed by `c`, are the coordinates of an analytic chart. -/
theorem _root_.Algebra.SubmersivePresentation.exists_isAnalyticChart {S ι σ : Type*}
    [CommRing S] [Algebra K S] [Finite ι] [Finite σ]
    (P : Algebra.SubmersivePresentation K S ι σ) (x : S →ₐ[K] K) {n : ℕ}
    (c : ↥(Set.range P.map)ᶜ ≃ Fin n) :
    ∃ e : OpenPartialHomeomorph (S →ₐ[K] K) (Fin n → K), x ∈ e.source ∧
      (∀ y i, e y i = y (P.val (c.symm i))) ∧ IsAnalyticChart e := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  let h := P.toPresentation.pointsHomeomorphZeroSet (K := K)
  have hh (y : S →ₐ[K] K) (i : ι) : (h y).val i = y (P.val i) :=
    congrFun (P.toPresentation.coe_pointsHomeomorphZeroSet_apply y) i
  let T : Fin n → MvPolynomial ι K := fun i ↦ X (c.symm i).val
  -- the gradients of the free variables pick out the free coordinates
  have hT (v : ι → K) : jacobiMatrixAt T (h x).val *ᵥ v = fun i ↦ v (c.symm i) := by
    ext i
    simp [T, Matrix.mulVec, dotProduct, jacobiMatrixAt_apply, pderiv_X, Pi.single_apply]
  have hu := P.isUnit_det_jacobiMatrixAt_submatrix x
  rw [← funext (hh x)] at hu
  let L := LinearMap.equivProdOfSurjectiveOfIsCompl _ _
    (LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_of_isUnit_det_submatrix _ P.map_inj hu))
    (LinearMap.range_eq_top.2
      (LinearMap.funLeft_surjective_of_injective K K _ Subtype.val_injective))
    (Matrix.isCompl_ker_mulVecLin_ker_funLeft _ P.map_inj hu)
  have hJ : Function.Bijective fun v ↦ (jacobiMatrixAt P.relation (h x).val *ᵥ v,
      jacobiMatrixAt T (h x).val *ᵥ v) := by
    simp only [hT]
    exact (L.trans (.prodCongr (.refl K _) (.funCongrLeft K K c.symm))).bijective
  obtain ⟨e, hx, he, han⟩ := exists_openPartialHomeomorph_zeroSet_eval P.relation T (h x) hJ
  have hval (y : S →ₐ[K] K) (a : S) : y a = aeval (h y).val (P.σ a) := by
    conv_lhs => rw [← P.aeval_val_σ a]
    rw [MvPolynomial.comp_aeval_apply, ← funext (hh y)]
  have heval (y : S →ₐ[K] K) (i : Fin n) : e (h y) i = y (P.val (c.symm i)) := by
    rw [he, eval_X, hh]
  refine ⟨h.toOpenPartialHomeomorph.trans e, by simpa using hx, heval, ⟨fun {w} hw a ↦ ?_,
    fun {y} _ ↦ ⟨Fin n, inferInstance, fun i ↦ P.val (c.symm i), id, analyticAt_id,
      .of_forall fun z ↦ funext (heval z)⟩⟩⟩
  have hw' : AnalyticAt K (fun w ↦ (e.symm w).val) w := han w (by simpa using hw)
  refine (AnalyticAt.aeval_mvPolynomial (fun i ↦ analyticAt_pi_iff.1 hw' i) (P.σ a)).congr
    (.of_forall fun w ↦ ?_)
  simp [hval _ a]

/-- **Analytic charts on the points of a smooth algebra.** Every point `x` of a smooth `K`-algebra
lies in the source of an analytic chart with values in `Kⁿ`, where `n` is the dimension of the
cotangent space `𝔪 ⧸ 𝔪 ^ 2` at `x`, for `𝔪` the kernel of `x`. -/
theorem _root_.Algebra.Smooth.exists_isAnalyticChart [Algebra.Smooth K A] (x : A →ₐ[K] K) :
    ∃ e : OpenPartialHomeomorph (A →ₐ[K] K)
        (Fin (Module.finrank K (RingHom.ker (x : A →+* K)).Cotangent) → K),
      x ∈ e.source ∧ IsAnalyticChart e := by
  obtain ⟨s, hs, hst⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth K A
  obtain ⟨g, hg, hxg⟩ : ∃ g ∈ s, x g ≠ 0 := by
    by_contra! h
    have hle : Ideal.span s ≤ RingHom.ker (x : A →+* K) := Ideal.span_le.2 h
    exact RingHom.ker_ne_top (x : A →+* K) (top_le_iff.1 (hs ▸ hle))
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := (hst g hg).out
  have hj := isOpenEmbedding_localization (k := K) (B := Localization.Away g) g
    (Units.isEmbedding_val₀ (G₀ := K)) (by simpa only [isUnit_iff_ne_zero] using isOpen_ne)
  obtain ⟨y, rfl⟩ : x ∈ Set.range fun y : Localization.Away g →ₐ[K] K ↦
      y.comp (IsScalarTower.toAlgHom K A (Localization.Away g)) := by
    rw [IsLocalization.Away.range_comp_toAlgHom g]
    exact isUnit_iff_ne_zero.2 hxg
  have : Algebra.FormallyEtale A (Localization.Away g) :=
    .of_isLocalization (Submonoid.powers g)
  have hn : Nat.card ↥(Set.range P.map)ᶜ = Module.finrank K (RingHom.ker
      (y.comp (IsScalarTower.toAlgHom K A (Localization.Away g)) : A →+* K)).Cotangent := by
    rw [y.kerCotangentEquivOfFormallyEtale.finrank_eq,
      y.finrank_cotangent_ker_of_submersivePresentation P]
  obtain ⟨e, hy, -, he⟩ := P.exists_isAnalyticChart y (Finite.equivFinOfCardEq hn)
  exact ⟨e.liftOpenEmbedding hj, Set.mem_image_of_mem _ hy, he.liftOpenEmbedding_localization g hj⟩

end Smooth

end TauCeti.PointTopology
