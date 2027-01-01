/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import TauCeti.Topology.Algebra.PointTopology.Functoriality

/-!
# Analytic charts on the points of an algebra

Let `K` be a nontrivially normed field, `k` a ring over which `K` is an algebra, for instance a
subfield of `K` or `K` itself, and `A` a `k`-algebra. A chart `e` of the space of points
`A →ₐ[k] K`, with its evaluation topology and values in a normed space over `K`, is *analytic* if

* its inverse is analytic: `w ↦ (e.symm w) a` is analytic on the target for every `a ∈ A`;
* it is itself analytic: near every point of the source it is an analytic function of the values of
  a point at finitely many elements of `A`.

Both conditions refer to the evaluations alone, so no atlas has to be chosen. A map into the source
is analytic in the coordinates of `e` exactly when all its evaluations are analytic
(`TauCeti.PointTopology.IsAnalyticChart.analyticAt_comp_iff`). Hence any two analytic charts are
compatible: the change of coordinates between them is analytic
(`TauCeti.PointTopology.IsAnalyticChart.analyticAt_symm_trans`).

If `K` is complete, `A` is of finite type and the evaluations of a family of points are analytic at
a parameter, they are all analytic on a common neighbourhood of it
(`TauCeti.PointTopology.eventually_forall_analyticAt`), and the family is continuous there
(`TauCeti.PointTopology.eventually_continuousAt_of_analyticAt_ofConv`).

Analytic charts are preserved by linear changes of coordinates, and by homeomorphisms between
spaces of points that change the evaluations linearly
(`TauCeti.PointTopology.IsAnalyticChart.homeomorph_trans`), such as base change to `K`
(`TauCeti.PointTopology.IsAnalyticChart.baseChangeHomeomorph_symm_trans`). An analytic chart on the
points of a localization `A[1/g]` is one on the points of `A`. Every point of a smooth algebra over
a complete field has an analytic chart; see
`TauCeti.Topology.Algebra.PointTopology.Smooth.Chart`.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §4, p. 11.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

open Filter Topology
open scoped TensorProduct

namespace TauCeti.PointTopology

variable {k K A E E' F : Type*} [CommSemiring k] [NontriviallyNormedField K] [Algebra k K]
  [CommRing A] [Algebra k A]
  [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup E'] [NormedSpace K E']
  [NormedAddCommGroup F] [NormedSpace K F]

/-- Let `K` be complete and `A` of finite type. If the evaluations of a family of points are
analytic at `z`, then near `z` they are all analytic, on a neighbourhood that does not depend on
the evaluation. -/
theorem eventually_forall_analyticAt [CompleteSpace K] [Algebra.FiniteType k A]
    {f : F → A →ₐ[k] K} {z : F} (hf : ∀ a, AnalyticAt K (fun z ↦ f z a) z) :
    ∀ᶠ y in 𝓝 z, ∀ a, AnalyticAt K (fun z ↦ f z a) y := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  filter_upwards [(eventually_all_finset s).2 fun a _ ↦ (hf a).eventually_analyticAt] with y hy a
  have ha : a ∈ Algebra.adjoin k (s : Set A) := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hy a ha
  | algebraMap c => simpa using analyticAt_const
  | add a b _ _ ha hb => simpa using ha.fun_add hb
  | mul a b _ _ ha hb => simpa using ha.fun_mul hb

/-- Let `K` be complete and `A` of finite type. A family of points whose evaluations are analytic at
`z` is continuous near `z`. -/
theorem eventually_continuousAt_of_analyticAt_ofConv [CompleteSpace K] [Algebra.FiniteType k A]
    {f : F → WithConv (A →ₐ[k] K)} {z : F}
    (hf : ∀ a, AnalyticAt K (fun z ↦ (f z).ofConv a) z) : ∀ᶠ y in 𝓝 z, ContinuousAt f y := by
  filter_upwards [eventually_forall_analyticAt hf] with y hy
  exact isHomeomorph_ofConv.isInducing.continuousAt_iff.2
    (continuousAt_iff.2 fun a ↦ (hy a).continuousAt)

/-- A chart `e` of the points `A →ₐ[k] K` is **analytic** if every evaluation is analytic in its
coordinates, and its coordinates are locally analytic functions of finitely many evaluations. -/
structure IsAnalyticChart (e : OpenPartialHomeomorph (A →ₐ[k] K) E) : Prop where
  /-- Every evaluation is analytic in the coordinates of the chart. -/
  analyticAt_symm_apply {w : E} (hw : w ∈ e.target) (a : A) :
    AnalyticAt K (fun w ↦ e.symm w a) w
  /-- Near every point of the source, the chart is an analytic function of finitely many
  evaluations. -/
  exists_eventually_eq {x : A →ₐ[k] K} (hx : x ∈ e.source) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → A) (Φ : (ι → K) → E),
      AnalyticAt K Φ (fun i ↦ x (a i)) ∧ ∀ᶠ y in 𝓝 x, e y = Φ fun i ↦ y (a i)

namespace IsAnalyticChart

variable {e : OpenPartialHomeomorph (A →ₐ[k] K) E} {e' : OpenPartialHomeomorph (A →ₐ[k] K) E'}

/-- The index type of the finitely many evaluations in `IsAnalyticChart.exists_eventually_eq` may
be taken in any universe. -/
private theorem exists_eventually_eq_of_fintype {e : (A →ₐ[k] K) → E} {x : A →ₐ[k] K}
    {ι : Type*} [Fintype ι] (a : ι → A) {Φ : (ι → K) → E} (hΦ : AnalyticAt K Φ fun i ↦ x (a i))
    (he : ∀ᶠ y in 𝓝 x, e y = Φ fun i ↦ y (a i)) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → A) (Φ : (ι → K) → E),
      AnalyticAt K Φ (fun i ↦ x (a i)) ∧ ∀ᶠ y in 𝓝 x, e y = Φ fun i ↦ y (a i) := by
  -- list `ι` by `Fin n`
  let c := Fintype.equivFin ι
  have hc (y : A →ₐ[k] K) : (fun i ↦ y ((a ∘ c.symm) (c i))) = fun i ↦ y (a i) := by simp
  refine ⟨Fin (Fintype.card ι), inferInstance, a ∘ c.symm, fun z ↦ Φ fun i ↦ z (c i), ?_, ?_⟩
  · exact AnalyticAt.comp (g := Φ) (f := fun (z : Fin (Fintype.card ι) → K) i ↦ z (c i))
      ((hc x).symm ▸ hΦ) (AnalyticAt.pi fun i ↦ (ContinuousLinearMap.proj (R := K)
        (φ := fun _ : Fin (Fintype.card ι) ↦ K) (c i)).analyticAt _)
  · filter_upwards [he] with y hy
    rw [hy, hc]

/-- A chart whose coordinates are evaluations at finitely many elements is analytic as soon as its
inverse is. -/
theorem of_apply_eq {ι : Type*} [Fintype ι] {e : OpenPartialHomeomorph (A →ₐ[k] K) (ι → K)}
    (a : ι → A) (he : ∀ y ∈ e.source, ∀ i, e y i = y (a i))
    (hsymm : ∀ w ∈ e.target, ∀ b, AnalyticAt K (fun w ↦ e.symm w b) w) : IsAnalyticChart e where
  analyticAt_symm_apply {w} hw := hsymm w hw
  exists_eventually_eq {x} hx := by
    refine exists_eventually_eq_of_fintype a analyticAt_id ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact funext (he y hy)

/-- A family of points with analytic evaluations is analytic in the coordinates of an analytic
chart. -/
theorem analyticAt_comp (he : IsAnalyticChart e) {f : F → A →ₐ[k] K} {z : F}
    (hz : f z ∈ e.source) (hf : ∀ a, AnalyticAt K (fun z ↦ f z a) z) :
    AnalyticAt K (fun z ↦ e (f z)) z := by
  obtain ⟨ι, _, a, Φ, hΦ, heΦ⟩ := he.exists_eventually_eq hz
  exact (hΦ.comp (f := fun z i ↦ f z (a i)) (AnalyticAt.pi fun i ↦ hf (a i))).congr
    (EventuallyEq.symm ((continuousAt_iff.2 fun a ↦ (hf a).continuousAt).eventually heΦ))

/-- **Analyticity is tested on evaluations.** A continuous family of points is analytic in the
coordinates of an analytic chart if and only if all its evaluations are analytic. -/
theorem analyticAt_comp_iff (he : IsAnalyticChart e) {f : F → A →ₐ[k] K} {z : F}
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
theorem liftOpenEmbedding_localization {B : Type*} [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] (g : A) [IsLocalization.Away g B]
    {e : OpenPartialHomeomorph (B →ₐ[k] K) E} (he : IsAnalyticChart e)
    (hj : IsOpenEmbedding fun y : B →ₐ[k] K ↦ y.comp (IsScalarTower.toAlgHom k A B)) :
    IsAnalyticChart (e.liftOpenEmbedding hj) where
  analyticAt_symm_apply hw a := he.analyticAt_symm_apply hw (algebraMap A B a)
  exists_eventually_eq := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ι, _, b, Φ, hΦ, heΦ⟩ := he.exists_eventually_eq hx
    choose m a hma using fun i ↦ IsLocalization.Away.surj g (b i)
    have hg (y : B →ₐ[k] K) : y (algebraMap A B g) ≠ 0 :=
      ((IsLocalization.Away.algebraMap_isUnit g).map y).ne_zero
    -- a point takes at `b i = a i / g ^ m i` the quotient of its values
    have hb (y : B →ₐ[k] K) (i : ι) :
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

/-- An analytic chart followed by a continuous linear change of coordinates is analytic. -/
theorem transHomeomorph_continuousLinearEquiv (he : IsAnalyticChart e) (u : E ≃L[K] E') :
    IsAnalyticChart (e.transHomeomorph u.toHomeomorph) where
  analyticAt_symm_apply {w} hw a :=
    AnalyticAt.comp (g := fun w ↦ e.symm w a) (he.analyticAt_symm_apply hw a)
      ((u.symm : E' →L[K] E).analyticAt w)
  exists_eventually_eq hx := by
    obtain ⟨ι, _, a, Φ, hΦ, heΦ⟩ := he.exists_eventually_eq hx
    refine ⟨ι, inferInstance, a, u ∘ Φ, ((u : E →L[K] E').analyticAt _).comp hΦ, ?_⟩
    filter_upwards [heΦ] with y hy
    simp [hy]

/-- **Analytic charts along a linear change of evaluations.** Let `φ` be a homeomorphism between
the points of two algebras `B` and `A`, possibly over different base rings. Suppose that for every
`a ∈ A` there is a fixed finite `K`-linear combination of evaluations at elements of `B`, with
elements and coefficients independent of `y`, whose value at `y` is `φ y a` for all `y`, and
conversely for `φ.symm`. Then `φ` followed by an analytic chart on the points of `A` is an analytic
chart on the points of `B`. Base change and translations of a group of points have this form. -/
theorem homeomorph_trans {k' B : Type*} [CommSemiring k'] [Algebra k' K] [CommRing B]
    [Algebra k' B] (he : IsAnalyticChart e) (φ : (B →ₐ[k'] K) ≃ₜ (A →ₐ[k] K))
    (hφ : ∀ a, ∃ c : B →₀ K, ∀ y, φ y a = Finsupp.linearCombination K y c)
    (hφ' : ∀ b, ∃ c : A →₀ K, ∀ x, φ.symm x b = Finsupp.linearCombination K x c) :
    IsAnalyticChart (φ.toOpenPartialHomeomorph.trans e) where
  analyticAt_symm_apply {w} hw b := by
    obtain ⟨c, hc⟩ := hφ' b
    have hw' : w ∈ e.target := by simpa using hw
    refine AnalyticAt.congr (f := fun w ↦ ∑ a ∈ c.support, c a • e.symm w a)
      (Finset.analyticAt_fun_sum _ fun a _ ↦ (he.analyticAt_symm_apply hw' a).fun_const_smul)
      (.of_forall fun w ↦ ?_)
    simp [hc, Finsupp.linearCombination_apply, Finsupp.sum]
  exists_eventually_eq {x} hx := by
    obtain ⟨ι, _, a, Φ, hΦ, heΦ⟩ := he.exists_eventually_eq (x := φ x) (by simpa using hx)
    choose c hc using fun i ↦ hφ (a i)
    -- the evaluations at the supports of the combinations `c i`
    have hsum (y : B →ₐ[k'] K) (i : ι) :
        φ y (a i) = ∑ b : (c i).support, c i b • y b := by
      rw [hc, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_coe_sort]
    refine exists_eventually_eq_of_fintype (ι := Σ i, (c i).support) (fun j ↦ (j.2 : B))
      (Φ := fun z ↦ Φ fun i ↦ ∑ b : (c i).support, c i b • z ⟨i, b⟩) ?_ ?_
    · refine AnalyticAt.comp (g := Φ)
        (f := fun (z : (Σ i, (c i).support) → K) i ↦ ∑ b : (c i).support, c i b • z ⟨i, b⟩) ?_ ?_
      · simpa only [← hsum] using hΦ
      · exact AnalyticAt.pi fun i ↦ Finset.analyticAt_fun_sum _ fun b _ ↦
          ((ContinuousLinearMap.proj (R := K) (φ := fun _ : (Σ i, (c i).support) ↦ K)
            ⟨i, b⟩).analyticAt _).fun_const_smul
    · filter_upwards [φ.continuous.continuousAt.eventually heΦ] with y hy
      simpa using hy.trans (congrArg Φ (funext (hsum y)))

/-- **Analytic charts and base change.** An analytic chart on the `K`-points of the base change
`K ⊗[k] A` is an analytic chart on the `K`-points of `A`. -/
theorem baseChangeHomeomorph_symm_trans {e : OpenPartialHomeomorph (K ⊗[k] A →ₐ[K] K) E}
    (he : IsAnalyticChart e) :
    IsAnalyticChart ((baseChangeHomeomorph k K A K).symm.toOpenPartialHomeomorph.trans e) := by
  refine he.homeomorph_trans _ (fun t ↦ ?_) fun a ↦ ⟨.single (1 ⊗ₜ a) 1, fun x ↦ by simp⟩
  induction t with
  | tmul r a => exact ⟨.single a r, fun x ↦ by simp⟩
  | add t t' ht ht' =>
    obtain ⟨c, hc⟩ := ht
    obtain ⟨c', hc'⟩ := ht'
    exact ⟨c + c', fun x ↦ by simp [hc, hc']⟩

end IsAnalyticChart

end TauCeti.PointTopology
