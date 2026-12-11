/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.RingTheory.DualNumber
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.ClosedPoint
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Chart
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Jet

/-!
# Algebraic and analytic orders on smooth curves

Let `K` be a nontrivially normed field, such as `ℂ`, and `x` a `K`-point of a scheme `X` over
`Spec K`, with the `K`-points in the point topology. Let `t` be a regular function on an open `U`
containing `x`, whose values form a chart `e` of the `K`-points at `x` with inverse an analytic
family of points at `e x`, as for the charts of
`TauCeti.SchemePointTopology.exists_openPartialHomeomorph_sectionValue`. Then the germ of
`t - t(x)` is irreducible in the local ring at `x`, a uniformizer when this local ring is a discrete
valuation ring, and algebraic and analytic orders at `x` agree.

* The jet of the inverse chart in the direction `1` is a point with values in the dual numbers
  `K[ε]`, reducing to `x` modulo `ε`, at which `t` has `ε`-part `1`. Evaluation at such a point
  kills the square of the maximal ideal `𝔪` of the local ring at `x`, but not the germ of
  `t - t(x)`, which lies in `𝔪`. So this germ is irreducible.
* If the germ of a regular function `a` is a unit times `(t - t(x)) ^ n`, its values in the
  coordinate `t` are `(w - e x) ^ n` times a function analytic and nonzero at `e x`, so they
  vanish to order exactly `n` at `e x`.

When the local ring at `x` is a discrete valuation ring, as at every `K`-point of a scheme smooth
of relative dimension one over `Spec K`, every nonzero germ is a unit times a power of `t - t(x)`.
So the order of vanishing at `x` of a regular function, its valuation in the local ring or, when
`X` is integral, `AlgebraicGeometry.Scheme.ord`, is the analytic order at `e x` of its values in
the coordinate `t`, and the order of a rational function `a / b` is the meromorphic order of the
quotient of the values of `a` and `b`. In particular a rational function is regular at `x` exactly
when its values have no pole at `e x`.

Over a complete field, such as `ℂ`, every `K`-point of a scheme smooth of relative dimension one
over `Spec K` has such a chart: smoothness gives a regular function with nonzero differential
(`TauCeti.SchemePointTopology.exists_sectionValue_snd_ne_zero`), whose values form a chart with
analytic inverse (`TauCeti.SchemePointTopology.exists_openPartialHomeomorph_sectionValue`). So
algebraic and analytic orders agree at every complex point of a smooth curve.

## Main results

* `TauCeti.SchemePointTopology.isDiscreteValuationRing_stalk_apply_closedPoint`: the local ring at
  a `K`-point of a scheme smooth of relative dimension one over `Spec K` is a discrete valuation
  ring.
* `TauCeti.SchemePointTopology.irreducible_germ_sub_germ_app`: for a regular function `t` with
  nonzero differential at `x`, the germ of `t - t(x)` is irreducible in the local ring at `x`.
* `TauCeti.SchemePointTopology.exists_sectionValue_snd_ne_zero_of_isAnalyticFamilyAt`: the
  coordinate of an analytic chart has nonzero differential.
* `TauCeti.SchemePointTopology.analyticOrderAt_sectionValue_eq_addVal` and
  `TauCeti.SchemePointTopology.analyticOrderAt_sectionValue_eq_ord`: the algebraic and analytic
  orders of regular functions agree.
* `TauCeti.SchemePointTopology.meromorphicOrderAt_sectionValue_div_eq_addVal` and
  `TauCeti.SchemePointTopology.meromorphicOrderAt_sectionValue_div_eq_ord`: so do those of
  rational functions.
* `TauCeti.SchemePointTopology.germ_dvd_germ_iff_meromorphicOrderAt_nonneg` and
  `TauCeti.SchemePointTopology.exists_algebraMap_eq_div_iff_meromorphicOrderAt_nonneg`: a rational
  function is regular at `x` exactly when its values have no pole at `e x`.
* `TauCeti.SchemePointTopology.exists_openPartialHomeomorph_analyticOrderAt_eq_addVal`: over a
  complete field, every `K`-point of a smooth curve has a chart in which the algebraic and analytic
  orders of regular functions agree.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology Filter TrivSqZeroExt

open scoped DualNumber TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

section IsLocalRing

variable {K : Type u} [CommRing K] [IsLocalRing K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}

/-- The value at a `K`-point `x` of the germ of a regular function is its value at `x`. -/
private theorem stalkClosedPointTo_germ (x : Points (R := K) f) {V : X.Opens}
    (hV : x.val (closedPoint K) ∈ V) (s : Γ(X, V)) :
    (Scheme.stalkClosedPointTo x.val).hom (X.presheaf.germ V _ hV s) = x.val.sectionValue s := by
  rw [Scheme.Hom.sectionValue_of_apply_closedPoint_mem x.val hV, CommRingCat.comp_apply]

/-- The germ at a `K`-point `x` of `t - t(x)`, for a regular function `t` near `x`, lies in the
maximal ideal of the local ring at `x`. -/
theorem germ_sub_germ_app_mem_maximalIdeal (x : Points (R := K) f) {U : X.Opens}
    (hU : x.val (closedPoint K) ∈ U) (t : Γ(X, U)) :
    X.presheaf.germ U _ hU t - X.presheaf.germ (f ⁻¹ᵁ ⊤) _ trivial
      (f.app ⊤ ((Scheme.ΓSpecIso (.of K)).inv (x.val.sectionValue t))) ∈
        maximalIdeal (X.presheaf.stalk (x.val (closedPoint K))) := by
  refine (mem_maximalIdeal _).mpr fun hu ↦ (hu.map (Scheme.stalkClosedPointTo x.val).hom).ne_zero ?_
  have hc : (Scheme.stalkClosedPointTo x.val).hom (X.presheaf.germ (f ⁻¹ᵁ ⊤) _ trivial
      (f.app ⊤ ((Scheme.ΓSpecIso (.of K)).inv (x.val.sectionValue t)))) = x.val.sectionValue t :=
    (stalkClosedPointTo_germ x _ _).trans <| by
      rw [Points.sectionValue_app_top, Iso.inv_hom_id_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
  rw [map_sub, stalkClosedPointTo_germ, hc, sub_self]

end IsLocalRing

section Field

variable {K : Type u} [Field K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}

/-- **The local ring at a rational point of a smooth curve is a discrete valuation ring.** On a
scheme smooth of relative dimension one over `Spec K`, the local ring at the underlying point of a
`K`-point is regular (`TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth`), hence a
domain, and of dimension one. -/
theorem isDiscreteValuationRing_stalk_apply_closedPoint [SmoothOfRelativeDimension 1 f]
    (x : Points (R := K) f) :
    haveI := SmoothOfRelativeDimension.smooth 1 f
    haveI := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth f (x.val (closedPoint K))
    IsDiscreteValuationRing (X.presheaf.stalk (x.val (closedPoint K))) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth f (x.val (closedPoint K))
  -- the underlying point of `x` is closed, hence of codimension one
  have hx : Order.coheight (x.val (closedPoint K)) = 1 := by
    exact_mod_cast TauCeti.AlgebraicGeometry.coheight_eq_of_isClosed_of_smoothOfRelativeDimension f
      (f.isClosed_singleton_apply_closedPoint x.property)
  exact TauCeti.AlgebraicGeometry.CodimensionOnePoint.isDiscreteValuationRing_stalk ⟨_, hx⟩

/-- **A nonzero differential keeps `t - t(x)` out of `𝔪²`.** Let `t` be a regular function near a
`K`-point `x` with nonzero differential at `x`: some point `y` with values in the dual numbers
`K[ε]`, reducing to `x` modulo `ε`, has nonzero `ε`-part at `t`. Then the germ of `t - t(x)` is
not in the square of the maximal ideal `𝔪` of the local ring at `x`: evaluation at `y` maps `𝔪`
into `ε K`, so it kills `𝔪²`, but not this germ. -/
theorem germ_sub_germ_app_notMem_maximalIdeal_sq {x : Points (R := K) f} {U : X.Opens}
    (hU : x.val (closedPoint K) ∈ U) {t : Γ(X, U)}
    (ht : ∃ y : Points (R := K[ε]) f, mapAlgHom (fstHom K K K) y = x ∧
      (y.val.sectionValue t).snd ≠ 0) :
    X.presheaf.germ U _ hU t - X.presheaf.germ (f ⁻¹ᵁ ⊤) _ trivial
      (f.app ⊤ ((Scheme.ΓSpecIso (.of K)).inv (x.val.sectionValue t))) ∉
        maximalIdeal (X.presheaf.stalk (x.val (closedPoint K))) ^ 2 := by
  obtain ⟨y, hyx, hyt⟩ := ht
  -- `y` maps the closed point of `Spec K[ε]` to that of `x`, so it evaluates germs at `x`
  have hq : y.val (closedPoint K[ε]) = x.val (closedPoint K) := by
    have : Subsingleton (Spec (.of K[ε])) := Ring.KrullDimLE.subsingleton_primeSpectrum K[ε]
    have h := Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (fstHom K K K).toRingHom)) y.val
      (closedPoint K)
    rw [← mapAlgHom_val, hyx] at h
    exact (congrArg y.val (Subsingleton.elim _ _)).trans h.symm
  let ev := X.presheaf.stalkSpecializes (specializes_of_eq hq) ≫ Scheme.stalkClosedPointTo y.val
  have hev (V : X.Opens) (hV : x.val (closedPoint K) ∈ V) (s : Γ(X, V)) :
      ev.hom (X.presheaf.germ V _ hV s) = y.val.sectionValue s := by
    rw [Scheme.Hom.sectionValue_of_apply_closedPoint_mem y.val (hq ▸ hV), ← CommRingCat.comp_apply,
      ← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes]
  -- reducing modulo `ε`, evaluation at `y` is evaluation at `x`, which vanishes on `𝔪`
  have hfst (a) (ha : a ∈ maximalIdeal (X.presheaf.stalk (x.val (closedPoint K)))) :
      (ev.hom a).fst = 0 := by
    obtain ⟨V, hV, s, rfl⟩ := X.presheaf.exists_germ_eq a
    have hyV : y.val ⁻¹ᵁ V = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem _ (hq ▸ hV)
    have h1 : x.val.sectionValue s = (y.val.sectionValue s).fst := by
      rw [← hyx, mapAlgHom_val, Scheme.Hom.sectionValue_specMap_comp _ _ hyV]
      simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, fstHom_apply]
    rw [hev, ← h1, ← stalkClosedPointTo_germ x hV]
    by_contra h
    exact (mem_maximalIdeal _).mp ha
      (isUnit_of_map_unit (Scheme.stalkClosedPointTo x.val).hom _ (Ne.isUnit h))
  intro h
  have hker : maximalIdeal (X.presheaf.stalk (x.val (closedPoint K))) ^ 2 ≤
      RingHom.ker ev.hom := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker, map_mul]
    ext <;> simp [hfst a ha, hfst b hb]
  have h0 := hker h
  have hcy : ev.hom (X.presheaf.germ (f ⁻¹ᵁ ⊤) _ trivial
      (f.app ⊤ ((Scheme.ΓSpecIso (.of K)).inv (x.val.sectionValue t)))) =
        algebraMap K K[ε] (x.val.sectionValue t) :=
    (hev _ _ _).trans (by rw [Points.sectionValue_app_top, Iso.inv_hom_id_apply])
  rw [RingHom.mem_ker, map_sub, hev, hcy] at h0
  exact hyt (by simpa [TrivSqZeroExt.algebraMap_eq_inl] using congrArg TrivSqZeroExt.snd h0)

/-- **An algebraic uniformizer.** Let `t` be a regular function near a `K`-point `x` with nonzero
differential at `x`: some point `y` with values in the dual numbers `K[ε]`, reducing to `x` modulo
`ε`, has nonzero `ε`-part at `t`. Then the germ of `t - t(x)` is irreducible in the local ring at
`x`, since it lies in the maximal ideal `𝔪` but not in `𝔪²`. When `X` is smooth of relative
dimension one over `Spec K`, that local ring is a discrete valuation ring, of which the germ is a
uniformizer. -/
theorem irreducible_germ_sub_germ_app {x : Points (R := K) f} {U : X.Opens}
    (hU : x.val (closedPoint K) ∈ U) {t : Γ(X, U)}
    (ht : ∃ y : Points (R := K[ε]) f, mapAlgHom (fstHom K K K) y = x ∧
      (y.val.sectionValue t).snd ≠ 0) :
    Irreducible (X.presheaf.germ U _ hU t - X.presheaf.germ (f ⁻¹ᵁ ⊤) _ trivial
      (f.app ⊤ ((Scheme.ΓSpecIso (.of K)).inv (x.val.sectionValue t)))) := by
  refine ⟨(mem_maximalIdeal _).mp (germ_sub_germ_app_mem_maximalIdeal x hU t), fun a b hab ↦ ?_⟩
  by_contra! h
  refine germ_sub_germ_app_notMem_maximalIdeal_sq hU ht ?_
  rw [hab, pow_two]
  exact Ideal.mul_mem_mul ((mem_maximalIdeal a).mpr h.left) ((mem_maximalIdeal b).mpr h.right)

end Field

section Analytic

variable {K : Type u} [NontriviallyNormedField K] {X : Scheme.{u}} {f : X ⟶ Spec (.of K)}
  {e : OpenPartialHomeomorph (Points (R := K) f) K} {x : Points (R := K) f} {U : X.Opens}
  {t : Γ(X, U)}

/-- **The coordinate of an analytic chart has nonzero differential.** If the values of a regular
function `t` form a chart `e` at `x` whose inverse is analytic at `e x`, then the jet of the inverse
in the direction `1` is a point with values in the dual numbers `K[ε]`, reducing to `x` modulo `ε`,
at which `t` has `ε`-part `1`. -/
theorem exists_sectionValue_snd_ne_zero_of_isAnalyticFamilyAt (hx : x ∈ e.source)
    (hU : x.val (closedPoint K) ∈ U) (he : ∀ z ∈ e.source, e z = z.val.sectionValue t)
    (han : IsAnalyticFamilyAt e.symm (e x)) :
    ∃ y : Points (R := K[ε]) f, mapAlgHom (fstHom K K K) y = x ∧
      (y.val.sectionValue t).snd ≠ 0 := by
  obtain ⟨y, hy⟩ := han.exists_isJet (1 : K)
  have hex : e.symm (e x) = x := e.left_inv hx
  refine ⟨y, hy.mapAlgHom_fstHom.trans hex, ?_⟩
  rw [isJet_iff.mp hy U (by rwa [hex]) t, snd_jetDualNumber]
  -- near `e x`, the value of `t` along the inverse chart is the coordinate itself
  have hid : (fun w ↦ (e.symm w).val.sectionValue t) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with w hw
    rw [← he _ (e.map_target hw), e.right_inv hw, id]
  rw [hid.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
  exact one_ne_zero

/-- **Analytic order of a factorization.** Let `t` be a regular function whose values form a chart
`e` at `x` with inverse analytic at `e x`. If the germ at `x` of a regular function `a` is a unit
times the `n`-th power of the germ of `t - t(x)`, then the values of `a` in the coordinate `t`
vanish to order exactly `n` at `e x`. -/
theorem analyticOrderAt_sectionValue_of_germ_eq (hx : x ∈ e.source)
    (hU : x.val (closedPoint K) ∈ U) (he : ∀ z ∈ e.source, e z = z.val.sectionValue t)
    (han : IsAnalyticFamilyAt e.symm (e x)) {V : X.Opens} (hV : x.val (closedPoint K) ∈ V)
    (a : Γ(X, V)) (u : (X.presheaf.stalk (x.val (closedPoint K)))ˣ) (n : ℕ)
    (ha : X.presheaf.germ V _ hV a = (u : X.presheaf.stalk _) * (X.presheaf.germ U _ hU t -
      X.presheaf.germ (f ⁻¹ᵁ ⊤) _ trivial
        (f.app ⊤ ((Scheme.ΓSpecIso (.of K)).inv (x.val.sectionValue t)))) ^ n) :
    analyticOrderAt (fun w ↦ (e.symm w).val.sectionValue a) (e x) = n := by
  have hex : e.symm (e x) = x := e.left_inv hx
  -- a representative `b` of the unit `u`, on an open `U₁ ⊆ U`
  obtain ⟨U₁, hU₁U, hU₁, b, hb⟩ := X.presheaf.exists_le_germ_eq (u : X.presheaf.stalk _) hU
  let i : U₁ ⟶ U := homOfLE hU₁U
  let j : U₁ ⟶ f ⁻¹ᵁ ⊤ := homOfLE le_top
  -- near `x`, `a` is `b * (t - t(x)) ^ n`
  obtain ⟨W, hW, iV, iW, haW⟩ := X.presheaf.germ_eq _ hV hU₁ a (b * (X.presheaf.map i.op t -
      X.presheaf.map j.op (f.app ⊤ ((Scheme.ΓSpecIso (.of K)).inv (x.val.sectionValue t)))) ^ n)
    (by rw [ha, map_mul, map_pow, map_sub, hb, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply])
  have hval : ∀ᶠ w in 𝓝 (e x), (e.symm w).val.sectionValue a =
      (w - e x) ^ n • (e.symm w).val.sectionValue b := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx),
      han.eventually_mem (U := W) (by rwa [hex])] with w hw hwW
    have hzW : (e.symm w).val ⁻¹ᵁ W = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem _ hwW
    have hzU₁ : (e.symm w).val ⁻¹ᵁ U₁ = ⊤ :=
      top_le_iff.mp (hzW.ge.trans ((e.symm w).val.preimage_mono iW.le))
    rw [← Scheme.Hom.sectionValue_res _ iV hzW, haW, Scheme.Hom.sectionValue_res _ iW hzW,
      Scheme.Hom.sectionValue_mul, Scheme.Hom.sectionValue_pow _ hzU₁, Scheme.Hom.sectionValue_sub,
      Scheme.Hom.sectionValue_res _ i hzU₁, Scheme.Hom.sectionValue_res _ j hzU₁,
      Points.sectionValue_app_top, Iso.inv_hom_id_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← he _ (e.map_target hw), e.right_inv hw, ← he x hx, smul_eq_mul, mul_comm]
  have hbx : (e.symm (e x)).val.sectionValue b ≠ 0 := by
    rw [hex, Scheme.Hom.sectionValue_of_apply_closedPoint_mem x.val hU₁, CommRingCat.comp_apply, hb]
    exact (u.isUnit.map (Scheme.stalkClosedPointTo x.val).hom).ne_zero
  exact (isAnalyticFamilyAt_iff.mp han V (by rwa [hex]) a).analyticOrderAt_eq_natCast.mpr
    ⟨_, isAnalyticFamilyAt_iff.mp han U₁ (by rwa [hex]) b, hbx, hval⟩

/-- If the germ at `x` of a regular function `a` vanishes, the values of `a` along an analytic
family through `x` vanish to infinite order. -/
private theorem analyticOrderAt_sectionValue_of_germ_eq_zero (hx : x ∈ e.source)
    (han : IsAnalyticFamilyAt e.symm (e x)) {V : X.Opens} (hV : x.val (closedPoint K) ∈ V)
    {a : Γ(X, V)} (ha : X.presheaf.germ V _ hV a = 0) :
    analyticOrderAt (fun w ↦ (e.symm w).val.sectionValue a) (e x) = ⊤ := by
  have hex : e.symm (e x) = x := e.left_inv hx
  obtain ⟨W, hW, iV, iV', haW⟩ := X.presheaf.germ_eq _ hV hV a 0 (by rw [ha, map_zero])
  rw [analyticOrderAt_eq_top]
  filter_upwards [han.eventually_mem (U := W) (by rwa [hex])] with w hwW
  rw [← Scheme.Hom.sectionValue_res _ iV (Scheme.preimage_eq_top_of_closedPoint_mem _ hwW), haW,
    map_zero, Scheme.Hom.sectionValue_zero]

/-- **Algebraic and analytic orders of regular functions agree.** Let `t` be a regular function on
an open `U` containing the `K`-point `x`, whose values form a chart `e` at `x` with inverse
analytic at `e x`, and suppose that the local ring at `x` is a discrete valuation ring, as on a
scheme smooth of relative dimension one over `Spec K`
(`isDiscreteValuationRing_stalk_apply_closedPoint`). Then the values of a regular function `a` in
the coordinate `t` vanish at `e x` to the order of the germ of `a` in that local ring. -/
theorem analyticOrderAt_sectionValue_eq_addVal
    [IsDomain (X.presheaf.stalk (x.val (closedPoint K)))]
    [IsDiscreteValuationRing (X.presheaf.stalk (x.val (closedPoint K)))] (hx : x ∈ e.source)
    (hU : x.val (closedPoint K) ∈ U) (he : ∀ z ∈ e.source, e z = z.val.sectionValue t)
    (han : IsAnalyticFamilyAt e.symm (e x)) {V : X.Opens} (hV : x.val (closedPoint K) ∈ V)
    (a : Γ(X, V)) :
    analyticOrderAt (fun w ↦ (e.symm w).val.sectionValue a) (e x) =
      IsDiscreteValuationRing.addVal _ (X.presheaf.germ V _ hV a) := by
  rcases eq_or_ne (X.presheaf.germ V _ hV a) 0 with ha | ha
  · rw [analyticOrderAt_sectionValue_of_germ_eq_zero hx han hV ha, ha,
      IsDiscreteValuationRing.addVal_zero]
  have hπ := irreducible_germ_sub_germ_app hU
    (exists_sectionValue_snd_ne_zero_of_isAnalyticFamilyAt hx hU he han)
  obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  rw [analyticOrderAt_sectionValue_of_germ_eq hx hU he han hV a u n hn,
    IsDiscreteValuationRing.addVal_def _ u hπ n hn]

/-- **The meromorphic order of a quotient.** In the setting of
`analyticOrderAt_sectionValue_eq_addVal`, the quotient of the values of regular functions `a` and
`b` in the coordinate `t` has meromorphic order at `e x` the difference of the valuations of the
germs of `a` and `b` in the local ring at `x`. -/
theorem meromorphicOrderAt_sectionValue_div_eq_addVal
    [IsDomain (X.presheaf.stalk (x.val (closedPoint K)))]
    [IsDiscreteValuationRing (X.presheaf.stalk (x.val (closedPoint K)))] (hx : x ∈ e.source)
    (hU : x.val (closedPoint K) ∈ U) (he : ∀ z ∈ e.source, e z = z.val.sectionValue t)
    (han : IsAnalyticFamilyAt e.symm (e x)) {V : X.Opens} (hV : x.val (closedPoint K) ∈ V)
    (a b : Γ(X, V)) :
    meromorphicOrderAt (fun w ↦ (e.symm w).val.sectionValue a / (e.symm w).val.sectionValue b)
        (e x) =
      (IsDiscreteValuationRing.addVal _ (X.presheaf.germ V _ hV a)).map (↑) -
        (IsDiscreteValuationRing.addVal _ (X.presheaf.germ V _ hV b)).map (↑) := by
  have hex : e.symm (e x) = x := e.left_inv hx
  have hA := isAnalyticFamilyAt_iff.mp han V (by rwa [hex]) a
  have hB := isAnalyticFamilyAt_iff.mp han V (by rwa [hex]) b
  rw [fun_meromorphicOrderAt_div hA.meromorphicAt hB.meromorphicAt, hA.meromorphicOrderAt_eq,
    hB.meromorphicOrderAt_eq, analyticOrderAt_sectionValue_eq_addVal hx hU he han hV a,
    analyticOrderAt_sectionValue_eq_addVal hx hU he han hV b]

/-- **Quotients without a pole are regular.** In the setting of
`analyticOrderAt_sectionValue_eq_addVal`, let `a` and `b` be regular functions near `x`, `b` with
nonzero germ at `x`. The germ of `b` divides that of `a` in the local ring at `x` exactly when the
quotient of their values in the coordinate `t` has nonnegative meromorphic order at `e x`, that is,
agrees near `e x`, away from `e x`, with a function analytic at `e x`
(`MeromorphicAt.meromorphicOrderAt_nonneg_iff`). -/
theorem germ_dvd_germ_iff_meromorphicOrderAt_nonneg
    [IsDomain (X.presheaf.stalk (x.val (closedPoint K)))]
    [IsDiscreteValuationRing (X.presheaf.stalk (x.val (closedPoint K)))] (hx : x ∈ e.source)
    (hU : x.val (closedPoint K) ∈ U) (he : ∀ z ∈ e.source, e z = z.val.sectionValue t)
    (han : IsAnalyticFamilyAt e.symm (e x)) {V : X.Opens} (hV : x.val (closedPoint K) ∈ V)
    {a b : Γ(X, V)} (hb : X.presheaf.germ V _ hV b ≠ 0) :
    X.presheaf.germ V _ hV b ∣ X.presheaf.germ V _ hV a ↔
      0 ≤ meromorphicOrderAt
        (fun w ↦ (e.symm w).val.sectionValue a / (e.symm w).val.sectionValue b) (e x) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hb)
  rw [meromorphicOrderAt_sectionValue_div_eq_addVal hx hU he han hV a b,
    ← IsDiscreteValuationRing.addVal_le_iff_dvd, ← hn, ENat.map_natCast]
  generalize IsDiscreteValuationRing.addVal _ (X.presheaf.germ V _ hV a) = m
  cases m using ENat.recTopCoe with
  | top => simp
  | coe m => rw [ENat.map_natCast, ← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_nonneg,
      sub_nonneg, Nat.cast_le, Nat.cast_le]

variable [IsIntegral X]

/-- **Rational functions without a pole are regular.** In the setting of
`analyticOrderAt_sectionValue_eq_addVal`, on an integral scheme, let `a` and `b` be regular
functions near `x`. The rational function `a / b` is regular at `x`, that is, comes from the local
ring at `x`, exactly when the quotient of the values of `a` and `b` in the coordinate `t` has
nonnegative meromorphic order at `e x`, that is, agrees near `e x`, away from `e x`, with a
function analytic at `e x`. -/
theorem exists_algebraMap_eq_div_iff_meromorphicOrderAt_nonneg
    [IsDiscreteValuationRing (X.presheaf.stalk (x.val (closedPoint K)))] (hx : x ∈ e.source)
    (hU : x.val (closedPoint K) ∈ U) (he : ∀ z ∈ e.source, e z = z.val.sectionValue t)
    (han : IsAnalyticFamilyAt e.symm (e x)) {V : X.Opens} (hV : x.val (closedPoint K) ∈ V)
    {a b : Γ(X, V)} :
    (∃ g : X.presheaf.stalk (x.val (closedPoint K)), algebraMap _ X.functionField g =
      algebraMap (X.presheaf.stalk _) X.functionField (X.presheaf.germ V _ hV a) /
        algebraMap (X.presheaf.stalk _) X.functionField (X.presheaf.germ V _ hV b)) ↔
      0 ≤ meromorphicOrderAt
        (fun w ↦ (e.symm w).val.sectionValue a / (e.symm w).val.sectionValue b) (e x) := by
  rcases eq_or_ne (X.presheaf.germ V _ hV b) 0 with hb | hb
  · -- both sides hold: `a / 0 = 0`, and the quotient of values vanishes near `e x`
    refine iff_of_true ⟨0, by rw [hb, map_zero, div_zero]⟩ ?_
    rw [meromorphicOrderAt_sectionValue_div_eq_addVal hx hU he han hV a b, hb,
      IsDiscreteValuationRing.addVal_zero, ENat.map_top, WithTop.LinearOrderedAddCommGroup.sub_top]
    exact le_top
  have hb' := Scheme.algebraMap_functionField_ne_zero hb
  rw [← germ_dvd_germ_iff_meromorphicOrderAt_nonneg hx hU he han hV hb]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, FaithfulSMul.algebraMap_injective _ X.functionField ?_⟩
    rw [map_mul, hg, mul_div_cancel₀ _ hb']
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [hg, map_mul, mul_div_cancel_left₀ _ hb']⟩

variable [IsLocallyNoetherian X]

/-- **Algebraic and analytic orders of regular functions agree,** with Mathlib's order of vanishing
`AlgebraicGeometry.Scheme.ord`. On a locally Noetherian integral scheme, let `t` be a regular
function on an open `U` containing the `K`-point `x`, whose values form a chart `e` at `x` with
inverse analytic at `e x`, and suppose that the local ring at `x` is a discrete valuation ring, as
on a scheme smooth of relative dimension one over `Spec K`
(`isDiscreteValuationRing_stalk_apply_closedPoint`). Then for a regular function `a` with nonzero
germ at `x`, the values of `a` in the coordinate `t` vanish at `e x` to the order of vanishing of
`a` at `x`. -/
theorem analyticOrderAt_sectionValue_eq_ord
    [IsDiscreteValuationRing (X.presheaf.stalk (x.val (closedPoint K)))] (hx : x ∈ e.source)
    (hU : x.val (closedPoint K) ∈ U) (he : ∀ z ∈ e.source, e z = z.val.sectionValue t)
    (han : IsAnalyticFamilyAt e.symm (e x)) {V : X.Opens} (hV : x.val (closedPoint K) ∈ V)
    {a : Γ(X, V)} (ha : X.presheaf.germ V _ hV a ≠ 0) :
    analyticOrderAt (fun w ↦ (e.symm w).val.sectionValue a) (e x) =
      (Scheme.ord (algebraMap (X.presheaf.stalk _) X.functionField (X.presheaf.germ V _ hV a))
        (x.val (closedPoint K))).toNat := by
  have hπ := irreducible_germ_sub_germ_app hU
    (exists_sectionValue_snd_ne_zero_of_isAnalyticFamilyAt hx hU he han)
  obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  rw [analyticOrderAt_sectionValue_of_germ_eq hx hU he han hV a u n hn,
    Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow _ u hπ n hn, Int.toNat_natCast]

/-- **Algebraic and analytic orders of rational functions agree.** In the setting of
`analyticOrderAt_sectionValue_eq_ord`, for regular functions `a` and `b` with nonzero germs at `x`,
the quotient of their values in the coordinate `t` is meromorphic at `e x` of order the order of
vanishing at `x` of the rational function `a / b`. -/
theorem meromorphicOrderAt_sectionValue_div_eq_ord
    [IsDiscreteValuationRing (X.presheaf.stalk (x.val (closedPoint K)))] (hx : x ∈ e.source)
    (hU : x.val (closedPoint K) ∈ U) (he : ∀ z ∈ e.source, e z = z.val.sectionValue t)
    (han : IsAnalyticFamilyAt e.symm (e x)) {V : X.Opens} (hV : x.val (closedPoint K) ∈ V)
    {a b : Γ(X, V)} (ha : X.presheaf.germ V _ hV a ≠ 0) (hb : X.presheaf.germ V _ hV b ≠ 0) :
    meromorphicOrderAt (fun w ↦ (e.symm w).val.sectionValue a / (e.symm w).val.sectionValue b)
        (e x) =
      Scheme.ord (algebraMap (X.presheaf.stalk _) X.functionField (X.presheaf.germ V _ hV a) /
        algebraMap (X.presheaf.stalk _) X.functionField (X.presheaf.germ V _ hV b))
        (x.val (closedPoint K)) := by
  have hex : e.symm (e x) = x := e.left_inv hx
  have hA := isAnalyticFamilyAt_iff.mp han V (by rwa [hex]) a
  have hB := isAnalyticFamilyAt_iff.mp han V (by rwa [hex]) b
  rw [fun_meromorphicOrderAt_div hA.meromorphicAt hB.meromorphicAt, hA.meromorphicOrderAt_eq,
    hB.meromorphicOrderAt_eq, analyticOrderAt_sectionValue_eq_ord hx hU he han hV ha,
    analyticOrderAt_sectionValue_eq_ord hx hU he han hV hb,
    Scheme.ord_div _ (Scheme.algebraMap_functionField_ne_zero ha)
      (Scheme.algebraMap_functionField_ne_zero hb)]
  simp only [ENat.map_natCast, Int.toNat_of_nonneg (Scheme.ord_algebraMap_nonneg ha),
    Int.toNat_of_nonneg (Scheme.ord_algebraMap_nonneg hb)]
  norm_cast

end Analytic

section Smooth

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of K)} [SmoothOfRelativeDimension 1 f]

/-- **Algebraic and analytic orders agree at every rational point of a smooth curve.** Over a
complete field, every `K`-point `x` of a scheme smooth of relative dimension one over `Spec K` has
a regular function `t` on an open neighbourhood `U` whose values form a chart `e` at `x` with
analytic inverse (`exists_openPartialHomeomorph_sectionValue`). In this chart every regular
function near `x` vanishes at `e x` to the order of its germ in the local ring at `x`, a discrete
valuation ring, so the other results of this file apply to `e`. -/
theorem exists_openPartialHomeomorph_analyticOrderAt_eq_addVal (x : Points (R := K) f) :
    haveI := SmoothOfRelativeDimension.smooth 1 f
    haveI := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth f (x.val (closedPoint K))
    haveI := isDiscreteValuationRing_stalk_apply_closedPoint x
    ∃ (U : X.Opens) (t : Γ(X, U)) (e : OpenPartialHomeomorph (Points (R := K) f) K),
      x.val (closedPoint K) ∈ U ∧ x ∈ e.source ∧ (∀ z ∈ e.source, e z = z.val.sectionValue t) ∧
        (∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w) ∧
          ∀ (V : X.Opens) (hV : x.val (closedPoint K) ∈ V) (a : Γ(X, V)),
            analyticOrderAt (fun w ↦ (e.symm w).val.sectionValue a) (e x) =
              IsDiscreteValuationRing.addVal _ (X.presheaf.germ V _ hV a) := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth f (x.val (closedPoint K))
  have := isDiscreteValuationRing_stalk_apply_closedPoint x
  obtain ⟨U, t, y, hU, hy, hyt⟩ := exists_sectionValue_snd_ne_zero one_ne_zero x
  obtain ⟨e, hx, he, han⟩ := exists_openPartialHomeomorph_sectionValue ⟨y, hy, hyt⟩
  exact ⟨U, t, e, hU, hx, he, han, fun V hV a ↦
    analyticOrderAt_sectionValue_eq_addVal hx hU he (han _ (e.map_source hx)) hV a⟩

end Smooth

end TauCeti.SchemePointTopology
