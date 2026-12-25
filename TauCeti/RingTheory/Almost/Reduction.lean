/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Homology.ModuleCat.QuotSMulTop
public import TauCeti.RingTheory.Almost.BasicSetup
import TauCeti.RingTheory.AdicCompletion.Surjective

/-!
# Almost exactness and reduction modulo an element

Let `I` be an idempotent ideal of a commutative ring `V` and `ϖ : V`. For a complex of `V`-modules,
this file compares "the homology is killed by `I`" for the complex and for its reduction modulo `ϖ`,
under torsion-freeness and `ϖ`-adic completeness assumptions on the terms. This is how almost
exactness is lifted from characteristic `p`. The condition "the homology at `B` of `A → B → C` is
killed by `I`" is written as `I • ker g ≤ range f`.

## Main results

* `TauCeti.Almost.smul_ker_le_range_of_quotSMulTop`: almost exactness of the reduction modulo `ϖ`
  implies almost exactness, when `A` is `ϖ`-adically precomplete, `B` is `ϖ`-adically separated
  and `ϖ` is regular on `C`.
* `TauCeti.Almost.smul_ker_quotSMulTop_le_range`: almost exactness at two consecutive places implies
  almost exactness of the reduction modulo `ϖ`, when `ϖ` is regular on the last term.
* `TauCeti.Almost.BasicSetup.isAlmostZero_homology_iff`: the homology of a complex of modules in
  one degree is almost zero iff the ideal of the setup multiplies the cycles into the boundaries.
* `TauCeti.Almost.BasicSetup.isAlmostZero_homology_of_moduleCatQuotSMulTop` and
  `TauCeti.Almost.BasicSetup.isAlmostZero_homology_moduleCatQuotSMulTop`: the two comparisons for
  the homology of a complex and of its reduction modulo `ϖ`.

## References

* P. Scholze, *Perfectoid spaces*, §6, proof of Proposition 6.14.
-/

public section

namespace TauCeti.Almost

open LinearMap Submodule

variable {V : Type*} [CommRing V] {I : Ideal V}
  {A B C D : Type*} [AddCommGroup A] [Module V A] [AddCommGroup B] [Module V B]
  [AddCommGroup C] [Module V C] [AddCommGroup D] [Module V D]

/-- Let `A → B → C` be a complex of `V`-modules with `A` `ϖ`-adically precomplete, `B`
`ϖ`-adically separated and `ϖ` regular on `C`, and let `I` be an idempotent ideal. If `I` kills the
homology at `B / ϖB` of the reduction modulo `ϖ`, then `I` kills the homology at `B`. -/
theorem smul_ker_le_range_of_quotSMulTop (hI : IsIdempotentElem I) (ϖ : V)
    [IsPrecomplete (Ideal.span {ϖ}) A] [IsHausdorff (Ideal.span {ϖ}) B] (hC : IsSMulRegular C ϖ)
    {f : A →ₗ[V] B} {g : B →ₗ[V] C} (hgf : g ∘ₗ f = 0)
    (h : I • ker (QuotSMulTop.map ϖ g) ≤ range (QuotSMulTop.map ϖ f)) : I • ker g ≤ range f := by
  have key : I • ker g ≤ range f ⊔ Ideal.span {ϖ} • ker g := by
    refine smul_le.2 fun r hr x hx ↦ ?_
    have hxbar : Submodule.Quotient.mk x ∈ ker (QuotSMulTop.map ϖ g) := by
      simp [mem_ker.1 hx]
    obtain ⟨ybar, hy⟩ := h (smul_mem_smul hr hxbar)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
    rw [QuotSMulTop.map_apply_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hy
    obtain ⟨w, -, hw⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hy
    have hgw : g w = 0 := IsSMulRegular.right_eq_zero_of_smul hC <| by
      rw [← map_smul, hw, map_sub, map_smul, mem_ker.1 hx, ← comp_apply, hgf]
      simp
    refine mem_sup.2 ⟨f y, mem_range_self f y, -(ϖ • w), ?_, by rw [hw]; abel⟩
    exact neg_mem (smul_mem_smul (Ideal.mem_span_singleton_self ϖ) (mem_ker.2 hgw))
  refine f.le_range_of_le_range_sup_smul (Ideal.span {ϖ}) ?_
  conv_lhs => rw [← hI.eq, mul_smul]
  refine (smul_mono_right I key).trans ?_
  rw [smul_sup, ← mul_smul I, mul_comm, mul_smul]
  exact sup_le_sup_right smul_le_right _

/-- Let `A → B → C → D` be maps of `V`-modules with `C → D` after `B → C` zero and `ϖ` regular on
`D`, and let `I` be an idempotent ideal. If `I` kills the homology at `B` and at `C`, then `I` kills
the homology at `B / ϖB` of the reduction modulo `ϖ`. -/
theorem smul_ker_quotSMulTop_le_range (hI : IsIdempotentElem I) (ϖ : V) (hD : IsSMulRegular D ϖ)
    {f : A →ₗ[V] B} {g : B →ₗ[V] C} {k : C →ₗ[V] D} (hkg : k ∘ₗ g = 0)
    (hB : I • ker g ≤ range f) (hC : I • ker k ≤ range g) :
    I • ker (QuotSMulTop.map ϖ g) ≤ range (QuotSMulTop.map ϖ f) := by
  refine smul_le.2 fun r hr xbar hxbar ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ xbar
  rw [mem_ker, QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero] at hxbar
  obtain ⟨w, -, hw⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hxbar
  have hkw : k w = 0 := IsSMulRegular.right_eq_zero_of_smul hD <| by
    rw [← map_smul, hw, ← comp_apply, hkg, LinearMap.zero_apply]
  rw [← hI.eq] at hr
  refine Submodule.mul_induction_on hr (fun d hd e he ↦ ?_) fun r s hr hs ↦ ?_
  · obtain ⟨v, hv⟩ := hC (smul_mem_smul he (mem_ker.2 hkw))
    have hcycle : g (e • x - ϖ • v) = 0 := by
      rw [map_sub, map_smul, map_smul, hv, ← hw, smul_comm, sub_self]
    obtain ⟨u, hu⟩ := hB (smul_mem_smul hd (mem_ker.2 hcycle))
    refine ⟨Submodule.Quotient.mk u, ?_⟩
    rw [QuotSMulTop.map_apply_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hu,
      smul_sub, mul_smul, sub_sub_cancel_left, smul_comm]
    exact neg_mem (smul_mem_pointwise_smul _ _ _ mem_top)
  · rw [add_smul]
    exact add_mem hr hs

namespace BasicSetup

open CategoryTheory
open scoped Pointwise

universe u v

variable {V : Type u} [CommRing V] (S : BasicSetup V) {ι : Type*} {c : ComplexShape ι}

/-- The homology of a short complex of modules is almost zero iff the ideal of the setup multiplies
the cycles into the boundaries. -/
theorem isAlmostZero_shortComplex_homology_iff (T : ShortComplex (ModuleCat.{v} V)) :
    S.IsAlmostZero T.homology ↔ S.ideal • ker T.g.hom ≤ range T.f.hom := by
  rw [T.moduleCatHomologyIso.toLinearEquiv.isAlmostZero_iff S, S.isAlmostZero_iff, smul_le]
  refine ⟨fun h r hr x hx ↦ ?_, fun h r hr q ↦ ?_⟩
  · have hq := h r hr (Submodule.Quotient.mk ⟨x, hx⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨y, hy⟩ := hq
    exact ⟨y, congrArg Subtype.val hy⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    obtain ⟨y, hy⟩ := h r hr x hx
    exact ⟨y, Subtype.ext hy⟩

/-- The homology in degree `i` of a complex of modules is almost zero iff the ideal of the setup
multiplies the cycles into the boundaries. -/
theorem isAlmostZero_homology_iff (K : HomologicalComplex (ModuleCat.{v} V) c) (i : ι) :
    S.IsAlmostZero (K.homology i) ↔
      S.ideal • ker (K.d i (c.next i)).hom ≤ range (K.d (c.prev i) i).hom :=
  S.isAlmostZero_shortComplex_homology_iff (K.sc i)

/-- The homology in degree `i` of the reduction of `K` modulo `ϖ` is almost zero iff the ideal of
the setup multiplies the cycles into the boundaries of the maps induced on the quotients
`QuotSMulTop ϖ`. -/
theorem isAlmostZero_homology_moduleCatQuotSMulTop_iff (ϖ : V)
    (K : HomologicalComplex (ModuleCat.{v} V) c) (i : ι) :
    S.IsAlmostZero ((K.moduleCatQuotSMulTop ϖ).homology i) ↔
      S.ideal • ker (QuotSMulTop.map ϖ (K.d i (c.next i)).hom) ≤
        range (QuotSMulTop.map ϖ (K.d (c.prev i) i).hom) := by
  have hker (n : ι) : ϖ • (⊤ : Submodule V (K.X n)) =
      ker ((K.moduleCatToQuotSMulTop ϖ).f n).hom := by
    ext x
    rw [mem_ker, K.moduleCatToQuotSMulTop_f_apply_eq_zero_iff, mem_smul_pointwise_iff_exists]
    simp
  -- The terms of the reduction of `K` are the quotients `QuotSMulTop ϖ (K.X n)`.
  let e (n : ι) : QuotSMulTop ϖ (K.X n) ≃ₗ[V] (K.moduleCatQuotSMulTop ϖ).X n :=
    (quotEquivOfEq _ _ (hker n)).trans <| ((K.moduleCatToQuotSMulTop ϖ).f n).hom
      |>.quotKerEquivOfSurjective (K.moduleCatToQuotSMulTop_f_surjective ϖ n)
  have hcomm (m n : ι) : ((K.moduleCatQuotSMulTop ϖ).d m n).hom ∘ₗ (e m).toLinearMap =
      (e n).toLinearMap ∘ₗ QuotSMulTop.map ϖ (K.d m n).hom :=
    linearMap_qext _ <| LinearMap.ext fun x ↦
      K.moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply x
  have hrange (m n : ι) : range ((K.moduleCatQuotSMulTop ϖ).d m n).hom =
      (range (QuotSMulTop.map ϖ (K.d m n).hom)).map (e n).toLinearMap := by
    rw [← range_comp, ← hcomm, range_comp, LinearEquiv.range, Submodule.map_top]
  have hcycles (m n : ι) : ker ((K.moduleCatQuotSMulTop ϖ).d m n).hom =
      (ker (QuotSMulTop.map ϖ (K.d m n).hom)).map (e m).toLinearMap := by
    rw [← map_comap_eq_of_surjective (f := (e m).toLinearMap) (e m).surjective
      (ker ((K.moduleCatQuotSMulTop ϖ).d m n).hom), ← ker_comp, hcomm, LinearEquiv.ker_comp]
  rw [S.isAlmostZero_homology_iff, hrange, hcycles, ← map_smul'',
    map_le_map_iff_of_injective (f := (e i).toLinearMap) (e i).injective]

/-- If the homology in degree `i` of the reduction of `K` modulo `ϖ` is almost zero, then so is that
of `K`, when the term before is `ϖ`-adically precomplete, the term in degree `i` is `ϖ`-adically
separated and `ϖ` is regular on the term after. -/
theorem isAlmostZero_homology_of_moduleCatQuotSMulTop (ϖ : V)
    (K : HomologicalComplex (ModuleCat.{v} V) c) (i : ι)
    [IsPrecomplete (Ideal.span {ϖ}) (K.X (c.prev i))] [IsHausdorff (Ideal.span {ϖ}) (K.X i)]
    (hreg : IsSMulRegular (K.X (c.next i)) ϖ)
    (h : S.IsAlmostZero ((K.moduleCatQuotSMulTop ϖ).homology i)) :
    S.IsAlmostZero (K.homology i) := by
  rw [S.isAlmostZero_homology_moduleCatQuotSMulTop_iff] at h
  rw [S.isAlmostZero_homology_iff]
  refine smul_ker_le_range_of_quotSMulTop S.isIdempotentElem ϖ hreg ?_ h
  rw [← ModuleCat.hom_comp, K.d_comp_d, ModuleCat.hom_zero]

/-- If the homology of `K` in two consecutive degrees `i` and `j` is almost zero and `ϖ` is regular
on the term after `j`, then the homology in degree `i` of the reduction of `K` modulo `ϖ` is almost
zero. -/
theorem isAlmostZero_homology_moduleCatQuotSMulTop (ϖ : V)
    (K : HomologicalComplex (ModuleCat.{v} V) c) {i j : ι} (hij : c.Rel i j)
    (hreg : IsSMulRegular (K.X (c.next j)) ϖ) (hi : S.IsAlmostZero (K.homology i))
    (hj : S.IsAlmostZero (K.homology j)) :
    S.IsAlmostZero ((K.moduleCatQuotSMulTop ϖ).homology i) := by
  obtain rfl := c.next_eq' hij
  rw [S.isAlmostZero_homology_iff] at hi hj
  rw [S.isAlmostZero_homology_moduleCatQuotSMulTop_iff]
  rw [c.prev_eq' hij] at hj
  refine smul_ker_quotSMulTop_le_range S.isIdempotentElem ϖ hreg ?_ hi hj
  rw [← ModuleCat.hom_comp, K.d_comp_d, ModuleCat.hom_zero]

end BasicSetup

end TauCeti.Almost
