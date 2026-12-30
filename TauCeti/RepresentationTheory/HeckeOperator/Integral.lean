/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OpenSubgroup
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

/-!
# Bochner integrals for Hecke operators

Let `ρ` be a representation over a commutative semiring on a real Banach space, `U` an open
subgroup and `v` a `U`-fixed vector. Suppose `m` is a left-invariant measure, `U` has finite
measure, and open sets and left translations are measurable. For a right-`U`-invariant
function `f` supported on finitely many left cosets, the Bochner integral
`∫ g, f g • ρ g v ∂m` equals `m.real U • ρ.heckeOperator U.toSubgroup f v`
(`Representation.integral_smul_apply_eq_measureReal_smul_heckeOperator`).
-/

public section

open MeasureTheory TopologicalSpace

namespace Representation

/-- For an open subgroup `U` of finite measure, a right-`U`-invariant function `f` supported
on finitely many left cosets and a `U`-fixed vector `v`, the Bochner integral of the weighted
orbit equals `m.real U • ρ.heckeOperator U.toSubgroup f v`. The representation is on a real
Banach space and the left-invariant measure has measurable open sets and left translations. -/
theorem integral_smul_apply_eq_measureReal_smul_heckeOperator {A G E : Type*}
    [CommSemiring A] [Group G] [TopologicalSpace G] {U : OpenSubgroup G}
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableConstSMul G G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Module A E] (ρ : Representation A G E) (m : Measure G)
    [m.IsMulLeftInvariant] (hfin : m (U : Set G) ≠ ⊤)
    {f : G → A} (hf : ∀ g u, u ∈ U → f (g * u) = f g)
    (hfFin : (Function.support fun q : G ⧸ U.toSubgroup ↦ f q.out).Finite)
    {v : E} (hv : ∀ u ∈ U, ρ u v = v) :
    ∫ g, f g • ρ g v ∂m = m.real U • ρ.heckeOperator U.toSubgroup f v := by
  classical
  let integrand (g : G) : E := f g • ρ g v
  let T := hfFin.toFinset
  have hmem (q : G ⧸ U.toSubgroup) : q ∈ T ↔ f q.out ≠ 0 := by
    simp only [T, Set.Finite.mem_toFinset, Function.mem_support]
  have hfT (g : G) (hg : f g ≠ 0) : (g : G ⧸ U.toSubgroup) ∈ T := by
    rwa [hmem, QuotientGroup.apply_out_mk hf]
  have hT (g : G) (hg : integrand g ≠ 0) : (g : G ⧸ U.toSubgroup) ∈ T :=
    hfT g (left_ne_zero_of_smul (by simpa only [integrand] using hg))
  have hmul (g u : G) (hu : u ∈ U) : integrand (g * u) = integrand g := by
    simp only [integrand, hf g u hu, map_mul, mul_apply_eq_comp, hv u hu]
  have hvU := (mem_weightSpace_comp_subgroup_subtype_one_iff (K := U.toSubgroup)).2 hv
  rw [heckeOperator_apply_eq_sum (s := T) (r := fun q : G ⧸ U.toSubgroup ↦ q.out) hf hvU
    (fun q _ q' _ h ↦ by simpa only [QuotientGroup.out_eq'] using h)
    (fun g hg ↦ ⟨_, hfT g hg, QuotientGroup.out_eq' _⟩)]
  have hint :=
    OpenSubgroup.integrable_of_mul_right_invariant_of_finite_coset_support m U hfin hmul hT
  simpa only [integrand] using OpenSubgroup.integral_eq_measureReal_smul_sum m U hint hmul hT

end Representation
