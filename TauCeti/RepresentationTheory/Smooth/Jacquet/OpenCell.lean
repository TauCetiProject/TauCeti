/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.AutModulus
public import TauCeti.RepresentationTheory.Smooth.CompactSupport.Coinvariants
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
public import TauCeti.RepresentationTheory.Smooth.Induction.OpenCell
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
public import TauCeti.RepresentationTheory.Smooth.Twist.Res
import TauCeti.RepresentationTheory.Smooth.Jacquet.Twist
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact

/-!
# The contribution of an open cell to the coinvariants of an induced representation

Let `P w N` be an open cell of a topological group `G`, for subgroups `P` and `N` and an element `w`
such that `(p, n) ↦ p * w * n` is an open embedding of `P × N` in `G`. Let `X` be a smooth
representation of `P` over a commutative ring `A`. Assume that every compact subset of `N` lies in a
compact open subgroup of `N` whose pro-order is invertible in `A`, and let `μ` be a Haar measure on
`N` with values in `A` that gives some compact open subgroup a volume in `Aˣ`.

The classes in `(Ind_P^G X)_N` of the vectors supported in `P w N` with compact support modulo `P`
form a copy of `X`: the class of such a vector `f` is determined by the integral
`∫ f(w n) dμ(n)`, which can be any element of `X`. This file constructs the map `X → (Ind_P^G X)_N`
and computes the action of the normalizer of `N` on its image.

## Main definitions

* `TauCeti.SmoothRep.cellClass μ hμ h`: the linear map `X → (Ind_P^G X)_N`.

## Main results

* `TauCeti.SmoothRep.coinvariantsMk_cellExtend`: the class of the extension by zero of `t` is the
  image of `∫ t dμ`.
* `TauCeti.SmoothRep.cellClass_injective`, `TauCeti.SmoothRep.range_cellClass`: the map is
  injective, and its image consists of the classes of the vectors supported in the cell.
* `TauCeti.SmoothRep.coinvariantsMk_ρ_cellExtend`: if `w m = m' w` with `m' ∈ P`, then an element
  `m` of a subgroup that normalizes `N` acts on the image as `m'` acts on `X`, multiplied by the
  modulus of conjugation by `m` on `N`.

## References

* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  unpublished notes, §0.1 and §6.
* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter III, §3.1.
-/

public section

open CategoryTheory Function LocallyConstant Representation Topology

namespace TauCeti.SmoothRep

universe u v v' w'

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P N : Subgroup G} [T2Space N]
  (hN : ∀ C : Set N, IsCompact C →
    ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧ C ⊆ U)
  (μ : HaarMeasureWithValues A N) {U₀ : CompactOpenSubgroup N}
  (hμ : IsUnit (μ (U₀.toOpenSubgroup.toCompactOpens U₀.isCompact)))

variable {w : G} {X : SmoothRep.{max v w'} A P}
  (h : IsOpenEmbedding fun x : P × N ↦ (x.1 : G) * w * x.2)

include hN hμ in
/-- **The class of a vector supported in an open cell** `P w N` in the coinvariants of `N` is zero
if and only if the integral of `t`, that is of `n ↦ f (w * n)` for this vector `f`, is zero. -/
theorem coinvariantsMk_cellExtend_eq_zero_iff (t : compactlySupported A N X.obj) :
    Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
      (cellExtend h t) = 0 ↔ μ.integral t = 0 := by
  have : IsSmooth ((indFunctor.{u, v, w'} A P).obj X).obj.ρ := ((indFunctor A P).obj X).property
  have : IsSmooth (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) :=
    IsSmooth.comp continuous_subtypeVal
  let T : (compactlySupportedRightRep A N X.obj).IntertwiningMap
      (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) :=
    { toLinearMap := cellExtend h
      isIntertwining' n := LinearMap.ext fun t ↦ cellExtend_compactlySupportedRightRep h t n }
  rw [Coinvariants.mk_eq_zero, ← LinearMap.mem_ker,
    μ.ker_integral_eq_coinvariantsKer_compactlySupportedRightRep hN hμ]
  exact T.apply_mem_coinvariantsKer_iff_of_forall_isCompact (cellExtend_injective h) hN

/-- **The map `X → (Ind_P^G X)_N` attached to an open cell** `P w N`. It sends `∫ t dμ` to the class
of the extension by zero of `t` (`TauCeti.SmoothRep.coinvariantsMk_cellExtend`). -/
noncomputable def cellClass : X.obj →ₗ[A]
    Coinvariants (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) :=
  Coinvariants.mk _ ∘ₗ cellExtend h ∘ₗ μ.integralSection hμ

/-- The image of `x` is the class of the extension by zero of a function with integral `x`. -/
theorem cellClass_apply (x : X.obj) :
    cellClass μ hμ h x = Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
      (cellExtend h (μ.integralSection hμ x)) :=
  (rfl)

include hN in
/-- **The class of the extension by zero** of `t` is the image of `∫ t dμ` under `cellClass`. -/
theorem coinvariantsMk_cellExtend (t : compactlySupported A N X.obj) :
    Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) (cellExtend h t) =
      cellClass μ hμ h (μ.integral t) := by
  rw [cellClass, LinearMap.comp_apply, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  refine (congrArg _ (map_sub (cellExtend h) _ _).symm).trans ?_
  rw [coinvariantsMk_cellExtend_eq_zero_iff hN μ hμ h, map_sub, μ.integral_integralSection,
    sub_self]

include hN in
/-- The map `X → (Ind_P^G X)_N` attached to an open cell is injective. -/
theorem cellClass_injective : Injective (cellClass (X := X) μ hμ h) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    rwa [cellClass, LinearMap.comp_apply, LinearMap.comp_apply,
      coinvariantsMk_cellExtend_eq_zero_iff hN μ hμ h, μ.integral_integralSection] at hx

include hN in
/-- **The image of `cellClass`** consists of the classes of the vectors of `Ind_P^G X` that vanish
outside the cell `P w N` and have compact support modulo `P`. -/
theorem range_cellClass :
    Set.range (cellClass (X := X) μ hμ h) = Coinvariants.mk _ ''
      {f | (∀ g, (∀ (p : P) (n : N), (p : G) * w * n ≠ g) → f.val.val g = 0) ∧
        IsCompact (coindSupport f.val)} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨fun g hg ↦ cellExtend_apply_eq_zero h _ hg, isCompact_coindSupport_cellExtend h _⟩,
      rfl⟩
  · rintro _ ⟨f, ⟨hf, hfc⟩, rfl⟩
    obtain ⟨t, rfl⟩ := exists_cellExtend_eq h hf hfc
    exact ⟨_, (coinvariantsMk_cellExtend hN μ hμ h t).symm⟩

include hN in
/-- **The action on the classes.** Let `m` be an element of a subgroup `Q` that normalizes `N`, and
let `w m = m' w` with `m' ∈ P`. Then `m` sends the class of the extension by zero of `t` to the
image of `m' • ∫ t dμ`, multiplied by the modulus of conjugation by `m` on `N`. -/
theorem coinvariantsMk_ρ_cellExtend {Q : Subgroup G}
    (hQ : Q ≤ Subgroup.normalizer (N : Set G)) (m : Q) {m' : P} (hm' : w * m = m' * w)
    (t : compactlySupported A N X.obj) :
    Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ m (cellExtend h t)) =
      HaarMeasureWithValues.conjModulus A hQ U₀.isCompact
          (μ.hasUnitProOrder_of_isUnit U₀.toOpenSubgroup U₀.isCompact hμ) m •
        cellClass μ hμ h (X.obj.ρ m' (μ.integral t)) := by
  rw [ρ_cellExtend h t (hQ m.property) hm', coinvariantsMk_cellExtend hN μ hμ h,
    CompactOpensAddContent.integral_comp_comm]
  have key := HaarMeasureWithValues.integral_congrLeftₗ U₀.isCompact
    (μ.hasUnitProOrder_of_isUnit U₀.toOpenSubgroup U₀.isCompact hμ)
    (N.normalizerConj (Subgroup.inclusion hQ m)) μ t
  rw [HaarMeasureWithValues.conjModulus_apply, Units.smul_def, ← map_smul, ← map_smul,
    ← Units.smul_def, ← key]
  rfl

end TauCeti.SmoothRep
