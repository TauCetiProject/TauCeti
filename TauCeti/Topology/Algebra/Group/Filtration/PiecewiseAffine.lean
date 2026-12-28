/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Filtration.Herbrand
public import TauCeti.Topology.PL.Map

/-!
# Piecewise affineness of subgroup Herbrand functions

In a bounded interval the monotone index integrand of a Herbrand function takes only finitely
many values. Each fiber is an interval on whose closure the Herbrand function is affine.
-/

public section

open Set

namespace TauCeti.GroupFiltration

variable {G : Type*} [Group G] [TopologicalSpace G] (F : GroupFiltration G) (H : Subgroup G)

/-- The subgroup Herbrand function is piecewise affine on every bounded nonnegative interval.
It suffices that the join at the upper endpoint has finite index. -/
theorem isPiecewiseAffineOn_herbrandPsi_Icc (b : ℝ) [(F b ⊔ H).FiniteIndex] :
    IsPiecewiseAffineOn (F.herbrandPsi H) (Icc 0 b) := by
  classical
  -- The larger subgroup has finite index and the same Herbrand function on this interval.
  have heq := eqOn_herbrandPsi_of_le_of_le_sup (F := F) (H := H) (u := b) le_sup_right le_rfl
  refine IsPiecewiseAffineOn.congr ?_ (heq.symm.mono Icc_subset_Iic_self)
  let index (t : ℝ) := (F t ⊔ (F b ⊔ H)).index
  have hmono : Monotone index := monotone_index_sup
  let values := index '' Icc 0 b
  have : Finite values := (Set.finite_Iic (index b) |>.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact hmono hx.2 : values ⊆ Iic (index b))).to_subtype
  let fiber (n : values) := {x ∈ Icc 0 b | index x = n.val}
  have hnonempty (n : values) : (fiber n).Nonempty := n.property
  have hconn (n : values) : (fiber n).OrdConnected :=
    ordConnected_Icc.inter (ordConnected_singleton.preimage_mono hmono)
  let point (n : values) := (hnonempty n).some
  let slope (n : values) : ℝ := n.val / (index 0 : ℝ)
  let piece (n : values) : ℝ →ᴬ[ℝ] ℝ :=
    slope n • ContinuousAffineMap.id ℝ ℝ +
      ContinuousAffineMap.const ℝ ℝ (F.herbrandPsi (F b ⊔ H) (point n) - slope n * point n)
  refine isPiecewiseAffineOn_of_finite (C := fun n ↦ closure (fiber n)) (A := piece)
    (fun n ↦ ?_) (fun x hx ↦ mem_iUnion.2 ⟨⟨index x, mem_image_of_mem index hx⟩,
      subset_closure ⟨hx, rfl⟩⟩) (fun n ↦ ?_)
  · have hsubset : fiber n ⊆ Icc 0 b := fun _ hx ↦ hx.1
    have hcompact := (isCompact_Icc (a := 0) (b := b)).of_isClosed_subset isClosed_closure
      (closure_minimal hsubset isClosed_Icc)
    obtain ⟨a, ha⟩ := hcompact.exists_isLeast ((hnonempty n).mono subset_closure)
    obtain ⟨c, hc⟩ := hcompact.exists_isGreatest ((hnonempty n).mono subset_closure)
    rw [show closure (fiber n) = Icc a c from
      subset_antisymm (fun _ hx ↦ ⟨ha.2 hx, hc.2 hx⟩)
        ((hconn n).convex.closure.ordConnected.out ha.1 hc.1)]
    convert (isConvexPolyhedron_setOf_le
      (ContinuousAffineMap.const ℝ ℝ a - ContinuousAffineMap.id ℝ ℝ)).inter
      (isConvexPolyhedron_setOf_le
        (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ c)) using 1
    ext x
    simp [ContinuousAffineMap.sub_apply]
  · have hp : point n ∈ fiber n := (hnonempty n).some_mem
    have increment {x y : ℝ} (hx : x ∈ fiber n) (hy : y ∈ fiber n) (hxy : x ≤ y) :
        F.herbrandPsi (F b ⊔ H) y - F.herbrandPsi (F b ⊔ H) x = (y - x) * slope n :=
      herbrandPsi_sub_herbrandPsi_of_forall_eq hx.1.1 hxy fun t hxt hty ↦
        ((hconn n).out hx hy ⟨hxt.le, hty⟩).2
    have heq : EqOn (F.herbrandPsi (F b ⊔ H)) (piece n) (fiber n) := by
      intro x hx
      simp only [piece, ContinuousAffineMap.add_apply, ContinuousAffineMap.smul_apply,
        ContinuousAffineMap.coe_id, id_eq, ContinuousAffineMap.coe_const, Function.const_apply,
        smul_eq_mul]
      rcases le_total (point n) x with hpx | hxp
      · linear_combination increment hp hx hpx
      · linear_combination -increment hx hp hxp
    exact (heq.closure continuous_herbrandPsi (piece n).continuous).mono inter_subset_right

/-- The subgroup Herbrand function is piecewise linear on the real line. -/
theorem isPLOn_herbrandPsi [∀ t, (F t ⊔ H).FiniteIndex] : IsPLOn (F.herbrandPsi H) univ := by
  have hneg : IsConvexPolyhedron (Iic (0 : ℝ)) := by
    simpa [Iic_def] using isConvexPolyhedron_setOf_le (ContinuousAffineMap.id ℝ ℝ)
  have hpos : IsConvexPolyhedron (Ici (0 : ℝ)) := by
    simpa [Ici_def] using isConvexPolyhedron_setOf_le (-ContinuousAffineMap.id ℝ ℝ)
  apply isPLOn_of_locally
  intro x _
  let b := x + 1
  refine ⟨Iio b, isOpen_Iio, lt_add_one x, ?_⟩
  have hbounded : IsPiecewiseAffineOn (F.herbrandPsi H) (Iic b) := by
    refine isPiecewiseAffineOn_of_inter_of_inter hneg hpos (fun y _ ↦ le_total y 0) ?_ ?_
    · refine (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) _).congr ?_
      exact fun _ hy ↦ herbrandPsi_of_nonpos hy.2
    · exact (isPiecewiseAffineOn_herbrandPsi_Icc F H b).mono fun _ hy ↦ ⟨hy.2, hy.1⟩
  exact hbounded.isPLOn.mono fun _ hy ↦ hy.2.le

end TauCeti.GroupFiltration
