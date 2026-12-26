/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Coarse.Close
public import TauCeti.Topology.MetricSpace.Hyperbolic.Basic

/-!
# The Gromov boundary of a hyperbolic space

A sequence `x` in a pseudometric space *converges at infinity* if its Gromov products
`(x m | x n)_p` tend to infinity as `m` and `n` do. Two sequences `x` and `y` are *equivalent at
infinity* if `(x n | y n)_p` tends to infinity. Neither notion depends on the base point `p`. In a
Gromov hyperbolic space, equivalence at infinity is an equivalence relation on the sequences that
converge at infinity, and the *Gromov boundary* is the set of its classes.

## Main definitions

* `Metric.ConvergesAtInfinity`: convergence of a sequence at infinity.
* `Metric.EquivalentAtInfinity`: equivalence of two sequences at infinity.
* `Metric.GromovBoundary X`: the Gromov boundary, and `Metric.GromovBoundary.mk` the class of a
  sequence that converges at infinity.

## Main results

* `Metric.IsGromovHyperbolic.equivalence_equivalentAtInfinity`: in a Gromov hyperbolic space,
  equivalence at infinity is an equivalence relation on the sequences converging at infinity.
* `Metric.GromovBoundary.mk_eq_mk_iff`: in a Gromov hyperbolic space, two sequences have the same
  class if and only if they are equivalent at infinity.
* `Metric.EquivalentAtInfinity.tendsto_prod`: in a Gromov hyperbolic space, if `x` converges at
  infinity and `y` is equivalent to `x`, then `(x m | y n)_p` tends to infinity as `m` and `n` do so
  independently.
* `Metric.GromovBoundary.instIsEmpty`: a bounded space has empty boundary.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §11.12 and Definition 11.97.
-/

public section

open Filter Topology

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] {x y z : ℕ → X} {φ ψ : ℕ → ℕ}

/-! ### Convergence and equivalence at infinity -/

/-- A sequence *converges at infinity* if the Gromov products `(x m | x n)_p` tend to infinity as
`m, n → ∞`, for every base point `p`. One base point is enough, by
`Metric.convergesAtInfinity_iff`. -/
def ConvergesAtInfinity (x : ℕ → X) : Prop :=
  ∀ p, Tendsto (fun n : ℕ × ℕ ↦ gromovProduct p (x n.1) (x n.2)) atTop atTop

/-- Two sequences are *equivalent at infinity* if the Gromov products `(x n | y n)_p` tend to
infinity, for every base point `p`. One base point is enough, by
`Metric.equivalentAtInfinity_iff`. -/
def EquivalentAtInfinity (x y : ℕ → X) : Prop :=
  ∀ p, Tendsto (fun n ↦ gromovProduct p (x n) (y n)) atTop atTop

/-- Convergence at infinity can be tested at any one base point. -/
theorem convergesAtInfinity_iff (p : X) : ConvergesAtInfinity x ↔
    Tendsto (fun n : ℕ × ℕ ↦ gromovProduct p (x n.1) (x n.2)) atTop atTop :=
  ⟨fun h ↦ h p, fun h q ↦ (tendsto_gromovProduct_atTop_iff p q).1 h⟩

/-- Equivalence at infinity can be tested at any one base point. -/
theorem equivalentAtInfinity_iff (p : X) : EquivalentAtInfinity x y ↔
    Tendsto (fun n ↦ gromovProduct p (x n) (y n)) atTop atTop :=
  ⟨fun h ↦ h p, fun h q ↦ (tendsto_gromovProduct_atTop_iff p q).1 h⟩

/-- The Gromov products of a sequence that converges at infinity tend to infinity. -/
theorem ConvergesAtInfinity.tendsto (hx : ConvergesAtInfinity x) (p : X) :
    Tendsto (fun n : ℕ × ℕ ↦ gromovProduct p (x n.1) (x n.2)) atTop atTop :=
  (convergesAtInfinity_iff p).1 hx

/-- The Gromov products of two sequences that are equivalent at infinity tend to infinity. -/
theorem EquivalentAtInfinity.tendsto (hxy : EquivalentAtInfinity x y) (p : X) :
    Tendsto (fun n ↦ gromovProduct p (x n) (y n)) atTop atTop :=
  (equivalentAtInfinity_iff p).1 hxy

/-- Any two subsequences of a sequence that converges at infinity are equivalent at infinity. -/
theorem ConvergesAtInfinity.equivalentAtInfinity_comp (hx : ConvergesAtInfinity x)
    (hφ : Tendsto φ atTop atTop) (hψ : Tendsto ψ atTop atTop) :
    EquivalentAtInfinity (x ∘ φ) (x ∘ ψ) :=
  fun p ↦ (hx.tendsto p).comp ((hφ.prod_atTop hψ).comp tendsto_atTop_diagonal)

/-- A sequence that converges at infinity is equivalent to itself. -/
theorem ConvergesAtInfinity.equivalentAtInfinity_self (hx : ConvergesAtInfinity x) :
    EquivalentAtInfinity x x :=
  hx.equivalentAtInfinity_comp tendsto_id tendsto_id

/-- Subsequences of a sequence that converges at infinity converge at infinity. -/
theorem ConvergesAtInfinity.comp_tendsto (hx : ConvergesAtInfinity x)
    (hφ : Tendsto φ atTop atTop) : ConvergesAtInfinity (x ∘ φ) :=
  fun p ↦ (hx.tendsto p).comp (hφ.prod_atTop hφ)

/-- Equivalence at infinity is symmetric. -/
theorem EquivalentAtInfinity.symm (hxy : EquivalentAtInfinity x y) : EquivalentAtInfinity y x :=
  fun p ↦ by simpa only [gromovProduct_comm p (y _)] using hxy.tendsto p

/-- Equivalence at infinity is symmetric. -/
theorem equivalentAtInfinity_comm : EquivalentAtInfinity x y ↔ EquivalentAtInfinity y x :=
  ⟨.symm, .symm⟩

/-- A sequence that converges at infinity leaves every ball. -/
theorem ConvergesAtInfinity.tendsto_dist (hx : ConvergesAtInfinity x) (p : X) :
    Tendsto (fun n ↦ dist p (x n)) atTop atTop := by
  simpa only [gromovProduct_self] using hx.equivalentAtInfinity_self.tendsto p

/-- A sequence that is close to a sequence converging at infinity is equivalent to it at
infinity. -/
theorem ConvergesAtInfinity.equivalentAtInfinity_of_coarselyClose (hx : ConvergesAtInfinity x)
    (hxy : CoarselyClose x y) : EquivalentAtInfinity x y := by
  obtain ⟨C, hC⟩ := coarselyClose_iff.1 hxy
  refine fun p ↦ tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_atTop_add_const_right _ (-C) (hx.equivalentAtInfinity_self.tendsto p))
  grind [abs_gromovProduct_sub_gromovProduct_le_dist_right p (x n) (x n) (y n),
    closeWith_iff.1 hC n]

/-- In a bounded space no sequence converges at infinity. -/
theorem not_convergesAtInfinity [BoundedSpace X] : ¬ ConvergesAtInfinity x := fun hx ↦ by
  obtain ⟨n, hn⟩ := ((hx.tendsto_dist (x 0)).eventually_gt_atTop (diam (Set.univ : Set X))).exists
  exact hn.not_ge (dist_le_diam_of_mem (Bornology.isBounded_univ.2 ‹_›) trivial trivial)

/-- In a Gromov hyperbolic space, equivalence at infinity is transitive. -/
theorem EquivalentAtInfinity.trans (hxy : EquivalentAtInfinity x y) (h : IsGromovHyperbolic X)
    (hyz : EquivalentAtInfinity y z) : EquivalentAtInfinity x z :=
  fun p ↦ h.tendsto_gromovProduct_trans (hxy.tendsto p) (hyz.tendsto p)

/-- If two sequences of a Gromov hyperbolic space are equivalent at infinity and the first of them
converges at infinity, then `(x m | y n)_p` tends to infinity as `m, n → ∞` independently. -/
theorem EquivalentAtInfinity.tendsto_prod (hxy : EquivalentAtInfinity x y)
    (h : IsGromovHyperbolic X) (hx : ConvergesAtInfinity x) (p : X) :
    Tendsto (fun n : ℕ × ℕ ↦ gromovProduct p (x n.1) (y n.2)) atTop atTop :=
  h.tendsto_gromovProduct_trans (hx.tendsto p)
    ((hxy.tendsto p).comp (tendsto_snd.mono_left prod_atTop_atTop_eq.ge))

/-- In a Gromov hyperbolic space, a sequence that is equivalent at infinity to a sequence converging
at infinity converges at infinity. -/
theorem EquivalentAtInfinity.convergesAtInfinity (hxy : EquivalentAtInfinity x y)
    (h : IsGromovHyperbolic X) (hx : ConvergesAtInfinity x) : ConvergesAtInfinity y :=
  fun p ↦ h.tendsto_gromovProduct_trans
    ((hxy.symm.tendsto p).comp (tendsto_fst.mono_left prod_atTop_atTop_eq.ge))
    (hxy.tendsto_prod h hx p)

/-- In a Gromov hyperbolic space, equivalence at infinity is an equivalence relation on the
sequences that converge at infinity. -/
theorem IsGromovHyperbolic.equivalence_equivalentAtInfinity (h : IsGromovHyperbolic X) :
    Equivalence fun x y : {x : ℕ → X // ConvergesAtInfinity x} ↦
      EquivalentAtInfinity x.val y.val where
  refl x := x.property.equivalentAtInfinity_self
  symm hxy := hxy.symm
  trans hxy hyz := hxy.trans h hyz

/-! ### The boundary -/

/-- The *Gromov boundary* of `X`: the sequences that converge at infinity, up to equivalence at
infinity. It is the intended object for Gromov hyperbolic `X`, where equivalence at infinity is
transitive. In general it is the quotient by the equivalence relation that it generates. -/
def GromovBoundary (X : Type*) [PseudoMetricSpace X] : Type _ :=
  Quot fun x y : {x : ℕ → X // ConvergesAtInfinity x} ↦ EquivalentAtInfinity x.val y.val

namespace GromovBoundary

/-- The point of the Gromov boundary defined by a sequence that converges at infinity. -/
def mk (x : ℕ → X) (hx : ConvergesAtInfinity x) : GromovBoundary X := Quot.mk _ ⟨x, hx⟩

/-- Every point of the boundary is the class of a sequence that converges at infinity. -/
@[elab_as_elim, induction_eliminator, cases_eliminator]
theorem ind {P : GromovBoundary X → Prop} (mk : ∀ x hx, P (mk x hx)) (ξ : GromovBoundary X) :
    P ξ :=
  Quot.ind (fun x ↦ mk x.val x.property) ξ

/-- Sequences that are equivalent at infinity define the same point of the boundary. -/
theorem mk_eq_mk {hx : ConvergesAtInfinity x} {hy : ConvergesAtInfinity y}
    (hxy : EquivalentAtInfinity x y) : mk x hx = mk y hy :=
  Quot.sound hxy

/-- In a Gromov hyperbolic space, two sequences define the same point of the boundary if and only if
they are equivalent at infinity. -/
@[simp]
theorem mk_eq_mk_iff (h : IsGromovHyperbolic X) {hx : ConvergesAtInfinity x}
    {hy : ConvergesAtInfinity y} : mk x hx = mk y hy ↔ EquivalentAtInfinity x y :=
  ⟨fun hxy ↦ h.equivalence_equivalentAtInfinity.eqvGen_iff.1 (Quot.eqvGen_exact hxy), mk_eq_mk⟩

/-- A function on sequences converging at infinity that takes equal values on equivalent ones
descends to the boundary. -/
def lift {β : Sort*} (f : ∀ x : ℕ → X, ConvergesAtInfinity x → β)
    (hf : ∀ x y hx hy, EquivalentAtInfinity x y → f x hx = f y hy) : GromovBoundary X → β :=
  Quot.lift (fun x ↦ f x.val x.property) fun x y ↦ hf x.val y.val x.property y.property

@[simp]
theorem lift_mk {β : Sort*} (f : ∀ x : ℕ → X, ConvergesAtInfinity x → β)
    (hf : ∀ x y hx hy, EquivalentAtInfinity x y → f x hx = f y hy) (hx : ConvergesAtInfinity x) :
    lift f hf (mk x hx) = f x hx :=
  (rfl)

/-- A bounded space has empty Gromov boundary. -/
instance instIsEmpty [BoundedSpace X] : IsEmpty (GromovBoundary X) :=
  ⟨fun ξ ↦ by cases ξ with | mk x hx => exact not_convergesAtInfinity hx⟩

end GromovBoundary

end Metric
