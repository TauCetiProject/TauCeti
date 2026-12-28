/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SuccPred.Archimedean
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Topology.Order.Jump
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Topology.Order.Cadlag

/-!
# Functions without jumps on a general time set

The value of a càdlàg path `f : ι → E` just before a time `t` is its left limit at `t`, or its value
at `s` when `t` has an immediate predecessor `s`. The jump of `f` at `t` is the difference between
`f t` and this value (`Function.jump`). On `ℕ` it is the increment `f n - f (n - 1)`, although every
function on `ℕ` is continuous. A càdlàg path has no jumps exactly when it is continuous and takes
the same value at the two ends of every gap `s ⋖ t`. This file studies the functions with these two
properties, on an arbitrary time set.

On a densely ordered time set such as `[0, ∞)` they are the continuous functions, and on `ℕ` they
are the constant functions. They replace continuous paths in the decomposition of a martingale into
a continuous and a purely discontinuous part, so that one statement covers discrete and continuous
time.

## Main declarations

* `TauCeti.HasNoJumps f`: `f` is continuous and `f t = f s` whenever `t` covers `s`.
* `TauCeti.hasNoJumps_iff_continuous`: on a densely ordered time set, this is continuity.
* `TauCeti.hasNoJumps_iff_forall_eq`: on a discrete time set such as `ℕ` or `ℤ`, this means that `f`
  is constant.
* `IsCadlag.hasNoJumps_iff`: a càdlàg function has no jumps if and only if, at every time, its value
  is its left limit and its value at the predecessor, when there is one.
* `IsCadlag.hasNoJumps_iff_jump_eq_zero`: a càdlàg function has no jumps if and only if its jump is
  `0` at every time.
* `TendstoLocallyUniformly.hasNoJumps`: a locally uniform limit of functions without jumps has no
  jumps.
-/

public section

open Filter Function Set Topology
open scoped TauCeti.Jump

namespace TauCeti

variable {ι E F G : Type*} [TopologicalSpace ι] [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace G]

section Preorder

variable [Preorder ι]

/-- A function of time has no jumps if it is continuous and takes the same value at `s` and `t`
whenever `s` is the immediate predecessor of `t`. -/
structure HasNoJumps (f : ι → E) : Prop where
  /-- A function without jumps is continuous. -/
  continuous : Continuous f
  /-- A function without jumps takes the same value at the two ends of a gap. -/
  eq_of_covBy : ∀ ⦃s t⦄, s ⋖ t → f t = f s

/-- A constant function has no jumps. -/
@[simp]
theorem hasNoJumps_const (c : E) : HasNoJumps fun _ : ι ↦ c :=
  ⟨continuous_const, fun _ _ _ ↦ rfl⟩

/-- On a densely ordered time set, the functions without jumps are the continuous functions. -/
@[simp]
theorem hasNoJumps_iff_continuous [DenselyOrdered ι] {f : ι → E} : HasNoJumps f ↔ Continuous f :=
  ⟨HasNoJumps.continuous, fun h ↦ ⟨h, fun _ _ hst ↦ (not_covBy_of_denselyOrdered hst).elim⟩⟩

namespace HasNoJumps

variable {f g : ι → E}

/-- The image of a function without jumps by a continuous map has no jumps. -/
theorem continuous_comp {φ : E → F} (hφ : Continuous φ) (hf : HasNoJumps f) :
    HasNoJumps fun t ↦ φ (f t) :=
  ⟨hφ.comp hf.continuous, fun _ _ hst ↦ congrArg φ (hf.eq_of_covBy hst)⟩

/-- The image of two functions without jumps by a continuous map of two variables has no jumps. -/
theorem continuous_comp₂ {φ : E → F → G} (hφ : Continuous φ.uncurry) (hf : HasNoJumps f)
    {g : ι → F} (hg : HasNoJumps g) : HasNoJumps fun t ↦ φ (f t) (g t) :=
  ⟨hφ.comp₂ hf.continuous hg.continuous, fun _ _ hst ↦
    congrArg₂ φ (hf.eq_of_covBy hst) (hg.eq_of_covBy hst)⟩

/-- The sum of two functions without jumps has no jumps. -/
theorem add [Add E] [ContinuousAdd E] (hf : HasNoJumps f) (hg : HasNoJumps g) :
    HasNoJumps (f + g) :=
  hf.continuous_comp₂ continuous_add hg

/-- The opposite of a function without jumps has no jumps. -/
theorem neg [Neg E] [ContinuousNeg E] (hf : HasNoJumps f) : HasNoJumps (-f) :=
  hf.continuous_comp (φ := Neg.neg) continuous_neg

/-- The difference of two functions without jumps has no jumps. -/
theorem sub [Sub E] [ContinuousSub E] (hf : HasNoJumps f) (hg : HasNoJumps g) :
    HasNoJumps (f - g) :=
  hf.continuous_comp₂ continuous_sub hg

/-- A multiple of a function without jumps has no jumps. -/
theorem const_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E] (hf : HasNoJumps f) (c : R) :
    HasNoJumps (c • f) :=
  hf.continuous_comp (φ := (c • ·)) (continuous_const_smul c)

end HasNoJumps

/-- A locally uniform limit of functions which frequently have no jumps along the convergence filter
has no jumps. -/
theorem _root_.TendstoLocallyUniformly.hasNoJumps {κ E : Type*} [UniformSpace E] [T2Space E]
    {p : Filter κ} {f : κ → ι → E} {g : ι → E} (h : TendstoLocallyUniformly f g p)
    (hf : ∃ᶠ n in p, HasNoJumps (f n)) : HasNoJumps g := by
  refine ⟨h.continuous (hf.mono fun _ hn ↦ hn.continuous), fun s t hst ↦ ?_⟩
  have hlim (r : ι) : Tendsto (f · r) p (𝓝 (g r)) :=
    h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ r)
  exact isClosed_diagonal.mem_of_frequently_of_tendsto
    (hf.mono fun _ hn ↦ mem_diagonal_iff.2 (hn.eq_of_covBy hst)) ((hlim t).prodMk_nhds (hlim s))

end Preorder

section LinearOrder

variable [LinearOrder ι] {f : ι → E}

/-- On a time set in which any two times are finitely many successors apart, such as `ℕ` or `ℤ`, the
functions without jumps are the constant functions. -/
theorem hasNoJumps_iff_forall_eq [SuccOrder ι] [IsSuccArchimedean ι] :
    HasNoJumps f ↔ ∀ s t, f s = f t := by
  refine ⟨fun hf s t ↦ ?_, fun h ↦ ⟨continuous_of_const h, fun s t _ ↦ h t s⟩⟩
  refine ((Succ.rec_linear (p := fun r ↦ f s = f r) (fun a ↦ ?_) s t).1 rfl)
  by_cases ha : IsMax a
  · rw [ha.succ_eq]
  · rw [hf.eq_of_covBy (Order.covBy_succ_of_not_isMax ha)]

/-- A càdlàg function has no jumps if and only if its value at every time `t` is its left limit at
`t`, and also its value at the immediate predecessor of `t` when there is one. -/
theorem _root_.IsCadlag.hasNoJumps_iff [OrderTopology ι] [T2Space E] (hf : IsCadlag f) :
    HasNoJumps f ↔ ∀ t, leftLim f t = f t ∧ ∀ s, s ⋖ t → f t = f s := by
  refine ⟨fun h t ↦ ⟨h.continuous.continuousWithinAt.leftLim_eq, fun s hst ↦ h.eq_of_covBy hst⟩,
    fun h ↦ ⟨continuous_iff_continuousAt.2 fun t ↦ ?_, fun s t hst ↦ (h t).2 s hst⟩⟩
  exact hf.inseparable_leftLim_iff.1 (.of_eq (h t).1)

/-- The left value of a function without jumps is its value. -/
theorem HasNoJumps.leftLimOrPred_eq [OrderTopology ι] [T2Space E] (hf : HasNoJumps f) (t : ι) :
    leftLimOrPred f t = f t :=
  hf.continuous.continuousWithinAt.leftLimOrPred_eq fun _ hst ↦ hf.eq_of_covBy hst

/-- The jump of a function without jumps is `0` at every time. -/
theorem HasNoJumps.jump_eq_zero [OrderTopology ι] [T2Space E] [AddGroup E] (hf : HasNoJumps f)
    (t : ι) : Δ f t = 0 :=
  jump_eq_zero_iff.2 (hf.leftLimOrPred_eq t)

/-- A càdlàg function has no jumps if and only if its jump is `0` at every time. -/
theorem _root_.IsCadlag.hasNoJumps_iff_jump_eq_zero [OrderTopology ι] [T2Space E] [AddGroup E]
    (hf : IsCadlag f) : HasNoJumps f ↔ ∀ t, Δ f t = 0 := by
  refine ⟨HasNoJumps.jump_eq_zero, fun h ↦ hf.hasNoJumps_iff.2 fun t ↦ ⟨?_, fun s hst ↦ ?_⟩⟩
  · exact (continuousWithinAt_Iic_of_jump_eq_zero (hf.tendsto_nhdsLT t) (h t)).leftLim_eq
  · exact sub_eq_zero.1 (jump_of_covBy hst f ▸ h t)

end LinearOrder

end TauCeti
