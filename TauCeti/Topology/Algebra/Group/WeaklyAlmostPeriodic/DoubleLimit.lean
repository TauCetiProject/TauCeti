/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Normed.Module.WeakSpace.BoundedContinuousFunction
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# The double-limit criterion for weak almost periodicity

A bounded continuous function `f` on a topological group, or on a semigroup `M` with separately
continuous multiplication, is weakly almost periodic when its translates `y ↦ f (x * y)` form a
relatively compact set for the weak topology of `M →ᵇ 𝕜`. By Grothendieck's criterion this holds if
and only if
`limₘ limₙ f (x m * y n) = limₙ limₘ f (x m * y n)`
for all sequences `x` and `y` in `M` such that both iterated limits exist. The condition only
involves the values of `f`, and it treats the two factors alike. This has consequences that are not
visible in the definition:

* the translates `y ↦ f (x * y)` are relatively weakly compact if and only if the translates
  `x ↦ f (x * y)` are, so left and right weak almost periodicity agree;
* on a group, weak almost periodicity of `f` and of `x ↦ f (x⁻¹)` are equivalent;
* it suffices to let `x` and `y` run through dense subsets of `M`.

Products of weakly almost periodic functions are weakly almost periodic, because products of
relatively weakly compact sets of bounded continuous functions are relatively weakly compact.

All statements are about the weak closure of the set of translates.

## Main declarations

* `BoundedContinuousFunction.isCompact_closure_toWeakSpace_range_mulLeft_iff_forall_tendsto`: the
  double-limit criterion.
* `BoundedContinuousFunction.isCompact_closure_toWeakSpace_range_mulLeft_iff_forall_tendsto_mem`:
  the criterion for sequences in dense subsets.
* `BoundedContinuousFunction.isCompact_closure_toWeakSpace_range_mulLeft_iff_mulRight`: the two
  kinds of translates.
* `BoundedContinuousFunction.isCompact_closure_toWeakSpace_range_mulLeft_comp_inv_iff`: inversion.
* `BoundedContinuousFunction.isCompact_closure_toWeakSpace_range_mulLeft_mul`: products.

## References

* A. Grothendieck, *Critères de compacité dans les espaces fonctionnels généraux*,
  Amer. J. Math. 74 (1952), 168–186.
* J. F. Berglund, H. D. Junghenn and P. Milnes, *Analysis on Semigroups*, Wiley (1989), Chapter 4.
-/

public section

open Bornology Filter Set Topology
open scoped BoundedContinuousFunction Pointwise

namespace BoundedContinuousFunction

section Mul

variable {M 𝕜 : Type*} [RCLike 𝕜] [Mul M] [TopologicalSpace M] [SeparatelyContinuousMul M]
  {f : M →ᵇ 𝕜}

/-- The translates `y ↦ f (x * y)` of a bounded continuous function form a relatively weakly compact
set if and only if the translates `x ↦ f (x * y)` do. -/
@[to_additive (dont_translate := 𝕜)
  /-- The translates `y ↦ f (x + y)` of a bounded continuous function form a relatively weakly
  compact set if and only if the translates `x ↦ f (x + y)` do. -/]
theorem isCompact_closure_toWeakSpace_range_mulLeft_iff_mulRight :
    IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
      range fun x : M ↦ f.compContinuous (ContinuousMap.mulLeft x))) ↔
      IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
        range fun y : M ↦ f.compContinuous (ContinuousMap.mulRight y))) :=
  isCompact_closure_toWeakSpace_range_comm fun x y ↦ by simp

/-- **The double-limit criterion for weak almost periodicity**, tested on dense subsets `D₁` and
`D₂` of `M`. The translates `y ↦ f (x * y)` form a relatively weakly compact set if and only if, for
all sequences `x` in `D₁` and `y` in `D₂` such that the iterated limits `limₘ limₙ f (x m * y n)`
and `limₙ limₘ f (x m * y n)` both exist, these limits are equal. -/
@[to_additive (dont_translate := 𝕜)
  /-- **The double-limit criterion for weak almost periodicity**, tested on dense subsets `D₁` and
  `D₂` of `M`. The translates `y ↦ f (x + y)` form a relatively weakly compact set if and only if,
  for all sequences `x` in `D₁` and `y` in `D₂` such that the iterated limits
  `limₘ limₙ f (x m + y n)` and `limₙ limₘ f (x m + y n)` both exist, these limits are equal. -/]
theorem isCompact_closure_toWeakSpace_range_mulLeft_iff_forall_tendsto_mem {D₁ D₂ : Set M}
    (h₁ : Dense D₁) (h₂ : Dense D₂) :
    IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
      range fun x : M ↦ f.compContinuous (ContinuousMap.mulLeft x))) ↔
      ∀ x y : ℕ → M, (∀ m, x m ∈ D₁) → (∀ n, y n ∈ D₂) → ∀ (u v : ℕ → 𝕜) (a b : 𝕜),
        (∀ m, Tendsto (fun n ↦ f (x m * y n)) atTop (𝓝 (u m))) → Tendsto u atTop (𝓝 a) →
        (∀ n, Tendsto (fun m ↦ f (x m * y n)) atTop (𝓝 (v n))) → Tendsto v atTop (𝓝 b) →
        a = b := by
  have hb : IsBounded ((fun x : M ↦ f.compContinuous (ContinuousMap.mulLeft x)) '' D₁) :=
    isBounded_iff_forall_norm_le.2 ⟨‖f‖, forall_mem_image.2 fun x _ ↦ f.norm_compContinuous_le _⟩
  rw [← isCompact_closure_toWeakSpace_image_iff_range_of_dense
    (G := fun y ↦ f.compContinuous (ContinuousMap.mulRight y)) (fun x y ↦ by simp) h₁,
    isCompact_closure_toWeakSpace_iff_forall_tendsto h₂ hb]
  refine ⟨fun h x y hx hy ↦ h _ y (fun m ↦ mem_image_of_mem _ (hx m)) hy, fun h g y hg hy ↦ ?_⟩
  choose x hx hxg using hg
  simpa [← hxg] using h x y hx hy

/-- **The double-limit criterion for weak almost periodicity.** The translates `y ↦ f (x * y)` of a
bounded continuous function form a relatively weakly compact set if and only if, for all sequences
`x` and `y` such that the iterated limits `limₘ limₙ f (x m * y n)` and `limₙ limₘ f (x m * y n)`
both exist, these limits are equal. -/
@[to_additive (dont_translate := 𝕜)
  /-- **The double-limit criterion for weak almost periodicity.** The translates `y ↦ f (x + y)` of
  a bounded continuous function form a relatively weakly compact set if and only if, for all
  sequences `x` and `y` such that the iterated limits `limₘ limₙ f (x m + y n)` and
  `limₙ limₘ f (x m + y n)` both exist, these limits are equal. -/]
theorem isCompact_closure_toWeakSpace_range_mulLeft_iff_forall_tendsto :
    IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
      range fun x : M ↦ f.compContinuous (ContinuousMap.mulLeft x))) ↔
      ∀ (x y : ℕ → M) (u v : ℕ → 𝕜) (a b : 𝕜),
        (∀ m, Tendsto (fun n ↦ f (x m * y n)) atTop (𝓝 (u m))) → Tendsto u atTop (𝓝 a) →
        (∀ n, Tendsto (fun m ↦ f (x m * y n)) atTop (𝓝 (v n))) → Tendsto v atTop (𝓝 b) →
        a = b := by
  simpa using isCompact_closure_toWeakSpace_range_mulLeft_iff_forall_tendsto_mem (f := f)
    dense_univ dense_univ

/-- If the translates `y ↦ f (x * y)` and `y ↦ g (x * y)` form relatively weakly compact sets, then
so do the translates of the pointwise product `f * g`. -/
theorem isCompact_closure_toWeakSpace_range_mulLeft_mul {g : M →ᵇ 𝕜}
    (hf : IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
      range fun x : M ↦ f.compContinuous (ContinuousMap.mulLeft x))))
    (hg : IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
      range fun x : M ↦ g.compContinuous (ContinuousMap.mulLeft x)))) :
    IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
      range fun x : M ↦ (f * g).compContinuous (ContinuousMap.mulLeft x))) := by
  have h (x : M) : (f * g).compContinuous (ContinuousMap.mulLeft x) =
      f.compContinuous (ContinuousMap.mulLeft x) * g.compContinuous (ContinuousMap.mulLeft x) := by
    ext; simp
  simpa only [h] using isCompact_closure_toWeakSpace_range_mul hf hg

end Mul

/-- If the translates `y ↦ f (x + y)` and `y ↦ g (x + y)` form relatively weakly compact sets, then
so do the translates of the pointwise product `f * g`. -/
theorem isCompact_closure_toWeakSpace_range_addLeft_mul {M 𝕜 : Type*} [RCLike 𝕜]
    [Add M] [TopologicalSpace M] [SeparatelyContinuousAdd M] {f g : M →ᵇ 𝕜}
    (hf : IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
      range fun x : M ↦ f.compContinuous (ContinuousMap.addLeft x))))
    (hg : IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
      range fun x : M ↦ g.compContinuous (ContinuousMap.addLeft x)))) :
    IsCompact (closure (toWeakSpace 𝕜 (M →ᵇ 𝕜) ''
      range fun x : M ↦ (f * g).compContinuous (ContinuousMap.addLeft x))) := by
  have h (x : M) : (f * g).compContinuous (ContinuousMap.addLeft x) =
      f.compContinuous (ContinuousMap.addLeft x) * g.compContinuous (ContinuousMap.addLeft x) := by
    ext; simp
  simpa only [h] using isCompact_closure_toWeakSpace_range_mul hf hg

/-- On a group, or more generally a division monoid, the translates `y ↦ f ((x * y)⁻¹)` of the
function `x ↦ f (x⁻¹)` form a relatively weakly compact set if and only if the translates
`y ↦ f (x * y)` of `f` do. -/
@[to_additive (dont_translate := 𝕜)
  /-- On an additive group, or more generally a subtraction monoid, the translates
  `y ↦ f (-(x + y))` of the function `x ↦ f (-x)` form a relatively weakly compact set if and only
  if the translates `y ↦ f (x + y)` of `f` do. -/]
theorem isCompact_closure_toWeakSpace_range_mulLeft_comp_inv_iff {G 𝕜 : Type*} [RCLike 𝕜]
    [DivisionMonoid G] [TopologicalSpace G] [SeparatelyContinuousMul G] [ContinuousInv G]
    {f : G →ᵇ 𝕜} :
    IsCompact (closure (toWeakSpace 𝕜 (G →ᵇ 𝕜) '' range fun x : G ↦
      (f.compContinuous ⟨fun y ↦ y⁻¹, continuous_inv⟩).compContinuous (ContinuousMap.mulLeft x))) ↔
      IsCompact (closure (toWeakSpace 𝕜 (G →ᵇ 𝕜) ''
        range fun x : G ↦ f.compContinuous (ContinuousMap.mulLeft x))) := by
  -- Inversion exchanges the two factors, so the double-limit conditions correspond.
  simp only [isCompact_closure_toWeakSpace_range_mulLeft_iff_forall_tendsto, compContinuous_apply,
    ContinuousMap.coe_mk, mul_inv_rev]
  refine ⟨fun h x y u v a b hu ha hv hb ↦ ?_, fun h x y u v a b hu ha hv hb ↦
    (h (fun n ↦ (y n)⁻¹) (fun m ↦ (x m)⁻¹) v u b a hv hb hu ha).symm⟩
  exact (h (fun n ↦ (y n)⁻¹) (fun m ↦ (x m)⁻¹) v u b a (by simpa using hv) hb
    (by simpa using hu) ha).symm

end BoundedContinuousFunction
