/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.FieldTheory.Finite.Trace
import TauCeti.Algebra.Lie.SpecialLinear.TraceForm
import TauCeti.RingTheory.Trace.Dual

/-!
# The trace form on `ad⁰` with values in the prime field

Let `k` be a finite field of characteristic `p`, regarded as a `ZMod p`-algebra, and let `ad⁰` be
the trace-zero `n × n` matrices over `k`. The pairing

```text
⟨X, Y⟩ = Tr_{k/𝔽_p} (tr (X Y))
```

takes values in the prime field `ZMod p`. It is defined, and invariant under the adjoint action,
for any commutative `ZMod p`-algebra `k`. When the matrix size `n` is nonzero in `k`, it identifies
`ad⁰` with its additive dual: the map `X ↦ ⟨X, -⟩` from `ad⁰` to the additive homomorphisms
`ad⁰ →+ ZMod p` is bijective. The pairing is invariant under the adjoint action of any
`ρ : G →* GL_n(k)`. Composed with a trivialization `ZMod p ≃ μ_p` this is the self-duality
`ad⁰ ρ ≅ Hom(ad⁰ ρ, μ_p)` that local and global Tate duality use for the trace-zero adjoint of a
residual Galois representation when the base field contains the `p`-th roots of unity.

The pairing is the transfer `LinearMap.compBilinForm` of the trace form of trace-zero matrices
along `Algebra.trace (ZMod p) k`. Bijectivity composes three existing equivalences: the trace
duality of `sl n k` with its `k`-linear dual (`LieAlgebra.SpecialLinear.traceDuality`), the
identification of `k`-linear and `ZMod p`-linear duals through the perfect trace of `k` over
`ZMod p` (`LinearMap.dualTransferEquiv`), and the identification of `ZMod p`-linear maps with
additive homomorphisms (`AddMonoidHom.toZModLinearMapEquiv`).

## Main definitions

* `TauCeti.adZeroTraceDual p`: the map `X ↦ (Y ↦ Tr_{k/𝔽_p} (tr (X Y)))`.

## Main results

* `TauCeti.adZeroTraceDual_bijective`: for finite `k` and `n` nonzero in `k`, the map is a bijection
  onto `ad⁰ →+ ZMod p`.
* `TauCeti.adZeroTraceDual_adZeroRepresentation`: the pairing is invariant under `ad⁰ ρ`.
* `TauCeti.adZeroTraceDual_adZeroRepresentation_eq_adZeroTraceDual_inv`: the adjoint of
  `ad⁰ ρ(g)` is `ad⁰ ρ(g⁻¹)`.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

variable {n k : Type*} [Fintype n] [CommRing k] (p : ℕ) [Algebra (ZMod p) k]

/-- The trace form of trace-zero matrices over `k`, followed by the trace of `k` over `ZMod p`:
the map sending `X` to the additive homomorphism `Y ↦ Tr_{k/𝔽_p} (tr (X Y))`. It is the transfer
`LinearMap.compBilinForm` of the restricted trace form `TauCeti.traceBilinForm` along
`Algebra.trace`, regarded as a map of additive groups. -/
def adZeroTraceDual :
    LinearMap.ker (traceLinearMap n k k) →+ (LinearMap.ker (traceLinearMap n k k) →+ ZMod p) :=
  LinearMap.toAddMonoidHom'.comp ((Algebra.trace (ZMod p) k).compBilinForm
    ((traceBilinForm k n).restrict (LinearMap.ker (traceLinearMap n k k)))).toAddMonoidHom

@[simp]
theorem adZeroTraceDual_apply (X Y : LinearMap.ker (traceLinearMap n k k)) :
    adZeroTraceDual p X Y =
      Algebra.trace (ZMod p) k (trace ((X : Matrix n n k) * (Y : Matrix n n k))) := by
  simp [adZeroTraceDual, traceBilinForm_apply]

/-- **The prime-field trace form on `ad⁰` is invariant** under the adjoint action of any
`ρ : G →* GL_n(k)`: `⟨ρ(g) X ρ(g)⁻¹, ρ(g) Y ρ(g)⁻¹⟩ = ⟨X, Y⟩`. -/
theorem adZeroTraceDual_adZeroRepresentation [DecidableEq n] {G : Type*} [Monoid G]
    (ρ : G →* GL n k) (g : G) (X Y : LinearMap.ker (traceLinearMap n k k)) :
    adZeroTraceDual p (adZeroRepresentation ρ g X) (adZeroRepresentation ρ g Y) =
      adZeroTraceDual p X Y := by
  rw [adZeroTraceDual_apply, adZeroTraceDual_apply, coe_adZeroRepresentation_apply,
    coe_adZeroRepresentation_apply, ← adRepresentation_apply_mul, trace_adRepresentation]

/-- **The adjoint of `ad⁰ ρ(g)` for the prime-field trace form** is `ad⁰ ρ(g⁻¹)`:
`⟨ρ(g) X ρ(g)⁻¹, Y⟩ = ⟨X, ρ(g)⁻¹ Y ρ(g)⟩`. -/
theorem adZeroTraceDual_adZeroRepresentation_eq_adZeroTraceDual_inv [DecidableEq n]
    {G : Type*} [Group G] (ρ : G →* GL n k) (g : G) (X Y : LinearMap.ker (traceLinearMap n k k)) :
    adZeroTraceDual p (adZeroRepresentation ρ g X) Y =
      adZeroTraceDual p X (adZeroRepresentation ρ g⁻¹ Y) := by
  rw [← adZeroTraceDual_adZeroRepresentation p ρ g X, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel, map_one, one_apply_eq_self]

section Field

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] [Algebra (ZMod p) k]

/-- **The prime-field trace form on `ad⁰` is perfect.** For a finite field `k` of characteristic
`p` and a matrix size `n` that is nonzero in `k`, every additive homomorphism from the trace-zero
matrices to `ZMod p` is `Y ↦ Tr_{k/𝔽_p} (tr (X Y))` for exactly one trace-zero `X`. -/
theorem adZeroTraceDual_bijective [Fact p.Prime] [Finite k] (hn : (Fintype.card n : k) ≠ 0) :
    Function.Bijective (adZeroTraceDual (n := n) (k := k) p) := by
  classical
  let := invertibleOfNonzero hn
  -- The trace-zero matrices as a kernel and as `sl n k` are the same submodule.
  let e : LinearMap.ker (traceLinearMap n k k) ≃ₗ[k] LieAlgebra.SpecialLinear.sl n k :=
    LinearEquiv.ofEq _ (LieAlgebra.SpecialLinear.sl n k).toSubmodule <| by
      ext X
      simp [LieAlgebra.SpecialLinear.mem_sl_iff]
  have he (X : LinearMap.ker (traceLinearMap n k k)) : (e X).val = X.val :=
    LinearEquiv.coe_ofEq_apply _ X
  have h : AddMonoidHom.toZModLinearMapEquiv p ∘ adZeroTraceDual (n := n) (k := k) p =
      (Algebra.trace (ZMod p) k).dualTransferEquiv ∘ e.dualMap ∘
        LieAlgebra.SpecialLinear.traceDuality k n ∘ e := by
    ext X Y
    simp [AddMonoidHom.toZModLinearMapEquiv, he]
  refine ((AddMonoidHom.toZModLinearMapEquiv p).bijective.of_comp_iff' _).1 ?_
  rw [h]
  exact (Algebra.trace (ZMod p) k).dualTransferEquiv.bijective.comp
    (e.dualMap.bijective.comp
      ((LieAlgebra.SpecialLinear.traceDuality k n).toLinearEquiv.bijective.comp e.bijective))

end Field

end TauCeti
