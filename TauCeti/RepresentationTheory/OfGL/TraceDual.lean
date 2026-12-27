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
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.Algebra.Lie.SpecialLinear.TraceForm
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.LinearAlgebra.BilinearForm.Transfer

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
along `Algebra.trace (ZMod p) k`. Injectivity combines the nondegeneracy of the trace form of
trace-zero matrices (`LieAlgebra.SpecialLinear.traceForm_nondegenerate`) with the fact that transfer
along the nonzero trace of `k` over `ZMod p` preserves left separation
(`LinearMap.separatingLeft_compBilinForm_iff`). Bijectivity then follows by counting, since an
elementary abelian `p`-group has as many homomorphisms to `ZMod p` as elements
(`TauCeti.natCard_addMonoidHom_zmod`).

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

variable {k : Type*} [Field k] [Algebra (ZMod p) k]

/-- **The prime-field trace form on `ad⁰` is perfect.** For a finite field `k` of characteristic
`p` and a matrix size `n` that is nonzero in `k`, every additive homomorphism from the trace-zero
matrices to `ZMod p` is `Y ↦ Tr_{k/𝔽_p} (tr (X Y))` for exactly one trace-zero `X`. -/
theorem adZeroTraceDual_bijective [Fact p.Prime] [Finite k] (hn : (Fintype.card n : k) ≠ 0) :
    Function.Bijective (adZeroTraceDual (n := n) (k := k) p) := by
  classical
  have hp : (p : k) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) k), ZMod.natCast_self, map_zero]
  have hnr : IsLeftRegular (Fintype.card n : k) := (isUnit_iff_ne_zero.2 hn).isRegular.left
  -- The trace form of `k`-valued trace-zero matrices is left-separating, as `sl n k` is.
  have hB : ((traceBilinForm k n).restrict (LinearMap.ker (traceLinearMap n k k))).SeparatingLeft :=
    fun Z hZ ↦ by
      have h0 : (⟨Z, LieAlgebra.SpecialLinear.mem_sl_iff.2 (LinearMap.mem_ker.1 Z.property)⟩ :
          LieAlgebra.SpecialLinear.sl n k) = 0 :=
        (LieAlgebra.SpecialLinear.traceForm_nondegenerate k n hnr).1 _ fun Y ↦ by
          simpa [traceBilinForm_apply] using
            hZ ⟨Y, LinearMap.mem_ker.2 (LieAlgebra.SpecialLinear.mem_sl_iff.1 Y.property)⟩
      exact Subtype.ext (congrArg Subtype.val h0)
  refine Function.Injective.bijective_of_nat_card_le (fun X X' hXX' ↦ ?_) ?_
  · -- Transfer along the nonzero trace of `k / 𝔽_p` keeps the form left-separating.
    rw [← sub_eq_zero]
    refine (LinearMap.separatingLeft_compBilinForm_iff (Algebra.trace_ne_zero (ZMod p) k)).2 hB
      _ fun Y ↦ ?_
    change adZeroTraceDual p (X - X') Y = 0
    rw [map_sub, sub_apply, hXX', sub_self]
  · rw [natCard_addMonoidHom_zmod (Module.nsmul_eq_zero_of_natCast_eq_zero hp)]

end Field

end TauCeti
