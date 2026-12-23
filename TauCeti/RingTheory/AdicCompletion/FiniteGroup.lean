/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Algebra.Module.Shrink
import TauCeti.Algebra.Group.Primary.Card
import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion
import TauCeti.NumberTheory.Padics.TensorPrimaryComponent

/-!
# The `p`-adic completion of a finite abelian group

For a prime `p`, the `p`-adic completion of a finite abelian group `M` has `p ^ v_p(#M)` elements
(`TauCeti.natCard_adicCompletion_span_singleton`). The completion is `ℤ_[p] ⊗ M`
(`PadicInt.tensorAdicCompletionEquiv`), which is the `p`-primary component `M[p^∞]`
(`TauCeti.AddCommGroup.primaryComponentEquivPadicIntTensor`), of size `p ^ v_p(#M)`
(`TauCeti.AddCommGroup.natCard_primaryComponent`).
-/

public section

namespace TauCeti

/-- **The `p`-adic completion of a finite abelian group** has `p ^ v_p(#M)` elements, as many as
the `p`-primary component of `M`. -/
theorem natCard_adicCompletion_span_singleton (M : Type*) [AddCommGroup M] [Finite M] {p : ℕ}
    (hp : p.Prime) :
    Nat.card (AdicCompletion (Ideal.span {(p : ℤ)}) M) = p ^ (Nat.card M).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Shrink.{0} M) := .of_equiv _ (equivShrink.{0} M)
  -- `PadicInt.tensorAdicCompletionEquiv` needs a type in `Type`, so pass to a `Shrink` of `M`
  rw [← Nat.card_congr
      (AdicCompletion.congr _ (Shrink.addEquiv : Shrink.{0} M ≃+ M).toIntLinearEquiv).toEquiv,
    ← Nat.card_congr (PadicInt.tensorAdicCompletionEquiv p (Shrink.{0} M)).toEquiv,
    ← Nat.card_congr (AddCommGroup.primaryComponentEquivPadicIntTensor p _ .of_finite).toEquiv,
    AddCommGroup.natCard_primaryComponent _ hp, Nat.card_congr (equivShrink.{0} M).symm]

end TauCeti
