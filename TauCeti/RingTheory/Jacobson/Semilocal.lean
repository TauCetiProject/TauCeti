/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Semilocal rings

A ring is semilocal if its quotient by the Jacobson radical is semisimple.
Semilocality is invariant under passing to the opposite ring.
-/

public section

namespace TauCeti

/-- A ring is semilocal if its quotient by the Jacobson radical is semisimple. -/
@[mk_iff]
class IsSemilocalRing (R : Type*) [Ring R] : Prop where
  /-- The quotient by the Jacobson radical is semisimple. -/
  isSemisimpleRing : IsSemisimpleRing (R ⧸ Ring.jacobson R)

attribute [instance] IsSemilocalRing.isSemisimpleRing

/-- A ring is semilocal if and only if its opposite is semilocal. -/
theorem isSemilocalRing_mulOpposite_iff (R : Type*) [Ring R] :
    IsSemilocalRing Rᵐᵒᵖ ↔ IsSemilocalRing R := by
  rw [isSemilocalRing_iff, isSemilocalRing_iff,
    TauCeti.Ring.isSemisimpleRing_quotient_jacobson_mulOpposite_iff]

/-- The opposite of a semilocal ring is semilocal. -/
instance (R : Type*) [Ring R] [IsSemilocalRing R] : IsSemilocalRing Rᵐᵒᵖ :=
  (isSemilocalRing_mulOpposite_iff R).mpr ‹IsSemilocalRing R›

end TauCeti
