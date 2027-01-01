/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Algebra.FreeAlgebra.TruncatedMagnus
public import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# The topology of the truncated Magnus algebras

Over a topological ring `R`, the truncated Magnus algebra `TauCeti.TruncatedMagnusAlgebra R X d`
carries the module topology. For finitely many variables it is a finite free `R`-module, and this
is the product topology on the coefficients of the words. We show that the truncated Magnus
algebra on finitely many variables is a topological ring, and that it is Hausdorff over a
Hausdorff ring.
-/

public section

namespace TauCeti.TruncatedMagnusAlgebra

variable (R : Type*) [CommRing R] [TopologicalSpace R] (X : Type*) (d : ℕ)

/-- A truncated Magnus algebra over a topological ring `R` carries the module topology. For
finitely many variables it is a finite free `R`-module, and this is the product topology on the
coefficients of the words. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (TruncatedMagnusAlgebra R X d) :=
  moduleTopology R _

instance : IsModuleTopology R (TruncatedMagnusAlgebra R X d) :=
  ⟨rfl⟩

/-- A truncated Magnus algebra on finitely many variables over a topological ring is a topological
ring. -/
instance [IsTopologicalRing R] [Finite X] : IsTopologicalRing (TruncatedMagnusAlgebra R X d) :=
  IsModuleTopology.isTopologicalRing R _

/-- A truncated Magnus algebra over a Hausdorff topological ring is Hausdorff. -/
instance [IsTopologicalSemiring R] [T2Space R] : T2Space (TruncatedMagnusAlgebra R X d) :=
  ModuleTopology.t2Space (basisWords R X d)

end TauCeti.TruncatedMagnusAlgebra
