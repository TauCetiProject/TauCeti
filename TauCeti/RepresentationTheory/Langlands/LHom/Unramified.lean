/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.Basic
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic

/-!
# Unramified L-homomorphisms

The point homomorphism of an L-homomorphism `(f, a)` is a homomorphism of L-groups over `W`
(`TauCeti.Langlands.LHom.rightHom_comp_pointHom`), so the results on
`TauCeti.Langlands.LGroup.IsUnramifiedOn` apply to it. This file expresses in terms of the crossed
cocycle `a` that it is unramified on a subgroup of `W`.

## Main results

* `TauCeti.Langlands.LHom.isUnramifiedOn_pointHom_iff`: the point homomorphism of `(f, a)` is
  unramified on `I` exactly when `a` is trivial on `I`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §15.
-/

public section

open CategoryTheory SemidirectProduct

namespace TauCeti.Langlands.LHom

universe u

/-- **Unramified L-homomorphisms.** The point homomorphism of an L-homomorphism `(f, a)` is
unramified on `I` exactly when the crossed cocycle `a` is trivial on `I`. -/
@[simp]
theorem isUnramifiedOn_pointHom_iff {E : Type u} [CommRing E] [TopologicalSpace E]
    [IsTopologicalSemiring E] {A B : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W]
    [TopologicalSpace W] {σ : W →* Aut A} {τ : W →* Aut B} (φ : LHom σ τ) {I : Subgroup W} :
    LGroup.IsUnramifiedOn (φ.pointHom : LGroup σ E →* LGroup τ E) I ↔ I ≤ φ.cocycle.ker := by
  simp [LGroup.isUnramifiedOn_iff_left_eq_one φ.rightHom_comp_pointHom, IsMemLE.le_iff_mem_imp_mem,
    CrossedCocycle.mem_ker]

end TauCeti.Langlands.LHom
