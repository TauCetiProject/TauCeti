/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Serial.Basic
public import TauCeti.RingTheory.Uniserial.Submodule
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers

/-!
# Testing left seriality on local idempotents

For a complete family of orthogonal idempotents with local corners, the ideals
`Reᵢ` supply projective covers of all simple modules. As in
`CompleteOrthogonalIdempotents.isLeftBiserial_iff`, this lets us test the ring
condition on the ideals `J eᵢ`, even when some projectives repeat up to isomorphism.
-/

public section

open TauCeti

namespace CompleteOrthogonalIdempotents

universe u

/-- A ring with a complete family of orthogonal idempotents with local corners is
left serial exactly when the radical of each corresponding left ideal is uniserial. -/
theorem isLeftSerial_iff {R : Type u} [Ring R] {ι : Type*} [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (hloc : ∀ i, IsLocalRing (he.idem i).Corner) :
    IsLeftSerial R ↔ ∀ i, Std.Total (α := Submodule R
      (Ring.jacobson R • (Ideal.span {e i} : Ideal R) : Ideal R)) (· ≤ ·) := by
  have := IsSemiperfectRing.of_isLocalRing_corner he hloc
  have hproj (i : ι) := (he.idem i).projective_span_singleton
  have hend (i : ι) : IsLocalRing (Module.End R (Ideal.span {e i} : Ideal R)) := by
    have := hloc i
    exact (he.idem i).isLocalRing_end_of_isLocalRing_corner
  constructor
  · intro h i
    have := hproj i
    have := hend i
    exact (Submodule.submodule_le_total_iff_jacobson_smul _).mp
      (h.total isIndecomposableModule_of_isLocalRing_end)
  · intro h
    rw [TauCeti.isLeftSerial_iff]
    intro P _ _ _ _ hP
    obtain ⟨n, ⟨D⟩⟩ := LabelledCovers.exists_fin.{u, u} R
    obtain ⟨j, ⟨g⟩, -⟩ :=
      (D.existsUnique_nonempty_iso_projective_iff (ModuleCat.of R P)).mpr
        ⟨inferInstance, inferInstance, hP⟩
    obtain ⟨i, f, hf⟩ := he.exists_isProjectiveCover_of_isLocalRing_corner hloc (D.L j)
    obtain ⟨a, -⟩ := (D.cover j).exists_linearEquiv hf
    have := hproj i
    have := hend i
    have := (Submodule.submodule_le_total_iff_jacobson_smul _).mpr (h i)
    let b := g.toLinearEquiv.trans a
    exact b.toLinearMap.submodule_le_total_of_injective b.injective

end CompleteOrthogonalIdempotents
