/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic

/-!
# Paths of invertible matrices in a larger ring

Let `f : A → B` be a ring homomorphism inducing the topology of `A`, for instance the inclusion of
a subring or an isometric homomorphism of normed rings. A path in `GLₙ(B)` all of whose points come
from `GLₙ(A)` is the image of a path in `GLₙ(A)`, so its ends define the same class in the stable
component group of `A` (`TauCeti.StableComponentGroup.mk_eq_mk_of_joinedIn_range`). This allows
homotopies of invertible matrices over `A` to be written down with elements of `B`, as in the
boundary maps of `K`-theory, where `A` is an ideal with a unit adjoined.
-/

public section

open Matrix Topology

namespace TauCeti

variable {A B : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [Ring B]
  [TopologicalSpace B]

/-- If a ring homomorphism `f : A → B` induces the topology of `A`, then two invertible matrices
over `A` have the same class in the stable component group of `A` as soon as their images over `B`
are joined by a path of images of invertible matrices over `A`. -/
theorem StableComponentGroup.mk_eq_mk_of_joinedIn_range {f : A →+* B} (hf : IsInducing f) {n : ℕ}
    {u v : GL (Fin n) A}
    (h : JoinedIn (Set.range (Units.map (f.mapMatrix (m := Fin n)).toMonoidHom))
      (Units.map (f.mapMatrix (m := Fin n)).toMonoidHom u)
      (Units.map (f.mapMatrix (m := Fin n)).toMonoidHom v)) :
    mk A n u = mk A n v := by
  have hF : IsInducing (Units.map (f.mapMatrix (m := Fin n)).toMonoidHom) :=
    (hf.matrix_map (m := Fin n) (n := Fin n)).units_map
  rw [← Set.image_univ, hF.joinedIn_image (Set.mem_univ u) (Set.mem_univ v)] at h
  refine mk_eq_mk_iff.2 ⟨n, le_rfl, ?_⟩
  rw [stabilizeGL_refl, MonoidHom.id_apply]
  exact h.joined.inv_mul_mem_connectedComponentOfOne

end TauCeti
