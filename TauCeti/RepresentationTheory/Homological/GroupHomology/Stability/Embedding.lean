/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.Conjugation

/-!
# Homology of general linear groups along embeddings of index types

An embedding `e : n ↪ m` of finite index types induces a homomorphism `GL n R →* GL m R`, extension
by the identity (`Function.Embedding.extendGL`). Any two embeddings differ by a permutation of `m`,
so these homomorphisms are conjugate by a permutation matrix, and on homology with trivial
coefficients they all induce the same map (`TauCeti.groupHomology.map_extendGL_eq`).

For instance the upper left inclusion `g ↦ diag(g, 1)`, which is the stabilization
`TauCeti.stabilizeGL` (`Function.Embedding.extendGL_castLEEmb`), and the lower right inclusion
`g ↦ diag(1, g)` agree on homology. The first is the map of homological stability, while the second
arises when `GL_n(R)` acts on the complex of unimodular frames of `Rⁿ`, as the inclusion of the
matrices fixing the first basis vectors and the first coordinates.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  §§3–4.
-/

public section

open Matrix

universe u v

namespace TauCeti.groupHomology

/-- **The homology of general linear groups does not depend on the embedding of index types.** Any
two embeddings `e e' : n ↪ m` induce, by extension by the identity, the same map
`H_q(GL n R, V) ⟶ H_q(GL m R, V)` on homology with trivial coefficients. -/
theorem map_extendGL_eq {n m : Type v} {k R : Type (max u v)} [CommRing k] [Ring R] [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] (V : Type (max u v)) [AddCommGroup V] [Module k V]
    (e e' : n ↪ m) (q : ℕ) :
    _root_.groupHomology.map (e.extendGL R)
        (Rep.isIntertwiningMap_trivial (R := k) V _).toRes q =
      _root_.groupHomology.map (e'.extendGL R)
        (Rep.isIntertwiningMap_trivial (R := k) V _).toRes q := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e e' e.injective e'.injective
  have he : e.trans σ.toEmbedding = e' := Function.Embedding.ext hσ
  refine map_trivial_eq_of_conj V (permutationGL σ)⁻¹ (fun u ↦ ?_) q
  rw [inv_inv, e.permutationGL_mul_extendGL_mul_inv, he]

end TauCeti.groupHomology
