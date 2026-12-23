/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix

import TauCeti.Algebra.Group.Hom.Conj
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Lattices in matrix representations

Let `K` be a commutative algebra over a commutative ring `O`. A representation
`u : G →* Matrix n n O` is a *lattice in* `r : G →* Matrix n n K` (`MonoidHom.IsLatticeIn`) if
one `P ∈ GL n K` conjugates every `r g` to the image of `u g` in `Matrix n n K`. This is the
matrix form of an integral model: for a continuous representation on a vector space with a
stable lattice `Λ`, `TauCeti.GaloisLattice.IntegralModel` records `Λ`, and
`TauCeti.GaloisLattice.IntegralModel.toGL` is the matrix form in a basis of `Λ`.

## Main definitions

* `MonoidHom.IsLatticeIn`: `u` is conjugate to `r` in `GL n K`.

## Main results

* `MonoidHom.isLatticeIn_iff`: the defining property of `MonoidHom.IsLatticeIn`.
* `MonoidHom.IsLatticeIn.charpoly_eq_map`: a lattice has the same characteristic polynomials.
* `MonoidHom.IsLatticeIn.exists_algHom`: an `O`-algebra map `Matrix n n O → Matrix n n K`
  sending `u g` to `r g` and keeping traces and determinants, injective when `O → K` is.
* `MonoidHom.IsLatticeIn.trace_eq`, `MonoidHom.IsLatticeIn.det_eq`,
  `MonoidHom.IsLatticeIn.det_one_sub`: it has the same traces and determinants, and the same
  determinants `det (1 - r g)`.
* `MonoidHom.IsLatticeIn.eq_one`: if `O → K` is injective, it is trivial where `r` is.
* `MonoidHom.IsLatticeIn.continuous`: if `O` has the topology induced from `K`, it is continuous
  when `r` is.
* `MonoidHom.exists_conj_apply_eq_map_of_mem`: if the entries of all `P⁻¹ * r g * P` lie in a
  subalgebra `A`, then `P` conjugates `r` to a representation with entries in `A`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean`, declarations
`New.Selmer.IsLatticeIn`, `New.Selmer.IsLatticeIn.charpoly_eq_map`. The trace, determinant,
triviality and continuity statements are adapted from `New.Selmer.IsLatticeIn.trace_eq`,
`New.Selmer.IsLatticeIn.exists_algHom`, `New.Selmer.IsLatticeIn.eq_one` and
`New.Selmer.IsLatticeIn.continuous` in
`src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean` and from
`New.Selmer.IsLatticeIn.det_one_sub` in `src/New/Congruences/FirstOrder/RibetElement.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

variable {G n : Type*} [Fintype n] [DecidableEq n]

namespace MonoidHom

variable {O K : Type*} [CommRing O] [CommRing K]

variable [Algebra O K]

/-- The representation `u` with entries in `O` is a *lattice in* `r`: there is one `P ∈ GL n K`
with `P⁻¹ * r g * P = u g` for every `g`, where `u g` is read in `K` through `algebraMap O K`. -/
def IsLatticeIn [Monoid G] (u : G →* Matrix n n O) (r : G →* Matrix n n K) : Prop :=
  ∃ P : GL n K, ∀ g, (P⁻¹).val * r g * P.val = (u g).map (algebraMap O K)

/-- The defining property of `MonoidHom.IsLatticeIn`: one `P ∈ GL n K` conjugates every `r g` to
the image of `u g`. -/
theorem isLatticeIn_iff [Monoid G] {u : G →* Matrix n n O} {r : G →* Matrix n n K} :
    u.IsLatticeIn r ↔ ∃ P : GL n K, ∀ g, (P⁻¹).val * r g * P.val = (u g).map (algebraMap O K) :=
  (Iff.rfl)

/-- If `u` is a lattice in `r`, then the characteristic polynomial of `r g` is the image of that
of `u g`. -/
theorem IsLatticeIn.charpoly_eq_map [Monoid G] {u : G →* Matrix n n O} {r : G →* Matrix n n K}
    (h : u.IsLatticeIn r) (g : G) :
    (r g).charpoly = (u g).charpoly.map (algebraMap O K) := by
  obtain ⟨P, hP⟩ := h
  rw [← charpoly_map, ← hP g, coe_units_inv, charpoly_units_conj']

/-- If the entries of `P⁻¹ * r g * P` lie in a subalgebra `A` for every `g`, then there is a
representation `u` with entries in `A` and `P⁻¹ * r g * P = u g` in `Matrix n n K`; in particular
`u.IsLatticeIn r` (`MonoidHom.isLatticeIn_iff`). -/
theorem exists_conj_apply_eq_map_of_mem [Monoid G] {R : Type*} [CommRing R] [Algebra R K]
    {A : Subalgebra R K} (r : G →* Matrix n n K) (P : GL n K)
    (h : ∀ g i j, ((P⁻¹).val * r g * P.val) i j ∈ A) :
    ∃ u : G →* Matrix n n A, ∀ g, (P⁻¹).val * r g * P.val = (u g).map (algebraMap A K) := by
  -- Lift the conjugate `r.conj P⁻¹` through the injective entrywise inclusion
  -- `Matrix n n A →* Matrix n n K`.
  let f : Matrix n n A →* Matrix n n K := (algebraMap A K).mapMatrix.toMonoidHom
  have hf (M : Matrix n n A) : f M = M.map (algebraMap A K) := RingHom.mapMatrix_apply _ M
  have hinj : Function.Injective f := fun M N hMN ↦
    map_injective (FaithfulSMul.algebraMap_injective A K) (by rwa [hf, hf] at hMN)
  obtain ⟨u, hu, -⟩ := (existsUnique_comp_eq_iff_of_injective (r.conj P⁻¹) f hinj).mpr fun g ↦ by
    obtain ⟨M, hM⟩ := Subalgebra.exists_map_algebraMap_eq (M := r.conj P⁻¹ g)
      (by simpa only [conj_inv_apply] using h g)
    exact ⟨M, by rw [hf, hM]⟩
  exact ⟨u, fun g ↦ by rw [← conj_inv_apply, ← hf, ← MonoidHom.comp_apply, hu]⟩

namespace IsLatticeIn

variable [Monoid G] {u : G →* Matrix n n O} {r : G →* Matrix n n K}

/-- A lattice `u` in `r` comes with the `O`-algebra map `M ↦ P * M * P⁻¹` from `Matrix n n O` to
`Matrix n n K`, with `M` read in `K`: it sends `u g` to `r g`, keeps traces and determinants, and
is injective when `O → K` is. -/
theorem exists_algHom (h : u.IsLatticeIn r) :
    ∃ f : Matrix n n O →ₐ[O] Matrix n n K, (∀ g, f (u g) = r g) ∧
      (∀ M, (f M).trace = algebraMap O K M.trace) ∧ (∀ M, (f M).det = algebraMap O K M.det) ∧
      (FaithfulSMul O K → Function.Injective f) := by
  obtain ⟨P, hP⟩ := isLatticeIn_iff.1 h
  let c : Matrix n n K ≃ₐ[O] Matrix n n K :=
    { toFun A := P.val * A * (P⁻¹).val
      invFun A := (P⁻¹).val * A * P.val
      left_inv A := by simp [mul_assoc]
      right_inv A := by simp [mul_assoc]
      map_mul' A B := by simp [mul_assoc]
      map_add' A B := by simp [mul_add, add_mul]
      map_smul' a A := by simp }
  have hf (M : Matrix n n O) : (c.toAlgHom.comp (Algebra.ofId O K).mapMatrix) M =
      P.val * M.map (algebraMap O K) * (P⁻¹).val := rfl
  refine ⟨c.toAlgHom.comp (Algebra.ofId O K).mapMatrix, fun g ↦ ?_, fun M ↦ ?_, fun M ↦ ?_,
    fun _ ↦ c.injective.comp fun M N hMN ↦ map_injective (FaithfulSMul.algebraMap_injective O K)
      hMN⟩
  · rw [hf, ← hP g]
    simp [mul_assoc]
  · rw [hf, trace_units_conj, AddMonoidHom.map_trace]
  · rw [hf, det_units_conj, RingHom.map_det, RingHom.mapMatrix_apply]

/-- A lattice has the traces of the representation. -/
theorem trace_eq (h : u.IsLatticeIn r) (g : G) :
    (r g).trace = algebraMap O K (u g).trace := by
  obtain ⟨f, hf, htr, -⟩ := h.exists_algHom
  rw [← hf g, htr]

/-- A lattice has the determinants of the representation. -/
theorem det_eq (h : u.IsLatticeIn r) (g : G) :
    (r g).det = algebraMap O K (u g).det := by
  obtain ⟨f, hf, -, hdet, -⟩ := h.exists_algHom
  rw [← hf g, hdet]

/-- The determinant `det (1 - r g)` is the image of `det (1 - u g)`. -/
theorem det_one_sub (h : u.IsLatticeIn r) (g : G) :
    (1 - r g).det = algebraMap O K (1 - u g).det := by
  obtain ⟨f, hf, -, hdet, -⟩ := h.exists_algHom
  rw [← hdet, map_sub, map_one, hf]

/-- If `O → K` is injective, a lattice is trivial wherever the representation is. -/
theorem eq_one [FaithfulSMul O K] (h : u.IsLatticeIn r) {g : G} (hg : r g = 1) : u g = 1 := by
  obtain ⟨f, hf, -, -, hinj⟩ := h.exists_algHom
  exact hinj inferInstance (by rw [hf, hg, map_one])

/-- If `O` carries the topology induced from `K`, a lattice in a continuous representation is
continuous. -/
theorem continuous [TopologicalSpace G] [TopologicalSpace O] [TopologicalSpace K]
    [IsTopologicalRing K] (hO : Topology.IsInducing (algebraMap O K)) (h : u.IsLatticeIn r)
    (hr : Continuous r) : Continuous u := by
  obtain ⟨P, hP⟩ := isLatticeIn_iff.1 h
  rw [hO.matrix_map.continuous_iff]
  simp_rw [Function.comp_def, ← hP]
  exact (continuous_const.matrix_mul hr).matrix_mul continuous_const

end IsLatticeIn

end MonoidHom
