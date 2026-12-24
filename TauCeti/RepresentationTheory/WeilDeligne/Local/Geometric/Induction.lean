/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Geometric.Induction
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Extension

/-!
# Geometricity along a finite extension of local fields

Let `L/K` be a finite extension of nonarchimedean local fields, embedded in a separable closure of
`K` by `ι`, with residue fields of cardinalities `q_K` and `q_L = q_K ^ f`. Let `ρ` be a
finite-dimensional representation of the Weil group `W_L` with open kernel, over a field of
characteristic zero. This file specializes `Representation.isGeometric_coind_iff` to the inclusion
`TauCeti.ClassFieldTheory.weilTransfer K L ι : W_L → W_K`:

* the representation of `W_K` induced from `ρ` is geometric relative to `q_K` exactly when `ρ` is
  geometric relative to `q_L`;
* if `w ∈ W_K` and `w' ∈ W_L` have the same degree, then the weights of the induced representation
  at `w`, relative to `q_K`, are those of `ρ(w')`, relative to `q_L`, each repeated `[L : K]` times.

Similarly a representation of `W_K` is geometric relative to `q_K` exactly when its restriction to
`W_L` is geometric relative to `q_L`. Hence induction and restriction of Weil–Deligne parameters
along `L/K` preserve and reflect geometricity, each parameter being measured by the residue field of
its own local field.

## Main results

* `TauCeti.ClassFieldTheory.isGeometric_coind_weilTransfer_iff`,
  `TauCeti.ClassFieldTheory.weightMultiset_coind_weilTransfer_apply`: induction.
* `TauCeti.ClassFieldTheory.isGeometric_comp_weilTransfer_iff`: restriction.
* `TauCeti.LocalWeilDeligneParameter.isGeometric_ind_r_iff`,
  `TauCeti.LocalWeilDeligneParameter.isGeometric_restrict_r_iff`: Weil–Deligne parameters.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §3.2, proof of Proposition 3.10(2).
-/

public section

open Module Representation
open _root_.ValuativeRel

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  (ι : L →ₐ[K] SeparableClosure K) {E V : Type*} [Field E] [Algebra ℚ E] [AddCommGroup V]
  [Module E V] [FiniteDimensional E V]

namespace ClassFieldTheory

section Induction

variable {ρ : Representation E (WeilGroup L) V}

/-- **Induction along `L/K` and geometricity.** For a representation `ρ` of `W_L` with open kernel,
the representation of `W_K` induced from `ρ` is geometric relative to the cardinality `q_K` of the
residue field of `K` exactly when `ρ` is geometric relative to `q_L`. -/
theorem isGeometric_coind_weilTransfer_iff (hρ : IsOpen (ρ.ker : Set (WeilGroup L))) :
    (coind (weilTransfer K L ι) ρ).IsGeometric (Nat.card 𝓀[K]) ↔
      ρ.IsGeometric (Nat.card 𝓀[L]) := by
  rw [isGeometric_coind_iff (injective_weilTransfer K L ι)
    (ker_weilDegree_comp_weilTransfer ι ▸ finite_image_ker_weilDegree ρ hρ)
    inertiaDegree_pos.ne' (Nat.cast_nonneg _)
    (range_weilDegree_comp_weilTransfer ι), natCard_residueField K L, Nat.cast_pow]

/-- **The weights of a representation induced along `L/K`.** Let `w ∈ W_K` and `w' ∈ W_L` have the
same degree. Then the weights of the representation induced from `ρ` at `w`, relative to `q_K`, are
those of `ρ(w')`, relative to `q_L`, each with its multiplicity multiplied by `[L : K]`. -/
theorem weightMultiset_coind_weilTransfer_apply (hρ : IsOpen (ρ.ker : Set (WeilGroup L)))
    {w : WeilGroup K} {w' : WeilGroup L} (h : weilDegree K w = weilDegree L w') :
    weightMultiset (Nat.card 𝓀[K]) (coind (weilTransfer K L ι) ρ w) =
      finrank K L • weightMultiset (Nat.card 𝓀[L]) (ρ w') := by
  rw [weightMultiset_coind_apply (injective_weilTransfer K L ι)
    (ker_weilDegree_comp_weilTransfer ι ▸ finite_image_ker_weilDegree ρ hρ)
    (f := inertiaDegree K L) (w' := w')
    inertiaDegree_pos.ne' (Nat.cast_nonneg _) (by rw [weilDegree_weilTransfer, h]),
    index_range_weilTransfer, natCard_residueField K L, Nat.cast_pow]

end Induction

/-- **Restriction along `L/K` and geometricity.** A representation of `W_K` with open kernel is
geometric relative to `q_K` exactly when its restriction to `W_L` is geometric relative to `q_L`. -/
theorem isGeometric_comp_weilTransfer_iff {ρ : Representation E (WeilGroup K) V}
    (hρ : IsOpen (ρ.ker : Set (WeilGroup K))) :
    Representation.IsGeometric (ρ.comp (weilTransfer K L ι)) (Nat.card 𝓀[L]) ↔
      ρ.IsGeometric (Nat.card 𝓀[K]) := by
  rw [natCard_residueField K L, Nat.cast_pow]
  exact isGeometric_comp_iff (finite_image_ker_weilDegree ρ hρ) _ inertiaDegree_pos.ne'
    (Nat.cast_nonneg _) (range_weilDegree_comp_weilTransfer ι)

end ClassFieldTheory

namespace LocalWeilDeligneParameter

/-- The Weil action of the parameter of `K` induced from a parameter `D'` of `L` is geometric
relative to `q_K` exactly when that of `D'` is geometric relative to `q_L`. -/
-- Not `@[simp]`: the simp lemma `ind_r` rewrites the left-hand side, so `simpNF` rejects the tag.
theorem isGeometric_ind_r_iff (hq : (Nat.card 𝓀[K] : E) ≠ 0)
    (D' : LocalWeilDeligneParameter L E V) :
    (ind ι hq D').r.IsGeometric (Nat.card 𝓀[K]) ↔ D'.r.IsGeometric (Nat.card 𝓀[L]) := by
  rw [ind_r]
  exact ClassFieldTheory.isGeometric_coind_weilTransfer_iff ι D'.isOpen_ker

/-- The Weil action of the restriction to `L` of a parameter `D` of `K` is geometric relative to
`q_L` exactly when that of `D` is geometric relative to `q_K`. -/
@[simp]
theorem isGeometric_restrict_r_iff (D : LocalWeilDeligneParameter K E V) :
    (restrict ι D).r.IsGeometric (Nat.card 𝓀[L]) ↔ D.r.IsGeometric (Nat.card 𝓀[K]) := by
  rw [← ClassFieldTheory.isGeometric_comp_weilTransfer_iff ι D.isOpen_ker]
  simp [isGeometric_iff]

end LocalWeilDeligneParameter

end TauCeti
