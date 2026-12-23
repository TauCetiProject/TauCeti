/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Yoneda.VertexSimple

/-!
# Graded and ungraded Ext for the one-arrow quiver

Give the path algebra of `1 ⟶ 2` its path-length grading, and let `S₁` and `S₂` be the graded
vertex simples at the source and at the target. The graded projective resolution of `S₁` is

```text
0 ⟶ P₂{1} ⟶ P₁ ⟶ S₁ ⟶ 0,
```

with `P₂{1} ⟶ P₁` right multiplication by the arrow. It gives `Ext¹(S₁, S₂{j}) = k` for `j = 1`
and `0` for `j ≠ 1`, while `Ext⁰(S₁, S₂{j}) = 0` for every `j`. The ungraded groups of the same pair
are `Ext¹(S₁, S₂) = k` and `Ext⁰(S₁, S₂) = 0`. So in both degrees the sum of the graded groups over
all internal degrees is the ungraded group, and in degree one the sum is concentrated in `j = 1`.
The pair is a graded Ext comparison pair by
`TauCeti.PathAlgebra.isGradedExtComparison_gradedVertexSimple`. By contrast,
`TauCeti/RepresentationTheory/Quiver/TwoLoop/GradedExt.lean` gives a cyclic graded module over the
two-loop quiver for which the two sides differ.

These are the cases `i = 1`, `j = 2` of the Ext groups between vertex simples of an arbitrary finite
quiver, computed in `TauCeti/RepresentationTheory/Quiver/PathAlgebra/Yoneda/VertexSimple.lean`.

## Main results

* `TauCeti.Quiver.Kronecker.shortExact_gradedVertexSimple_src_A2`: the graded projective
  resolution of `S₁`.
* `TauCeti.Quiver.Kronecker.finrank_gradedExt_one_src_tgt_A2`: the graded groups
  `Ext¹(S₁, S₂{j})`, and `TauCeti.Quiver.Kronecker.finrank_directSum_gradedExt_one_src_tgt_A2` their
  sum.
* `TauCeti.Quiver.Kronecker.finrank_ext_one_src_tgt_A2`: the ungraded group `Ext¹(S₁, S₂)`.
* `TauCeti.Quiver.Kronecker.subsingleton_gradedExt_zero_src_tgt_A2` and
  `TauCeti.Quiver.Kronecker.subsingleton_ext_zero_src_tgt_A2`: the vanishing in degree zero.

## References

* I. Assem, D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras I*, Chapter III, Sections 2--3, for the projective resolution of a vertex simple.
* Z. Dancso and A. Licata, *Koszul algebras and flow lattices*, Section 2.2, for the shift
  convention.
-/

public section

noncomputable section

namespace TauCeti.Quiver.Kronecker

open CategoryTheory CategoryTheory.Abelian PathAlgebra
open scoped _root_.DirectSum

universe t t' u v

variable {A : Type v} [Unique A]

/-- The only arrow out of the source of `1 ⟶ 2` is the arrow to the target. -/
private theorem sigma_hom_src_eq (b : (l : Kronecker A) × (src ⟶ l)) :
    b = ⟨tgt, arrow default⟩ := by
  have : Subsingleton ((src : Kronecker A) ⟶ tgt) := by
    let _ : Fintype A := Unique.fintype
    rw [← Fintype.card_le_one_iff_subsingleton, card_hom_src_tgt, Fintype.card_unique]
  obtain ⟨_ | _, b⟩ := b
  · exact isEmptyElim b
  · exact congrArg _ (Subsingleton.elim _ _)

section Graded

variable (k : Type u) [CommRing k]

/-- **The graded projective resolution of the source simple of `1 ⟶ 2`** is
`0 ⟶ P₂{1} ⟶ P₁ ⟶ S₁ ⟶ 0`, whose left map is right multiplication by the arrow. -/
theorem shortExact_gradedVertexSimple_src_A2 :
    (ShortComplex.mk (gradedVertexProjectiveArrowHom k (arrow (default : A)))
      (gradedVertexProjectiveToSimple k (Kronecker A) src)
      (gradedVertexProjectiveArrowHom_comp_gradedVertexProjectiveToSimple k _)).ShortExact :=
  shortExact_gradedVertexProjectiveArrowHom k _ sigma_hom_src_eq

variable [HasExt.{t} (GradedModuleCat.{max u v} (integerGrade k (Kronecker A)))]

/-- **`Ext¹(S₁, S₂{j})` for `1 ⟶ 2`** has rank one if `j = 1` and zero otherwise. -/
theorem finrank_gradedExt_one_src_tgt_A2 [Nontrivial k] (j : ℤ) :
    Module.finrank k (GradedExt.{t} (GradedModuleCat.shift (integerGrade k (Kronecker A)))
      (gradedVertexSimple k (Kronecker A) src) (gradedVertexSimple k (Kronecker A) tgt) 1 j) =
        if j = 1 then 1 else 0 := by
  let _ : Fintype A := Unique.fintype
  rw [finrank_gradedExt_one_gradedVertexSimple, Nat.card_eq_fintype_card, card_hom_src_tgt,
    Fintype.card_unique]

/-- The groups `Ext¹(S₁, S₂{j})` for `1 ⟶ 2` have total rank one. -/
theorem finrank_directSum_gradedExt_one_src_tgt_A2 :
    Module.finrank k (⨁ j : ℤ, GradedExt.{t}
      (GradedModuleCat.shift (integerGrade k (Kronecker A)))
      (gradedVertexSimple k (Kronecker A) src) (gradedVertexSimple k (Kronecker A) tgt) 1 j) =
        1 := by
  let _ : Fintype A := Unique.fintype
  rcases subsingleton_or_nontrivial k with _ | _
  · exact Module.finrank_subsingleton
  · rw [finrank_directSum_gradedExt_one_gradedVertexSimple, Nat.card_eq_fintype_card,
      card_hom_src_tgt, Fintype.card_unique]

/-- `Ext⁰(S₁, S₂{j})` vanishes for `1 ⟶ 2` in every internal degree `j`. -/
theorem subsingleton_gradedExt_zero_src_tgt_A2 (j : ℤ) :
    Subsingleton (GradedExt.{t} (GradedModuleCat.shift (integerGrade k (Kronecker A)))
      (gradedVertexSimple k (Kronecker A) src) (gradedVertexSimple k (Kronecker A) tgt) 0 j) :=
  subsingleton_gradedExt_zero_gradedVertexSimple_of_ne k src_ne_tgt j

end Graded

section Ungraded

/-- `Ext⁰(S₁, S₂)` vanishes for `1 ⟶ 2`, for the modules underlying the graded vertex simples over
any commutative ring. -/
theorem subsingleton_ext_zero_src_tgt_A2 (k : Type u) [CommRing k]
    [HasExt.{t'} (ModuleCat.{max u v} (pathAlgebra k (Kronecker A)))] :
    Subsingleton (Ext.{t'}
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k (Kronecker A) src))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k (Kronecker A) tgt)) 0) :=
  subsingleton_ext_zero_toModuleCat_gradedVertexSimple_of_ne k src_ne_tgt

variable (k : Type u) [Field k]
  [HasExt.{t'} (ModuleCat.{max u v} (pathAlgebra k (Kronecker A)))]

/-- **`Ext¹(S₁, S₂)` is one-dimensional for `1 ⟶ 2`**, for the modules underlying the graded vertex
simples. It agrees with the sum over `j` of the graded groups `Ext¹(S₁, S₂{j})`. -/
theorem finrank_ext_one_src_tgt_A2 :
    Module.finrank k (Ext.{t'}
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k (Kronecker A) src))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k (Kronecker A) tgt)) 1) = 1 := by
  let _ : Fintype A := Unique.fintype
  rw [finrank_ext_one_toModuleCat_gradedVertexSimple, Nat.card_eq_fintype_card, card_hom_src_tgt,
    Fintype.card_unique]

end Ungraded

end TauCeti.Quiver.Kronecker
