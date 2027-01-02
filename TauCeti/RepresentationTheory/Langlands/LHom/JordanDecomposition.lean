/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.FrobeniusClass
public import TauCeti.RepresentationTheory.Langlands.LHom.ConjClass
import TauCeti.GroupTheory.OrderOfElement.Cauchy

/-!
# L-homomorphisms and the Jordan decomposition

Let `E` be a perfect topological field, and let `φ = (f, a)` be an L-homomorphism from `G₁(E) ⋊ W`
to `G₂(E) ⋊ W` with point homomorphism `ρ`. Let `x = (g, w)` be an element such that `w` acts on
`G₁` with order nonzero in `E` and `ρ(1, w)` is semisimple. This file shows that `ρ` maps the
semisimple and the unipotent part of `x` to those of `ρ(x)`. So the map that `φ` induces on
conjugacy classes commutes with taking semisimple parts of classes over `w`.

In characteristic zero the assumptions hold for all `x` if `φ` is admissible. Consequently, the
semisimple class of the composite of a parameter with an admissible `φ` at a Frobenius element is
the image of that of the parameter.

Semisimplicity of `ρ(1, w)` cannot be omitted. Let `W` act trivially on `G₂`. Then a parameter
`W → G₂(E) ⋊ W` with a nontrivial unipotent value at `w`, such as
`TauCeti.Langlands.LGroup.unipotentCocycle`, is the point homomorphism of an L-homomorphism from the
L-group of the trivial group. It maps the semisimple element `w` to an element that is not
semisimple.

## Main results

* `TauCeti.Langlands.LHom.semisimplePart_pointHom` and
  `TauCeti.Langlands.LHom.unipotentPart_pointHom`: the point homomorphism preserves the Jordan
  decomposition of `x` under the assumptions above.
* `TauCeti.Langlands.LHom.semisimplePart_mapConjClass`: the same for conjugacy classes.
* `TauCeti.Langlands.LHom.semisimpleClass_eq_mapConjClass`: under these assumptions for `w = η γ`,
  the semisimple class of a parameter at `γ` goes to that of its image.
* `TauCeti.Langlands.LHom.IsAdmissible.semisimplePart_pointHom`,
  `TauCeti.Langlands.LHom.IsAdmissible.unipotentPart_pointHom`,
  `TauCeti.Langlands.LHom.IsAdmissible.semisimplePart_mapConjClass` and
  `TauCeti.Langlands.LHom.IsAdmissible.semisimpleClass_eq_mapConjClass`: these statements for
  admissible L-homomorphisms in characteristic zero, for all elements and classes.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B} [Finite σ.range] [Finite τ.range]

section PerfectField

variable [PerfectField E] (φ : LHom σ τ)

/-- **L-homomorphisms and unipotent parts.** Let `w` be the component of `x` in `W`. If `w` acts on
the source with order nonzero in `E` and the value of the L-homomorphism at `w` is semisimple, then
the point homomorphism maps the unipotent part of `x` to that of the image of `x`. -/
theorem unipotentPart_pointHom {x : LGroup σ E} (hn : (orderOf (σ x.right) : E) ≠ 0)
    (hφ : LGroup.IsSemisimple (φ.pointHom (inr x.right))) :
    LGroup.unipotentPart (φ.pointHom x) =
      BialgHom.mapDomain φ.hom.hom (LGroup.unipotentPart x) :=
  LGroup.unipotentPart_apply_of_isSemisimple (F := (φ.pointHom : LGroup σ E →* LGroup τ E))
    (φ.isSemisimple_pointHom (by simpa using hφ) (LGroup.isSemisimple_semisimplePart_iff.mpr hn))
    ((LGroup.isUnipotentPoint_unipotentPart x).mapDomain _) (by simp)

/-- **L-homomorphisms and semisimple parts.** Let `w` be the component of `x` in `W`. If `w` acts on
the source with order nonzero in `E` and the value of the L-homomorphism at `w` is semisimple, then
the point homomorphism maps the semisimple part of `x` to that of the image of `x`. -/
theorem semisimplePart_pointHom {x : LGroup σ E} (hn : (orderOf (σ x.right) : E) ≠ 0)
    (hφ : LGroup.IsSemisimple (φ.pointHom (inr x.right))) :
    LGroup.semisimplePart (φ.pointHom x) = φ.pointHom (LGroup.semisimplePart x) := by
  simp [LGroup.semisimplePart_def, φ.unipotentPart_pointHom hn hφ]

/-- **L-homomorphisms and semisimple parts of conjugacy classes.** If `w` acts on the source with
order nonzero in `E` and the value of the L-homomorphism at `w` is semisimple, then the map on
conjugacy classes commutes with taking semisimple parts of classes over `w`. -/
theorem semisimplePart_mapConjClass {c : LGroup.ConjClass σ E}
    (hn : (orderOf (σ c.right) : E) ≠ 0) (hφ : LGroup.IsSemisimple (φ.pointHom (inr c.right))) :
    (φ.mapConjClass c).semisimplePart = φ.mapConjClass c.semisimplePart := by
  induction c using InlConjClasses.ind with | h x =>
  rw [InlConjClasses.right_mk] at hn hφ
  rw [mapConjClass_mk, LGroup.ConjClass.semisimplePart_mk, LGroup.ConjClass.semisimplePart_mk,
    mapConjClass_mk, φ.semisimplePart_pointHom hn hφ]

/-- **Functoriality of semisimple classes.** Let `b` and `b'` be parameters for `G₁` and `G₂`, and
let `φ` be an L-homomorphism that maps the value of `b` at `γ` to that of `b'`. If `η γ` acts on
`G₁` with order nonzero in `E` and the value of `φ` at `η γ` is semisimple, then `φ` maps the
semisimple class of `b` at `γ` to that of `b'`. -/
theorem semisimpleClass_eq_mapConjClass {Γ : Type*} [Group Γ] {η : Γ →* W}
    {b : CrossedCocycle ((pointsAction σ E).comp η)}
    {b' : CrossedCocycle ((pointsAction τ E).comp η)} {γ : Γ}
    (hn : (orderOf (σ (η γ)) : E) ≠ 0) (hφ : LGroup.IsSemisimple (φ.pointHom (inr (η γ))))
    (h : b'.toSemidirectHom γ = φ.pointHom (b.toSemidirectHom γ)) :
    b'.semisimpleClass γ = φ.mapConjClass (b.semisimpleClass γ) := by
  rw [CrossedCocycle.semisimpleClass_def, CrossedCocycle.semisimpleClass_def, h,
    ← mapConjClass_mk, φ.semisimplePart_mapConjClass (by simpa using hn) (by simpa using hφ)]

end PerfectField

section IsAdmissible

variable [CharZero E] {φ : LHom σ τ}

/-- **An admissible L-homomorphism preserves unipotent parts.** -/
theorem IsAdmissible.unipotentPart_pointHom (hφ : φ.IsAdmissible) (x : LGroup σ E) :
    LGroup.unipotentPart (φ.pointHom x) =
      BialgHom.mapDomain φ.hom.hom (LGroup.unipotentPart x) :=
  φ.unipotentPart_pointHom (σ.range.natCast_orderOf_ne_zero ⟨x.right, rfl⟩ (NeZero.ne _))
    (hφ.isSemisimple_pointHom_inr _)

/-- **An admissible L-homomorphism preserves semisimple parts.** -/
theorem IsAdmissible.semisimplePart_pointHom (hφ : φ.IsAdmissible) (x : LGroup σ E) :
    LGroup.semisimplePart (φ.pointHom x) = φ.pointHom (LGroup.semisimplePart x) :=
  φ.semisimplePart_pointHom (σ.range.natCast_orderOf_ne_zero ⟨x.right, rfl⟩ (NeZero.ne _))
    (hφ.isSemisimple_pointHom_inr _)

/-- **An admissible L-homomorphism preserves semisimple parts of conjugacy classes.** -/
theorem IsAdmissible.semisimplePart_mapConjClass (hφ : φ.IsAdmissible)
    (c : LGroup.ConjClass σ E) :
    (φ.mapConjClass c).semisimplePart = φ.mapConjClass c.semisimplePart :=
  φ.semisimplePart_mapConjClass (σ.range.natCast_orderOf_ne_zero ⟨c.right, rfl⟩ (NeZero.ne _))
    (hφ.isSemisimple_pointHom_inr _)

/-- **Functoriality of semisimple classes under admissible L-homomorphisms.** Let `b` and `b'` be
parameters for `G₁` and `G₂`, and let `φ` be an admissible L-homomorphism that maps the value of `b`
at `γ` to that of `b'`. Then it maps the semisimple class of `b` at `γ` to that of `b'`. If the
parameters are unramified at a place and `γ` is a lift of Frobenius, these are their semisimple
classes at the place. -/
theorem IsAdmissible.semisimpleClass_eq_mapConjClass (hφ : φ.IsAdmissible) {Γ : Type*} [Group Γ]
    {η : Γ →* W} {b : CrossedCocycle ((pointsAction σ E).comp η)}
    {b' : CrossedCocycle ((pointsAction τ E).comp η)} {γ : Γ}
    (h : b'.toSemidirectHom γ = φ.pointHom (b.toSemidirectHom γ)) :
    b'.semisimpleClass γ = φ.mapConjClass (b.semisimpleClass γ) :=
  φ.semisimpleClass_eq_mapConjClass
    (σ.range.natCast_orderOf_ne_zero ⟨η γ, rfl⟩ (NeZero.ne _)) (hφ.isSemisimple_pointHom_inr _) h

end IsAdmissible

end TauCeti.Langlands.LHom
