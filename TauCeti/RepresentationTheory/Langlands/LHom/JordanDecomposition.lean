/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.FrobeniusClass
public import TauCeti.RepresentationTheory.Langlands.LHom.ConjClass

/-!
# L-homomorphisms and the Jordan decomposition

Let `E` be a topological field of characteristic zero, and let `φ = (f, a)` be an admissible
L-homomorphism from `G₁(E) ⋊ W` to `G₂(E) ⋊ W`. This file shows that its point homomorphism maps the
semisimple and the unipotent part of `x` to those of the image of `x`. So the map that `φ` induces
on conjugacy classes commutes with taking semisimple parts. Consequently, the semisimple class of
the composite of a parameter with `φ` at a Frobenius element is the image of that of the parameter.

Admissibility cannot be omitted. A parameter with a nontrivial unipotent value at `w` is the point
homomorphism of an L-homomorphism from the L-group of the trivial group. It maps the semisimple
element `w` to an element that is not semisimple.

## Main results

* `TauCeti.Langlands.LHom.IsAdmissible.semisimplePart_pointHom` and
  `TauCeti.Langlands.LHom.IsAdmissible.unipotentPart_pointHom`: the point homomorphism of an
  admissible L-homomorphism preserves the Jordan decomposition.
* `TauCeti.Langlands.LHom.IsAdmissible.semisimplePart_mapConjClass`: the same for conjugacy classes.
* `TauCeti.Langlands.LHom.IsAdmissible.semisimpleClass_eq_mapConjClass`: admissible L-homomorphisms
  map the semisimple classes of a parameter to those of its image.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 15.1.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E] [CharZero E]
  {A B : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B} [Finite σ.range] [Finite τ.range] {φ : LHom σ τ}

/-- **An admissible L-homomorphism preserves unipotent parts.** -/
theorem IsAdmissible.unipotentPart_pointHom (hφ : φ.IsAdmissible) (x : LGroup σ E) :
    LGroup.unipotentPart (φ.pointHom x) =
      BialgHom.mapDomain φ.hom.hom (LGroup.unipotentPart x) :=
  LGroup.unipotentPart_apply_of_isSemisimple (F := (φ.pointHom : LGroup σ E →* LGroup τ E))
    (hφ.isSemisimple_pointHom (LGroup.isSemisimple_semisimplePart x))
    ((LGroup.isUnipotentPoint_unipotentPart x).mapDomain _) (by simp)

/-- **An admissible L-homomorphism preserves semisimple parts.** -/
theorem IsAdmissible.semisimplePart_pointHom (hφ : φ.IsAdmissible) (x : LGroup σ E) :
    LGroup.semisimplePart (φ.pointHom x) = φ.pointHom (LGroup.semisimplePart x) :=
  LGroup.semisimplePart_apply_of_isSemisimple (F := (φ.pointHom : LGroup σ E →* LGroup τ E))
    (hφ.isSemisimple_pointHom (LGroup.isSemisimple_semisimplePart x))
    ((LGroup.isUnipotentPoint_unipotentPart x).mapDomain φ.hom.hom) (by simp)

/-- **An admissible L-homomorphism preserves semisimple parts of conjugacy classes.** -/
theorem IsAdmissible.semisimplePart_mapConjClass (hφ : φ.IsAdmissible)
    (c : LGroup.ConjClass σ E) :
    (φ.mapConjClass c).semisimplePart = φ.mapConjClass c.semisimplePart := by
  induction c using InlConjClasses.ind with | h x =>
  rw [mapConjClass_mk, LGroup.ConjClass.semisimplePart_mk, LGroup.ConjClass.semisimplePart_mk,
    mapConjClass_mk, hφ.semisimplePart_pointHom]

/-- **Functoriality of semisimple classes.** Let `b` and `b'` be parameters for `G₁` and `G₂`, and
let `φ` be an admissible L-homomorphism that maps the value of `b` at `γ` to that of `b'`. Then it
maps the semisimple class of `b` at `γ` to that of `b'`. If the parameters are unramified at a place
and `γ` is a lift of Frobenius, these are their semisimple classes at the place. -/
theorem IsAdmissible.semisimpleClass_eq_mapConjClass (hφ : φ.IsAdmissible) {Γ : Type*} [Group Γ]
    {η : Γ →* W} {b : CrossedCocycle ((pointsAction σ E).comp η)}
    {b' : CrossedCocycle ((pointsAction τ E).comp η)} {γ : Γ}
    (h : b'.toSemidirectHom γ = φ.pointHom (b.toSemidirectHom γ)) :
    b'.semisimpleClass γ = φ.mapConjClass (b.semisimpleClass γ) := by
  rw [CrossedCocycle.semisimpleClass_def, CrossedCocycle.semisimpleClass_def, h,
    ← mapConjClass_mk, hφ.semisimplePart_mapConjClass]

end TauCeti.Langlands.LHom
