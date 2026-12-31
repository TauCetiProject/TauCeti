/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Simple.Basic
public import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector
import TauCeti.Algebra.Group.Semiconj

/-!
# One-dimensional representations from linear characters

A **linear character** of a monoid `G` over a commutative semiring `k` is a multiplicative
character `χ : G →* kˣ`. It acts on the one-dimensional `k`-module `k` by scalar multiplication.
This file packages that action as `Representation.ofLinearCharacter χ`, bundles it as an object
`FDRep.ofLinearCharacter χ` of `FDRep k G`, and records the facts every consumer of a linear
character needs: over a commutative ring it has rank one, its trace character is `χ` and `g` acts
with characteristic polynomial `X - χ g`. Over a field it is simple. Restriction along a
homomorphism pulls `χ` back, and two of these representations are isomorphic exactly when the two
characters are equal.

The construction is the common core of the linear characters of the Borel subgroup and of
`GL₂`; keeping it here avoids separate scalar-action implementations for each group. It is also
the smallest nonzero representation over a field, and it is what the induction machinery is fed
in the classical worked examples: `Ind_H^G` of a linear character of a subgroup is a *monomial*
representation, and its irreducibility is what the Mackey criterion decides.

## Main definitions

* `Representation.ofLinearCharacter`: the one-dimensional representation associated to a
  unit-valued multiplicative character.
* `FDRep.ofLinearCharacter`: the same representation as an object of `FDRep k G`.
* `Representation.ofLinearCharacterEquivOfDistribMulAction`: the line of a character by which `G`
  acts on `k`, such as the sign character `ℤˣ →* kˣ`, is that action.

## Main results

* `Representation.ofLinearCharacter_apply`: the action is multiplication by the character value.
* `Representation.ofLinearCharacter_eq_smul_one`: as an endomorphism, the action is `χ g • 1`.
* `Representation.asAlgebraHom_ofLinearCharacter_apply`: the group algebra acts on the line by the
  scalars of the algebra map `k[G] → k` extending the character.
* `Representation.ofLinearCharacter_comp`: restriction of the representation is precomposition of
  the character.
* `Representation.ofLinearCharacter_unitsMap_intCastRingHom`: the sign character of `ℤˣ` gives
  the multiplication action of `ℤˣ` on `k`.
* `Representation.ofLinearCharacter_injective`: the representation remembers its character.
* `Representation.ofLinearCharacter_apply_eq_one_iff`: `g` acts trivially exactly when
  `χ g = 1`.
* `Representation.ofLinearCharacter_one`: the trivial character carries the trivial
  representation.
* `Representation.char_ofLinearCharacter`: the trace character is the original character, coerced
  into the coefficient ring. `FDRep.char_ofLinearCharacter` is the bundled form over a field.
* `Representation.charpoly_ofLinearCharacter_apply`: over a commutative ring, `g` acts with
  characteristic polynomial `X - χ g`.
* `Representation.isIrreducible_ofLinearCharacter`: a line has no room for a proper nonzero
  subrepresentation.
* `Representation.nonempty_equiv_ofLinearCharacter_iff`: the lines of two linear characters are
  equivalent exactly when the characters are equal.
* `Representation.exists_equiv_ofLinearCharacter_of_finrank_eq_one`: a representation on a free
  module of rank one is the line of a linear character.
* `Representation.algebraMap_intertwiningMap_ofLinearCharacter_bijective`: the endomorphisms of
  the line of a linear character are the scalars.
* `Representation.IsIrreducible.exists_linearCharacter_of_commute`: over an algebraically closed
  field, an irreducible finite-dimensional representation whose operators commute pairwise acts
  through a linear character.
* `Representation.IsIrreducible.nonempty_equiv_ofLinearCharacter_iff`: an irreducible
  representation is the line of `χ` exactly when each `g` acts by the scalar `χ g`.
* `Representation.stabilizer_ofLinearCharacter_one` and
  `Representation.ker_le_stabilizer_ofLinearCharacter`: the stabilizer of `1` is the kernel of
  `χ`, which fixes every vector.
* `Representation.mem_invariants_ofLinearCharacter`: a subgroup in the kernel of `χ` fixes every
  vector of the line, so its invariants are the whole line
  (`Representation.invariants_ofLinearCharacter_comp_subtype_eq_top`).
* `FDRep.ofLinearCharacter_def`: the bundled representation is the unbundled one, bundled.
* `FDRep.finrank_ofLinearCharacter`: it is a line.
* `FDRep.simple_ofLinearCharacter`: it is a simple object of `FDRep k G`, being a line.
* `FDRep.actionRes_obj_ofLinearCharacter`: restricting along `f : S →* G` gives the
  one-dimensional representation of the pulled-back character `χ ∘ f`.
* `FDRep.nonempty_iso_ofLinearCharacter_iff`: two of these are isomorphic exactly when the two
  linear characters are equal.
* `FDRep.exists_character_eq_of_commute`: over an algebraically closed field, an irreducible
  representation whose operators commute pairwise has a linear character as its character.

## Implementation notes

Neither definition is exposed: consumers go through the lemmas rather than the body.
`FDRep.ofLinearCharacter_def` is the defining equation the dependent API is derived from, and with
Mathlib's `FDRep.of_ρ'` it recovers the action. Since both sides use the carrier `k`,
`FDRep.actionRes_obj_ofLinearCharacter` is an equality of objects; conjugation, restriction and
comparison of these objects are computed inside `G →* kˣ` through it and
`FDRep.nonempty_iso_ofLinearCharacter_iff`.
-/

public section

open CategoryTheory

universe u v

namespace Representation

variable {k : Type u} {G : Type v}

/-- **The one-dimensional representation associated to a multiplicative character.** An element
`g : G` acts on the line `k` by multiplication by the unit `χ g`. -/
def ofLinearCharacter [CommSemiring k] [Monoid G] (χ : G →* kˣ) : Representation k G k :=
  (Algebra.lsmul k k k).toMonoidHom.comp ((Units.coeHom k).comp χ)

/-- The representation associated to `χ` acts by multiplication by `χ`. -/
@[simp]
theorem ofLinearCharacter_apply [CommSemiring k] [Monoid G] (χ : G →* kˣ) (g : G) (x : k) :
    ofLinearCharacter χ g x = (χ g : k) * x :=
  (rfl)

/-- The representation associated to `χ` acts by the scalar endomorphisms `χ g • 1`. -/
theorem ofLinearCharacter_eq_smul_one [CommSemiring k] [Monoid G] (χ : G →* kˣ) (g : G) :
    ofLinearCharacter χ g = (χ g : k) • 1 := by
  ext
  simp

/-- **The group algebra acts on the line of `χ` by scalars.** An element `x` of `k[G]` acts on
the line `k` by multiplication by its image under the algebra map `k[G] → k` extending `χ`. -/
@[simp]
theorem asAlgebraHom_ofLinearCharacter_apply [CommSemiring k] [Monoid G] (χ : G →* kˣ)
    (x : MonoidAlgebra k G) (a : k) :
    (ofLinearCharacter χ).asAlgebraHom x a =
      MonoidAlgebra.lift k k G ((Units.coeHom k).comp χ) x * a := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_mul]
  | single g r => simp [mul_assoc]

/-- **Restricting a one-dimensional representation is precomposition of its character.** -/
@[simp]
theorem ofLinearCharacter_comp [CommSemiring k] [Monoid G] {H : Type*} [Monoid H]
    (χ : G →* kˣ) (f : H →* G) :
    (ofLinearCharacter χ).comp f = ofLinearCharacter (χ.comp f) := by
  apply MonoidHom.ext
  intro h
  apply LinearMap.ext
  intro x
  rfl

/-- **The one-dimensional representation remembers its multiplicative character.** -/
theorem ofLinearCharacter_injective [CommSemiring k] [Monoid G] :
    Function.Injective (ofLinearCharacter : (G →* kˣ) → Representation k G k) := by
  intro χ ψ h
  apply MonoidHom.ext
  intro g
  apply Units.ext
  have := congrArg (fun ρ : Representation k G k => ρ g 1) h
  simpa using this

/-- The one-dimensional representation associated to `χ` is trivial exactly on the kernel
of `χ`. -/
@[simp]
theorem ofLinearCharacter_apply_eq_one_iff [CommSemiring k] [Monoid G] (χ : G →* kˣ) {g : G} :
    ofLinearCharacter χ g = 1 ↔ χ g = 1 := by
  refine ⟨fun h ↦ Units.ext ?_, fun h ↦ LinearMap.ext fun x ↦ by simp [h]⟩
  simpa using LinearMap.congr_fun h 1

/-- **The trivial linear character carries the trivial representation.** This is the sanity check
that fixes the convention: `χ = 1` acts by the scalar `1`. -/
@[simp]
theorem ofLinearCharacter_one [CommSemiring k] [Monoid G] :
    ofLinearCharacter (1 : G →* kˣ) = Representation.trivial k G k :=
  MonoidHom.ext fun _ => LinearMap.ext fun x => by simp

/-- **A linear character by which `G` acts on `k` is that action.** If every `g : G` acts on `k` by
multiplication by `χ g`, the line of `χ` is the action `g • x` of `G` on `k`
(`Representation.ofDistribMulAction`), through the identity of `k`. For instance the sign character
`ℤˣ →* kˣ` induced by `ℤ → k` is the action of `ℤˣ` on `k` by signs, and so is its composite
`TauCeti.uliftIntUnitsSign` with `MulEquiv.ulift`, for the copy `ULift ℤˣ` of `ℤˣ` acting through
`ULift.down`. -/
def ofLinearCharacterEquivOfDistribMulAction [CommSemiring k] [Monoid G] [DistribMulAction G k]
    [SMulCommClass G k k] (χ : G →* kˣ) (hχ : ∀ g x, (χ g : k) * x = g • x) :
    (ofLinearCharacter χ).Equiv (ofDistribMulAction k G k) :=
  .mk (LinearEquiv.refl k k) fun g ↦ LinearMap.ext fun x ↦ hχ g x

/-- The identification `ofLinearCharacterEquivOfDistribMulAction` is the identity of `k`. -/
@[simp]
theorem ofLinearCharacterEquivOfDistribMulAction_apply [CommSemiring k] [Monoid G]
    [DistribMulAction G k] [SMulCommClass G k k] (χ : G →* kˣ)
    (hχ : ∀ g x, (χ g : k) * x = g • x) (x : k) :
    ofLinearCharacterEquivOfDistribMulAction χ hχ x = x :=
  (rfl)

/-- The kernel of the line of a linear character is the kernel of the character. -/
@[simp]
theorem ker_ofLinearCharacter [CommSemiring k] [Group G] (χ : G →* kˣ) :
    (ofLinearCharacter χ).ker = χ.ker := by
  ext g
  simpa only [MonoidHom.mem_ker] using ofLinearCharacter_apply_eq_one_iff χ

/-- **The sign character of `ℤˣ` carries the multiplication action of `ℤˣ`.** Over a commutative
ring `k`, the character `ℤˣ →* kˣ` induced by `ℤ → k` acts on `k` by `u • a`, so its
one-dimensional representation is the action of `ℤˣ` on `k`. -/
@[simp]
theorem ofLinearCharacter_unitsMap_intCastRingHom [CommRing k] :
    ofLinearCharacter (Units.map (Int.castRingHom k : ℤ →* k)) = ofDistribMulAction k ℤˣ k := by
  ext u
  simp [ofLinearCharacter_apply, Units.smul_def]

/-- **The trace character of a one-dimensional representation is its multiplicative character.** -/
@[simp]
theorem char_ofLinearCharacter [CommRing k] [Monoid G] (χ : G →* kˣ) (g : G) :
    (ofLinearCharacter χ).character g = (χ g : k) := by
  have h : ofLinearCharacter χ g = LinearMap.id.smulRight (χ g : k) :=
    LinearMap.ext fun x ↦ by simp [mul_comm]
  simp [character, h]

/-- **The characteristic polynomial of a one-dimensional representation.** The element `g` acts
on the line `k` with characteristic polynomial `X - χ g`. -/
@[simp]
theorem charpoly_ofLinearCharacter_apply [CommRing k] [Monoid G] (χ : G →* kˣ) (g : G) :
    (ofLinearCharacter χ g).charpoly = Polynomial.X - Polynomial.C (χ g : k) := by
  rw [← LinearMap.charpoly_toMatrix _ (Module.Basis.singleton Unit k)]
  simp [Matrix.charpoly, Matrix.det_unique, LinearMap.toMatrix_apply]

/-- A one-dimensional representation is irreducible, having no room for a proper nonzero
subrepresentation. -/
instance isIrreducible_ofLinearCharacter [Field k] [Monoid G] (χ : G →* kˣ) :
    (ofLinearCharacter (k := k) χ).IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ (Module.finrank_self k)

/-- **An irreducible representation is the line of a linear character `χ` exactly when every `g`
acts by the scalar `χ g`.** If it does, a nonzero vector spans an equivariant copy of the line `k`,
and irreducibility makes this copy everything. -/
theorem IsIrreducible.nonempty_equiv_ofLinearCharacter_iff [Field k] [Monoid G] {V : Type*}
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hρ : ρ.IsIrreducible)
    (χ : G →* kˣ) :
    Nonempty (ρ.Equiv (ofLinearCharacter χ)) ↔ ∀ g, ρ g = (χ g : k) • (1 : Module.End k V) := by
  refine ⟨fun ⟨e⟩ g ↦ LinearMap.ext fun v ↦ e.injective ?_, fun h ↦ ?_⟩
  · simpa using IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  let := hρ
  have := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  -- A nonzero vector spans an equivariant copy of the line, which Schur makes bijective.
  let f : IntertwiningMap (ofLinearCharacter χ) ρ :=
    (LinearMap.toSpanSingleton k V v).intertwiningMap_of_isIntertwiningMap _ _ fun g c ↦ by
      simpa [h, mul_smul] using smul_comm (χ g : k) c v
  have hf : f ≠ 0 := fun h0 ↦ hv (by simpa [f] using DFunLike.congr_fun h0 1)
  exact (IsIrreducible.nonempty_equiv_of_ne_zero f hf).map (·.symm)

/-- **The lines of two linear characters are equivalent exactly when the characters agree.** An
equivalence of lines is multiplication by its value `f 1` at `1`, which is a unit, so
equivariance reads `χ g * f 1 = ψ g * f 1` and that unit cancels; conversely equal characters give
the identity. -/
@[simp]
theorem nonempty_equiv_ofLinearCharacter_iff [CommSemiring k] [Monoid G] (χ ψ : G →* kˣ) :
    Nonempty ((ofLinearCharacter χ).Equiv (ofLinearCharacter ψ)) ↔ χ = ψ := by
  refine ⟨fun ⟨f⟩ ↦ MonoidHom.ext fun g ↦ Units.ext ?_, fun h ↦ ⟨h ▸ Equiv.refl _⟩⟩
  have hlin (c : k) : f c = c * f 1 := by simpa using f.toLinearEquiv.map_smul c (1 : k)
  apply EquivLike.injective f
  rw [hlin (χ g : k), hlin (ψ g : k)]
  simpa [hlin (χ g : k)] using IntertwiningMap.isIntertwining _ _ f.toIntertwiningMap g 1

/-- **A representation of a group on a free module of rank one is the line of a linear
character.** -/
theorem exists_equiv_ofLinearCharacter_of_finrank_eq_one [CommSemiring k]
    [StrongRankCondition k] [Group G] {V : Type*} [AddCommMonoid V] [Module k V] [Module.Free k V]
    (ρ : Representation k G V) (h : Module.finrank k V = 1) :
    ∃ χ : G →* kˣ, Nonempty (ρ.Equiv (ofLinearCharacter χ)) := by
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one h
  choose c hc using fun g ↦ (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h (ρ g)).exists
  have hc1 (g : G) : e.symm (ρ g (e 1)) = c g := by simp [hc g]
  let χ : G →* k :=
    { toFun := c
      map_one' := by simp [← hc1]
      map_mul' g g' := by rw [← hc1, map_mul, hc g, hc g']; simp [mul_comm] }
  exact ⟨χ.toHomUnits, ⟨.mk e.symm fun g ↦ LinearMap.ext fun a ↦ by
    simp [hc g, χ]⟩⟩

/-- The line of a character has scalar endomorphisms. -/
theorem algebraMap_intertwiningMap_ofLinearCharacter_bijective [CommSemiring k] [Monoid G]
    (χ : G →* kˣ) :
    Function.Bijective
      (algebraMap k (IntertwiningMap (ofLinearCharacter χ) (ofLinearCharacter χ))) := by
  refine ⟨fun a b hab ↦ ?_, fun f ↦ ⟨f 1, IntertwiningMap.ext (LinearMap.ext_ring ?_)⟩⟩
  · simpa using DFunLike.congr_fun hab (1 : k)
  · simp

section Stabilizer

variable [CommSemiring k] [Group G]

/-- The stabilizer of `1` in the representation of a linear character `χ` is the kernel of `χ`. -/
@[simp]
theorem stabilizer_ofLinearCharacter_one (χ : G →* kˣ) :
    (ofLinearCharacter χ).stabilizer 1 = χ.ker := by
  ext g
  simp [mem_stabilizer, Units.val_eq_one]

/-- The kernel of a linear character `χ` fixes every vector of its representation. -/
theorem ker_le_stabilizer_ofLinearCharacter (χ : G →* kˣ) (x : k) :
    χ.ker ≤ (ofLinearCharacter χ).stabilizer x := by
  simpa using (ofLinearCharacter χ).le_stabilizer_smul x 1

/-- A subgroup in the kernel of a linear character `χ` fixes every vector of its line. -/
theorem mem_invariants_ofLinearCharacter {k : Type u} [CommRing k] (χ : G →* kˣ)
    {U : Subgroup G} (hU : U ≤ χ.ker) (x : k) :
    x ∈ invariants ((ofLinearCharacter χ).comp U.subtype) := fun u ↦
  mem_stabilizer.1 (ker_le_stabilizer_ofLinearCharacter χ x (hU u.property))

/-- A subgroup in the kernel of a linear character `χ` fixes the whole line of `χ`. -/
theorem invariants_ofLinearCharacter_comp_subtype_eq_top {k : Type u} [CommRing k]
    (χ : G →* kˣ) {U : Subgroup G} (hU : U ≤ χ.ker) :
    invariants ((ofLinearCharacter χ).comp U.subtype) = ⊤ :=
  eq_top_iff.2 fun x _ ↦ mem_invariants_ofLinearCharacter χ hU x

end Stabilizer

/-- **An irreducible representation whose operators commute acts through a linear character.**
Over an algebraically closed field, Schur's lemma makes each operator `ρ g` of a finite-dimensional
irreducible representation whose operators commute pairwise a scalar, and these scalars form a
linear character `χ` with `ρ g = χ g • id`. -/
theorem IsIrreducible.exists_linearCharacter_of_commute [Field k] [IsAlgClosed k] [Group G]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    [hρ : ρ.IsIrreducible] (hcomm : ∀ g h : G, Commute (ρ g) (ρ h)) :
    ∃ χ : G →* kˣ, ∀ g, ρ g = (χ g : k) • LinearMap.id := by
  have : Nontrivial V := hρ.nontrivial
  choose c hc using fun g => hρ.exists_forall_apply_eq_smul (ρ g) fun h v =>
    (hcomm g h).apply_apply v
  let χ : G →* k :=
    { toFun := c
      map_one' := map_one_of_forall_apply_eq_smul ρ hc
      map_mul' := map_mul_of_forall_apply_eq_smul ρ hc }
  exact ⟨χ.toHomUnits, fun g => LinearMap.ext (hc g)⟩

end Representation

namespace FDRep

variable {k : Type u} {G : Type v}

/-- **The one-dimensional representation carrying a linear character, as an object of
`FDRep k G`.** This is the shape induction consumes. -/
noncomputable def ofLinearCharacter [CommRing k] [Monoid G] (χ : G →* kˣ) : FDRep k G :=
  FDRep.of (Representation.ofLinearCharacter χ)

/-- **The bundled one-dimensional representation is the unbundled one, bundled.** This is the
defining equation of `FDRep.ofLinearCharacter`; with `FDRep.of_ρ'` it recovers the action, so
consumers never need to unfold the definition. -/
theorem ofLinearCharacter_def [CommRing k] [Monoid G] (χ : G →* kˣ) :
    ofLinearCharacter (k := k) χ = FDRep.of (Representation.ofLinearCharacter χ) :=
  (rfl)

/-- **Restricting a linear character along a homomorphism pulls the character back.** Both sides
are the line `k` with `s` acting by the scalar `χ (f s)`, so this is an equality of objects, not
merely an isomorphism; it is what lets conjugation and restriction of a one-dimensional
representation be computed inside `G →* kˣ`. -/
@[simp]
theorem actionRes_obj_ofLinearCharacter [CommRing k] [Monoid G] {S : Type*} [Monoid S]
    (f : S →* G) (χ : G →* kˣ) :
    (Action.res (FGModuleCat k) f).obj (ofLinearCharacter χ) = ofLinearCharacter (χ.comp f) :=
  (rfl)

/-- A linear character is carried by a line. -/
@[simp]
theorem finrank_ofLinearCharacter [CommRing k] [Monoid G] (χ : G →* kˣ) :
    Module.finrank k (ofLinearCharacter (k := k) χ) = 1 :=
  CommSemiring.finrank_self k

/-- **The character of `FDRep.ofLinearCharacter` is the linear character it was built from.** -/
@[simp]
theorem char_ofLinearCharacter [Field k] [Monoid G] (χ : G →* kˣ) (g : G) :
    (ofLinearCharacter (k := k) χ).character g = (χ g : k) :=
  Representation.char_ofLinearCharacter χ g

/-- **The one-dimensional representation of a linear character is a simple object**, being a
line. -/
instance simple_ofLinearCharacter [Field k] [Monoid G] (χ : G →* kˣ) :
    Simple (ofLinearCharacter (k := k) χ) :=
  have : Representation.IsIrreducible (ofLinearCharacter (k := k) χ).ρ :=
    Representation.isIrreducible_ofLinearCharacter χ
  FDRep.simple_of_isIrreducible _

/-- **Two one-dimensional representations are isomorphic exactly when their linear characters
agree.** The underlying linear equivalence of an isomorphism intertwines the two lines, so this is
`Representation.nonempty_equiv_ofLinearCharacter_iff`; conversely equal characters give literally
the same object. -/
@[simp]
theorem nonempty_iso_ofLinearCharacter_iff [CommRing k] [Monoid G] (χ ψ : G →* kˣ) :
    Nonempty (ofLinearCharacter (k := k) χ ≅ ofLinearCharacter ψ) ↔ χ = ψ := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => ⟨h ▸ Iso.refl _⟩⟩
  rw [ofLinearCharacter_def, ofLinearCharacter_def] at e
  refine (Representation.nonempty_equiv_ofLinearCharacter_iff χ ψ).1
    ⟨.mk (isoToLinearEquiv e) fun g => LinearMap.ext fun v => ?_⟩
  simpa [LinearEquiv.conj_apply] using
    (DFunLike.congr_fun (FDRep.Iso.conj_ρ e g) (isoToLinearEquiv e v)).symm

/-- **An irreducible representation whose operators commute has a linear character.**  Over an
algebraically closed field, if the operators of an irreducible representation `W` commute
pairwise, Schur's lemma makes each a scalar, so `W` is a line and its character is the linear
character of those scalars. -/
theorem exists_character_eq_of_commute [Field k] [IsAlgClosed k] [Group G] (W : FDRep k G)
    [Simple W] (hcomm : ∀ g h : G, Commute (W.ρ g) (W.ρ h)) :
    ∃ χ : G →* kˣ, W.character = fun g => (χ g : k) := by
  have hW := FDRep.isIrreducible_of_simple W
  have : Nontrivial W := hW.nontrivial
  obtain ⟨χ, hχ⟩ := hW.exists_linearCharacter_of_commute W.ρ hcomm
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  -- The line through `v` is stable, hence everything: `W` is one-dimensional.
  have hfin : Module.finrank k W = 1 :=
    hW.finrank_eq_one_of_forall_exists_apply_eq_smul hv fun g => ⟨χ g, by simp [hχ]⟩
  refine ⟨χ, funext fun g => ?_⟩
  simp [character, hχ, hfin]

end FDRep
