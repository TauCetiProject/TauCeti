/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.GroupTheory.GroupAction.Hom
public import TauCeti.GroupTheory.WildInertialParameter.TwistedCentralizer
public import TauCeti.RepresentationTheory.Langlands.AdmissibleParameter.Basic

/-!
# Restriction of admissible parameters to wild inertia

Let `φ : W × SL₂(k) →* G(k) ⋊ W` be an admissible parameter and `i : P →* W` a homomorphism, in the
main example the inclusion of the wild inertia group in the Weil group of a nonarchimedean local
field. The restriction `p ↦ φ (i p, 1)` is a wild inertial parameter
(`TauCeti.WildInertialParameter`): it extends to a section of the L-group, namely to the restriction
of `φ` to `W`. Restriction commutes with conjugation by `G(k)`, so it induces a map on conjugacy
classes.

A wild inertial parameter is only required to extend to some homomorphic section of the L-group.
The *admissible* wild parameters are those that extend to an admissible parameter, that is, the
image of the restriction map. They are stable under conjugation. In the definition of Kurinczuk,
Skodlerack and Stevens the extension is required to be admissible.

## Main definitions

* `TauCeti.Langlands.AdmissibleParameter.toWildInertialParameter`: the restriction of an admissible
  parameter to wild inertia.
* `TauCeti.Langlands.AdmissibleParameter.wildRestriction`: restriction as an equivariant map.
* `TauCeti.Langlands.admissibleWildParameters`: the wild inertial parameters with an admissible
  extension, as a subset stable under conjugation.
* `TauCeti.Langlands.AdmissibleParameter.wildClass`: restriction on conjugacy classes.

## Main results

* `TauCeti.Langlands.AdmissibleParameter.toWildInertialParameter_smul`: restriction commutes with
  conjugation.
* `TauCeti.Langlands.AdmissibleParameter.range_le_twistedCentralizer`: the values of an admissible
  parameter lie in the twisted centralizer of its restriction to a normal subgroup.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §1.20.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open scoped MatrixGroups SemidirectProduct

namespace TauCeti.Langlands

universe u v

variable {k : Type u} [Field k] [TopologicalSpace k] {H : _root_.CommHopfAlgCat.{u} k}
  {W : Type v} [Group W] [TopologicalSpace W] {σ : W →* Aut H} [Finite σ.range] {I : Subgroup W}
  {P : Type*} [Group P]

namespace AdmissibleParameter

/-- The **restriction to wild inertia** of an admissible parameter `φ`: the wild inertial parameter
`p ↦ φ (i p, 1)`, where `i : P →* W` is the inclusion of the wild inertia group. -/
def toWildInertialParameter (φ : AdmissibleParameter σ I) (i : P →* W) :
    WildInertialParameter (rightHom : LGroup σ k →* W) i :=
  .ofSection φ.weil φ.rightHom_comp_weil

@[simp]
theorem toWildInertialParameter_apply (φ : AdmissibleParameter σ I) (i : P →* W) (p : P) :
    φ.toWildInertialParameter i p = φ (i p, 1) :=
  (WildInertialParameter.ofSection_apply ..).trans (φ.weil_apply _)

@[simp]
theorem toMonoidHom_toWildInertialParameter (φ : AdmissibleParameter σ I) (i : P →* W) :
    (φ.toWildInertialParameter i).toMonoidHom = φ.weil.comp i :=
  WildInertialParameter.toMonoidHom_ofSection ..

/-- The restriction of the standard parameter `(w, s) ↦ (1, w)` is `p ↦ (1, i p)`. -/
@[simp]
theorem toWildInertialParameter_standard [NeZero (Nat.card σ.range : k)] (i : P →* W) :
    (standard σ I).toWildInertialParameter i = .ofSection inr rightHom_comp_inr :=
  WildInertialParameter.ext fun p ↦ by simp

/-- Restriction to wild inertia commutes with conjugation by the kernel of the projection. -/
@[simp]
theorem toWildInertialParameter_smul [SeparatelyContinuousMul (LGroup σ k)]
    (x : (rightHom : LGroup σ k →* W).ker) (φ : AdmissibleParameter σ I) (i : P →* W) :
    (x • φ).toWildInertialParameter i = x • φ.toWildInertialParameter i :=
  WildInertialParameter.ext fun p ↦ by simp

/-- The values of an admissible parameter lie in the twisted centralizer of its restriction to a
normal subgroup of `W`. -/
theorem range_le_twistedCentralizer {P : Subgroup W} [P.Normal] {φ : AdmissibleParameter σ I}
    {ρ : WildInertialParameter (rightHom : LGroup σ k →* W) P.subtype}
    (h : φ.toWildInertialParameter P.subtype = ρ) :
    φ.toMonoidHom.range ≤ ρ.toMonoidHom.twistedCentralizer rightHom :=
  MonoidHom.range_le_twistedCentralizer_of_prod φ.rightHom_comp_toMonoidHom (by
    rw [← h, toMonoidHom_toWildInertialParameter]
    exact MonoidHom.ext fun p ↦ by simp)

variable [SeparatelyContinuousMul (LGroup σ k)]

variable (σ I) in
/-- **Restriction to wild inertia as an equivariant map** for conjugation by the kernel of the
projection to `W`. -/
def wildRestriction (i : P →* W) : AdmissibleParameter σ I →[(rightHom : LGroup σ k →* W).ker]
    WildInertialParameter (rightHom : LGroup σ k →* W) i where
  toFun φ := φ.toWildInertialParameter i
  map_smul' x φ := φ.toWildInertialParameter_smul x i

@[simp]
theorem wildRestriction_apply (φ : AdmissibleParameter σ I) (i : P →* W) :
    wildRestriction σ I i φ = φ.toWildInertialParameter i :=
  (rfl)

end AdmissibleParameter

variable [SeparatelyContinuousMul (LGroup σ k)]

variable (σ I) in
/-- The **admissible wild parameters**: the wild inertial parameters that extend to an admissible
parameter. They are stable under conjugation by the kernel of the projection to `W`. -/
def admissibleWildParameters (i : P →* W) :
    SubMulAction (rightHom : LGroup σ k →* W).ker
      (WildInertialParameter (rightHom : LGroup σ k →* W) i) :=
  (AdmissibleParameter.wildRestriction σ I i).range

theorem mem_admissibleWildParameters {i : P →* W}
    {ρ : WildInertialParameter (rightHom : LGroup σ k →* W) i} :
    ρ ∈ admissibleWildParameters σ I i ↔
      ∃ φ : AdmissibleParameter σ I, φ.toWildInertialParameter i = ρ :=
  MulActionHom.mem_range _

namespace AdmissibleParameter

@[simp]
theorem toWildInertialParameter_mem (φ : AdmissibleParameter σ I) (i : P →* W) :
    φ.toWildInertialParameter i ∈ admissibleWildParameters σ I i :=
  mem_admissibleWildParameters.mpr ⟨φ, rfl⟩

/-- **Restriction to wild inertia on conjugacy classes**, from conjugacy classes of admissible
parameters to conjugacy classes of admissible wild parameters. -/
def wildClass (i : P →* W) :
    MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker (AdmissibleParameter σ I) →
      MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker
        (admissibleWildParameters σ I i) :=
  MulActionHom.orbitRelQuotientMap (σ := id)
    ⟨fun φ ↦ ⟨φ.toWildInertialParameter i, φ.toWildInertialParameter_mem i⟩,
      fun x φ ↦ Subtype.ext (φ.toWildInertialParameter_smul x i)⟩

@[simp]
theorem wildClass_mk (φ : AdmissibleParameter σ I) (i : P →* W) :
    wildClass i (Quotient.mk _ φ) =
      Quotient.mk _ ⟨φ.toWildInertialParameter i, φ.toWildInertialParameter_mem i⟩ :=
  MulActionHom.orbitRelQuotientMap_mk _ φ

/-- Every conjugacy class of admissible wild parameters is the restriction of a conjugacy class of
admissible parameters. -/
theorem wildClass_surjective (i : P →* W) :
    Function.Surjective (wildClass (σ := σ) (I := I) i) :=
  MulActionHom.orbitRelQuotientMap_surjective _ fun ⟨_, hρ⟩ ↦
    (mem_admissibleWildParameters.mp hρ).imp fun _ h ↦ Subtype.ext h

end AdmissibleParameter

end TauCeti.Langlands
