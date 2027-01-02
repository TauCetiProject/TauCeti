/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Snake
public import TauCeti.RepresentationTheory.QuotSMulTop
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# The torsion of a representation, and the connecting map of multiplication by a scalar

For a representation `ρ` of a monoid `G` on a module `V` over a commutative ring `k` and an
element `r : k`, every operator `ρ g` is `k`-linear and so preserves the `r`-torsion
`V[r] = Submodule.torsionBy k V r`. The representation therefore restricts to it; this is
`Representation.torsionBy`, the kernel counterpart of the reduction `Representation.quotSMulTop`
on the cokernel `V ⧸ rV`. An intertwining map restricts to the torsion
(`Representation.IntertwiningMap.torsionBy`), as it reduces modulo `r`
(`Representation.IntertwiningMap.quotSMulTop`).

For a short exact sequence `0 → V₁ → V₂ → V₃ → 0` of representations, the snake lemma for
multiplication by `r` gives the six-term exact sequence

`0 → V₁[r] → V₂[r] → V₃[r] → V₁ ⧸ rV₁ → V₂ ⧸ rV₂ → V₃ ⧸ rV₃ → 0`

of `TauCeti/Algebra/Module/Torsion/Snake.lean`. Each `g : G` acts on the short exact sequence by
a morphism of short exact sequences, so naturality of the connecting map
(`TauCeti.torsionByδ_comp_torsionByMap`) makes it intertwining
(`Representation.IntertwiningMap.torsionByδ`): the whole six-term sequence is a sequence of
representations. For `k = ℤ`, `r = ℓ` a prime and `G` a group acting on abelian groups, this is
the sequence of `G`-modules behind the comparison of `V ⧸ ℓV` with `V[ℓ]` in
Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, (7.3.3).

Every operator `ρ g` also preserves the whole torsion submodule, which is therefore a
subrepresentation, `Representation.torsionSubrepresentation`, and `ρ` descends to the quotient
of `V` by its torsion, `Representation.quotientTorsion`. For `k = ℤ` this is the action on a
finitely generated abelian group modulo its torsion, a lattice.

The vectors annihilated by an ideal `I` similarly carry a representation over `k ⧸ I`,
`Representation.torsionByIdeal`, functorial in intertwining maps. For the maximal ideal of a
local coefficient ring this gives the representation on the socle over the residue field.

## Main definitions

* `Representation.torsionBySubrepresentation`: the `r`-torsion `V[r]` as a subrepresentation.
* `Representation.torsionBy`: the representation induced by `ρ` on the `r`-torsion `V[r]`.
* `Representation.torsionSubrepresentation`: the torsion submodule as a subrepresentation.
* `Representation.quotientTorsion`: the representation induced by `ρ` on `V` modulo its torsion.
* `Representation.IntertwiningMap.torsionBy`: the restriction of an intertwining map to the
  `r`-torsion.
* `Representation.IntertwiningMap.torsionByδ`: the connecting map `V₃[r] → V₁ ⧸ rV₁` of a short
  exact sequence of representations, as an intertwining map.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  §VII.3, (7.3.3).
-/

public section

open Function

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- The `r`-torsion `V[r] = Submodule.torsionBy k V r` as a subrepresentation of `ρ`: it is
`G`-stable because every operator `ρ g` is `k`-linear. -/
def torsionBySubrepresentation (ρ : Representation k G V) (r : k) : Subrepresentation ρ where
  toSubmodule := Submodule.torsionBy k V r
  apply_mem_toSubmodule g x hx := by
    rw [Submodule.mem_torsionBy_iff] at hx ⊢
    rw [← map_smul, hx, map_zero]

/-- The submodule underlying the `r`-torsion subrepresentation is `Submodule.torsionBy k V r`. -/
@[simp]
theorem toSubmodule_torsionBySubrepresentation (ρ : Representation k G V) (r : k) :
    (ρ.torsionBySubrepresentation r).toSubmodule = Submodule.torsionBy k V r :=
  (rfl)

/-- A vector lies in the `r`-torsion subrepresentation exactly when `r` kills it. -/
@[simp]
theorem mem_torsionBySubrepresentation {ρ : Representation k G V} {r : k} {x : V} :
    x ∈ ρ.torsionBySubrepresentation r ↔ r • x = 0 :=
  Submodule.mem_torsionBy_iff r x

/-- The representation induced by `ρ` on the `r`-torsion `V[r] = Submodule.torsionBy k V r`:
Mathlib's subrepresentation on the `G`-stable submodule `V[r]`
(`Representation.torsionBySubrepresentation`). Its operators are the restrictions
`TauCeti.torsionByMap r (ρ g)` (`Representation.torsionBy_apply`). -/
noncomputable def torsionBy (ρ : Representation k G V) (r : k) :
    Representation k G (Submodule.torsionBy k V r) :=
  ρ.subrepresentation (Submodule.torsionBy k V r)
    (ρ.torsionBySubrepresentation r).apply_mem_toSubmodule

/-- The operators of `ρ.torsionBy r` are the restrictions `TauCeti.torsionByMap r (ρ g)`. -/
@[simp]
theorem torsionBy_apply (ρ : Representation k G V) (r : k) (g : G) :
    ρ.torsionBy r g = TauCeti.torsionByMap r (ρ g) := by
  ext x
  rw [TauCeti.coe_torsionByMap_apply]
  rfl

/-- `ρ.torsionBy r g` acts on an `r`-torsion vector as `ρ g`. -/
theorem coe_torsionBy_apply (ρ : Representation k G V) (r : k) (g : G)
    (x : Submodule.torsionBy k V r) : (ρ.torsionBy r g x : V) = ρ g x :=
  (rfl)

/-- The torsion submodule `Submodule.torsion k V` as a subrepresentation of `ρ`: it is `G`-stable
because every operator `ρ g` is `k`-linear. -/
def torsionSubrepresentation (ρ : Representation k G V) : Subrepresentation ρ where
  toSubmodule := Submodule.torsion k V
  apply_mem_toSubmodule g _ hx := (ρ g).le_comap_torsion hx

/-- The submodule underlying the torsion subrepresentation is `Submodule.torsion k V`. -/
@[simp]
theorem toSubmodule_torsionSubrepresentation (ρ : Representation k G V) :
    ρ.torsionSubrepresentation.toSubmodule = Submodule.torsion k V :=
  (rfl)

/-- A vector lies in the torsion subrepresentation exactly when it is a torsion vector. -/
@[simp]
theorem mem_torsionSubrepresentation {ρ : Representation k G V} {x : V} :
    x ∈ ρ.torsionSubrepresentation ↔ x ∈ Submodule.torsion k V :=
  Iff.rfl

/-- The representation induced by `ρ` on the quotient `V ⧸ Submodule.torsion k V` of `V` by its
torsion: the quotient of `ρ` by `Representation.torsionSubrepresentation`. -/
noncomputable def quotientTorsion (ρ : Representation k G V) :
    Representation k G (V ⧸ Submodule.torsion k V) :=
  ρ.torsionSubrepresentation.quotient

/-- `ρ.quotientTorsion g` sends the class of `x` to the class of `ρ g x`. -/
@[simp]
theorem quotientTorsion_mk (ρ : Representation k G V) (g : G) (x : V) :
    ρ.quotientTorsion g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ g x) :=
  (rfl)

section IdealTorsion

open Submodule

variable {A G V W : Type*} [CommRing A] [Monoid G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W]

/-- The action on the vectors killed by `I`, as a representation over the quotient ring. -/
def torsionByIdeal (ρ : Representation A G V) (I : Ideal A) :
    Representation (A ⧸ I) G (torsionBySet A V I) where
  toFun g := (ρ g).torsionByIdeal I
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by simp [Module.End.mul_eq_comp]

@[simp]
theorem torsionByIdeal_apply (ρ : Representation A G V) (I : Ideal A) (g : G) :
    ρ.torsionByIdeal I g = (ρ g).torsionByIdeal I := (rfl)

/-- An intertwiner induces an intertwiner of the quotient-ring representations on ideal
torsion. -/
def IntertwiningMap.torsionByIdeal {ρ : Representation A G V} {σ : Representation A G W}
    (f : ρ.IntertwiningMap σ) (I : Ideal A) :
    (ρ.torsionByIdeal I).IntertwiningMap (σ.torsionByIdeal I) where
  toLinearMap := f.toLinearMap.torsionByIdeal I
  isIntertwining' g := by
    simp only [torsionByIdeal_apply, ← LinearMap.torsionByIdeal_comp, f.isIntertwining']

@[simp]
theorem IntertwiningMap.toLinearMap_torsionByIdeal {ρ : Representation A G V}
    {σ : Representation A G W} (f : ρ.IntertwiningMap σ) (I : Ideal A) :
    (f.torsionByIdeal I).toLinearMap = f.toLinearMap.torsionByIdeal I := (rfl)

@[simp]
theorem IntertwiningMap.coe_torsionByIdeal_apply {ρ : Representation A G V}
    {σ : Representation A G W} (f : ρ.IntertwiningMap σ) (I : Ideal A) (v : torsionBySet A V I) :
    (f.torsionByIdeal I v : W) = f v :=
  LinearMap.coe_torsionByIdeal_apply _ _ _

/-- The restriction of an injective intertwiner to the vectors killed by an ideal is injective. -/
theorem IntertwiningMap.injective_torsionByIdeal {ρ : Representation A G V}
    {σ : Representation A G W} {f : ρ.IntertwiningMap σ} (hf : Function.Injective f)
    (I : Ideal A) : Function.Injective (f.torsionByIdeal I) :=
  LinearMap.injective_torsionByIdeal (f := f.toLinearMap) hf I

end IdealTorsion

namespace IntertwiningMap

variable {W : Type*} [AddCommGroup W] [Module k W] {ρ : Representation k G V}
  {σ : Representation k G W}

/-- **Restriction of an intertwining map to the `r`-torsion**: `TauCeti.torsionByMap r f`
intertwines `ρ.torsionBy r` and `σ.torsionBy r`. -/
noncomputable def torsionBy (f : IntertwiningMap ρ σ) (r : k) :
    IntertwiningMap (ρ.torsionBy r) (σ.torsionBy r) where
  toLinearMap := TauCeti.torsionByMap r f.toLinearMap
  isIntertwining' g := by
    rw [torsionBy_apply, torsionBy_apply, ← TauCeti.torsionByMap_comp,
      ← TauCeti.torsionByMap_comp, f.isIntertwining']

/-- The linear map underlying the restriction of an intertwining map is `TauCeti.torsionByMap`. -/
@[simp]
theorem toLinearMap_torsionBy (f : IntertwiningMap ρ σ) (r : k) :
    (f.torsionBy r).toLinearMap = TauCeti.torsionByMap r f.toLinearMap :=
  (rfl)

variable {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup V₃] [Module k V₃] {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
  {ρ₃ : Representation k G V₃} {f : IntertwiningMap ρ₁ ρ₂} {g : IntertwiningMap ρ₂ ρ₃}

/-- **The connecting map of a short exact sequence of representations** for multiplication by
`r`: the snake-lemma map `TauCeti.torsionByδ r : V₃[r] → V₁ ⧸ rV₁` of
`0 → V₁ → V₂ → V₃ → 0` intertwines `ρ₃.torsionBy r` and `ρ₁.quotSMulTop r`. Each `γ : G` acts on
the sequence by the morphism `(ρ₁ γ, ρ₂ γ, ρ₃ γ)`, which the connecting map commutes with by
naturality. -/
noncomputable def torsionByδ (r : k) (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    IntertwiningMap (ρ₃.torsionBy r) (ρ₁.quotSMulTop r) where
  toLinearMap := TauCeti.torsionByδ r (f := f.toLinearMap) (g := g.toLinearMap) hfg hf hg
  isIntertwining' γ := by
    rw [torsionBy_apply, quotSMulTop_apply]
    exact TauCeti.torsionByδ_comp_torsionByMap hfg hf hg hfg hf hg (f.isIntertwining' γ).symm
      (g.isIntertwining' γ).symm

/-- The linear map underlying the connecting map of representations is `TauCeti.torsionByδ`. -/
@[simp]
theorem toLinearMap_torsionByδ (r : k) (hfg : Exact f g) (hf : Injective f)
    (hg : Surjective g) :
    (torsionByδ r hfg hf hg).toLinearMap =
      TauCeti.torsionByδ r (f := f.toLinearMap) (g := g.toLinearMap) hfg hf hg :=
  (rfl)

end IntertwiningMap

end Representation
