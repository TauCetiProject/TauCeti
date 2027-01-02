/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.Intertwining.Semilinear

/-!
# Restricting the scalars of a representation

A representation of a monoid `G` on a `k`-module `V` is also a representation over any semiring
`R` acting on `V` compatibly with `k`, in the sense of `LinearMap.CompatibleSMul V V R k`: every
`k`-linear operator is then `R`-linear. `Representation.restrictScalars` packages this
observation.

The main instance is `R = ℤ` for an additive group `V`, through
`LinearMap.CompatibleSMul.intModule`: `ρ.restrictScalars ℤ` reads `ρ` as a representation on the
underlying abelian group. It is the discrete counterpart of
`ContRepresentation.restrictScalarsInt`. It is what lets a representation that is naturally
linear over a larger ring, such as a quotient `M ⧸ r • M` of a module over the valuation ring of a
local field, be compared with integral representations that carry no such structure, such as the
unit group of a local field. Tate cohomology and the Herbrand quotient of such a comparison are
taken in `Rep ℤ G`.

## Main definitions

* `Representation.restrictScalars`: a representation over `k`, read as a representation over a
  compatible semiring `R` with the same operators.
* `Representation.asAlgebraHom_restrictScalars`: the action of `R[G]` on the restriction is
  obtained by mapping coefficients into `k[G]`.
* `Representation.IntertwiningMap.restrictScalars`: the same change of scalars on intertwining maps,
  compatible with identities, composition and addition.
* `Representation.Equiv.restrictScalars`: the same change of scalars on equivalences.
* `Representation.Equiv.map_symm_map_restrictScalars`,
  `Representation.Equiv.map_map_symm_restrictScalars`: the images of `R`-submodules under an
  equivalence over `k` and under its inverse undo each other.
* `Representation.Equiv.map_trans_restrictScalars`: the images of `R`-submodules under a composite
  of two equivalences over `k`.
* `Representation.restrictScalars_prod`: restriction of scalars commutes with products of
  representations.
* `Representation.isSimpleOrder_subrepresentation_of_restrictScalars`: if `R` acts on `V` through
  `k`, meaning `IsScalarTower R k V`, a representation over `k` has exactly two subrepresentations
  if its restriction to `R` has exactly two. Here `LinearMap.CompatibleSMul V V R k` alone is not
  enough.
* `Representation.IsIrreducible.of_restrictScalars`: for fields `R` and `k` with
  `IsScalarTower R k V`, a representation over `k` is irreducible if its restriction to `R` is
  irreducible.
-/

public section

namespace Representation

variable {k G V : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
variable (R : Type*) [Semiring R] [Module R V] [LinearMap.CompatibleSMul V V R k]

/-- A representation on a `k`-module, read as a representation over a semiring `R` whose action
is compatible with that of `k`: each operator is restricted to an `R`-linear map. For `R = ℤ`
this reads `ρ` as a representation on the underlying abelian group. Its operators are those of
`ρ` (`Representation.restrictScalars_apply`). -/
def restrictScalars (ρ : Representation k G V) : Representation R G V where
  toFun g := (ρ g).restrictScalars R
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

/-- The operators of `ρ.restrictScalars R` are those of `ρ`. -/
@[simp]
theorem restrictScalars_apply (ρ : Representation k G V) (g : G) (v : V) :
    ρ.restrictScalars R g v = ρ g v :=
  (rfl)

/-- On the restriction of `ρ` to `R`, an element of `R[G]` acts by the same operator as its
image in `k[G]`, now read as an `R`-linear map. -/
@[simp]
theorem asAlgebraHom_restrictScalars {R k G V : Type*} [CommSemiring R] [CommSemiring k]
    [Algebra R k] [Monoid G] [AddCommMonoid V] [Module R V] [Module k V] [IsScalarTower R k V]
    (ρ : Representation k G V) (a : MonoidAlgebra R G) :
    (ρ.restrictScalars R).asAlgebraHom a =
      (ρ.asAlgebraHom (MonoidAlgebra.mapAlgHom G (Algebra.ofId R k) a)).restrictScalars R := by
  let f : V →ₛₗ[algebraMap R k] V :=
    (LinearMap.id : V →ₗ[R] V).toSemilinearMapOfCompHom fun r v => (algebraMap_smul k r v).symm
  have hf (v : V) : f v = v := by simp [f]
  refine LinearMap.ext fun v => ?_
  simpa only [hf, MonoidAlgebra.mapAlgHom_ofId_apply, LinearMap.restrictScalars_apply] using
    f.map_asAlgebraHom_apply_of_intertwines (ρ := ρ.restrictScalars R) (τ := ρ)
      (fun g x => by rw [hf, hf, restrictScalars_apply]) a v

section Equivalence

variable {W : Type*} [AddCommMonoid W] [Module k W] [Module R W]
  [LinearMap.CompatibleSMul W W R k] [LinearMap.CompatibleSMul V W R k]
  {ρ : Representation k G V} {σ : Representation k G W}

/-- An intertwining map between representations over `k`, read as an intertwining map between their
restrictions to `R`. The underlying function is unchanged. -/
def IntertwiningMap.restrictScalars (f : IntertwiningMap ρ σ) :
    IntertwiningMap (ρ.restrictScalars R) (σ.restrictScalars R) where
  toLinearMap := f.toLinearMap.restrictScalars R
  isIntertwining' g := LinearMap.ext fun v ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Representation.restrictScalars_apply, IntertwiningMap.toLinearMap_apply] using
      f.isIntertwining _ _ g v

@[simp]
protected theorem IntertwiningMap.restrictScalars_apply (f : IntertwiningMap ρ σ) (v : V) :
    f.restrictScalars R v = f v :=
  (rfl)

@[simp]
theorem IntertwiningMap.toLinearMap_restrictScalars (f : IntertwiningMap ρ σ) :
    (f.restrictScalars R).toLinearMap = f.toLinearMap.restrictScalars R :=
  (rfl)

/-- Restricting the scalars of the identity intertwining map gives the identity. -/
@[simp]
theorem IntertwiningMap.restrictScalars_id :
    (IntertwiningMap.id ρ).restrictScalars R = .id (ρ.restrictScalars R) := by
  ext; simp

/-- Restricting the scalars of intertwining maps commutes with composition. -/
@[simp]
theorem IntertwiningMap.restrictScalars_comp {U : Type*} [AddCommMonoid U] [Module k U]
    [Module R U] [LinearMap.CompatibleSMul U U R k] [LinearMap.CompatibleSMul W U R k]
    [LinearMap.CompatibleSMul V U R k] {τ : Representation k G U}
    (f : IntertwiningMap σ τ) (g : IntertwiningMap ρ σ) :
    (f.comp g).restrictScalars R = (f.restrictScalars R).comp (g.restrictScalars R) := by
  ext; simp

/-- Restricting the scalars of intertwining maps is additive. -/
@[simp]
theorem IntertwiningMap.restrictScalars_add (f g : IntertwiningMap ρ σ) :
    (f + g).restrictScalars R = f.restrictScalars R + g.restrictScalars R := by
  ext; simp

/-- The equivalence between the restrictions of `ρ` and `σ` to `R` induced by the
`k`-linear equivalence `e`. Both the forward and inverse maps are unchanged. -/
def Equiv.restrictScalars (e : ρ.Equiv σ) :
    (ρ.restrictScalars R).Equiv (σ.restrictScalars R) :=
  Equiv.mk (e.toLinearEquiv.restrictScalars R)
    (e.toIntertwiningMap.restrictScalars R).isIntertwining'

@[simp]
theorem Equiv.restrictScalars_apply (e : ρ.Equiv σ) (v : V) :
    e.restrictScalars R v = e v :=
  (rfl)

@[simp]
theorem Equiv.restrictScalars_symm_apply (e : ρ.Equiv σ) (w : W) :
    (e.restrictScalars R).symm w = e.symm w :=
  (rfl)

@[simp]
theorem Equiv.restrictScalars_toLinearEquiv (e : ρ.Equiv σ) :
    (e.restrictScalars R).toLinearEquiv = e.toLinearEquiv.restrictScalars R :=
  (rfl)

variable {R}

omit [LinearMap.CompatibleSMul V V R k] [LinearMap.CompatibleSMul W W R k] in
/-- The image of an `R`-submodule under an equivalence of representations over `k` is carried back
to it by the inverse. -/
@[simp]
theorem Equiv.map_symm_map_restrictScalars [LinearMap.CompatibleSMul W V R k] (e : ρ.Equiv σ)
    (L : Submodule R V) :
    (L.map (e.toLinearMap.restrictScalars R)).map (e.symm.toLinearMap.restrictScalars R) = L := by
  ext
  simp

omit [LinearMap.CompatibleSMul V V R k] [LinearMap.CompatibleSMul W W R k] in
/-- The image of an `R`-submodule under the inverse of an equivalence of representations over `k`
is carried back to it by the equivalence. -/
@[simp]
theorem Equiv.map_map_symm_restrictScalars [LinearMap.CompatibleSMul W V R k] (e : ρ.Equiv σ)
    (M : Submodule R W) :
    (M.map (e.symm.toLinearMap.restrictScalars R)).map (e.toLinearMap.restrictScalars R) = M := by
  ext
  simp

omit [LinearMap.CompatibleSMul V V R k] [LinearMap.CompatibleSMul W W R k] in
/-- The image of an `R`-submodule under a composite of equivalences of representations over `k`. -/
theorem Equiv.map_trans_restrictScalars {U : Type*} [AddCommMonoid U] [Module k U] [Module R U]
    [LinearMap.CompatibleSMul W U R k] [LinearMap.CompatibleSMul V U R k]
    {τ : Representation k G U} (e : ρ.Equiv σ) (e' : σ.Equiv τ) (L : Submodule R V) :
    L.map ((e.trans e').toLinearMap.restrictScalars R) =
      (L.map (e.toLinearMap.restrictScalars R)).map (e'.toLinearMap.restrictScalars R) := by
  rw [← Submodule.map_comp, ← LinearMap.restrictScalars_comp, ← Equiv.toLinearMap_trans]

end Equivalence

variable {W : Type*} [AddCommMonoid W] [Module k W] [Module R W]
  [LinearMap.CompatibleSMul W W R k] [LinearMap.CompatibleSMul (V × W) (V × W) R k]

/-- Restricting scalars preserves the submodule of invariant vectors. -/
@[simp] theorem invariants_restrictScalars {k G V : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (R : Type*) [CommRing R] [Module R V]
    [SMul R k] [IsScalarTower R k V]
    (ρ : Representation k G V) :
    (ρ.restrictScalars R).invariants = ρ.invariants.restrictScalars R := by
  ext; simp

/-- Restriction of scalars commutes with products of representations: restricting the
product is the product of the restrictions. The product carrier carries the compatibility
hypothesis `LinearMap.CompatibleSMul (V × W) (V × W) R k` explicitly, since Mathlib has
no product instance for `LinearMap.CompatibleSMul` (only the pi-type instance
`LinearMap.CompatibleSMul.pi`). -/
@[simp]
theorem restrictScalars_prod (ρ : Representation k G V) (σ : Representation k G W) :
    (ρ.prod σ).restrictScalars R = (ρ.restrictScalars R).prod (σ.restrictScalars R) := by
  ext g v <;> simp [Representation.restrictScalars_apply]

/-- Let `R` be a semiring acting on `k` and on `V` with `(r • c) • v = r • (c • v)`, that is
`IsScalarTower R k V`. A representation over `k` has exactly two subrepresentations if its
restriction to `R` has exactly two: a stable `k`-submodule is a stable `R`-submodule. Over fields,
this is `Representation.IsIrreducible.of_restrictScalars`.

The compatibility `LinearMap.CompatibleSMul V V R k`, which suffices to define the restriction, does
not suffice here: for `k = ℤ`, `R = V = ℚ` and trivial `G`, the restriction to `ℚ` is simple but `V`
has many subgroups. -/
theorem isSimpleOrder_subrepresentation_of_restrictScalars {k G V : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] (R : Type*) [Semiring R] [Module R V] [SMul R k]
    [IsScalarTower R k V] {ρ : Representation k G V}
    (h : IsSimpleOrder (Subrepresentation (ρ.restrictScalars R))) :
    IsSimpleOrder (Subrepresentation ρ) := by
  let F (W : Subrepresentation ρ) : Subrepresentation (ρ.restrictScalars R) :=
    ⟨W.toSubmodule.restrictScalars R, fun g v hv ↦ by
      rw [Submodule.restrictScalars_mem] at hv ⊢
      rw [restrictScalars_apply]
      exact W.apply_mem_toSubmodule g hv⟩
  have hF : Function.Injective F := fun W W' hW ↦ Subrepresentation.toSubmodule_injective <|
    Submodule.restrictScalars_injective R k V congr(($hW).toSubmodule)
  have hbot : F ⊥ = ⊥ :=
    Subrepresentation.toSubmodule_injective (Submodule.restrictScalars_bot R k V)
  have htop : F ⊤ = ⊤ :=
    Subrepresentation.toSubmodule_injective (Submodule.restrictScalars_top R k V)
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun hW ↦ bot_ne_top (hbot.symm.trans (congr(F $hW).trans htop))⟩
  exact ⟨fun W ↦ (eq_bot_or_eq_top (F W)).imp (fun hW ↦ hF (hW.trans hbot.symm))
    fun hW ↦ hF (hW.trans htop.symm)⟩

/-- Let `R` and `k` be fields with `IsScalarTower R k V`. A representation over `k` that is
irreducible after restricting its scalars to `R` is irreducible. -/
theorem IsIrreducible.of_restrictScalars {k R G V : Type*} [Field k] [Field R] [SMul R k]
    [Monoid G] [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower R k V]
    {ρ : Representation k G V} (h : (ρ.restrictScalars R).IsIrreducible) : ρ.IsIrreducible :=
  isSimpleOrder_subrepresentation_of_restrictScalars R h

end Representation
