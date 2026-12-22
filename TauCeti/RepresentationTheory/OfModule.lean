/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
import TauCeti.LinearAlgebra.Trace.Pi
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Intertwining.Transport
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RingTheory.Idempotents.Jacobson

/-!
# The representation carried by a `k[G]`-module

Mathlib's `Representation.ofModule' M` reads a `k[G]`-module `M` whose `k`-module structure is
already the restriction of its `k[G]`-module structure as a representation of `G` on `M` itself,
rather than on a type synonym.  That is the convenient form -- a left ideal, say, stays a left
ideal -- but nothing is recorded about it, so the general theory of representations, which runs
on the type synonym `ρ.asModule`, cannot be applied to it.

This file records what is needed to pass between the two.  The algebra map of `ofModule' M` is
the given action (`TauCeti.Representation.asAlgebraHom_ofModule'`), so `(ofModule' M).asModule` is
`M` again, with the same `k[G]`-action
(`TauCeti.Representation.ofModule'AsModuleEquiv`).  Consequently `ofModule' M` is irreducible
exactly when `M` is a simple `k[G]`-module
(`TauCeti.Representation.isIrreducible_ofModule'_iff`), which is how a module built by hand -- a
left ideal, for instance -- is recognised as an irreducible representation.  That last statement
is stated here, beside the comparison of modules it is read off from, rather than among the
self-contained criteria of `TauCeti.RepresentationTheory.Irreducible`, which say nothing about
where the representation came from.

The action of `G` on a `k[G]`-module `M` also commutes with every `k[G]`-linear endomorphism, so it
is a representation over the ring `End_{k[G]}(M)` (`TauCeti.Representation.ofModuleEnd`). Its
subrepresentations are `k[G]`-submodules (`TauCeti.Representation.ofModuleEnd_smul_mem`), so it is
irreducible when `M` is simple
(`TauCeti.Representation.isSimpleOrder_subrepresentation_ofModuleEnd`).

Characters are read off in the same spirit: the character of `ofModule'` of a finite product of
`k[G]`-modules is the sum of the characters of the factors
(`TauCeti.Representation.char_ofModule'_pi`), and a factor `ρ.asModule` contributes the character
of `ρ` itself (`Representation.char_ofModule'_asModule`).  Together they compute the
character of a direct sum of representations assembled as a `k[G]`-module.

## Main results

* `TauCeti.Representation.ofModule'_apply`: a group element acts by the corresponding
  group-algebra basis element.
* `TauCeti.Representation.asAlgebraHom_ofModule'`: the algebra map of `ofModule' M` is the action
  of `k[G]` on `M`.
* `TauCeti.Representation.ofModule'AsModuleEquiv`: `(ofModule' M).asModule` is `M` as a
  `k[G]`-module.
* `TauCeti.Representation.isIrreducible_ofModule'_iff`: `ofModule' M` is irreducible exactly when
  `M` is simple.
* `Representation.exists_isIrreducible_asAlgebraHom_ne_zero`: a nonzero idempotent of `k[G]`, `G`
  finite, acts nontrivially on some irreducible representation.
* `TauCeti.Representation.ofModuleEnd`: the action of `G` on a `k[G]`-module `M`, over
  `End_{k[G]}(M)`.
* `TauCeti.Representation.ofModuleEnd_smul_mem`: the subrepresentations of `ofModuleEnd k G M`
  are `k[G]`-submodules.
* `TauCeti.Representation.isSimpleOrder_subrepresentation_ofModuleEnd`: `ofModuleEnd k G M` is
  irreducible when `M` is simple.
* `TauCeti.Representation.char_ofModule'_pi`: the character of `ofModule'` of a finite product is
  the sum of the characters of the factors.
* `Representation.char_ofModule'_asModule`: the character of `ofModule' ρ.asModule` is the
  character of `ρ`.
-/

public section

namespace TauCeti

namespace Representation

open scoped MonoidAlgebra

section Semiring

variable {k G : Type*} [CommSemiring k] [Monoid G]
variable (M : Type*) [AddCommMonoid M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]

/-- A group element acts on `Representation.ofModule' M` through the corresponding group-algebra
basis element. -/
@[simp]
theorem ofModule'_apply (g : G) (x : M) :
    _root_.Representation.ofModule' (k := k) (G := G) M g x = MonoidAlgebra.single g (1 : k) • x :=
  rfl

/-- The algebra map of `Representation.ofModule' M` is the action of `k[G]` on `M` that it was
built from. -/
-- Both are the `k[G]`-linear extension of the same map on group elements, and `MonoidAlgebra.lift`
-- says that extension is unique.
theorem asAlgebraHom_ofModule' :
    (_root_.Representation.ofModule' (k := k) (G := G) M).asAlgebraHom = Algebra.lsmul k k M := by
  rw [_root_.Representation.asAlgebraHom_def, _root_.Representation.ofModule']
  exact (MonoidAlgebra.lift k (Module.End k M) G).apply_symm_apply _

@[simp]
theorem asAlgebraHom_ofModule'_apply (r : k[G]) (x : M) :
    (_root_.Representation.ofModule' (k := k) (G := G) M).asAlgebraHom r x = r • x := by
  rw [asAlgebraHom_ofModule']
  rfl

/-- **The `k[G]`-module underlying `Representation.ofModule' M` is `M` itself.**  The map is the
identity; the content is that the two `k[G]`-actions agree. -/
noncomputable def ofModule'AsModuleEquiv :
    (_root_.Representation.ofModule' (k := k) (G := G) M).asModule ≃ₗ[k[G]] M where
  toFun := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv
  invFun := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv.symm
  map_add' := map_add _
  map_smul' r x := by
    rw [RingHom.id_apply, _root_.Representation.asModuleEquiv_map_smul,
      asAlgebraHom_ofModule'_apply]
  left_inv := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv.left_inv
  right_inv := (_root_.Representation.ofModule' (k := k) (G := G) M).asModuleEquiv.right_inv

/-- `TauCeti.Representation.ofModule'AsModuleEquiv` is the identity map: its two sides are the
same type, and all it records is that their `k[G]`-actions agree. -/
-- The proof is written `(rfl)` rather than `rfl`: the parenthesised form suppresses the automatic
-- `@[defeq]` tag, which an exported theorem may carry only if the definitions it unfolds are
-- exposed, and there is no reason to expose the body of the equivalence.
@[simp]
theorem ofModule'AsModuleEquiv_apply
    (x : (_root_.Representation.ofModule' (k := k) (G := G) M).asModule) :
    ofModule'AsModuleEquiv M x = x :=
  (rfl)

end Semiring

section Comp

variable {k G H : Type*} [CommSemiring k] [Monoid G] [Monoid H]
variable {M N : Type*} [AddCommMonoid M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
  [Module k[H] M] [AddCommMonoid N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
  [Module k[H] N]

/-- **Linear maps over a restricted group algebra are equivariant.** If `k[H]` acts on `M` and
`N` through `f : H →* G`, then a `k[H]`-linear map `M → N` commutes with the action of `f h` in
`Representation.ofModule'`. -/
theorem map_ofModule'_comp (f : H →* G)
    (hM : ∀ (a : k[H]) (x : M), a • x = MonoidAlgebra.mapDomainRingHom k f a • x)
    (hN : ∀ (a : k[H]) (y : N), a • y = MonoidAlgebra.mapDomainRingHom k f a • y)
    (e : M →ₗ[k[H]] N) (h : H) (x : M) :
    e (_root_.Representation.ofModule' (k := k) (G := G) M (f h) x) =
      _root_.Representation.ofModule' (k := k) (G := G) N (f h) (e x) := by
  simp only [ofModule'_apply]
  have := e.map_smul (MonoidAlgebra.single h 1) x
  rwa [hM, hN, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single] at this

end Comp

section End

variable (k G : Type*) [CommSemiring k] [Monoid G]
variable (M : Type*) [AddCommMonoid M] [Module k[G] M]

/-- **The action of `G` on a `k[G]`-module `M`, over the ring `End_{k[G]}(M)`.** A group element
`g` acts by the basis element `MonoidAlgebra.single g 1`, which commutes with every `k[G]`-linear
endomorphism of `M`. -/
noncomputable def ofModuleEnd : _root_.Representation (Module.End k[G] M) G M where
  toFun g :=
    { toFun v := MonoidAlgebra.single g (1 : k) • v
      map_add' := smul_add _
      map_smul' f v := (f.map_smul _ v).symm }
  map_one' := by
    ext v
    simp [← MonoidAlgebra.one_def]
  map_mul' g h := by
    ext v
    simp [smul_smul]

variable {k G M}

/-- A group element acts on `TauCeti.Representation.ofModuleEnd k G M` through the corresponding
group-algebra basis element. -/
@[simp]
theorem ofModuleEnd_apply (g : G) (v : M) :
    ofModuleEnd k G M g v = MonoidAlgebra.single g (1 : k) • v :=
  (rfl)

/-- **The subrepresentations of `ofModuleEnd k G M` are `k[G]`-submodules.** A group element acts
by its basis element, and a scalar `c` by `MonoidAlgebra.single 1 c`, which is central in `k[G]`
and so acts by an element of `End_{k[G]}(M)`. -/
theorem ofModuleEnd_smul_mem {W : Subrepresentation (ofModuleEnd k G M)} (x : k[G]) {v : M}
    (hv : v ∈ W) : x • v ∈ W := by
  rw [← Subrepresentation.mem_toSubmodule] at hv ⊢
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simpa [add_smul] using add_mem hx hy
  | single g c =>
    let f : Module.End k[G] M :=
      { toFun w := MonoidAlgebra.single (1 : G) c • w
        map_add' := smul_add _
        map_smul' y w := by simp only [RingHom.id_apply, smul_smul, MonoidAlgebra.single_one_comm] }
    have hf : MonoidAlgebra.single g c • v = f • ofModuleEnd k G M g v := by
      simp [f, Module.End.smul_def, smul_smul, MonoidAlgebra.single_mul_single]
    rw [hf]
    exact W.toSubmodule.smul_mem f (W.apply_mem_toSubmodule g hv)

end End

section EndSimple

variable {k G : Type*} [CommRing k] [Monoid G]
variable {M : Type*} [AddCommGroup M] [Module k[G] M]

/-- **The representation of `G` over `End_{k[G]}(M)` on a simple `k[G]`-module `M` is
irreducible**, as its subrepresentations are `k[G]`-submodules
(`TauCeti.Representation.ofModuleEnd_smul_mem`). -/
instance isSimpleOrder_subrepresentation_ofModuleEnd [IsSimpleModule k[G] M] :
    IsSimpleOrder (Subrepresentation (ofModuleEnd k G M)) where
  __ := have := IsSimpleModule.nontrivial k[G] M; Subrepresentation.instNontrivial
  eq_bot_or_eq_top W := by
    let N : Submodule k[G] M :=
      { carrier := W
        add_mem' := W.toSubmodule.add_mem
        zero_mem' := W.toSubmodule.zero_mem
        smul_mem' x _ hv := ofModuleEnd_smul_mem x hv }
    refine (IsSimpleOrder.eq_bot_or_eq_top N).imp (fun h ↦ ?_) (fun h ↦ ?_) <;>
      refine SetLike.ext fun v ↦ ?_
    · simpa [N] using SetLike.ext_iff.1 h v
    · simpa [N] using SetLike.ext_iff.1 h v

end EndSimple

section Field

variable {k G : Type*} [Field k] [Monoid G]
variable (M : Type*) [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]

/-- **`Representation.ofModule' M` is irreducible exactly when `M` is a simple `k[G]`-module.**
This is the form of `Representation.irreducible_iff_isSimpleModule_asModule` that applies to a
module given in advance, with no type synonym in the way. -/
theorem isIrreducible_ofModule'_iff :
    (_root_.Representation.ofModule' (k := k) (G := G) M).IsIrreducible ↔
      IsSimpleModule k[G] M := by
  rw [_root_.Representation.irreducible_iff_isSimpleModule_asModule]
  exact (ofModule'AsModuleEquiv M).isSimpleModule_iff

/-- **A nonzero idempotent is seen by an irreducible representation.** For a finite monoid `G` and a
nonzero idempotent `e` of `k[G]`, there is an irreducible representation of `G` on some `k ^ n` on
which `e` does not act as zero. -/
theorem _root_.Representation.exists_isIrreducible_asAlgebraHom_ne_zero [Finite G] {e : k[G]}
    (he : IsIdempotentElem e) (h0 : e ≠ 0) :
    ∃ (n : ℕ) (χ : _root_.Representation k G (Fin n → k)),
      χ.IsIrreducible ∧ χ.asAlgebraHom e ≠ 0 := by
  obtain ⟨I, hI, heI⟩ : ∃ I : Submodule k[G] k[G], IsCoatom I ∧ e ∉ I := by
    by_contra! h
    exact h0 (IsIdempotentElem.eq_zero_of_mem_jacobson he (Submodule.mem_sInf.2 fun I hI ↦ h I hI))
  have hsimple : IsSimpleModule k[G] (k[G] ⧸ I) := isSimpleModule_iff_isCoatom.2 hI
  have : Module.Finite k (k[G] ⧸ I) := Module.Finite.trans k[G] _
  let σ := _root_.Representation.ofModule' (k := k) (G := G) (k[G] ⧸ I)
  let E := σ.transportEquiv (Module.finBasis k (k[G] ⧸ I)).equivFun
  refine ⟨_, _, E.isIrreducible ((isIrreducible_ofModule'_iff _).2 hsimple), fun hχ ↦ heI ?_⟩
  have h1 := E.apply_asAlgebraHom e (Submodule.Quotient.mk 1)
  rw [hχ, LinearMap.zero_apply, map_eq_zero_iff E E.injective, asAlgebraHom_ofModule'_apply,
    ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at h1
  exact (Submodule.Quotient.mk_eq_zero I).1 h1

end Field

section Character

variable {k G : Type*} [Field k] [Monoid G]

/-- **The character of `Representation.ofModule'` of a finite product of `k[G]`-modules is the
sum of the characters of the factors.**  This is the finite-product counterpart of
`Representation.char_prod`, for representations read off a `k[G]`-module; a factor of
the form `ρ.asModule` is then evaluated by `Representation.char_ofModule'_asModule`. -/
-- A group element acts on the product coordinatewise: `(MonoidAlgebra.single g 1 • x) i` is
-- `MonoidAlgebra.single g 1 • x i`, by `ofModule'_apply` and `Pi.smul_apply`, both of which hold
-- by `rfl`.  Rewriting with them instead of `rfl` is measurably slower, so `rfl` is kept.
@[simp]
theorem char_ofModule'_pi {ι : Type*} [Fintype ι] (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] [∀ i, Module k[G] (M i)] [∀ i, IsScalarTower k k[G] (M i)]
    [∀ i, FiniteDimensional k (M i)] (g : G) :
    (_root_.Representation.ofModule' (k := k) (G := G) ((i : ι) → M i)).character g =
      ∑ i, (_root_.Representation.ofModule' (k := k) (G := G) (M i)).character g :=
  LinearMap.trace_piMap fun i ↦ _root_.Representation.ofModule' (k := k) (G := G) (M i) g

/-- **The character of `Representation.ofModule' ρ.asModule` is the character of `ρ`.**  This
lets a character computed on a `k[G]`-module assembled from `asModule` summands be expressed
through the original representations. -/
-- `ρ.asModuleEquiv` conjugates the action on `ρ.asModule` into `ρ g`, and the trace is invariant
-- under conjugation.  The conjugation identity is proved pointwise with explicit rewrites rather
-- than `simp`, which would leave a goal closed only by identifying `ρ.asModule` with `V`.
@[simp]
theorem _root_.Representation.char_ofModule'_asModule {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : _root_.Representation k G V) (g : G) :
    (_root_.Representation.ofModule' (k := k) (G := G) ρ.asModule).character g = ρ.character g := by
  have h : _root_.Representation.ofModule' (k := k) (G := G) ρ.asModule g =
      ρ.asModuleEquiv.symm.conj (ρ g) := by
    ext x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      _root_.Representation.asModuleEquiv_symm_map_rho, LinearEquiv.symm_apply_apply,
      ofModule'_apply, MonoidAlgebra.of_apply]
  rw [_root_.Representation.character, h, LinearMap.trace_conj', _root_.Representation.character]

end Character

end Representation

end TauCeti
