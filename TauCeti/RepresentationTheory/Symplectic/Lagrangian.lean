/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basic
public import TauCeti.RepresentationTheory.Symplectic.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Isotropic and Lagrangian submodules of a symplectic module

Let `(V, L, ω)` be a `G`-equivariant symplectic `A`-module
(`TauCeti.EquivariantSymplecticModule`). An `A`-submodule `W ≤ V` is *isotropic* when
`ω(W, W) = 0`, that is when `W` lies in its orthogonal `W^⊥ = {y | ∀ x ∈ W, ω(x, y) = 0}`
(Mathlib's `Submodule.orthogonalBilin`), and *Lagrangian* when `W^⊥ = W`. The pairing takes values
in the similitude line `L` rather than in `A`, and both notions are phrased through it directly, so
they do not depend on a trivialisation of `L`. Over a field the Lagrangian subspaces of a symplectic
space of dimension `2d` are exactly its isotropic subspaces of dimension `d`. The Lagrangian
submodules of the de Rham realisation of a symplectic pair are the points of its period domain, the
Lagrangian Grassmannian, in the work of Lawrence–Venkatesh and Betts–Stix.

No `G`-stability is imposed: the Lagrangians in a period domain are arbitrary submodules over the
coefficient algebra. Over a ring that is not a field a Lagrangian need not be a direct summand: for
`A = k[ε]/(ε²)` and the standard plane `A²`, the submodule `ε • A²` is its own orthogonal. Its
quotient `k²` is not projective over `A`.

Over any `A`, every isotropic submodule lies in a Lagrangian one, by Zorn's lemma
(`LinearMap.IsAlt.exists_le_eq_orthogonalBilin`), so Lagrangians exist. Trivialising the line by
`e : L ≃ₗ[A] A` turns `ω` into a nondegenerate alternating bilinear form, whose orthogonal
complements are those of `ω`; over a field this gives the dimension count through
`LinearMap.BilinForm.eq_orthogonal_iff_two_mul_finrank_eq`.

## Main definitions

* `TauCeti.EquivariantSymplecticModule.IsIsotropic`: `W ≤ W^⊥`.
* `TauCeti.EquivariantSymplecticModule.IsLagrangian`: `W^⊥ = W`.

## Main results

* `TauCeti.EquivariantSymplecticModule.isLagrangian_iff_isIsotropic_and_orthogonalBilin_le`: a
  Lagrangian is an isotropic submodule containing its orthogonal.
* `TauCeti.EquivariantSymplecticModule.IsIsotropic.exists_isLagrangian_le`: every isotropic
  submodule lies in a Lagrangian one.
* `TauCeti.EquivariantSymplecticModule.nondegenerate_compr₂` and
  `TauCeti.EquivariantSymplecticModule.isLagrangian_iff_orthogonal_compr₂_eq`: comparison with the
  bilinear form obtained by trivialising the line, or composing with any injective `L → A`.
* `TauCeti.EquivariantSymplecticModule.isLagrangian_compr₂_iff`: the Lagrangians of the composed
  bilinear form in the sense of `LinearMap.BilinForm.IsLagrangian` are the complemented
  Lagrangians of the pairing; over a field, all of them
  (`TauCeti.EquivariantSymplecticModule.isLagrangian_compr₂_iff_of_field`).
* `TauCeti.EquivariantSymplecticModule.isLagrangian_standardPlane_span_single`: the coordinate
  lines of the standard symplectic plane are Lagrangian.
* `TauCeti.EquivariantSymplecticModule.Hom.isLagrangian_comap_iff`: pulling back along a morphism
  of symplectic pairs that is surjective on modules and injective on lines, for instance an
  isomorphism, preserves and detects Lagrangians.
* `TauCeti.EquivariantSymplecticModule.isLagrangian_iff_isIsotropic_and_two_mul_finrank_eq`: over a
  field, a subspace is Lagrangian exactly when it is isotropic of half the dimension.
* `TauCeti.EquivariantSymplecticModule.even_finrank`: over a field, a symplectic space has even
  dimension.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Annals of Mathematics
  201 (2025); arXiv:2204.13674v1, Definitions 4.3 and 4.4 and §4.1.3.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Inventiones
  Mathematicae 221 (2020).
-/

public section

open Module Submodule

namespace TauCeti

namespace EquivariantSymplecticModule

variable {G A V L : Type*} [Monoid G] [CommRing A] [MulSemiringAction G A]
  [AddCommGroup V] [Module A V] [DistribMulAction G V] [SMulDistribClass G A V]
  [AddCommGroup L] [Module A L] [DistribMulAction G L] [SMulDistribClass G A L]

section Defs

variable (M : EquivariantSymplecticModule G A V L)

/-- A submodule `W` of a symplectic module is **isotropic** when the pairing vanishes on `W × W`,
that is when `W` lies in its orthogonal. -/
def IsIsotropic (W : Submodule A V) : Prop :=
  W ≤ W.orthogonalBilin M.form

/-- A submodule `W` of a symplectic module is **Lagrangian** when it is its own orthogonal:
`y ∈ W` exactly when `ω(x, y) = 0` for every `x ∈ W`. -/
def IsLagrangian (W : Submodule A V) : Prop :=
  W.orthogonalBilin M.form = W

variable {M} {W W' : Submodule A V}

theorem isIsotropic_iff_le_orthogonalBilin : M.IsIsotropic W ↔ W ≤ W.orthogonalBilin M.form :=
  Iff.rfl

/-- A submodule is isotropic exactly when the pairing vanishes on it. -/
theorem isIsotropic_iff : M.IsIsotropic W ↔ ∀ x ∈ W, ∀ y ∈ W, M.form x y = 0 :=
  ⟨fun h x hx _ hy ↦ h hy x hx, fun h y hy x hx ↦ h x hx y hy⟩

/-- Two vectors of an isotropic submodule pair to zero. -/
theorem IsIsotropic.form_eq_zero (h : M.IsIsotropic W) {x y : V} (hx : x ∈ W) (hy : y ∈ W) :
    M.form x y = 0 :=
  isIsotropic_iff.1 h x hx y hy

/-- A submodule of an isotropic submodule is isotropic. -/
theorem IsIsotropic.mono (h : M.IsIsotropic W') (hW : W ≤ W') : M.IsIsotropic W :=
  hW.trans (h.trans (orthogonalBilin_le hW))

@[simp]
theorem isIsotropic_bot : M.IsIsotropic ⊥ :=
  bot_le

/-- Every cyclic submodule is isotropic, since the pairing is alternating. -/
@[simp]
theorem isIsotropic_span_singleton (x : V) : M.IsIsotropic (A ∙ x) := by
  refine isIsotropic_iff.2 fun y hy z hz ↦ ?_
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 hy
  obtain ⟨b, rfl⟩ := mem_span_singleton.1 hz
  simp

theorem isLagrangian_iff_orthogonalBilin_eq : M.IsLagrangian W ↔ W.orthogonalBilin M.form = W :=
  Iff.rfl

theorem IsLagrangian.orthogonalBilin_eq (h : M.IsLagrangian W) : W.orthogonalBilin M.form = W :=
  h

/-- A vector belongs to a Lagrangian exactly when it is orthogonal to it. -/
theorem IsLagrangian.mem_iff (h : M.IsLagrangian W) {y : V} :
    y ∈ W ↔ ∀ x ∈ W, M.form x y = 0 := by
  rw [← mem_orthogonalBilin, h.orthogonalBilin_eq]

/-- A Lagrangian is isotropic. -/
theorem IsLagrangian.isIsotropic (h : M.IsLagrangian W) : M.IsIsotropic W :=
  h.symm.le

/-- A Lagrangian is an isotropic submodule containing its orthogonal. -/
theorem isLagrangian_iff_isIsotropic_and_orthogonalBilin_le :
    M.IsLagrangian W ↔ M.IsIsotropic W ∧ W.orthogonalBilin M.form ≤ W :=
  ⟨fun h ↦ ⟨h.isIsotropic, h.le⟩, fun h ↦ le_antisymm h.2 h.1⟩

/-- An isotropic submodule is Lagrangian once it contains its orthogonal. -/
theorem IsIsotropic.isLagrangian (h : M.IsIsotropic W) (hW : W.orthogonalBilin M.form ≤ W) :
    M.IsLagrangian W :=
  isLagrangian_iff_isIsotropic_and_orthogonalBilin_le.2 ⟨h, hW⟩

/-- A Lagrangian is maximal among isotropic submodules. -/
theorem IsLagrangian.eq_of_le (h : M.IsLagrangian W) (h' : M.IsIsotropic W') (hW : W ≤ W') :
    W = W' :=
  le_antisymm hW (h'.trans ((orthogonalBilin_le hW).trans h.le))

/-- **Isotropic submodules lie in Lagrangians.** Every isotropic submodule of a symplectic module
lies in a Lagrangian one. -/
theorem IsIsotropic.exists_isLagrangian_le (h : M.IsIsotropic W) :
    ∃ W', W ≤ W' ∧ M.IsLagrangian W' := by
  obtain ⟨W', hW, hW'⟩ := M.isAlt.exists_le_eq_orthogonalBilin h
  exact ⟨W', hW, hW'.symm⟩

variable (M) in
/-- Every symplectic module has a Lagrangian submodule. -/
theorem exists_isLagrangian : ∃ W, M.IsLagrangian W :=
  (isIsotropic_bot (M := M)).exists_isLagrangian_le.imp fun _ ↦ And.right

end Defs

section Trivialisation

variable (M : EquivariantSymplecticModule G A V L) {e : L →ₗ[A] A} (he : Function.Injective e)
include he

/-- Composing the pairing with an injective map `e : L → A`, for instance a trivialisation of the
similitude line, gives a nondegenerate bilinear form. -/
theorem nondegenerate_compr₂ : LinearMap.BilinForm.Nondegenerate (M.form.compr₂ e) := by
  refine (M.isAlt.isRefl.compr₂_of_injective he).nondegenerate_iff_separatingLeft.2 <|
    LinearMap.separatingLeft_iff_ker_eq_bot.2 <| LinearMap.ker_eq_bot.2 fun x y hxy ↦ ?_
  refine M.form_bijective.1 <| LinearMap.ext fun z ↦ he ?_
  simpa using LinearMap.congr_fun hxy z

/-- Being Lagrangian is being self-orthogonal for the bilinear form obtained by composing with an
injective map `e : L → A`, for instance any trivialisation of the similitude line. -/
theorem isLagrangian_iff_orthogonal_compr₂_eq {W : Submodule A V} :
    M.IsLagrangian W ↔ LinearMap.BilinForm.orthogonal (M.form.compr₂ e) W = W := by
  rw [LinearMap.BilinForm.orthogonal, orthogonalBilin_compr₂_of_injective he,
    isLagrangian_iff_orthogonalBilin_eq]

/-- A Lagrangian for the bilinear form obtained by composing with an injective map `e : L → A`,
in the sense of `LinearMap.BilinForm.IsLagrangian`, is exactly a complemented Lagrangian of the
pairing. -/
theorem isLagrangian_compr₂_iff {W : Submodule A V} :
    LinearMap.BilinForm.IsLagrangian (M.form.compr₂ e) W ↔ IsComplemented W ∧ M.IsLagrangian W := by
  rw [LinearMap.BilinForm.isLagrangian_iff, M.isLagrangian_iff_orthogonal_compr₂_eq he]

end Trivialisation

section Restrict

variable {H : Type*} [Monoid H] [MulSemiringAction H A] [DistribMulAction H V]
  [SMulDistribClass H A V] [DistribMulAction H L] [SMulDistribClass H A L]
  (M : EquivariantSymplecticModule G A V L) (f : H →* G)
  (hV : ∀ (h : H) (x : V), h • x = f h • x) (hL : ∀ (h : H) (l : L), h • l = f h • l)

/-- Restricting the monoid does not change which submodules are isotropic. -/
@[simp]
theorem isIsotropic_restrict {W : Submodule A V} :
    (M.restrict f hV hL).IsIsotropic W ↔ M.IsIsotropic W := by
  rw [IsIsotropic, IsIsotropic, restrict_form]

/-- Restricting the monoid does not change which submodules are Lagrangian. -/
@[simp]
theorem isLagrangian_restrict {W : Submodule A V} :
    (M.restrict f hV hL).IsLagrangian W ↔ M.IsLagrangian W := by
  rw [IsLagrangian, IsLagrangian, restrict_form]

end Restrict

section StandardPlane

/-- The coordinate lines `A • eᵢ` of the standard symplectic plane are Lagrangian. -/
theorem isLagrangian_standardPlane_span_single (i : Fin 2) :
    (standardPlane G A).IsLagrangian (A ∙ Pi.single i 1) := by
  ext y
  simp only [mem_orthogonalBilin_span, Set.mem_singleton_iff, forall_eq,
    standardPlane_form_apply, mem_span_singleton]
  -- `y` lies on the line exactly when its other coordinate vanishes, and then `y = yᵢ • eᵢ`.
  refine ⟨fun h ↦ ⟨y i, funext fun j ↦ ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨a, rfl⟩
    fin_cases i <;> simp

end StandardPlane

section Hom

variable {k : Type*} [CommSemiring k] [Algebra k A]
  {A' V' L' : Type*} [CommRing A'] [MulSemiringAction G A'] [Algebra k A']
  [AddCommGroup V'] [Module A' V'] [DistribMulAction G V'] [SMulDistribClass G A' V']
  [AddCommGroup L'] [Module A' L'] [DistribMulAction G L'] [SMulDistribClass G A' L']
  {M : EquivariantSymplecticModule G A V L} {M' : EquivariantSymplecticModule G A' V' L'}

namespace Hom

variable (f : Hom k M M')

/-- For a morphism of symplectic pairs injective on lines, the preimage of the orthogonal of `W'`
lies in the orthogonal of the preimage of `W'`. -/
theorem comap_orthogonalBilin_le (hL : Function.Injective f.lineHom) (W' : Submodule A' V') :
    (W'.orthogonalBilin M'.form).comap f.moduleHom ≤
      (W'.comap f.moduleHom).orthogonalBilin M.form := by
  intro y hy x hx
  apply hL
  rw [f.lineHom_form, map_zero]
  exact hy _ hx

/-- For a morphism of symplectic pairs surjective on modules and injective on lines, the
orthogonal of the preimage of `W'` is the preimage of the orthogonal of `W'`. -/
theorem orthogonalBilin_comap (hV : Function.Surjective f.moduleHom)
    (hL : Function.Injective f.lineHom) (W' : Submodule A' V') :
    (W'.comap f.moduleHom).orthogonalBilin M.form =
      (W'.orthogonalBilin M'.form).comap f.moduleHom := by
  refine le_antisymm (fun y hy x' hx' ↦ ?_) (f.comap_orthogonalBilin_le hL W')
  obtain ⟨x, rfl⟩ := hV x'
  rw [← f.lineHom_form, hy x hx', map_zero]

/-- The preimage of an isotropic submodule under a morphism of symplectic pairs injective on lines
is isotropic. -/
theorem isIsotropic_comap (hL : Function.Injective f.lineHom) {W' : Submodule A' V'}
    (h : M'.IsIsotropic W') : M.IsIsotropic (W'.comap f.moduleHom) :=
  (comap_mono h).trans (f.comap_orthogonalBilin_le hL W')

/-- **Lagrangians pull back along isomorphisms.** For a morphism of symplectic pairs surjective
on modules and injective on lines, for instance an isomorphism, the preimage of `W'` is Lagrangian
exactly when `W'` is. -/
theorem isLagrangian_comap_iff (hV : Function.Surjective f.moduleHom)
    (hL : Function.Injective f.lineHom) {W' : Submodule A' V'} :
    M.IsLagrangian (W'.comap f.moduleHom) ↔ M'.IsLagrangian W' := by
  rw [isLagrangian_iff_orthogonalBilin_eq, isLagrangian_iff_orthogonalBilin_eq,
    f.orthogonalBilin_comap hV hL]
  refine ⟨fun h ↦ SetLike.ext fun y' ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨y, rfl⟩ := hV y'
  simpa using SetLike.ext_iff.1 h y

end Hom

end Hom

section Field

variable {K : Type*} [Field K] [MulSemiringAction G K] [Module K V] [SMulDistribClass G K V]
  [Module K L] [SMulDistribClass G K L] (M : EquivariantSymplecticModule G K V L)
  {W : Submodule K V}

variable {M} in
/-- An isotropic subspace of a symplectic space over a field has at most half its dimension. -/
theorem IsIsotropic.two_mul_finrank_le (h : M.IsIsotropic W) :
    2 * finrank K W ≤ finrank K V := by
  have := M.finite
  exact LinearMap.two_mul_finrank_le_finrank_of_apply_eq_zero_of_injective M.form_bijective.1
    (M.nonempty_linearEquiv_self.some.finrank_eq.trans (finrank_self K)) (isIsotropic_iff.1 h)

/-- **Lagrangians are the isotropic subspaces of half the dimension.** Over a field, a subspace of
a symplectic space is Lagrangian exactly when it is isotropic and has half the dimension of the
space. -/
theorem isLagrangian_iff_isIsotropic_and_two_mul_finrank_eq :
    M.IsLagrangian W ↔ M.IsIsotropic W ∧ 2 * finrank K W = finrank K V := by
  have := M.finite
  obtain ⟨e⟩ := M.nonempty_linearEquiv_self
  have key := LinearMap.BilinForm.eq_orthogonal_iff_two_mul_finrank_eq
    (M.nondegenerate_compr₂ e.injective) (U := W)
  rw [LinearMap.BilinForm.orthogonal, orthogonalBilin_compr₂_of_injective e.injective] at key
  exact ⟨fun h ↦ ⟨h.isIsotropic, (key h.isIsotropic).1 h.symm⟩,
    fun ⟨h, hd⟩ ↦ ((key h).2 hd).symm⟩

variable {M} in
/-- A Lagrangian subspace of a symplectic space over a field has half its dimension. -/
theorem IsLagrangian.two_mul_finrank_eq (h : M.IsLagrangian W) :
    2 * finrank K W = finrank K V :=
  ((M.isLagrangian_iff_isIsotropic_and_two_mul_finrank_eq).1 h).2

/-- Over a field every subspace is complemented, so a Lagrangian for the bilinear form obtained by
composing with an injective map `e : L → K`, in the sense of `LinearMap.BilinForm.IsLagrangian`, is
exactly a Lagrangian of the pairing. -/
theorem isLagrangian_compr₂_iff_of_field {e : L →ₗ[K] K} (he : Function.Injective e) :
    LinearMap.BilinForm.IsLagrangian (M.form.compr₂ e) W ↔ M.IsLagrangian W :=
  (M.isLagrangian_compr₂_iff he).trans (and_iff_right (Submodule.exists_isCompl W))

include M in
/-- A symplectic space over a field has even dimension. -/
theorem even_finrank : Even (finrank K V) := by
  obtain ⟨W, hW⟩ := exists_isLagrangian M
  exact ⟨finrank K W, by rw [← hW.two_mul_finrank_eq, two_mul]⟩

end Field

end EquivariantSymplecticModule

end TauCeti
