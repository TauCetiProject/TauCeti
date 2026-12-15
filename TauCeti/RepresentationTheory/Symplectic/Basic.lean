/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.Algebra.Group.Action.MulDistribMulAction
public import TauCeti.Algebra.Group.Action.Pi
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Equivariant symplectic modules and symplectic pairs

Let a monoid `G` act on a commutative ring `A` by ring endomorphisms (`MulSemiringAction G A`),
for instance a group acting by ring automorphisms. A *`G`-equivariant symplectic `A`-module* is a
triple `(V, L, ω)` where

* `V` is a finite projective (that is, finite locally free) `A`-module,
* `L` is an `A`-module free of rank one, the *similitude line*,
* `ω : V × V → L` is an `A`-bilinear alternating pairing that is *perfect*: `x ↦ ω(x, -)` is an
  isomorphism `V ≃ Hom_A(V, L)`,

and `G` acts semilinearly on `V` and `L` (`g • (a • x) = (g • a) • (g • x)`), with `ω`
equivariant: `g • ω(x, y) = ω(g • x, g • y)`. The pair `(A, V)`, with `L` and `ω` understood, is a
*symplectic pair*.

The motivating case is that of Betts and Stix: `G` is a profinite group, `A` is a
finite-dimensional commutative `ℚ_p`-algebra with a continuous action of `G` by `ℚ_p`-algebra
automorphisms, and `V` and `L` are continuous `ℚ_p`-representations of `G`. For a family
`X → Y' → Y` of polarised abelian varieties over a finite étale cover and a point `y ∈ Y(F)`, the
pair `(H⁰_ét(X_y, ℚ_p), H¹_ét(X_y, ℚ_p))` with the polarisation pairing is a symplectic pair of
representations of the absolute Galois group of `F`; when `Y' = Y` it is the pair
`(ℚ_p, H¹_ét(X_y, ℚ_p))` with the Weil pairing to `ℚ_p(-1)`. Neither continuity nor
finite-dimensionality enters the definition here; they are properties of the actions and of `A`
that applications impose separately. The algebra `A` need be neither reduced nor split. Its
`ℚ_p`-points `Σ_A = A →ₐ[ℚ_p] ℚ_p` form a finite set (`Finite.algHom`) with the right action of `G`
by precomposition (`AlgHom.mulActionMulOpposite`); they count `ℚ_p`-points only, so `Σ_A` is empty
for `A = ℚ_{p²}` although `A` is étale of dimension two.

A morphism of symplectic pairs `(A, V) → (A', V')` over a base ring `k` is a triple of
`G`-equivariant maps: a `k`-algebra map `f_A : A → A'`, and `f_A`-semilinear maps `f_V : V → V'`
and `f_L : L → L'` with `f_L (ω(x, y)) = ω'(f_V x, f_V y)`. These compose, and a morphism is
determined by its three components (`TauCeti.EquivariantSymplecticModule.Hom.ext`). A morphism has
an inverse exactly when its three components are bijective.

## Main definitions

* `TauCeti.EquivariantSymplecticModule G A V L`: a `G`-equivariant symplectic `A`-module structure
  on `V` with similitude line `L`.
* `TauCeti.EquivariantSymplecticModule.formEquiv`: the isomorphism `V ≃ₗ[A] (V →ₗ[A] L)` given by
  a perfect pairing.
* `TauCeti.EquivariantSymplecticModule.restrict`: the restriction along a monoid homomorphism
  `H →* G`, for instance to a subgroup of `G`.
* `TauCeti.EquivariantSymplecticModule.standardPlane`: the standard symplectic plane `A²` with
  `ω(x, y) = x₀ y₁ - x₁ y₀` and the coordinatewise action of `G`.
* `TauCeti.EquivariantSymplecticModule.Hom`: morphisms of symplectic pairs, with
  `TauCeti.EquivariantSymplecticModule.Hom.id` and `TauCeti.EquivariantSymplecticModule.Hom.comp`.
* `TauCeti.EquivariantSymplecticModule.Hom.invOfBijective`: the inverse of a morphism whose three
  components are bijective.

## Main results

* `TauCeti.EquivariantSymplecticModule.form_swap`: `ω(y, x) = -ω(x, y)`.
* `TauCeti.EquivariantSymplecticModule.nondegenerate`: a perfect pairing is nondegenerate.
* `TauCeti.EquivariantSymplecticModule.Hom.ext`: a morphism of symplectic pairs is determined by
  its algebra, module and line components.
* `TauCeti.EquivariantSymplecticModule.Hom.id_comp`,
  `TauCeti.EquivariantSymplecticModule.Hom.comp_id`,
  `TauCeti.EquivariantSymplecticModule.Hom.comp_assoc`: the category laws.
* `TauCeti.EquivariantSymplecticModule.Hom.exists_comp_eq_id_and_comp_eq_id_iff`: a morphism of
  symplectic pairs is an isomorphism exactly when its algebra, module and line components are
  bijective.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Annals of Mathematics
  201 (2025); arXiv:2204.13674v1, Definitions 4.3 and 4.4 and Example 4.5.
-/

public section

namespace TauCeti

/-- A **`G`-equivariant symplectic `A`-module** structure on `V` with similitude line `L`, for a
monoid `G` acting on the commutative ring `A` by ring endomorphisms (by automorphisms when `G` is
a group) and semilinearly on `V` and `L`: an alternating `A`-bilinear pairing
`form : V → V → L` that is perfect (`x ↦ form x` is bijective onto `V →ₗ[A] L`) and
`G`-equivariant, with `V` finite projective and `L` free of rank one over `A`. Together with `A`
it is a *symplectic pair* of Betts–Stix. -/
@[ext]
structure EquivariantSymplecticModule (G A V L : Type*) [Monoid G] [CommRing A]
    [MulSemiringAction G A] [AddCommGroup V] [Module A V] [DistribMulAction G V]
    [SMulDistribClass G A V] [AddCommGroup L] [Module A L] [DistribMulAction G L]
    [SMulDistribClass G A L] where
  /-- The symplectic pairing. -/
  form : V →ₗ[A] V →ₗ[A] L
  /-- The pairing is alternating. -/
  isAlt : form.IsAlt
  /-- The pairing is perfect: it identifies `V` with `V →ₗ[A] L`. -/
  form_bijective : Function.Bijective form
  /-- The pairing is `G`-equivariant. -/
  smul_form (g : G) (x y : V) : g • form x y = form (g • x) (g • y)
  /-- The module `V` is finitely generated. -/
  finite : Module.Finite A V
  /-- The module `V` is projective; together with `finite`, it is finite locally free. -/
  projective : Module.Projective A V
  /-- The similitude line `L` is free of rank one. -/
  nonempty_linearEquiv_self : Nonempty (L ≃ₗ[A] A)

namespace EquivariantSymplecticModule

variable {G A V L : Type*} [Monoid G] [CommRing A] [MulSemiringAction G A]
  [AddCommGroup V] [Module A V] [DistribMulAction G V] [SMulDistribClass G A V]
  [AddCommGroup L] [Module A L] [DistribMulAction G L] [SMulDistribClass G A L]

section Basic

variable (M : EquivariantSymplecticModule G A V L)

/-- A symplectic pairing vanishes on the diagonal. -/
@[simp]
theorem form_apply_self (x : V) : M.form x x = 0 :=
  M.isAlt x

/-- A symplectic pairing is antisymmetric: `ω(y, x) = -ω(x, y)`. -/
theorem form_swap (x y : V) : M.form y x = -M.form x y :=
  (M.isAlt.neg x y).symm

/-- A perfect pairing is nondegenerate. -/
theorem nondegenerate : M.form.Nondegenerate :=
  M.isAlt.isRefl.nondegenerate_iff_separatingLeft.2 <|
    LinearMap.separatingLeft_iff_ker_eq_bot.2 <| LinearMap.ker_eq_bot.2 M.form_bijective.1

/-- The isomorphism `V ≃ₗ[A] (V →ₗ[A] L)`, `x ↦ ω(x, -)`, given by a perfect pairing. -/
noncomputable def formEquiv : V ≃ₗ[A] (V →ₗ[A] L) :=
  LinearEquiv.ofBijective M.form M.form_bijective

@[simp]
theorem formEquiv_apply (x : V) : M.formEquiv x = M.form x :=
  (rfl)

@[simp]
theorem form_formEquiv_symm_apply (φ : V →ₗ[A] L) : M.form (M.formEquiv.symm φ) = φ :=
  M.formEquiv.apply_symm_apply φ

@[simp]
theorem formEquiv_symm_form (x : V) : M.formEquiv.symm (M.form x) = x :=
  M.formEquiv.symm_apply_apply x

end Basic

section Restrict

variable {H : Type*} [Monoid H] [MulSemiringAction H A] [DistribMulAction H V]
  [SMulDistribClass H A V] [DistribMulAction H L] [SMulDistribClass H A L]

/-- The **restriction** of a `G`-equivariant symplectic module along a monoid homomorphism
`f : H →* G`, for actions of `H` on `V` and `L` through `f`, such as the actions of a subgroup
of `G`: the same pairing, regarded as `H`-equivariant. -/
def restrict (M : EquivariantSymplecticModule G A V L) (f : H →* G)
    (hV : ∀ (h : H) (x : V), h • x = f h • x) (hL : ∀ (h : H) (l : L), h • l = f h • l) :
    EquivariantSymplecticModule H A V L where
  form := M.form
  isAlt := M.isAlt
  form_bijective := M.form_bijective
  smul_form h x y := by rw [hL, hV, hV, M.smul_form]
  finite := M.finite
  projective := M.projective
  nonempty_linearEquiv_self := M.nonempty_linearEquiv_self

@[simp]
theorem restrict_form (M : EquivariantSymplecticModule G A V L) (f : H →* G)
    (hV : ∀ (h : H) (x : V), h • x = f h • x) (hL : ∀ (h : H) (l : L), h • l = f h • l) :
    (M.restrict f hV hL).form = M.form :=
  (rfl)

end Restrict

section StandardPlane

variable (G A)

/-- The **standard symplectic plane** over `A`: the free module `A²` with the pairing
`ω(x, y) = x₀ y₁ - x₁ y₀` of matrix `!![0, 1; -1, 0]`, similitude line `A`, and `G` acting on
each coordinate. -/
noncomputable def standardPlane : EquivariantSymplecticModule G A (Fin 2 → A) A where
  form := Matrix.toLinearMap₂' A !![0, 1; -1, 0]
  isAlt x := by simp [Matrix.toLinearMap₂'_apply_fin_two, mul_comm]
  form_bijective := by
    -- A functional `f` on `A²` is the pairing with `(f e₁, -f e₀)`.
    refine ⟨fun x x' h ↦ funext fun i ↦ ?_,
      fun f ↦ ⟨![f (Pi.single 1 1), -f (Pi.single 0 1)], LinearMap.ext fun y ↦ ?_⟩⟩
    · fin_cases i
      · simpa [Matrix.toLinearMap₂'_apply_fin_two] using LinearMap.congr_fun h (Pi.single 1 1)
      · simpa [Matrix.toLinearMap₂'_apply_fin_two] using LinearMap.congr_fun h (Pi.single 0 1)
    · have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      conv_rhs => rw [hy]
      simp [Matrix.toLinearMap₂'_apply_fin_two]
      ring
  smul_form g x y := by simp [Matrix.toLinearMap₂'_apply_fin_two, smul_mul']
  finite := inferInstance
  projective := inferInstance
  nonempty_linearEquiv_self := ⟨LinearEquiv.refl A A⟩

theorem standardPlane_form : (standardPlane G A).form = Matrix.toLinearMap₂' A !![0, 1; -1, 0] :=
  (rfl)

variable {G A} in
@[simp]
theorem standardPlane_form_apply (x y : Fin 2 → A) :
    (standardPlane G A).form x y = x 0 * y 1 - x 1 * y 0 := by
  simp [standardPlane_form, Matrix.toLinearMap₂'_apply_fin_two, sub_eq_add_neg]

end StandardPlane

section Hom

variable (k : Type*) [CommSemiring k] [Algebra k A]
  {A' V' L' : Type*} [CommRing A'] [MulSemiringAction G A'] [Algebra k A']
  [AddCommGroup V'] [Module A' V'] [DistribMulAction G V'] [SMulDistribClass G A' V']
  [AddCommGroup L'] [Module A' L'] [DistribMulAction G L'] [SMulDistribClass G A' L']

/-- A **morphism of symplectic pairs** `(A, V) → (A', V')` over `k`: a `G`-equivariant
`k`-algebra map `algHom : A → A'`, together with `G`-equivariant `algHom`-semilinear maps
`moduleHom : V → V'` and `lineHom : L → L'` carrying the pairing of `M` to that of `M'`. -/
structure Hom (M : EquivariantSymplecticModule G A V L)
    (M' : EquivariantSymplecticModule G A' V' L') where
  /-- The map of coefficient algebras. -/
  algHom : A →ₐ[k] A'
  /-- The map of coefficient algebras is `G`-equivariant. -/
  algHom_smul (g : G) (a : A) : algHom (g • a) = g • algHom a
  /-- The map of modules, semilinear over `algHom`. -/
  moduleHom : V →ₛₗ[(algHom : A →+* A')] V'
  /-- The map of similitude lines, semilinear over `algHom`. -/
  lineHom : L →ₛₗ[(algHom : A →+* A')] L'
  /-- The map of modules is `G`-equivariant. -/
  moduleHom_smul (g : G) (x : V) : moduleHom (g • x) = g • moduleHom x
  /-- The map of similitude lines is `G`-equivariant. -/
  lineHom_smul (g : G) (l : L) : lineHom (g • l) = g • lineHom l
  /-- The maps carry one pairing to the other. -/
  lineHom_form (x y : V) : lineHom (M.form x y) = M'.form (moduleHom x) (moduleHom y)

namespace Hom

variable {k} {M : EquivariantSymplecticModule G A V L} {M' : EquivariantSymplecticModule G A' V' L'}

/-- A morphism of symplectic pairs is determined by its algebra, module and line components. -/
@[ext]
theorem ext {f f' : Hom k M M'} (hA : f.algHom = f'.algHom)
    (hV : ∀ x, f.moduleHom x = f'.moduleHom x) (hL : ∀ l, f.lineHom l = f'.lineHom l) :
    f = f' := by
  rcases f with ⟨fA, _, fV, fL, _, _, _⟩
  rcases f' with ⟨fA', _, fV', fL', _, _, _⟩
  simp only at hA hV hL
  subst hA
  obtain rfl : fV = fV' := LinearMap.ext hV
  obtain rfl : fL = fL' := LinearMap.ext hL
  rfl

variable (M) in
/-- The identity morphism of a symplectic pair. -/
def id : Hom k M M where
  algHom := AlgHom.id k A
  algHom_smul _ _ := rfl
  moduleHom := LinearMap.id
  lineHom := LinearMap.id
  moduleHom_smul _ _ := rfl
  lineHom_smul _ _ := rfl
  lineHom_form _ _ := rfl

@[simp]
theorem id_algHom : (id M : Hom k M M).algHom = AlgHom.id k A :=
  (rfl)

@[simp]
theorem id_moduleHom_apply (x : V) : (id M : Hom k M M).moduleHom x = x :=
  (rfl)

@[simp]
theorem id_lineHom_apply (l : L) : (id M : Hom k M M).lineHom l = l :=
  (rfl)

variable {A'' V'' L'' : Type*} [CommRing A''] [MulSemiringAction G A''] [Algebra k A'']
  [AddCommGroup V''] [Module A'' V''] [DistribMulAction G V''] [SMulDistribClass G A'' V'']
  [AddCommGroup L''] [Module A'' L''] [DistribMulAction G L''] [SMulDistribClass G A'' L'']
  {M'' : EquivariantSymplecticModule G A'' V'' L''}

/-- The composite of two morphisms of symplectic pairs. -/
def comp (f' : Hom k M' M'') (f : Hom k M M') : Hom k M M'' :=
  letI : RingHomCompTriple (f.algHom : A →+* A') (f'.algHom : A' →+* A'')
      ((f'.algHom.comp f.algHom : A →ₐ[k] A'') : A →+* A'') := ⟨rfl⟩
  { algHom := f'.algHom.comp f.algHom
    algHom_smul g a := by simp [f.algHom_smul, f'.algHom_smul]
    moduleHom := f'.moduleHom.comp f.moduleHom
    lineHom := f'.lineHom.comp f.lineHom
    moduleHom_smul g x := by simp [f.moduleHom_smul, f'.moduleHom_smul]
    lineHom_smul g l := by simp [f.lineHom_smul, f'.lineHom_smul]
    lineHom_form x y := by simp [f.lineHom_form, f'.lineHom_form] }

@[simp]
theorem comp_algHom (f' : Hom k M' M'') (f : Hom k M M') :
    (f'.comp f).algHom = f'.algHom.comp f.algHom :=
  (rfl)

@[simp]
theorem comp_moduleHom_apply (f' : Hom k M' M'') (f : Hom k M M') (x : V) :
    (f'.comp f).moduleHom x = f'.moduleHom (f.moduleHom x) :=
  (rfl)

@[simp]
theorem comp_lineHom_apply (f' : Hom k M' M'') (f : Hom k M M') (l : L) :
    (f'.comp f).lineHom l = f'.lineHom (f.lineHom l) :=
  (rfl)

@[simp]
theorem id_comp (f : Hom k M M') : (id M').comp f = f := by
  ext <;> simp

@[simp]
theorem comp_id (f : Hom k M M') : f.comp (id M) = f := by
  ext <;> simp

theorem comp_assoc {A''' V''' L''' : Type*} [CommRing A'''] [MulSemiringAction G A''']
    [Algebra k A'''] [AddCommGroup V'''] [Module A''' V'''] [DistribMulAction G V''']
    [SMulDistribClass G A''' V'''] [AddCommGroup L'''] [Module A''' L'''] [DistribMulAction G L''']
    [SMulDistribClass G A''' L'''] {M''' : EquivariantSymplecticModule G A''' V''' L'''}
    (f'' : Hom k M'' M''') (f' : Hom k M' M'') (f : Hom k M M') :
    (f''.comp f').comp f = f''.comp (f'.comp f) := by
  ext <;> simp

section Inverse

/-- The ring map underlying a bijective algebra map and that of its inverse are mutually inverse:
Mathlib's `RingHomInvPair.of_ringEquiv`, with both maps written as coerced algebra maps, the
form in which they appear in `invOfBijective`. -/
private theorem ringHomInvPair_ofBijective {R B B' : Type*} [CommSemiring R] [Semiring B]
    [Semiring B'] [Algebra R B] [Algebra R B'] (φ : B →ₐ[R] B') (hφ : Function.Bijective φ) :
    RingHomInvPair (φ : B →+* B') (((AlgEquiv.ofBijective φ hφ).symm : B' →ₐ[R] B) : B' →+* B) :=
  RingHomInvPair.of_ringEquiv (AlgEquiv.ofBijective φ hφ).toRingEquiv

/-- The mirror of `ringHomInvPair_ofBijective`: Mathlib's `RingHomInvPair.of_ringEquiv_symm`. -/
private theorem ringHomInvPair_ofBijective_symm {R B B' : Type*} [CommSemiring R] [Semiring B]
    [Semiring B'] [Algebra R B] [Algebra R B'] (φ : B →ₐ[R] B') (hφ : Function.Bijective φ) :
    RingHomInvPair (((AlgEquiv.ofBijective φ hφ).symm : B' →ₐ[R] B) : B' →+* B) (φ : B →+* B') :=
  RingHomInvPair.of_ringEquiv_symm (AlgEquiv.ofBijective φ hφ).toRingEquiv

variable (f : Hom k M M') (hA : Function.Bijective f.algHom)
  (hV : Function.Bijective f.moduleHom) (hL : Function.Bijective f.lineHom)

/-- The **inverse** of a morphism of symplectic pairs whose algebra, module and line components are
bijective: the componentwise inverse maps. -/
noncomputable def invOfBijective : Hom k M' M :=
  letI := ringHomInvPair_ofBijective f.algHom hA
  letI := ringHomInvPair_ofBijective_symm f.algHom hA
  { algHom := (AlgEquiv.ofBijective f.algHom hA).symm
    algHom_smul g a := hA.1 <| by simp [AlgEquiv.ofBijective_apply_symm_apply, f.algHom_smul]
    moduleHom := (LinearEquiv.ofBijective f.moduleHom hV).symm.toLinearMap
    lineHom := (LinearEquiv.ofBijective f.lineHom hL).symm.toLinearMap
    moduleHom_smul g x := hV.1 <| by
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_ofBijective_symm_apply,
        f.moduleHom_smul]
    lineHom_smul g l := hL.1 <| by
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_ofBijective_symm_apply,
        f.lineHom_smul]
    lineHom_form x y := hL.1 <| by
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_ofBijective_symm_apply,
        f.lineHom_form] }

@[simp]
theorem algHom_invOfBijective_algHom_apply (a : A') :
    f.algHom ((f.invOfBijective hA hV hL).algHom a) = a :=
  AlgEquiv.ofBijective_apply_symm_apply f.algHom hA a

@[simp]
theorem invOfBijective_algHom_algHom_apply (a : A) :
    (f.invOfBijective hA hV hL).algHom (f.algHom a) = a :=
  AlgEquiv.ofBijective_symm_apply_apply f.algHom hA a

@[simp]
theorem moduleHom_invOfBijective_moduleHom_apply (x : V') :
    f.moduleHom ((f.invOfBijective hA hV hL).moduleHom x) = x :=
  letI := ringHomInvPair_ofBijective f.algHom hA
  letI := ringHomInvPair_ofBijective_symm f.algHom hA
  LinearEquiv.apply_ofBijective_symm_apply f.moduleHom x

@[simp]
theorem invOfBijective_moduleHom_moduleHom_apply (x : V) :
    (f.invOfBijective hA hV hL).moduleHom (f.moduleHom x) = x :=
  letI := ringHomInvPair_ofBijective f.algHom hA
  letI := ringHomInvPair_ofBijective_symm f.algHom hA
  LinearEquiv.ofBijective_symm_apply_apply f.moduleHom x

@[simp]
theorem lineHom_invOfBijective_lineHom_apply (l : L') :
    f.lineHom ((f.invOfBijective hA hV hL).lineHom l) = l :=
  letI := ringHomInvPair_ofBijective f.algHom hA
  letI := ringHomInvPair_ofBijective_symm f.algHom hA
  LinearEquiv.apply_ofBijective_symm_apply f.lineHom l

@[simp]
theorem invOfBijective_lineHom_lineHom_apply (l : L) :
    (f.invOfBijective hA hV hL).lineHom (f.lineHom l) = l :=
  letI := ringHomInvPair_ofBijective f.algHom hA
  letI := ringHomInvPair_ofBijective_symm f.algHom hA
  LinearEquiv.ofBijective_symm_apply_apply f.lineHom l

@[simp]
theorem comp_invOfBijective : f.comp (f.invOfBijective hA hV hL) = id M' := by
  ext <;> simp

@[simp]
theorem invOfBijective_comp : (f.invOfBijective hA hV hL).comp f = id M := by
  ext <;> simp

end Inverse

/-- A morphism of symplectic pairs is an isomorphism exactly when its algebra, module and line
components are bijective. -/
theorem exists_comp_eq_id_and_comp_eq_id_iff (f : Hom k M M') :
    (∃ f' : Hom k M' M, f'.comp f = id M ∧ f.comp f' = id M') ↔
      Function.Bijective f.algHom ∧ Function.Bijective f.moduleHom ∧
        Function.Bijective f.lineHom := by
  refine ⟨fun ⟨f', h, h'⟩ ↦ ?_, fun ⟨hA, hV, hL⟩ ↦
    ⟨f.invOfBijective hA hV hL, invOfBijective_comp f hA hV hL, comp_invOfBijective f hA hV hL⟩⟩
  simp only [Hom.ext_iff, AlgHom.ext_iff, comp_algHom, AlgHom.comp_apply, id_algHom,
    AlgHom.id_apply, comp_moduleHom_apply, id_moduleHom_apply, comp_lineHom_apply,
    id_lineHom_apply] at h h'
  exact ⟨Function.bijective_iff_has_inverse.2 ⟨_, h.1, h'.1⟩,
    Function.bijective_iff_has_inverse.2 ⟨_, h.2.1, h'.2.1⟩,
    Function.bijective_iff_has_inverse.2 ⟨_, h.2.2, h'.2.2⟩⟩

end Hom

end Hom

end EquivariantSymplecticModule

end TauCeti
