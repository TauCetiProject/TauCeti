/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Extensions of a representation by a module with trivial action

Let `k` be a commutative semiring, `G` a group, `H ≤ G` a subgroup and `M` a `k`-linear
representation of `G`. This file sets up two categories of extensions of `M` whose kernel carries
the trivial `G`-action, following Feng, Galatius and Venkatesh:

* the category `C_k(G; M)` (`TauCeti.TrivialKernelExtension k M`) of pairs `(V, π)`, with
  `π : V ⟶ M` a surjective map of representations such that `G` acts trivially on `T = ker π`;
* the category `C_k(G, H; M)` (`TauCeti.SectionedExtension k H M`) of triples `(V, π, s)` as
  above, together with an `H`-equivariant `k`-linear section `s` of `π`.

The first is the subcategory `MorphismProperty.Over` of `Over M` cut out by the morphism property
`TauCeti.trivialKernelSurjections`, so an object `E` has middle term `E.left` and projection
`E.hom`. Morphisms in both categories are `G`-equivariant maps over `M`, and in `C_k(G, H; M)` they
must in addition carry one chosen section to the other. They need not induce the identity on
kernels; `SectionedExtension.homEquiv` below describes exactly which kernel maps arise.

The section of an object `(V, π, s)` of `C_k(G, H; M)` measures the failure of `V` to split
`G`-equivariantly by the function `α(g, m) = g • s m - s (g • m)` (`SectionedExtension.cocycle`).
It takes values in `T`, vanishes for `g ∈ H` and satisfies the cocycle relation
`α(g g', m) = α(g, g' • m) + α(g', m)`. Through `(m, t) ↦ s m + t` the module `V` is `M × T`,
on which `g` acts by `(m, t) ↦ (g • m, t + α(g, m))`. In particular the extension is recovered
from its kernel and its cocycle. A morphism `E ⟶ E'` is the same as a `k`-linear map on kernels
which carries the cocycle of `E` to that of `E'` (`SectionedExtension.homEquiv`).

This is the extension category whose initial object is the universal extension of `M` by the
relative homology `H₁(G, H; M)`, the algebraic input to the universality of the Galois action on
symplectic K-theory.

## Main definitions

* `TauCeti.trivialKernelSurjections k G`: the surjective maps of representations whose kernel
  carries the trivial action.
* `TauCeti.TrivialKernelExtension k M`: the category `C_k(G; M)`. Its terminal object is
  `𝟙 M`, by `MorphismProperty.Over.mkIdTerminal`.
* `TauCeti.TrivialKernelExtension.ker` and `kerMap`: the kernel `T` of an extension and the
  `k`-linear map induced on kernels by a morphism.
* `TauCeti.TrivialKernelExtension.IsSplitOver H`: the objects admitting an `H`-equivariant
  `k`-linear section; they span the `H`-split subcategory of `C_k(G; M)`.
* `TauCeti.SectionedExtension k H M`: the category `C_k(G, H; M)`, with the functor
  `SectionedExtension.forget` to `C_k(G; M)` forgetting the section.
* `TauCeti.SectionedExtension.cocycle`: the cocycle `α(g, m) = g • s m - s (g • m)`.
* `TauCeti.SectionedExtension.prodEquiv`: the `k`-linear identification `M × T ≃ V`.
* `TauCeti.SectionedExtension.toKer`: the projection `V → T` along the section.
* `TauCeti.SectionedExtension.ofCocycle`: conversely, the extension `M × T ⟶ M` with action
  `(m, t) ↦ (g • m, t + α(g, m))` built from any family `α` of `k`-linear maps `M → T`
  vanishing on `H` and satisfying the cocycle relation; `ofCocycleKerEquiv` identifies its kernel
  with `T`, carrying its cocycle to `α`.

## Main results

* `TauCeti.TrivialKernelExtension.isSplitOver_iff_exists_retraction`: an extension splits over `H`
  if and only if there is an `H`-invariant retraction of `V` onto its kernel.
* `TauCeti.TrivialKernelExtension.isSplitOver_top_iff_of_isInitial`: an initial object of
  `C_k(G; M)` splits `G`-equivariantly if and only if its kernel is zero.
* `TauCeti.SectionedExtension.cocycle_mul`, `cocycle_eq_zero_of_mem`: the cocycle relation and
  the vanishing on `H`.
* `TauCeti.SectionedExtension.ρ_prodEquiv`: the action on `M × T` is
  `(m, t) ↦ (g • m, t + α(g, m))`.
* `TauCeti.SectionedExtension.homEquiv`: morphisms `E ⟶ E'` are the `k`-linear maps of kernels
  carrying the cocycle of `E` to that of `E'`.
* `TauCeti.SectionedExtension.mkIdTerminal` and `mkIdInitial`: `𝟙 M` is terminal in
  `C_k(G, H; M)`, and also initial when `H = G`.
* `TauCeti.SectionedExtension.forget` is faithful, and `SectionedExtension.forgetToSplit` is
  faithful and essentially surjective.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  (2023), Definition 7.3 and equations (7.4)–(7.6).
-/

public section

universe w u v

open CategoryTheory Limits

namespace TauCeti

variable (k : Type u) (G : Type v) [CommSemiring k] [Group G]

/-- The surjective maps of representations `π : V ⟶ M` such that `G` acts trivially on the
kernel of `π`. -/
def trivialKernelSurjections : MorphismProperty (Rep.{w} k G) :=
  fun V _ π ↦ Function.Surjective π.hom ∧ ∀ (g : G) (v : V), π.hom v = 0 → V.ρ g v = v

variable {k G}

lemma trivialKernelSurjections_iff {V M : Rep.{w} k G} (π : V ⟶ M) :
    trivialKernelSurjections k G π ↔
      Function.Surjective π.hom ∧ ∀ (g : G) (v : V), π.hom v = 0 → V.ρ g v = v :=
  Iff.rfl

instance : (trivialKernelSurjections.{w} k G).ContainsIdentities where
  id_mem M := ⟨Function.surjective_id, fun g v hv ↦ by simp_all⟩

variable (k)

/-- **An extension of a representation by a module with trivial action**, an object of the
category `C_k(G; M)`: a representation `V = E.left` of `G` together with a surjective map of
representations `π = E.hom : V ⟶ M` such that `G` acts trivially on the kernel of `π`.
Morphisms are maps of representations over `M`. -/
abbrev TrivialKernelExtension (M : Rep.{w} k G) :=
  (trivialKernelSurjections.{w} k G).Over ⊤ M

namespace TrivialKernelExtension

variable {k} {M : Rep.{w} k G}

section Kernel

variable (E : TrivialKernelExtension k M)

/-- The projection of an extension is surjective. -/
lemma hom_surjective : Function.Surjective E.hom.hom :=
  E.prop.1

/-- Every element of `G` fixes every vector in the kernel of the projection. -/
lemma ρ_apply_of_hom_apply_eq_zero (g : G) {v : E.left} (hv : E.hom.hom v = 0) :
    E.left.ρ g v = v :=
  E.prop.2 g v hv

/-- The kernel `T = ker π` of an extension, a `k`-submodule of `V` on which `G` acts trivially:
the underlying submodule of the kernel `Representation.IntertwiningMap.ker` of `π`. -/
def ker : Submodule k E.left :=
  E.hom.hom.ker.toSubmodule

@[simp]
lemma mem_ker {v : E.left} : v ∈ E.ker ↔ E.hom.hom v = 0 :=
  Representation.IntertwiningMap.mem_ker _ _ _ v

-- The `simp` normal form writes the source and target of `E.hom` as `E.left` and `M`.
@[simp]
lemma hom_apply_coe_ker (t : E.ker) : (Rep.Hom.hom (A := E.left) (B := M) E.hom) t = 0 :=
  E.mem_ker.1 t.property

/-- Every element of `G` fixes every vector of the kernel. -/
lemma ρ_apply_of_mem_ker (g : G) {v : E.left} (hv : v ∈ E.ker) : E.left.ρ g v = v :=
  E.ρ_apply_of_hom_apply_eq_zero g (E.mem_ker.1 hv)

end Kernel

variable {E E' E'' : TrivialKernelExtension k M}

@[simp]
lemma hom_apply_left_apply (f : E ⟶ E') (v : E.left) :
    (Rep.Hom.hom (A := E'.left) (B := M) E'.hom) (f.left.hom v) = E.hom.hom v := by
  rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, MorphismProperty.Over.w f]

/-- The `k`-linear map induced on kernels by a morphism of extensions. -/
def kerMap (f : E ⟶ E') : E.ker →ₗ[k] E'.ker :=
  f.left.hom.toLinearMap.restrict fun v hv ↦ by
    rw [mem_ker] at hv ⊢
    exact (hom_apply_left_apply f v).trans hv

@[simp]
lemma coe_kerMap_apply (f : E ⟶ E') (t : E.ker) :
    (kerMap f t : E'.left) = f.left.hom t := (rfl)

@[simp]
lemma kerMap_id (E : TrivialKernelExtension k M) : kerMap (𝟙 E) = LinearMap.id := by
  ext t
  simp

@[simp]
lemma kerMap_comp (f : E ⟶ E') (g : E' ⟶ E'') : kerMap (f ≫ g) = kerMap g ∘ₗ kerMap f := by
  ext t
  simp

/-- The kernel map of an isomorphism of extensions is bijective. -/
lemma kerMap_bijective (f : E ⟶ E') [IsIso f] : Function.Bijective (kerMap f) :=
  ⟨LinearMap.injective_of_comp_eq_id _ (kerMap (inv f))
      (by rw [← kerMap_comp, IsIso.hom_inv_id, kerMap_id]),
    LinearMap.surjective_of_comp_eq_id (kerMap (inv f)) _
      (by rw [← kerMap_comp, IsIso.inv_hom_id, kerMap_id])⟩

section Split

variable (H : Subgroup G)

/-- An extension `π : V ⟶ M` **splits over** a subgroup `H` if `π` has an `H`-equivariant
`k`-linear section. The extensions which split over `H` span the `H`-split subcategory
`ObjectProperty.FullSubcategory (IsSplitOver H)` of `C_k(G; M)`. -/
def IsSplitOver (E : TrivialKernelExtension k M) : Prop :=
  ∃ s : M.V →ₗ[k] E.left.V, (∀ h ∈ H, ∀ m, s (M.ρ h m) = E.left.ρ h (s m)) ∧
    ∀ m, E.hom.hom (s m) = m

lemma isSplitOver_iff (E : TrivialKernelExtension k M) :
    IsSplitOver H E ↔ ∃ s : M.V →ₗ[k] E.left.V, (∀ h ∈ H, ∀ m, s (M.ρ h m) = E.left.ρ h (s m)) ∧
      ∀ m, E.hom.hom (s m) = m :=
  Iff.rfl

end Split

end TrivialKernelExtension

/-- **An extension with a chosen section over a subgroup**, an object of the category
`C_k(G, H; M)`: an extension `π : V ⟶ M` of `M` by a module with trivial `G`-action, together with
an `H`-equivariant `k`-linear section `s` of `π`. -/
structure SectionedExtension (H : Subgroup G) (M : Rep.{w} k G)
    extends toTrivialKernelExtension : TrivialKernelExtension k M where
  /-- The chosen section `s : M → V` of `π`. -/
  s : M.V →ₗ[k] left.V
  /-- The section is `H`-equivariant. -/
  s_ρ_apply (h : G) (hh : h ∈ H) (m : M.V) : s (M.ρ h m) = left.ρ h (s m)
  /-- The section is a section of `π`, stated with the source and target of `π` written as
  `left` and `M` as in `simp` normal form. -/
  hom_s_apply (m : M.V) : (Rep.Hom.hom (A := left) (B := M) hom) (s m) = m

namespace SectionedExtension

open TrivialKernelExtension

variable {k} {H : Subgroup G} {M : Rep.{w} k G}

attribute [simp] hom_s_apply

/-- The extension with a chosen section over `H` given by a map of representations `π : V ⟶ M`
whose kernel carries the trivial action and an `H`-equivariant `k`-linear section `s` of `π`.
The surjectivity of `π` follows from the section. -/
@[expose] def ofSection (V : Rep.{w} k G) (π : V ⟶ M)
    (hρ : ∀ (g : G) (v : V), π.hom v = 0 → V.ρ g v = v) (s : M.V →ₗ[k] V.V)
    (hs : ∀ h ∈ H, ∀ m, s (M.ρ h m) = V.ρ h (s m))
    (hπs : ∀ m, π.hom (s m) = m) : SectionedExtension k H M where
  toTrivialKernelExtension := MorphismProperty.Over.mk ⊤ π
    ((trivialKernelSurjections_iff π).2 ⟨fun m ↦ ⟨s m, hπs m⟩, hρ⟩)
  s := s
  s_ρ_apply := hs
  hom_s_apply := hπs

section ofSection

variable (V : Rep.{w} k G) (π : V ⟶ M) (hρ : ∀ (g : G) (v : V), π.hom v = 0 → V.ρ g v = v)
  (s : M.V →ₗ[k] V.V) (hs : ∀ h ∈ H, ∀ m, s (M.ρ h m) = V.ρ h (s m)) (hπs : ∀ m, π.hom (s m) = m)

@[simp]
lemma ofSection_left : (ofSection V π hρ s hs hπs).left = V := (rfl)

@[simp]
lemma ofSection_hom : (ofSection V π hρ s hs hπs).hom = π := (rfl)

@[simp]
lemma ofSection_s : (ofSection V π hρ s hs hπs).s = s := (rfl)

end ofSection

section Cocycle

variable (E : SectionedExtension k H M)

lemma isSplitOver : IsSplitOver H E.toTrivialKernelExtension :=
  ⟨E.s, E.s_ρ_apply, E.hom_s_apply⟩

/-- The **cocycle** `α(g, m) = g • s m - s (g • m)` of an extension with a chosen section,
valued in the kernel `T` of `π`. It measures the failure of the section to be
`g`-equivariant. -/
def cocycle (g : G) : M.V →ₗ[k] ker E.toTrivialKernelExtension :=
  LinearMap.codRestrict (ker E.toTrivialKernelExtension) (E.left.ρ g ∘ₗ E.s - E.s ∘ₗ M.ρ g)
    fun m ↦ by simp [Rep.hom_comm_apply]

@[simp]
lemma coe_cocycle_apply (g : G) (m : M.V) :
    (E.cocycle g m : E.left) = E.left.ρ g (E.s m) - E.s (M.ρ g m) := (rfl)

lemma cocycle_apply_eq_zero_iff (g : G) (m : M.V) :
    E.cocycle g m = 0 ↔ E.left.ρ g (E.s m) = E.s (M.ρ g m) := by
  rw [← Subtype.coe_inj, coe_cocycle_apply, Submodule.coe_zero, sub_eq_zero]

/-- The cocycle vanishes on `H`, where the section is equivariant. -/
lemma cocycle_eq_zero_of_mem {h : G} (hh : h ∈ H) : E.cocycle h = 0 := by
  ext m
  simp [E.s_ρ_apply h hh]

@[simp]
lemma cocycle_one : E.cocycle 1 = 0 :=
  E.cocycle_eq_zero_of_mem H.one_mem

/-- The **cocycle relation** `α(g g', m) = α(g, g' • m) + α(g', m)`. -/
lemma cocycle_mul (g g' : G) (m : M.V) :
    E.cocycle (g * g') m = E.cocycle g (M.ρ g' m) + E.cocycle g' m := by
  ext
  have h := ρ_apply_of_mem_ker _ g (E.cocycle g' m).property
  simp only [coe_cocycle_apply] at h
  simp only [coe_cocycle_apply, map_mul, mul_apply_eq_comp, Submodule.coe_add]
  rw [map_sub] at h
  rw [← h]
  abel

/-- The `k`-linear identification `(m, t) ↦ s m + t` of `M × T` with the middle term `V`,
where `T` is the kernel of `π`. -/
def prodEquiv : (M.V × ker E.toTrivialKernelExtension) ≃ₗ[k] E.left where
  toFun x := E.s x.1 + x.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
    abel
  map_smul' c x := by simp
  invFun v := (E.hom.hom v, ⟨v - E.s (E.hom.hom v), by simp⟩)
  left_inv x := by
    ext
    · simp [(mem_ker _).1 x.2.property]
    · simp [(mem_ker _).1 x.2.property]
  right_inv v := by simp

@[simp]
lemma prodEquiv_apply (x : M.V × ker E.toTrivialKernelExtension) :
    E.prodEquiv x = E.s x.1 + x.2 := (rfl)

@[simp]
lemma prodEquiv_symm_apply_fst (v : E.left) : (E.prodEquiv.symm v).1 = E.hom.hom v := (rfl)

@[simp]
lemma coe_prodEquiv_symm_apply_snd (v : E.left) :
    ((E.prodEquiv.symm v).2 : E.left) = v - E.s (E.hom.hom v) := (rfl)

@[simp]
lemma prodEquiv_symm_s_apply (m : M.V) : E.prodEquiv.symm (E.s m) = (m, 0) := by
  rw [LinearEquiv.symm_apply_eq, prodEquiv_apply, Submodule.coe_zero, add_zero]

@[simp]
lemma prodEquiv_symm_coe_ker (t : ker E.toTrivialKernelExtension) :
    E.prodEquiv.symm t = (0, t) := by
  rw [LinearEquiv.symm_apply_eq, prodEquiv_apply, map_zero, zero_add]

/-- On `M × T`, the element `g` acts by `(m, t) ↦ (g • m, t + α(g, m))`. -/
lemma ρ_prodEquiv (g : G) (x : M.V × ker E.toTrivialKernelExtension) :
    E.left.ρ g (E.prodEquiv x) = E.prodEquiv (M.ρ g x.1, x.2 + E.cocycle g x.1) := by
  simp only [prodEquiv_apply, map_add, Submodule.coe_add, coe_cocycle_apply,
    ρ_apply_of_mem_ker _ g x.2.property]
  abel

/-- On `M × T`, an element `h ∈ H` acts diagonally, by `(m, t) ↦ (h • m, t)`. -/
lemma ρ_prodEquiv_of_mem {h : G} (hh : h ∈ H) (x : M.V × ker E.toTrivialKernelExtension) :
    E.left.ρ h (E.prodEquiv x) = E.prodEquiv (M.ρ h x.1, x.2) := by
  rw [ρ_prodEquiv, E.cocycle_eq_zero_of_mem hh, LinearMap.zero_apply, add_zero]

/-- The projection `v ↦ v - s (π v)` of the middle term `V` onto the kernel `T` along the chosen
section: the second coordinate of `V ≃ M × T`. -/
def toKer : E.left.V →ₗ[k] ker E.toTrivialKernelExtension :=
  LinearMap.snd k M.V _ ∘ₗ E.prodEquiv.symm.toLinearMap

@[simp]
lemma coe_toKer_apply (v : E.left) : (E.toKer v : E.left) = v - E.s (E.hom.hom v) := (rfl)

@[simp]
lemma toKer_s_apply (m : M.V) : E.toKer (E.s m) = 0 := by
  ext
  simp

@[simp]
lemma toKer_coe_ker (t : ker E.toTrivialKernelExtension) : E.toKer t = t := by
  ext
  simp

lemma toKer_prodEquiv (x : M.V × ker E.toTrivialKernelExtension) :
    E.toKer (E.prodEquiv x) = x.2 := by
  rw [prodEquiv_apply, map_add, toKer_s_apply, toKer_coe_ker, zero_add]

lemma toKer_surjective : Function.Surjective E.toKer :=
  fun t ↦ ⟨t, E.toKer_coe_ker t⟩

/-- The action of `g` changes the component in the kernel by the cocycle. -/
@[simp]
lemma toKer_ρ_apply (g : G) (v : E.left) :
    E.toKer (E.left.ρ g v) = E.toKer v + E.cocycle g (E.hom.hom v) := by
  obtain ⟨x, rfl⟩ := E.prodEquiv.surjective v
  rw [ρ_prodEquiv, toKer_prodEquiv, toKer_prodEquiv]
  simp

/-- The action on the middle term `V`, in terms of the section, the projection onto the kernel and
the cocycle. -/
lemma ρ_apply_eq (g : G) (v : E.left) :
    E.left.ρ g v = E.s (M.ρ g (E.hom.hom v)) + (E.toKer v + E.cocycle g (E.hom.hom v)) := by
  obtain ⟨x, rfl⟩ := E.prodEquiv.surjective v
  rw [ρ_prodEquiv, toKer_prodEquiv]
  simp

/-- If `g` acts trivially on `V ⧸ J V`, the values of the cocycle at `g` lie in `J T`. -/
lemma cocycle_mem_smul_top (J : Ideal k) {g : G}
    (hg : ∀ v, E.left.ρ g v - v ∈ (J • ⊤ : Submodule k E.left.V)) (m : M.V) :
    E.cocycle g m ∈ (J • ⊤ : Submodule k (ker E.toTrivialKernelExtension)) := by
  have h : E.toKer (E.left.ρ g (E.s m) - E.s m) = E.cocycle g m := by
    ext
    simp [Rep.hom_comm_apply]
  rw [← h]
  exact Submodule.smul_top_le_comap_smul_top J E.toKer (hg (E.s m))

end Cocycle

/-- A morphism of extensions with chosen sections over `H`: a morphism of the underlying
extensions carrying one chosen section to the other. The induced map on kernels need not be the
identity; it must carry the cocycle of `E` to that of `E'` (see `homEquiv`). -/
@[ext]
structure Hom (E E' : SectionedExtension k H M) where
  /-- The underlying morphism of extensions, forgetting the sections. -/
  toHom : E.toTrivialKernelExtension ⟶ E'.toTrivialKernelExtension
  left_s_apply (m : M.V) : toHom.left.hom (E.s m) = E'.s m := by simp

attribute [simp] Hom.left_s_apply

instance : Category (SectionedExtension k H M) where
  Hom := Hom
  id E := { toHom := 𝟙 E.toTrivialKernelExtension, left_s_apply _ := rfl }
  comp f g :=
    { toHom := f.toHom ≫ g.toHom
      left_s_apply m := by simp }

variable {E E' E'' : SectionedExtension k H M}

@[ext]
lemma hom_ext {f g : E ⟶ E'} (h : f.toHom = g.toHom) : f = g :=
  Hom.ext h

@[simp]
lemma id_toHom (E : SectionedExtension k H M) : Hom.toHom (𝟙 E) = 𝟙 E.toTrivialKernelExtension :=
  (rfl)

@[simp]
lemma comp_toHom (f : E ⟶ E') (g : E' ⟶ E'') : (f ≫ g).toHom = f.toHom ≫ g.toHom := (rfl)

/-- A morphism carries the cocycle of `E` to the cocycle of `E'` through its kernel map. -/
@[simp]
lemma kerMap_cocycle (f : E ⟶ E') (g : G) (m : M.V) :
    kerMap f.toHom (E.cocycle g m) = E'.cocycle g m := by
  ext
  simp [Rep.hom_comm_apply]

/-- A morphism commutes with the projections onto the kernels. -/
@[simp]
lemma kerMap_toKer (f : E ⟶ E') (v : E.left) :
    kerMap f.toHom (E.toKer v) = E'.toKer (f.toHom.left.hom v) := by
  ext
  simp

/-- The middle-term map of a morphism, in the coordinates `M × T` of `prodEquiv`, is the identity
on `M` and the kernel map on `T`. -/
lemma left_prodEquiv (f : E ⟶ E') (x : M.V × ker E.toTrivialKernelExtension) :
    f.toHom.left.hom (E.prodEquiv x) = E'.prodEquiv (x.1, kerMap f.toHom x.2) := by
  simp

/-- A morphism of extensions with chosen sections is determined by its kernel map. -/
lemma hom_ext_kerMap {f g : E ⟶ E'} (h : kerMap f.toHom = kerMap g.toHom) : f = g := by
  ext v
  obtain ⟨x, rfl⟩ := E.prodEquiv.surjective v
  simp only [Representation.IntertwiningMap.toLinearMap_apply, left_prodEquiv, h]

/-- The morphism of extensions with chosen sections induced by a `k`-linear map of kernels
carrying the cocycle of `E` to that of `E'`: in the coordinates of `prodEquiv`, it is
`(m, t) ↦ (m, φ t)`. -/
def homOfKerMap (φ : ker E.toTrivialKernelExtension →ₗ[k] ker E'.toTrivialKernelExtension)
    (hφ : ∀ g m, φ (E.cocycle g m) = E'.cocycle g m) : E ⟶ E' where
  toHom := MorphismProperty.Over.homMk (Rep.ofHom
    { toLinearMap := E'.prodEquiv.toLinearMap ∘ₗ (LinearMap.id.prodMap φ) ∘ₗ
        E.prodEquiv.symm.toLinearMap
      isIntertwining' g := by
        ext v
        obtain ⟨x, rfl⟩ := E.prodEquiv.surjective v
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
          ρ_prodEquiv, LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
          map_add, hφ] }) (by
    ext v
    simp)
  left_s_apply m := by
    simp

@[simp]
lemma kerMap_homOfKerMap
    (φ : ker E.toTrivialKernelExtension →ₗ[k] ker E'.toTrivialKernelExtension)
    (hφ : ∀ g m, φ (E.cocycle g m) = E'.cocycle g m) :
    kerMap (homOfKerMap φ hφ).toHom = φ := by
  ext t
  simp [homOfKerMap]

/-- **Morphisms of extensions with chosen sections are kernel maps compatible with the
cocycles**: a morphism `E ⟶ E'` is the same as a `k`-linear map `φ : T → T'` of kernels with
`φ (α(g, m)) = α'(g, m)`. -/
def homEquiv (E E' : SectionedExtension k H M) :
    (E ⟶ E') ≃ {φ : ker E.toTrivialKernelExtension →ₗ[k] ker E'.toTrivialKernelExtension //
      ∀ g m, φ (E.cocycle g m) = E'.cocycle g m} where
  toFun f := ⟨kerMap f.toHom, kerMap_cocycle f⟩
  invFun φ := homOfKerMap φ.val φ.property
  left_inv f := hom_ext_kerMap (by simp)
  right_inv φ := by simp

@[simp]
lemma coe_homEquiv_apply (f : E ⟶ E') :
    (homEquiv E E' f : ker E.toTrivialKernelExtension →ₗ[k] ker E'.toTrivialKernelExtension) =
    kerMap f.toHom := (rfl)

@[simp]
lemma homEquiv_symm_apply
    (φ : {φ : ker E.toTrivialKernelExtension →ₗ[k] ker E'.toTrivialKernelExtension //
      ∀ g m, φ (E.cocycle g m) = E'.cocycle g m}) :
    (homEquiv E E').symm φ = homOfKerMap φ.val φ.property := (rfl)

section OfCocycle

variable {T : Type w} [AddCommGroup T] [Module k T] (α : G → M.V →ₗ[k] T)

/-- A family `α g : M → T` satisfying the cocycle relation vanishes at `g = 1`. -/
lemma map_one_of_cocycle_mul (hα : ∀ g g' m, α (g * g') m = α g (M.ρ g' m) + α g' m) :
    α 1 = 0 := by
  ext m
  simpa using hα 1 1 m

/-- **The representation twisted by a cocycle**: for a family of `k`-linear maps `α g : M → T`
satisfying the cocycle relation `α(g g', m) = α(g, g' • m) + α(g', m)`, the representation of `G`
on `M × T` in which `g` acts by `(m, t) ↦ (g • m, t + α(g, m))`. -/
def cocycleRepresentation (hα : ∀ g g' m, α (g * g') m = α g (M.ρ g' m) + α g' m) :
    Representation k G (M.V × T) where
  toFun g := (M.ρ g ∘ₗ LinearMap.fst k M.V T).prod
    (LinearMap.snd k M.V T + α g ∘ₗ LinearMap.fst k M.V T)
  map_one' := LinearMap.ext fun x ↦ Prod.ext (by simp) (by simp [map_one_of_cocycle_mul α hα])
  map_mul' g g' := LinearMap.ext fun x ↦ Prod.ext (by simp) (by simp [hα]; abel)

variable {α} (hα : ∀ g g' m, α (g * g') m = α g (M.ρ g' m) + α g' m)

@[simp]
lemma cocycleRepresentation_apply (g : G) (x : M.V × T) :
    cocycleRepresentation α hα g x = (M.ρ g x.1, x.2 + α g x.1) := (rfl)

variable (hH : ∀ h ∈ H, α h = 0)

variable (α) in
/-- **The extension of `M` by `T` with a prescribed cocycle**: for a family of `k`-linear maps
`α g : M → T` vanishing on `H` and satisfying the cocycle relation, the projection
`M × T ⟶ M` from the twisted representation `cocycleRepresentation α hα`, with the
`H`-equivariant section `m ↦ (m, 0)`. Its kernel is `T` and its cocycle is `α`
(`ofCocycleKerEquiv_cocycle`). -/
@[expose] def ofCocycle : SectionedExtension k H M :=
  ofSection (Rep.of (cocycleRepresentation α hα))
    (Rep.ofHom ⟨LinearMap.fst k M.V T, fun _ ↦ LinearMap.ext fun _ ↦ by simp⟩)
    (fun g x hx ↦ by
      simp only [Rep.hom_ofHom, Representation.IntertwiningMap.coe_mk, LinearMap.fst_apply] at hx
      ext <;> simp [hx])
    (LinearMap.inl k M.V T) (fun h hh m ↦ by ext <;> simp [hH h hh]) fun _ ↦ (rfl)

@[simp]
lemma ofCocycle_left : (ofCocycle α hα hH).left = Rep.of (cocycleRepresentation α hα) := (rfl)

@[simp]
lemma ofCocycle_left_ρ_apply (g : G) (x : M.V × T) :
    (ofCocycle α hα hH).left.ρ g x = ((M.ρ g x.1, x.2 + α g x.1) : M.V × T) := (rfl)

-- The `simp` normal form writes the source and target of the projection as `left` and `M`.
@[simp]
lemma ofCocycle_hom_apply (x : M.V × T) :
    (Rep.Hom.hom (A := (ofCocycle α hα hH).left) (B := M) (ofCocycle α hα hH).hom) x = x.1 :=
  (rfl)

@[simp]
lemma ofCocycle_s_apply (m : M.V) : (ofCocycle α hα hH).s m = ((m, 0) : M.V × T) := (rfl)

lemma mem_ker_ofCocycle_iff (x : M.V × T) :
    x ∈ ker (ofCocycle α hα hH).toTrivialKernelExtension ↔ x.1 = 0 :=
  (mem_ker _).trans (Eq.congr_left (ofCocycle_hom_apply hα hH x))

/-- The kernel of `ofCocycle α hα hH`, the vectors `(0, t)` of `M × T`, is `T`. -/
def ofCocycleKerEquiv : ker (ofCocycle α hα hH).toTrivialKernelExtension ≃ₗ[k] T where
  toFun x := (x.val : M.V × T).2
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  invFun t := ⟨((0, t) : M.V × T), (mem_ker_ofCocycle_iff hα hH _).2 (rfl)⟩
  left_inv x := Subtype.ext <| Prod.ext ((mem_ker_ofCocycle_iff hα hH _).1 x.property).symm (rfl)
  right_inv _ := (rfl)

lemma ofCocycleKerEquiv_apply (x : ker (ofCocycle α hα hH).toTrivialKernelExtension) :
    ofCocycleKerEquiv hα hH x = (x.val : M.V × T).2 := (rfl)

@[simp]
lemma coe_ofCocycleKerEquiv_symm_apply (t : T) :
    (((ofCocycleKerEquiv hα hH).symm t).val : M.V × T) = (0, t) := (rfl)

/-- The cocycle of `ofCocycle α hα hH` is `α`. -/
@[simp]
lemma ofCocycleKerEquiv_cocycle (g : G) (m : M.V) :
    ofCocycleKerEquiv hα hH ((ofCocycle α hα hH).cocycle g m) = α g m := by
  simp only [ofCocycleKerEquiv_apply, coe_cocycle_apply, ofCocycle_left_ρ_apply, ofCocycle_s_apply]
  -- The subtraction is that of `M × T`, but its instance is the one carried by the middle term of
  -- `ofCocycle α hα hH`, which `Prod.snd_sub` does not match syntactically.
  exact (sub_zero _).trans (zero_add _)

end OfCocycle

variable (H M)

/-- The functor `C_k(G, H; M) ⥤ C_k(G; M)` forgetting the chosen section. -/
@[expose, simps]
def forget : SectionedExtension k H M ⥤ TrivialKernelExtension k M where
  obj E := E.toTrivialKernelExtension
  map f := f.toHom

/-- The functor `C_k(G, H; M) ⥤ C_k(G; M)` forgetting the chosen section lands in the `H`-split
subcategory. -/
@[expose, simps!]
def forgetToSplit :
    SectionedExtension k H M ⥤
      ObjectProperty.FullSubcategory (TrivialKernelExtension.IsSplitOver (M := M) H) :=
  ObjectProperty.lift _ (forget H M) isSplitOver

/-- Every extension which splits over `H` is the underlying extension of an object of
`C_k(G, H; M)`. -/
lemma exists_forget_obj_eq {E : TrivialKernelExtension k M} (hE : E.IsSplitOver H) :
    ∃ E' : SectionedExtension k H M, (forget H M).obj E' = E := by
  obtain ⟨s, hs, hπs⟩ := hE
  exact ⟨{ toTrivialKernelExtension := E, s, s_ρ_apply := hs, hom_s_apply := hπs }, rfl⟩

/-- A morphism of extensions with chosen sections is determined by its underlying morphism of
extensions. -/
instance : (forget H M).Faithful where
  map_injective h := hom_ext h

instance : (forgetToSplit H M).Faithful :=
  .of_comp_iso (ObjectProperty.liftCompιIso _ (forget H M) isSplitOver)

/-- Every extension which splits over `H` underlies an extension with a chosen section. -/
instance : (forgetToSplit H M).EssSurj where
  mem_essImage E := by
    obtain ⟨E', hE'⟩ := exists_forget_obj_eq H M E.property
    exact ⟨E', ⟨(ObjectProperty.ι _).preimageIso (eqToIso hE')⟩⟩

/-- The extension `𝟙 M : M ⟶ M`, with zero kernel and the identity section. -/
@[expose] def mkId : SectionedExtension k H M :=
  ofSection M (𝟙 M) (fun _ _ hv ↦ by simp_all) LinearMap.id (fun _ _ _ ↦ rfl) fun _ ↦ by simp

@[simp] lemma mkId_left : (mkId H M).left = M := (rfl)

@[simp] lemma mkId_hom : (mkId H M).hom = 𝟙 M := (rfl)

@[simp] lemma mkId_s : (mkId H M).s = LinearMap.id := (rfl)

/-- Forgetting the section sends `mkId H M` to the terminal object `𝟙 M` of `C_k(G; M)`
(`MorphismProperty.Over.mkIdTerminal`). -/
lemma forget_obj_mkId :
    (forget H M).obj (mkId H M) =
      MorphismProperty.Over.mk ⊤ (𝟙 M) ((trivialKernelSurjections k G).id_mem M) :=
  (rfl)

/-- The extension `𝟙 M` has zero kernel. -/
@[simp]
lemma mkId_ker : ker (mkId H M).toTrivialKernelExtension = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  rw [mem_ker, mkId_hom] at hv
  -- `hv : (𝟙 M).hom v = 0` with `v : (mkId H M).left`; `simp` cannot apply `Rep.id_apply` to it
  -- because the type of `v` is not syntactically `M`, so we use the lemma by unification.
  exact (Rep.id_apply M v).symm.trans hv

instance : Subsingleton (ker (mkId H M).toTrivialKernelExtension) := by
  rw [mkId_ker]
  infer_instance

/-- The extension `𝟙 M` is terminal in `C_k(G, H; M)`: a morphism to it is a kernel map to the
zero kernel. -/
def mkIdTerminal : IsTerminal (mkId H M) :=
  .ofUniqueHom (fun E ↦ (homEquiv E _).symm ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩)
    fun _ _ ↦ hom_ext_kerMap (Subsingleton.elim _ _)

/-- For `H = G`, the extension `𝟙 M` is also initial in `C_k(G, G; M)`: the unique morphism to
`E` is its section, which is then `G`-equivariant. -/
def mkIdInitial : IsInitial (mkId ⊤ M) :=
  .ofUniqueHom (fun E ↦ (homEquiv _ E).symm
      ⟨0, fun g m ↦ by simp [E.cocycle_eq_zero_of_mem (Subgroup.mem_top g)]⟩)
    fun _ _ ↦ hom_ext_kerMap <| LinearMap.ext fun t ↦ by
      rw [Subsingleton.elim t 0, map_zero, map_zero]

end SectionedExtension

namespace TrivialKernelExtension

open SectionedExtension

variable {k} {M : Rep.{w} k G}

/-- **Splittings as retractions**: an extension `π : V ⟶ M` splits over `H` if and only if there is
an `H`-invariant `k`-linear retraction of `V` onto the kernel of `π`. -/
lemma isSplitOver_iff_exists_retraction (H : Subgroup G) (E : TrivialKernelExtension k M) :
    IsSplitOver H E ↔ ∃ r : E.left.V →ₗ[k] E.ker,
      (∀ h ∈ H, ∀ v, r (E.left.ρ h v) = r v) ∧ ∀ t : E.ker, r t = t := by
  constructor
  · intro hE
    obtain ⟨E', hE'⟩ := exists_forget_obj_eq H M hE
    rw [SectionedExtension.forget_obj] at hE'
    subst hE'
    refine ⟨E'.toKer, fun h hh v ↦ ?_, E'.toKer_coe_ker⟩
    rw [toKer_ρ_apply, E'.cocycle_eq_zero_of_mem hh, LinearMap.zero_apply, add_zero]
  · rintro ⟨r, hr, hrt⟩
    let p : E.left.V →ₗ[k] M.V := E.hom.hom.toLinearMap
    have hp (h : G) (v : E.left.V) : p (E.left.ρ h v) = M.ρ h (p v) :=
      Rep.hom_comm_apply (A := E.left) (B := M) E.hom h v
    have hker {v : E.left.V} (hv : p v = 0) : v ∈ E.ker := E.mem_ker.2 hv
    have hpt (t : E.ker) : p t = 0 := E.mem_ker.1 t.property
    -- `(r, π) : V → T × M` is bijective, and the section is `m ↦ (r, π)⁻¹ (0, m)`
    have hbij : Function.Bijective (r.prod p) := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ ?_, fun ⟨t, m⟩ ↦ ?_⟩
      · obtain ⟨hrv, hpv⟩ := Prod.ext_iff.1 hv
        exact congrArg Subtype.val ((hrt ⟨v, hker hpv⟩).symm.trans hrv)
      · obtain ⟨v, hv⟩ : ∃ v, p v = m := E.hom_surjective m
        let w : E.ker := ⟨t - r v, hker (by rw [map_sub, hpt, hpt, sub_zero])⟩
        refine ⟨v + w, Prod.ext (Subtype.ext ?_) (by simp [hpt, hv])⟩
        have hrw : r (v + w) = r v + w := by rw [map_add, hrt]
        exact (congrArg Subtype.val hrw).trans (add_sub_cancel _ _)
    let e := LinearEquiv.ofBijective (r.prod p) hbij
    have he (m : M.V) : r (e.symm (0, m)) = 0 ∧ p (e.symm (0, m)) = m :=
      Prod.ext_iff.1 (e.apply_symm_apply (0, m))
    refine ⟨e.symm.toLinearMap ∘ₗ LinearMap.inr k E.ker M.V, fun h hh m ↦ ?_, fun m ↦ (he m).2⟩
    refine hbij.1 (Prod.ext ?_ ?_)
    · exact (he _).1.trans ((hr h hh _).trans (he m).1).symm
    · exact (he _).2.trans ((hp h _).trans (congrArg _ (he m).2)).symm

/-- **An initial extension splits only if its kernel is zero**: for an initial object `E` of the
category `C_k(G; M)`, the projection has a `G`-equivariant section if and only if the kernel of `E`
is zero. -/
lemma isSplitOver_top_iff_of_isInitial {E : TrivialKernelExtension k M} (hE : IsInitial E) :
    IsSplitOver ⊤ E ↔ Subsingleton E.ker := by
  constructor
  · rw [isSplitOver_iff]
    rintro ⟨s, hs, hπs⟩
    -- the endomorphism `s ∘ π` of `E` kills the kernel, and it is the identity
    let e : E ⟶ E := MorphismProperty.Over.homMk (E.hom ≫ Rep.ofHom
      ⟨s, fun g ↦ LinearMap.ext (hs g (Subgroup.mem_top g))⟩) (by ext v; simp [hπs])
    -- this holds by the definitions of `Over.homMk`, `Rep.ofHom` and composition in `Rep k G`
    have he (v : E.left) : e.left.hom v = s (E.hom.hom v) := rfl
    refine subsingleton_of_forall_eq 0 fun t ↦ Subtype.ext ?_
    calc (t : E.left) = (𝟙 E : E ⟶ E).left.hom t := rfl
      _ = e.left.hom t := by rw [hE.hom_ext e (𝟙 E)]
      _ = s (E.hom.hom (t : E.left)) := he t
      _ = 0 := by rw [E.mem_ker.1 t.property, map_zero]
  · exact fun _ ↦ (E.isSplitOver_iff_exists_retraction ⊤).2
      ⟨0, fun _ _ _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩

end TrivialKernelExtension

end TauCeti
