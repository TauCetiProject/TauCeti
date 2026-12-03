/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Extensions of a representation by a module with trivial action

Let `k` be a commutative semiring, `G` a group, `H ≤ G` a subgroup and `M` a `k`-linear
representation of `G`. This file sets up two categories of extensions of `M` whose kernel carries
the trivial `G`-action, following Feng, Galatius and Venkatesh:

* the category `C_k(G; M)` (`TauCeti.TrivialKernelExtension k M`) of pairs `(V, π)`, with
  `π : V ⟶ M` a surjective map of representations such that `G` acts trivially on `T = ker π`;
* the category `C_k(G, H; M)` (`TauCeti.SectionedExtension k H M`) of triples `(V, π, s)` as
  above, together with an `H`-equivariant `k`-linear section `s` of `π`.

Morphisms in both categories are `G`-equivariant maps over `M`, and in `C_k(G, H; M)` they must in
addition carry one chosen section to the other. They may induce an arbitrary `k`-linear map on
kernels.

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

* `TauCeti.TrivialKernelExtension k M`: the category `C_k(G; M)`, with terminal object
  `TrivialKernelExtension.mkId M` given by `𝟙 M`.
* `TauCeti.TrivialKernelExtension.IsSplitOver H`: the objects admitting an `H`-equivariant
  `k`-linear section; they span the `H`-split subcategory of `C_k(G; M)`.
* `TauCeti.SectionedExtension k H M`: the category `C_k(G, H; M)`, with the functor
  `SectionedExtension.forget` to `C_k(G; M)` forgetting the section.
* `TauCeti.SectionedExtension.cocycle`: the cocycle `α(g, m) = g • s m - s (g • m)`.
* `TauCeti.SectionedExtension.prodEquiv`: the `k`-linear identification `M × T ≃ V`.

## Main results

* `TauCeti.SectionedExtension.cocycle_mul`, `cocycle_eq_zero_of_mem`: the cocycle relation and
  the vanishing on `H`.
* `TauCeti.SectionedExtension.ρ_prodEquiv`: the action on `M × T` is
  `(m, t) ↦ (g • m, t + α(g, m))`.
* `TauCeti.SectionedExtension.homEquiv`: morphisms `E ⟶ E'` are the `k`-linear maps of kernels
  carrying the cocycle of `E` to that of `E'`.
* `TauCeti.SectionedExtension.mkIdTerminal` and `mkIdInitial`: `𝟙 M` is terminal in
  `C_k(G, H; M)`, and also initial when `H = G`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  (2023), Definition 7.3 and equations (7.4)–(7.6).
-/

public section

universe w u v

open CategoryTheory Limits

namespace TauCeti

variable (k : Type u) {G : Type v} [CommSemiring k] [Group G]

/-- **An extension of a representation by a module with trivial action**, an object of the
category `C_k(G; M)`: a representation `V` of `G` together with a surjective map of
representations `π : V ⟶ M` such that `G` acts trivially on the kernel of `π`. -/
structure TrivialKernelExtension (M : Rep.{w} k G) where
  /-- The middle term `V` of the extension. -/
  V : Rep.{w} k G
  /-- The projection `π : V ⟶ M`. -/
  π : V ⟶ M
  /-- The projection is surjective. -/
  surjective_π : Function.Surjective π.hom
  /-- Every element of `G` fixes every vector in the kernel of the projection. -/
  ρ_apply_of_π_eq_zero (g : G) {v : V} : π.hom v = 0 → V.ρ g v = v

namespace TrivialKernelExtension

variable {k} {M : Rep.{w} k G}

section Kernel

variable (E : TrivialKernelExtension k M)

/-- The kernel `T = ker π` of an extension, a `k`-submodule of `V` on which `G` acts trivially. -/
def kernel : Submodule k E.V :=
  LinearMap.ker E.π.hom.toLinearMap

@[simp]
lemma mem_kernel {v : E.V} : v ∈ E.kernel ↔ E.π.hom v = 0 :=
  LinearMap.mem_ker

@[simp]
lemma π_hom_apply_coe_kernel (t : E.kernel) : E.π.hom t = 0 :=
  E.mem_kernel.1 t.property

/-- Every element of `G` fixes every vector of the kernel. -/
lemma ρ_apply_of_mem_kernel (g : G) {v : E.V} (hv : v ∈ E.kernel) : E.V.ρ g v = v :=
  E.ρ_apply_of_π_eq_zero g (E.mem_kernel.1 hv)

end Kernel

/-- A morphism of extensions of `M`: a map of representations over `M`. It may induce any
`k`-linear map on kernels. -/
@[ext]
structure Hom (E E' : TrivialKernelExtension k M) where
  /-- The underlying map of representations. -/
  hom : E.V ⟶ E'.V
  w : hom ≫ E'.π = E.π := by cat_disch

attribute [reassoc (attr := simp)] Hom.w

instance : Category (TrivialKernelExtension k M) where
  Hom := Hom
  id E := { hom := 𝟙 E.V }
  comp f g := { hom := f.hom ≫ g.hom }

variable {E E' E'' : TrivialKernelExtension k M}

@[ext]
lemma hom_ext {f g : E ⟶ E'} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom (E : TrivialKernelExtension k M) : Hom.hom (𝟙 E) = 𝟙 E.V := rfl

@[simp]
lemma comp_hom (f : E ⟶ E') (g : E' ⟶ E'') : (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[simp]
lemma Hom.π_hom_apply (f : E ⟶ E') (v : E.V) : E'.π.hom (f.hom.hom v) = E.π.hom v := by
  rw [← Representation.IntertwiningMap.comp_apply, ← Rep.hom_comp, f.w]

/-- The `k`-linear map induced on kernels by a morphism of extensions. -/
def Hom.kernelMap (f : E ⟶ E') : E.kernel →ₗ[k] E'.kernel :=
  f.hom.hom.toLinearMap.restrict fun v hv ↦ by simpa using hv

@[simp]
lemma Hom.coe_kernelMap_apply (f : E ⟶ E') (t : E.kernel) :
    (f.kernelMap t : E'.V) = f.hom.hom t := (rfl)

variable (M) in
/-- The extension `𝟙 M : M ⟶ M`, with zero kernel. -/
@[expose] def mkId : TrivialKernelExtension k M where
  V := M
  π := 𝟙 M
  surjective_π := Function.surjective_id
  ρ_apply_of_π_eq_zero g v hv := by simp_all

@[simp] lemma mkId_V : (mkId M).V = M := rfl

@[simp] lemma mkId_π : (mkId M).π = 𝟙 M := rfl

variable (M) in
/-- The extension `𝟙 M` is terminal in `C_k(G; M)`: the unique morphism from `E` is `π`. -/
def mkIdTerminal : IsTerminal (mkId M) :=
  .ofUniqueHom (fun E ↦ { hom := E.π }) fun E f ↦ hom_ext <| by
    rw [← Category.comp_id f.hom]
    exact f.w

section Split

variable (H : Subgroup G)

/-- An extension `π : V ⟶ M` **splits over** a subgroup `H` if `π` has an `H`-equivariant
`k`-linear section. The extensions which split over `H` span the `H`-split subcategory
`ObjectProperty.FullSubcategory (IsSplitOver H)` of `C_k(G; M)`. -/
def IsSplitOver (E : TrivialKernelExtension k M) : Prop :=
  ∃ s : M.V →ₗ[k] E.V, (∀ h ∈ H, ∀ m, s (M.ρ h m) = E.V.ρ h (s m)) ∧ ∀ m, E.π.hom (s m) = m

end Split

end TrivialKernelExtension

/-- **An extension with a chosen section over a subgroup**, an object of the category
`C_k(G, H; M)`: an extension `π : V ⟶ M` of `M` by a module with trivial `G`-action, together with
an `H`-equivariant `k`-linear section `s` of `π`. -/
structure SectionedExtension (H : Subgroup G) (M : Rep.{w} k G)
    extends TrivialKernelExtension k M where
  /-- The chosen section `s : M → V` of `π`. -/
  s : M.V →ₗ[k] V.V
  /-- The section is `H`-equivariant. -/
  s_ρ_apply (h : G) (hh : h ∈ H) (m : M.V) : s (M.ρ h m) = V.ρ h (s m)
  /-- The section is a section of `π`. -/
  π_s_apply (m : M.V) : π.hom (s m) = m

namespace SectionedExtension

open TrivialKernelExtension

variable {k} {H : Subgroup G} {M : Rep.{w} k G}

attribute [simp] π_s_apply

/-- The extension with a chosen section over `H` given by a map of representations `π : V ⟶ M`
whose kernel carries the trivial action and an `H`-equivariant `k`-linear section `s` of `π`.
The surjectivity of `π` follows from the section. -/
@[expose] def ofSection (V : Rep.{w} k G) (π : V ⟶ M)
    (hρ : ∀ (g : G) {v : V}, π.hom v = 0 → V.ρ g v = v) (s : M.V →ₗ[k] V.V)
    (hs : ∀ h ∈ H, ∀ m, s (M.ρ h m) = V.ρ h (s m))
    (hπs : ∀ m, π.hom (s m) = m) : SectionedExtension k H M where
  V := V
  π := π
  surjective_π m := ⟨s m, hπs m⟩
  ρ_apply_of_π_eq_zero := hρ
  s := s
  s_ρ_apply := hs
  π_s_apply := hπs

section Cocycle

variable (E : SectionedExtension k H M)

lemma isSplitOver : E.IsSplitOver H :=
  ⟨E.s, E.s_ρ_apply, E.π_s_apply⟩

/-- The **cocycle** `α(g, m) = g • s m - s (g • m)` of an extension with a chosen section,
valued in the kernel `T` of `π`. It measures the failure of the section to be
`g`-equivariant. -/
def cocycle (g : G) : M.V →ₗ[k] E.kernel :=
  LinearMap.codRestrict E.kernel (E.V.ρ g ∘ₗ E.s - E.s ∘ₗ M.ρ g) fun m ↦ by
    simp [Rep.hom_comm_apply]

@[simp]
lemma coe_cocycle_apply (g : G) (m : M.V) :
    (E.cocycle g m : E.V) = E.V.ρ g (E.s m) - E.s (M.ρ g m) := (rfl)

lemma cocycle_apply_eq_zero_iff (g : G) (m : M.V) :
    E.cocycle g m = 0 ↔ E.V.ρ g (E.s m) = E.s (M.ρ g m) := by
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
  have h := E.ρ_apply_of_mem_kernel g (E.cocycle g' m).property
  simp only [coe_cocycle_apply] at h
  simp only [coe_cocycle_apply, map_mul, mul_apply_eq_comp, Submodule.coe_add]
  rw [map_sub] at h
  rw [← h]
  abel

/-- The `k`-linear identification `(m, t) ↦ s m + t` of `M × T` with the middle term `V`,
where `T` is the kernel of `π`. -/
def prodEquiv : (M.V × E.kernel) ≃ₗ[k] E.V where
  toFun x := E.s x.1 + x.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
    abel
  map_smul' c x := by simp
  invFun v := (E.π.hom v, ⟨v - E.s (E.π.hom v), by simp⟩)
  left_inv x := by
    ext
    · simp [E.mem_kernel.1 x.2.property]
    · simp [E.mem_kernel.1 x.2.property]
  right_inv v := by simp

@[simp]
lemma prodEquiv_apply (x : M.V × E.kernel) : E.prodEquiv x = E.s x.1 + x.2 := (rfl)

@[simp]
lemma prodEquiv_symm_apply_fst (v : E.V) : (E.prodEquiv.symm v).1 = E.π.hom v := (rfl)

@[simp]
lemma coe_prodEquiv_symm_apply_snd (v : E.V) :
    ((E.prodEquiv.symm v).2 : E.V) = v - E.s (E.π.hom v) := (rfl)

@[simp]
lemma prodEquiv_symm_s_apply (m : M.V) : E.prodEquiv.symm (E.s m) = (m, 0) := by
  rw [LinearEquiv.symm_apply_eq, prodEquiv_apply, Submodule.coe_zero, add_zero]

@[simp]
lemma prodEquiv_symm_coe_kernel (t : E.kernel) : E.prodEquiv.symm t = (0, t) := by
  rw [LinearEquiv.symm_apply_eq, prodEquiv_apply, map_zero, zero_add]

/-- On `M × T`, the element `g` acts by `(m, t) ↦ (g • m, t + α(g, m))`. -/
lemma ρ_prodEquiv (g : G) (x : M.V × E.kernel) :
    E.V.ρ g (E.prodEquiv x) = E.prodEquiv (M.ρ g x.1, x.2 + E.cocycle g x.1) := by
  simp only [prodEquiv_apply, map_add, Submodule.coe_add, coe_cocycle_apply,
    E.ρ_apply_of_mem_kernel g x.2.property]
  abel

/-- On `M × T`, an element `h ∈ H` acts diagonally, by `(m, t) ↦ (h • m, t)`. -/
lemma ρ_prodEquiv_of_mem {h : G} (hh : h ∈ H) (x : M.V × E.kernel) :
    E.V.ρ h (E.prodEquiv x) = E.prodEquiv (M.ρ h x.1, x.2) := by
  rw [ρ_prodEquiv, E.cocycle_eq_zero_of_mem hh, LinearMap.zero_apply, add_zero]

end Cocycle

/-- A morphism of extensions with chosen sections over `H`: a map of representations over `M`
carrying one chosen section to the other. It may induce any `k`-linear map on kernels. -/
@[ext]
structure Hom (E E' : SectionedExtension k H M) where
  /-- The underlying map of representations. -/
  hom : E.V ⟶ E'.V
  w : hom ≫ E'.π = E.π := by cat_disch
  hom_s_apply (m : M.V) : hom.hom (E.s m) = E'.s m := by simp

attribute [reassoc (attr := simp)] Hom.w
attribute [simp] Hom.hom_s_apply

instance : Category (SectionedExtension k H M) where
  Hom := Hom
  id E := { hom := 𝟙 E.V }
  comp f g := { hom := f.hom ≫ g.hom }

variable {E E' E'' : SectionedExtension k H M}

@[ext]
lemma hom_ext {f g : E ⟶ E'} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom (E : SectionedExtension k H M) : Hom.hom (𝟙 E) = 𝟙 E.V := rfl

@[simp]
lemma comp_hom (f : E ⟶ E') (g : E' ⟶ E'') : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The underlying morphism of extensions, forgetting the sections. -/
def Hom.toHom (f : E ⟶ E') : E.toTrivialKernelExtension ⟶ E'.toTrivialKernelExtension where
  hom := f.hom
  w := f.w

@[simp]
lemma Hom.toHom_hom (f : E ⟶ E') : f.toHom.hom = f.hom := (rfl)

@[simp]
lemma id_toHom (E : SectionedExtension k H M) : Hom.toHom (𝟙 E) = 𝟙 E.toTrivialKernelExtension :=
  (rfl)

@[simp]
lemma comp_toHom (f : E ⟶ E') (g : E' ⟶ E'') : (f ≫ g).toHom = f.toHom ≫ g.toHom := (rfl)

/-- A morphism carries the cocycle of `E` to the cocycle of `E'` through its kernel map. -/
@[simp]
lemma Hom.kernelMap_cocycle (f : E ⟶ E') (g : G) (m : M.V) :
    f.toHom.kernelMap (E.cocycle g m) = E'.cocycle g m := by
  ext
  simp [Rep.hom_comm_apply]

/-- The middle-term map of a morphism, in the coordinates `M × T` of `prodEquiv`, is the identity
on `M` and the kernel map on `T`. -/
lemma Hom.hom_prodEquiv (f : E ⟶ E') (x : M.V × E.kernel) :
    f.hom.hom (E.prodEquiv x) = E'.prodEquiv (x.1, f.toHom.kernelMap x.2) := by
  simp

/-- A morphism of extensions with chosen sections is determined by its kernel map. -/
lemma Hom.ext_kernelMap {f g : E ⟶ E'} (h : f.toHom.kernelMap = g.toHom.kernelMap) : f = g := by
  have key (v : E.V) : f.hom.hom v = g.hom.hom v := by
    obtain ⟨x, rfl⟩ := E.prodEquiv.surjective v
    rw [Hom.hom_prodEquiv, Hom.hom_prodEquiv, h]
  ext v
  exact key v

/-- The morphism of extensions with chosen sections induced by a `k`-linear map of kernels
carrying the cocycle of `E` to that of `E'`: in the coordinates of `prodEquiv`, it is
`(m, t) ↦ (m, φ t)`. -/
def Hom.ofKernelMap (φ : E.kernel →ₗ[k] E'.kernel)
    (hφ : ∀ g m, φ (E.cocycle g m) = E'.cocycle g m) : E ⟶ E' where
  hom := Rep.ofHom
    { toLinearMap := E'.prodEquiv.toLinearMap ∘ₗ (LinearMap.id.prodMap φ) ∘ₗ
        E.prodEquiv.symm.toLinearMap
      isIntertwining' g := by
        ext v
        obtain ⟨x, rfl⟩ := E.prodEquiv.surjective v
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
          ρ_prodEquiv, LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_apply,
          map_add, hφ] }
  w := by
    ext v
    simp
  hom_s_apply m := by
    simp

@[simp]
lemma Hom.kernelMap_ofKernelMap (φ : E.kernel →ₗ[k] E'.kernel)
    (hφ : ∀ g m, φ (E.cocycle g m) = E'.cocycle g m) :
    (Hom.ofKernelMap φ hφ).toHom.kernelMap = φ := by
  ext t
  simp [Hom.ofKernelMap]

/-- **Morphisms of extensions with chosen sections are kernel maps compatible with the
cocycles**: a morphism `E ⟶ E'` is the same as a `k`-linear map `φ : T → T'` of kernels with
`φ (α(g, m)) = α'(g, m)`. -/
def homEquiv (E E' : SectionedExtension k H M) :
    (E ⟶ E') ≃ {φ : E.kernel →ₗ[k] E'.kernel // ∀ g m, φ (E.cocycle g m) = E'.cocycle g m} where
  toFun f := ⟨f.toHom.kernelMap, f.kernelMap_cocycle⟩
  invFun φ := Hom.ofKernelMap φ.val φ.property
  left_inv f := Hom.ext_kernelMap (by simp)
  right_inv φ := by simp

@[simp]
lemma coe_homEquiv_apply (f : E ⟶ E') : (homEquiv E E' f : E.kernel →ₗ[k] E'.kernel) =
    f.toHom.kernelMap := (rfl)

variable (H M)

/-- The functor `C_k(G, H; M) ⥤ C_k(G; M)` forgetting the chosen section. -/
@[expose, simps]
def forget : SectionedExtension k H M ⥤ TrivialKernelExtension k M where
  obj E := E.toTrivialKernelExtension
  map f := f.toHom

/-- The functor `C_k(G, H; M) ⥤ C_k(G; M)` forgetting the chosen section lands in the `H`-split
subcategory. -/
def forgetToSplit :
    SectionedExtension k H M ⥤
      ObjectProperty.FullSubcategory (TrivialKernelExtension.IsSplitOver (M := M) H) :=
  ObjectProperty.lift _ (forget H M) isSplitOver

/-- Every extension which splits over `H` is the underlying extension of an object of
`C_k(G, H; M)`. -/
lemma exists_forget_obj_eq {E : TrivialKernelExtension k M} (hE : E.IsSplitOver H) :
    ∃ E' : SectionedExtension k H M, (forget H M).obj E' = E := by
  obtain ⟨s, hs, hπs⟩ := hE
  exact ⟨{ E with s, s_ρ_apply := hs, π_s_apply := hπs }, rfl⟩

/-- The extension `𝟙 M : M ⟶ M`, with zero kernel and the identity section. -/
@[expose] def mkId : SectionedExtension k H M :=
  ofSection M (𝟙 M) (fun _ _ hv ↦ by simp_all) LinearMap.id (fun _ _ _ ↦ rfl) fun _ ↦ rfl

@[simp] lemma mkId_V : (mkId H M).V = M := rfl

@[simp] lemma mkId_π : (mkId H M).π = 𝟙 M := rfl

@[simp] lemma mkId_s : (mkId H M).s = LinearMap.id := rfl

@[simp]
lemma forget_obj_mkId : (forget H M).obj (mkId H M) = TrivialKernelExtension.mkId M := rfl

/-- The extension `𝟙 M` has zero kernel. -/
@[simp]
lemma mkId_kernel : (mkId H M).kernel = ⊥ := by
  ext v
  rw [TrivialKernelExtension.mem_kernel, Submodule.mem_bot]
  -- The projection of `mkId H M` is `𝟙 M`, whose underlying function is the identity of `M`.
  exact Iff.rfl

/-- The extension `𝟙 M` is terminal in `C_k(G, H; M)`: the unique morphism from `E` is `π`. -/
def mkIdTerminal : IsTerminal (mkId H M) :=
  .ofUniqueHom (fun E ↦ { hom := E.π, hom_s_apply := E.π_s_apply })
    fun E f ↦ hom_ext <| by
      rw [← Category.comp_id f.hom]
      exact f.w

/-- For `H = G`, the extension `𝟙 M` is also initial in `C_k(G, G; M)`: the unique morphism to
`E` is its section, which is then `G`-equivariant. -/
def mkIdInitial : IsInitial (mkId ⊤ M) :=
  .ofUniqueHom (fun E ↦ (homEquiv _ E).symm
      ⟨0, fun g m ↦ by
        rw [E.cocycle_eq_zero_of_mem (Subgroup.mem_top g), LinearMap.zero_apply,
          LinearMap.zero_apply]⟩)
    fun E f ↦ Hom.ext_kernelMap <| LinearMap.ext fun t ↦ by
      obtain rfl : t = 0 := Subtype.ext ((Submodule.mem_bot k).1 (mkId_kernel ⊤ M ▸ t.property))
      simp only [map_zero]

end SectionedExtension

end TauCeti
