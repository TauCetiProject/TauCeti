/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Center.Linear
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Smooth.Category
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.Intertwining

/-!
# The centre of the category of smooth representations

For a commutative ring `A` and a topological group `G`, the *smooth centre*
`TauCeti.SmoothCenter A G` is the centre `CatCenter (SmoothRep A G)` of the category of smooth
representations: the endomorphisms `z` of the identity functor, a family of intertwining maps
`z_V : V → V` commuting with every morphism. It is a commutative ring, written `Z(G, A)`, and an
`A`-algebra through the scalar endomorphisms `a ↦ (v ↦ a • v)`, as is the centre of any linear
category (`TauCeti.CategoryTheory.Center.Linear`). Mathlib's `CatCenter.app`,
`CatCenter.naturality` and `CatCenter.ext` give evaluation, commutation with morphisms (here
`TauCeti.SmoothCenter.naturality_apply`, on every vector) and equality tested on every object (here
`TauCeti.SmoothCenter.ext`, on every vector), and Mathlib's action of
`CatCenter C` on morphisms (`CatCenter.smul_eq`, `CatCenter.smul_eq'`) is the action of `Z(G, A)`
on `Hom_G(V, W)`, compatible from both sides.

An element of `Z(G, A)` restricts to subrepresentations and passes to quotients
(`TauCeti.SmoothCenter.app_subtype`, `TauCeti.SmoothCenter.app_mkQ`). It is determined by its
values on the permutation representations `A[G ⧸ U]` for `U` open
(`TauCeti.SmoothCenter.ext_of_ofMulAction_quotient`), or, for locally profinite `G`, compact open
(`TauCeti.SmoothCenter.ext_of_ofMulAction_quotient_isCompact`): a vector `v` fixed by `U` is the
image of the coset `U` under the intertwining map `A[G ⧸ U] → V`, `g U ↦ ρ g v`. Both come from
`TauCeti.SmoothCenter.ext_of_ofMulAction_quotient_of_exists_le_stabilizer`. On a `G`-invariant
vector, and so on every trivial representation, `z` acts by a scalar `scalar z`
(`TauCeti.SmoothCenter.app_apply_of_forall_eq`, `TauCeti.SmoothCenter.app_trivial_apply`), and
`scalar` is an `A`-algebra homomorphism `Z(G, A) → A`. For a trivial group the smooth centre is
`A` (`TauCeti.SmoothCenter.algEquivOfSubsingleton`).

Conversely, let `𝒦` be a family of open subgroups such that every open subgroup contains a member
of `𝒦`, and let `e_K ∈ A[G ⧸ K]`, `K ∈ 𝒦`, be compatible: for `K' ≤ K` in `𝒦` and `g` such that
`K'` fixes the coset `gK`, the map `A[G ⧸ K'] → A[G ⧸ K]`, `xK' ↦ xgK`, sends `e_{K'}` to `g e_K`.
Acting on a vector `v` fixed by `K ∈ 𝒦` as the image of `e_K` under `g K ↦ ρ g v` defines an
element of `Z(G, A)` (`TauCeti.SmoothCenter.ofCosetFamily`,
`TauCeti.SmoothCenter.ofCosetFamily_app_apply`).

A central element `c` of the group algebra `A[G]` acts on every smooth representation by an
intertwining map `v ↦ c • v`, and these maps commute with every morphism. This gives an
`A`-algebra homomorphism `TauCeti.SmoothCenter.ofCenter` from the centre of `A[G]` to `Z(G, A)`;
for a discrete group it is an isomorphism (`TauCeti.RepresentationTheory.Smooth.Center.Discrete`).

## Main definitions

* `TauCeti.SmoothRep.centerActionHom`: the action of the smooth centre on a smooth representation
  `V`, as a homomorphism of `A`-algebras to `End_A(V)`.
* `TauCeti.SmoothCenter A G`: the centre of the category `SmoothRep A G`, a commutative
  `A`-algebra.
* `TauCeti.SmoothCenter.scalar`: the `A`-algebra homomorphism sending `z` to the scalar by which
  it acts on every trivial representation.
* `TauCeti.SmoothCenter.algEquivOfSubsingleton`: for a trivial group, `A ≃ₐ[A] Z(G, A)`.
* `TauCeti.SmoothCenter.ofCenter`: the `A`-algebra homomorphism from the centre of `A[G]` to the
  smooth centre.
* `TauCeti.SmoothCenter.ofCosetFamily`: the element of the smooth centre given by a compatible
  family of coset elements.

## References

* J. Bernstein, *Second adjointness for representations of reductive p-adic groups*, 1987
  manuscript, §1.8, p. 8 (the centre and its action on morphisms and extensions).
-/

public section

open CategoryTheory Representation

universe w u v

namespace TauCeti

variable (A : Type u) [CommRing A] (G : Type v) [Group G] [TopologicalSpace G]

/-- The **smooth centre** `Z(G, A)`: the centre `CatCenter (SmoothRep A G)` of the category of
smooth representations, the ring of natural endomorphisms of its identity functor. -/
abbrev SmoothCenter : Type _ :=
  CatCenter (SmoothRep.{w} A G)

namespace SmoothCenter

variable {A G}

/-- The image of `a : A` in the smooth centre acts on every smooth representation by `a`. -/
@[simp] lemma algebraMap_app_hom_hom_apply (a : A) (V : SmoothRep.{w} A G) (v : V.obj) :
    ((algebraMap A (SmoothCenter.{w} A G) a).app V).hom.hom v = a • v := by
  rw [CatCenter.algebraMap_app]
  simp [SmoothRep.hom_smul, Rep.smul_hom]

/-- Two elements of the smooth centre are equal if they act alike on every vector of every smooth
representation. -/
@[ext] lemma ext {z z' : SmoothCenter.{w} A G}
    (h : ∀ (V : SmoothRep.{w} A G) (v : V.obj), (z.app V).hom.hom v = (z'.app V).hom.hom v) :
    z = z' :=
  CatCenter.ext _ _ fun V ↦ ObjectProperty.hom_ext _ <| Rep.hom_ext <|
    IntertwiningMap.ext <| LinearMap.ext (h V)

/-- An element `z` of the smooth centre commutes with every morphism `f : V ⟶ W`, evaluated at a
vector `x` of `V`: `CategoryTheory.NatTrans.naturality_apply`, stated with the intertwining maps
`(z.app V).hom.hom` and `f.hom.hom` of the `SmoothRep` API. -/
lemma naturality_apply (z : SmoothCenter.{w} A G) {V W : SmoothRep.{w} A G} (f : V ⟶ W)
    (x : V.obj) : (z.app W).hom.hom (f.hom.hom x) = f.hom.hom ((z.app V).hom.hom x) :=
  NatTrans.naturality_apply (End.asHom z) f x

/-- **The centre restricts to subrepresentations**: on a subrepresentation `W` of a smooth
representation `V`, an element `z` of the smooth centre acts as it acts on `V`. -/
lemma app_subtype (z : SmoothCenter.{w} A G) {V : SmoothRep.{w} A G}
    (W : Subrepresentation V.obj.ρ) (x : W.toSubmodule) :
    ((z.app (SmoothRep.of W.toRepresentation)).hom.hom x : V.obj) = (z.app V).hom.hom x := by
  have := congr($(z.naturality (X := SmoothRep.of W.toRepresentation) (Y := V)
    (ObjectProperty.homMk (Rep.ofHom W.subtype))).hom.hom x)
  simpa using this.symm

variable [SeparatelyContinuousMul G] in
/-- **The centre passes to quotients**: on the quotient of a smooth representation `V` by a
subrepresentation `W`, an element `z` of the smooth centre acts on the class of `v` as the class
of `z_V v`. -/
lemma app_mkQ (z : SmoothCenter.{w} A G) {V : SmoothRep.{w} A G}
    (W : Subrepresentation V.obj.ρ) (v : V.obj) :
    (z.app (SmoothRep.of W.quotient)).hom.hom (W.toSubmodule.mkQ v) =
      W.toSubmodule.mkQ ((z.app V).hom.hom v) := by
  have := congr($(z.naturality (X := V) (Y := SmoothRep.of W.quotient)
    (ObjectProperty.homMk (Rep.ofHom (W.toSubmodule.mkQ.intertwiningMap_of_isIntertwiningMap _ _
      fun _ _ ↦ rfl)))).hom.hom v)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom] at this
  exact this

section OfCenter

/-! ### The centre of the group algebra -/

/-- The element of the smooth centre given by a central element `c` of `A[G]`: it acts on every
smooth representation as `c`, through `Representation.asAlgebraHom`. The underlying function of
`ofCenter`. -/
private noncomputable def ofCenterFun (c : Subalgebra.center A (MonoidAlgebra A G)) :
    SmoothCenter.{w} A G :=
  .of
    { app V := ObjectProperty.homMk
        (Rep.ofHom (IntertwiningMap.centralAlgebraMul V.obj.ρ c.property))
      naturality V W f := by
        ext v
        exact (IntertwiningMap.apply_asAlgebraHom f.hom.hom c v).symm }

private lemma ofCenterFun_app_hom_hom_apply (c : Subalgebra.center A (MonoidAlgebra A G))
    (V : SmoothRep.{w} A G) (v : V.obj) :
    ((ofCenterFun c).app V).hom.hom v = V.obj.ρ.asAlgebraHom c v :=
  (rfl)

/-- A central element of `A[G]`, acting on every smooth representation, as an element of the
smooth centre: the `A`-algebra homomorphism from the centre of `A[G]` to `Z(G, A)`. -/
noncomputable def ofCenter :
    Subalgebra.center A (MonoidAlgebra A G) →ₐ[A] SmoothCenter.{w} A G where
  toFun := ofCenterFun
  map_one' := by ext; simp [ofCenterFun_app_hom_hom_apply]
  map_mul' c c' := by
    ext V v
    rw [CatCenter.mul_app]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply,
      ofCenterFun_app_hom_hom_apply, Subalgebra.coe_mul]
    rw [Subalgebra.mem_center_iff.1 c'.property, map_mul, mul_apply_eq_comp]
  map_zero' := by ext; simp [ofCenterFun_app_hom_hom_apply]
  map_add' c c' := by
    ext V v
    simp only [CatCenter.app_add, SmoothRep.add_hom, Rep.add_hom, IntertwiningMap.coe_add,
      Pi.add_apply, ofCenterFun_app_hom_hom_apply, Subalgebra.coe_add, map_add,
      LinearMap.add_apply]
  commutes' a := by
    ext V v
    rw [algebraMap_app_hom_hom_apply, ofCenterFun_app_hom_hom_apply]
    simp

/-- `ofCenter c` acts on every vector `v` as `c`. -/
@[simp] lemma ofCenter_app_hom_hom_apply (c : Subalgebra.center A (MonoidAlgebra A G))
    (V : SmoothRep.{w} A G) (v : V.obj) :
    ((ofCenter c).app V).hom.hom v = V.obj.ρ.asAlgebraHom c v :=
  (rfl)

end OfCenter

section Generators

/-! ### Generators: the permutation representations `A[G ⧸ U]`

The permutation representations `A[G ⧸ U]` live in `Type (max u v)`, so the statements of this
section are about `SmoothCenter.{max u v} A G`. -/

variable [SeparatelyContinuousMul G]

/-- The value of `z` at a vector `v` fixed by an open subgroup `U` is the image of `z` applied to
the coset `U` of `A[G ⧸ U]` under the intertwining map `g U ↦ ρ g v`. -/
lemma app_apply_eq_cosetLift (z : SmoothCenter.{max u v} A G) (V : SmoothRep.{max u v} A G)
    (U : OpenSubgroup G) {v : V.obj} (hv : (U : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    (z.app V).hom.hom v = V.obj.ρ.cosetLift U v hv
      ((z.app (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))))).hom.hom
        (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)) := by
  have := congr($(z.naturality (X := SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))))
    (Y := V) (ObjectProperty.homMk (Rep.ofHom (V.obj.ρ.cosetLift U v hv)))).hom.hom
      (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1))
  simpa using this

/-- **Permutation representations detect the smooth centre**, relative to a class `P` of open
subgroups such that every vector of every smooth representation is fixed by some `U` in `P`: two
elements of `Z(G, A)` that agree on `A[G ⧸ U]` for every `U` in `P` are equal. -/
lemma ext_of_ofMulAction_quotient_of_exists_le_stabilizer (P : OpenSubgroup G → Prop)
    (hP : ∀ (V : SmoothRep.{max u v} A G) (v : V.obj),
      ∃ U : OpenSubgroup G, P U ∧ (U : Subgroup G) ≤ V.obj.ρ.stabilizer v)
    {z z' : SmoothCenter.{max u v} A G}
    (h : ∀ U : OpenSubgroup G, P U →
      z.app (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))) =
        z'.app (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))))) :
    z = z' := by
  ext V v
  obtain ⟨U, hPU, hU⟩ := hP V v
  rw [app_apply_eq_cosetLift z V U hU, app_apply_eq_cosetLift z' V U hU, h U hPU]

/-- **The permutation representations `A[G ⧸ U]` detect the smooth centre**: two elements of
`Z(G, A)` that agree on `A[G ⧸ U]` for every open subgroup `U` are equal. -/
lemma ext_of_ofMulAction_quotient {z z' : SmoothCenter.{max u v} A G}
    (h : ∀ U : OpenSubgroup G, z.app (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))) =
      z'.app (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))))) :
    z = z' :=
  ext_of_ofMulAction_quotient_of_exists_le_stabilizer (fun _ ↦ True)
    (fun V v ↦ ⟨⟨V.obj.ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩, trivial, le_rfl⟩)
    fun U _ ↦ h U

/-- The scalar by which an element `z` of the smooth centre acts on every trivial representation
(`app_trivial_apply`), read off as the coefficient of `z` applied to the basis vector of the
permutation representation `A[G ⧸ G]` on the single coset of `G`. It is an `A`-algebra
homomorphism `Z(G, A) → A`. -/
noncomputable def scalar : SmoothCenter.{max u v} A G →ₐ[A] A where
  toFun z :=
    (z.app (SmoothRep.of (ofMulAction A G (G ⧸ ((⊤ : OpenSubgroup G) : Subgroup G))))).hom.hom
    (MonoidAlgebra.single ((1 : G) : G ⧸ ((⊤ : OpenSubgroup G) : Subgroup G)) 1) |>.coeff
      ((1 : G) : G ⧸ ((⊤ : OpenSubgroup G) : Subgroup G))
  map_one' := by simp
  map_mul' z z' := by
    dsimp only
    set X := SmoothRep.of (ofMulAction A G (G ⧸ ((⊤ : OpenSubgroup G) : Subgroup G)))
    set q : G ⧸ ((⊤ : OpenSubgroup G) : Subgroup G) :=
      ((1 : G) : G ⧸ ((⊤ : OpenSubgroup G) : Subgroup G))
    -- `A[G ⧸ G]` is one-dimensional, so `z` sends its basis vector to a multiple of it.
    set c := ((z.app X).hom.hom (.single q 1)).coeff q
    have hz : (z.app X).hom.hom (.single q 1) = c • .single q 1 := by
      rw [MonoidAlgebra.smul_single', mul_one]
      -- Instance search does not see `G ⧸ ↑(⊤ : OpenSubgroup G)` as `G ⧸ ⊤`, so the
      -- `Subsingleton` instance is passed by hand, here and in `app_single_one_top`.
      exact @MonoidAlgebra.eq_single_of_subsingleton _ _ _
        QuotientGroup.subsingleton_quotient_top _ _
    rw [CatCenter.mul_app]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply]
    rw [hz]
    simp
  map_zero' := by simp
  map_add' _ _ := by
    simp [Rep.add_hom]
  commutes' a := by
    dsimp only
    rw [algebraMap_app_hom_hom_apply]
    simp

/-- An element `z` of the smooth centre sends the basis vector of `A[G ⧸ G]` to `scalar z`
times it. -/
lemma app_single_one_top (z : SmoothCenter.{max u v} A G) :
    (z.app (SmoothRep.of (ofMulAction A G (G ⧸ ((⊤ : OpenSubgroup G) : Subgroup G))))).hom.hom
        (MonoidAlgebra.single ((1 : G) : G ⧸ ((⊤ : OpenSubgroup G) : Subgroup G)) 1) =
      MonoidAlgebra.single ((1 : G) : G ⧸ ((⊤ : OpenSubgroup G) : Subgroup G)) (scalar z) :=
  @MonoidAlgebra.eq_single_of_subsingleton _ _ _ QuotientGroup.subsingleton_quotient_top _ _

/-- **The smooth centre acts on invariant vectors by a scalar**: on a `G`-invariant vector `v`,
an element `z` of `Z(G, A)` acts as the scalar `scalar z`. -/
lemma app_apply_of_forall_eq (z : SmoothCenter.{max u v} A G) (V : SmoothRep.{max u v} A G)
    {v : V.obj} (hv : ∀ g, V.obj.ρ g v = v) :
    (z.app V).hom.hom v = scalar z • v := by
  have hv' : ((⊤ : OpenSubgroup G) : Subgroup G) ≤ V.obj.ρ.stabilizer v := fun g _ ↦ by
    rw [mem_stabilizer]
    exact hv g
  rw [app_apply_eq_cosetLift z V ⊤ hv', app_single_one_top, cosetLift_single, map_one,
    one_apply_eq_self]

/-- **The smooth centre acts on a trivial representation by a scalar**: on a trivial
representation `M`, an element `z` of `Z(G, A)` acts as the scalar `scalar z`. -/
lemma app_trivial_apply (z : SmoothCenter.{max u v} A G) (M : Type (max u v)) [AddCommGroup M]
    [Module A M] (m : M) :
    (z.app (SmoothRep.of (trivial A G M))).hom.hom m = scalar z • m :=
  app_apply_of_forall_eq z _ fun _ ↦ rfl

variable (A G) in
/-- **The smooth centre of a trivial group is the coefficient ring**: for a group with one
element, `A → Z(G, A)` is an isomorphism, with inverse `scalar`, since every vector is invariant. -/
noncomputable def algEquivOfSubsingleton [Subsingleton G] : A ≃ₐ[A] SmoothCenter.{max u v} A G :=
  AlgEquiv.ofAlgHom (Algebra.ofId A _) scalar (by
    ext z V v
    simp [app_apply_of_forall_eq z V (v := v) fun g ↦ by simp [Subsingleton.elim g 1]])
    (AlgHom.ext scalar.commutes)

/-- `algEquivOfSubsingleton` sends `a` to the scalar `a`. -/
@[simp] lemma algEquivOfSubsingleton_apply [Subsingleton G] (a : A) :
    algEquivOfSubsingleton A G a = algebraMap A _ a :=
  (rfl)

/-- The inverse of `algEquivOfSubsingleton` is `scalar`. -/
@[simp] lemma algEquivOfSubsingleton_symm_apply [Subsingleton G]
    (z : SmoothCenter.{max u v} A G) :
    (algEquivOfSubsingleton A G).symm z = scalar z :=
  (rfl)

end Generators

section OfCosetFamily

/-! ### Central elements from compatible coset elements

Let `𝒦` be a family of open subgroups such that every open subgroup contains a member of `𝒦`, and
let `e_K ∈ A[G ⧸ K]` for `K ∈ 𝒦` be compatible: for `K' ≤ K` in `𝒦` and `g ∈ G` such that `K'`
fixes the coset `gK`, the map `A[G ⧸ K'] → A[G ⧸ K]`, `xK' ↦ xgK`, sends `e_{K'}` to `g e_K`.
Acting on a vector `v` fixed by `K ∈ 𝒦` as the image of `e_K` under `A[G ⧸ K] → V`, `xK ↦ x v`,
is then an element of the smooth centre (`TauCeti.SmoothCenter.ofCosetFamily`). -/

variable [SeparatelyContinuousMul G] {𝒦 : Set (OpenSubgroup G)}
  (hcof : ∀ U : OpenSubgroup G, ∃ K ∈ 𝒦, K ≤ U)
include hcof

omit [SeparatelyContinuousMul G] in
/-- Every vector of a smooth representation is fixed by a level in `𝒦`. -/
private lemma exists_mem_le_stabilizer (V : SmoothRep.{max u v} A G) (v : V.obj) :
    ∃ K ∈ 𝒦, (K : Subgroup G) ≤ V.obj.ρ.stabilizer v :=
  hcof ⟨_, IsSmooth.isOpen_stabilizer v⟩

variable (e : ∀ K ∈ 𝒦, MonoidAlgebra A (G ⧸ (K : Subgroup G)))

/-- The action of a family of coset elements `e` on a vector `v`, through a chosen level `K ∈ 𝒦`
fixing `v`: the image of `e_K` under `A[G ⧸ K] → V`, `xK ↦ x v`. -/
private noncomputable def cosetFamilyFun (V : SmoothRep.{max u v} A G) (v : V.obj) : V.obj :=
  V.obj.ρ.cosetLift _ v (exists_mem_le_stabilizer hcof V v).choose_spec.2
    (e _ (exists_mem_le_stabilizer hcof V v).choose_spec.1)

variable (he : ∀ K (hK : K ∈ 𝒦) K' (hK' : K' ∈ 𝒦), K' ≤ K → ∀ (g : G)
  (hg : (K' : Subgroup G) ≤ (ofMulAction A G (G ⧸ (K : Subgroup G))).stabilizer
    (MonoidAlgebra.single (g : G ⧸ (K : Subgroup G)) 1)),
  (ofMulAction A G (G ⧸ (K : Subgroup G))).cosetLift _ _ hg (e K' hK') =
    ofMulAction A G (G ⧸ (K : Subgroup G)) g (e K hK))
include he

/-- **The action of a compatible family on a translate of a vector fixed by a level**: for
`K ∈ 𝒦` and an intertwining map `ψ : A[G ⧸ K] → V`, the action of `e` on `ψ (gK)` is
`g ψ(e_K)`. Every other property of the action follows from this. -/
private lemma cosetFamilyFun_apply (V : SmoothRep.{max u v} A G) {K : OpenSubgroup G}
    (hK : K ∈ 𝒦) (ψ : IntertwiningMap (ofMulAction A G (G ⧸ (K : Subgroup G))) V.obj.ρ) (g : G) :
    cosetFamilyFun hcof e V (ψ (MonoidAlgebra.single (g : G ⧸ (K : Subgroup G)) 1)) =
      V.obj.ρ g (ψ (e K hK)) := by
  set w := ψ (MonoidAlgebra.single (g : G ⧸ (K : Subgroup G)) 1)
  obtain ⟨hK₀, h₀⟩ := (exists_mem_le_stabilizer hcof V w).choose_spec
  set K₀ := (exists_mem_le_stabilizer hcof V w).choose
  -- A level `K₁ ∈ 𝒦` below `K₀`, `K` and the stabilizer of the coset `gK`.
  obtain ⟨K₁, hK₁, h₁⟩ := hcof (K₀ ⊓ K ⊓
    ⟨(ofMulAction A G (G ⧸ (K : Subgroup G))).stabilizer
      (MonoidAlgebra.single (g : G ⧸ (K : Subgroup G)) 1), IsSmooth.isOpen_stabilizer _⟩)
  have h₁₀ : K₁ ≤ K₀ := fun x hx ↦ (h₁ hx).left.left
  have h₁K : K₁ ≤ K := fun x hx ↦ (h₁ hx).left.right
  have h₁₀' : (K₁ : Subgroup G) ≤ (ofMulAction A G (G ⧸ (K₀ : Subgroup G))).stabilizer
      (MonoidAlgebra.single ((1 : G) : G ⧸ (K₀ : Subgroup G)) 1) :=
    fun x hx ↦ le_stabilizer_ofMulAction_single_one A _ (h₁₀ hx)
  have h₁g : (K₁ : Subgroup G) ≤ (ofMulAction A G (G ⧸ (K : Subgroup G))).stabilizer
      (MonoidAlgebra.single (g : G ⧸ (K : Subgroup G)) 1) :=
    fun x hx ↦ (h₁ hx).right
  -- The two factorizations of the intertwining map `A[G ⧸ K₁] → V` sending `K₁` to `w`.
  have hφ : (V.obj.ρ.cosetLift _ w h₀).comp
      ((ofMulAction A G (G ⧸ (K₀ : Subgroup G))).cosetLift _ _ h₁₀') =
      ψ.comp ((ofMulAction A G (G ⧸ (K : Subgroup G))).cosetLift _ _ h₁g) := by
    ext1
    simp [w]
  calc cosetFamilyFun hcof e V w
      = V.obj.ρ.cosetLift _ w h₀ (e K₀ hK₀) := rfl
    _ = ψ ((ofMulAction A G (G ⧸ (K : Subgroup G))).cosetLift _ _ h₁g (e K₁ hK₁)) := by
      have hT := he K₀ hK₀ K₁ hK₁ h₁₀ 1 h₁₀'
      rw [map_one, one_apply_eq_self] at hT
      rw [← hT]
      exact congr($hφ _)
    _ = V.obj.ρ g (ψ (e K hK)) := by
      rw [he K hK K₁ hK₁ h₁K g h₁g, IntertwiningMap.isIntertwining]

/-- The action of a compatible family on a vector `v` fixed by any level `K ∈ 𝒦` is the image of
`e_K` under `A[G ⧸ K] → V`, `xK ↦ x v`. -/
private lemma cosetFamilyFun_eq (V : SmoothRep.{max u v} A G) {K : OpenSubgroup G} (hK : K ∈ 𝒦)
    {v : V.obj} (hv : (K : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    cosetFamilyFun hcof e V v = V.obj.ρ.cosetLift _ v hv (e K hK) := by
  simpa using cosetFamilyFun_apply hcof e he V hK (V.obj.ρ.cosetLift _ v hv) 1

/-- The action of a compatible family on a smooth representation, an intertwining endomorphism. -/
private noncomputable def cosetFamilyHom (V : SmoothRep.{max u v} A G) :
    IntertwiningMap V.obj.ρ V.obj.ρ where
  toFun := cosetFamilyFun hcof e V
  map_add' v w := by
    obtain ⟨K, hK, hKvw⟩ := hcof (⟨_, IsSmooth.isOpen_stabilizer (ρ := V.obj.ρ) v⟩ ⊓
      ⟨_, IsSmooth.isOpen_stabilizer (ρ := V.obj.ρ) w⟩)
    have hv : (K : Subgroup G) ≤ V.obj.ρ.stabilizer v := fun x hx ↦ (hKvw hx).left
    have hw : (K : Subgroup G) ≤ V.obj.ρ.stabilizer w := fun x hx ↦ (hKvw hx).right
    simpa [cosetFamilyFun_eq hcof e he V hK hv, cosetFamilyFun_eq hcof e he V hK hw]
      using cosetFamilyFun_apply hcof e he V hK
        (V.obj.ρ.cosetLift _ v hv + V.obj.ρ.cosetLift _ w hw) 1
  map_smul' a v := by
    obtain ⟨K, hK, hv⟩ := exists_mem_le_stabilizer hcof V v
    simpa [cosetFamilyFun_eq hcof e he V hK hv]
      using cosetFamilyFun_apply hcof e he V hK (a • V.obj.ρ.cosetLift _ v hv) 1
  isIntertwining' g := LinearMap.ext fun v ↦ by
    obtain ⟨K, hK, hv⟩ := exists_mem_le_stabilizer hcof V v
    simpa [cosetFamilyFun_eq hcof e he V hK hv]
      using cosetFamilyFun_apply hcof e he V hK (V.obj.ρ.cosetLift _ v hv) g

/-- **The element of the smooth centre given by compatible coset elements**: for a family `𝒦` of
open subgroups such that every open subgroup contains a member of `𝒦`, and elements
`e_K ∈ A[G ⧸ K]` compatible across the levels and with translation, the element of `Z(G, A)`
acting on a vector `v` fixed by `K ∈ 𝒦` as the image of `e_K` under `A[G ⧸ K] → V`, `xK ↦ x v`
(`TauCeti.SmoothCenter.ofCosetFamily_app_apply`). -/
noncomputable def ofCosetFamily : SmoothCenter.{max u v} A G :=
  .of
    { app V := ObjectProperty.homMk (Rep.ofHom (cosetFamilyHom hcof e he V))
      naturality V W f := by
        ext v
        obtain ⟨K, hK, hv⟩ := exists_mem_le_stabilizer hcof V v
        have := cosetFamilyFun_apply hcof e he W hK (f.hom.hom.comp (V.obj.ρ.cosetLift _ v hv)) 1
        simpa [cosetFamilyHom, cosetFamilyFun_eq hcof e he V hK hv] using this }

/-- On a vector `v` fixed by a level `K ∈ 𝒦`, the element of the smooth centre given by a
compatible family `e` acts as the image of `e_K` under `A[G ⧸ K] → V`, `xK ↦ x v`. -/
lemma ofCosetFamily_app_apply (V : SmoothRep.{max u v} A G) {K : OpenSubgroup G} (hK : K ∈ 𝒦)
    {v : V.obj} (hv : (K : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    ((ofCosetFamily hcof e he).app V).hom.hom v = V.obj.ρ.cosetLift _ v hv (e K hK) :=
  cosetFamilyFun_eq hcof e he V hK hv

end OfCosetFamily

section Compact

/-- **Compact open permutation representations detect the smooth centre**: for a locally
profinite group `G`, two elements of `Z(G, A)` that agree on `A[G ⧸ U]` for every compact open
subgroup `U` are equal. -/
lemma ext_of_ofMulAction_quotient_isCompact [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]
    {z z' : SmoothCenter.{max u v} A G}
    (h : ∀ U : OpenSubgroup G, IsCompact (U : Set G) →
      z.app (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))) =
        z'.app (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))))) :
    z = z' :=
  ext_of_ofMulAction_quotient_of_exists_le_stabilizer (fun U ↦ IsCompact (U : Set G))
    (fun V v ↦ mem_smoothVectors_iff_exists_isCompact_openSubgroup.1
      (IsSmooth.mem_smoothVectors (ρ := V.obj.ρ) v)) h

end Compact

end SmoothCenter

namespace SmoothRep

variable {A G}

/-- The action of the smooth centre `Z(G, A)` on a smooth representation `V`, as a homomorphism of
`A`-algebras to the `A`-linear endomorphisms of `V`. -/
noncomputable def centerActionHom (V : SmoothRep.{w} A G) :
    SmoothCenter.{w} A G →ₐ[A] Module.End A V.obj :=
  let F := (isSmoothProperty.{w} A G).ι ⋙ forget₂ (Rep.{w} A G) (ModuleCat.{w} A)
  AlgHom.comp { (ModuleCat.endRingEquiv (F.obj V)).toRingHom with commutes' _ := rfl }
    ((F.mapEndAlgHom A V).comp (CatCenter.appAlgHom A V))

/-- The action of a central element `z` on `V` is the component of `z` at `V`. -/
@[simp]
theorem centerActionHom_apply (V : SmoothRep.{w} A G) (z : SmoothCenter.{w} A G) (x : V.obj) :
    V.centerActionHom z x = (z.app V).hom.hom x := by
  let F := (isSmoothProperty.{w} A G).ι ⋙ forget₂ (Rep.{w} A G) (ModuleCat.{w} A)
  have h := F.mapEndAlgHom_asHom A V (CatCenter.appAlgHom A V z)
  rw [CatCenter.appAlgHom_asHom] at h
  exact congr(ModuleCat.Hom.hom $h x)

/-- A central element that vanishes on `V` vanishes on every subrepresentation of `V`. -/
theorem centerActionHom_eq_zero_of_injective {W V : SmoothRep.{w} A G} (f : W ⟶ V)
    (hf : Function.Injective f.hom.hom) (z : SmoothCenter.{w} A G)
    (hz : V.centerActionHom z = 0) : W.centerActionHom z = 0 := by
  ext x
  refine hf ?_
  rw [centerActionHom_apply, ← SmoothCenter.naturality_apply, ← centerActionHom_apply, hz]
  simp

/-- A central element that vanishes on `V` vanishes on every quotient of `V`. -/
theorem centerActionHom_eq_zero_of_surjective {V Q : SmoothRep.{w} A G} (f : V ⟶ Q)
    (hf : Function.Surjective f.hom.hom) (z : SmoothCenter.{w} A G)
    (hz : V.centerActionHom z = 0) : Q.centerActionHom z = 0 := by
  ext y
  obtain ⟨x, rfl⟩ := hf y
  rw [centerActionHom_apply, SmoothCenter.naturality_apply, ← centerActionHom_apply, hz]
  simp

end SmoothRep

end TauCeti
