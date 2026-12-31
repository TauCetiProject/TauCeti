/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# The completion of a group algebra along the open subgroups

Let `A` be a commutative semiring and `G` a topological group. This file defines the inverse limit
`lim_U A[G ⧸ U]` of the permutation modules on the cosets of the open subgroups `U` of `G`, and
makes it an `A`-algebra that acts on every smooth representation of `G` over `A`.

The open subgroups are not assumed to be normal, so `A[G ⧸ U]` is only a representation of `G` and
the limit has no levelwise multiplication. The action comes first: an element `x` acts on a vector
`v` fixed by `U` as the image of its component `x_U ∈ A[G ⧸ U]` under the map `g U ↦ ρ g v`, which
does not depend on `U`. The representations `A[G ⧸ U]` are themselves smooth, and the component of
the product `x * y` at `U` is the action of `x` on `y_U`. Since intertwining maps commute with the
action, `x * y` acts on every smooth representation as `x` after `y`, and the associativity of the
product is this statement for the representations `A[G ⧸ U]`.

For a locally profinite group `G`, the coefficients of the components of an element at the compact
open subgroups `K` are the values on the indicator functions of the cosets `gK` of an essentially
compact distribution on `G` (`TauCeti.LocallyConstantDistribution.IsEssentiallyCompact`). The
construction here needs neither compact open subgroups nor test functions.

The action of a compatible family follows the construction of elements of the smooth centre,
`TauCeti.SmoothCenter.ofCosetFamily`. There the family is also required to be compatible with left
translation, so that it acts by equivariant maps. Here only the compatibility along the quotient
maps is assumed: the elements act by linear maps, and the group elements are among them.

## Main definitions

* `TauCeti.cosetCompletion A G`: the inverse limit of the `A[G ⧸ U]`, as an `A`-algebra.
* `TauCeti.cosetCompletion.proj`, `TauCeti.cosetCompletion.mk`: the components of an element, and
  the element with given components.
* `TauCeti.cosetCompletion.of A G`: the canonical map from `G`.
* `Representation.cosetCompletionHom ρ`: the action on a smooth representation `ρ`.

## Main results

* `Representation.cosetCompletionHom_apply_eq_cosetLift`: the action on a vector fixed by `U` is
  given by the component at `U`.
* `TauCeti.cosetCompletion.proj_mul`: the components of a product.
* `Representation.IntertwiningMap.map_cosetCompletionHom`: intertwining maps between smooth
  representations are linear over the completion.

## References

* J. Shotton, *The category of finitely presented smooth mod `p` representations of `GL₂(F)`*,
  Doc. Math. 25 (2020), 143–157, §3.
-/

public section

open Representation

universe u v

namespace TauCeti

variable (A : Type u) [CommSemiring A] (G : Type v) [Group G] [TopologicalSpace G]

/-- The families of elements of the permutation modules `A[G ⧸ U]`, `U` ranging over the open
subgroups of `G`, that are compatible along the quotient maps `G ⧸ U → G ⧸ V` for `U ≤ V`. This is
the implementation of `cosetCompletion`; it is private, and the public interface is
`cosetCompletion.proj`, `cosetCompletion.mk` and `cosetCompletion.ext`. -/
private def cosetFamilies :
    Submodule A (∀ U : OpenSubgroup G, MonoidAlgebra A (G ⧸ (U : Subgroup G))) where
  carrier := {x | ∀ ⦃U V : OpenSubgroup G⦄ (h : U ≤ V),
    MonoidAlgebra.mapDomain (Subgroup.quotientMapOfLE h) (x U) = x V}
  add_mem' hx hy _ _ h := by
    rw [Pi.add_apply, Pi.add_apply, MonoidAlgebra.mapDomain_add, hx h, hy h]
  zero_mem' _ _ _ := by
    rw [Pi.zero_apply, Pi.zero_apply, MonoidAlgebra.mapDomain_zero]
  smul_mem' r _ hx _ _ h := by
    rw [Pi.smul_apply, Pi.smul_apply, MonoidAlgebra.mapDomain_smul, hx h]

/-- The **completion of the group algebra `A[G]` along the open subgroups** of `G`: the inverse
limit of the permutation modules `A[G ⧸ U]` over the open subgroups `U` of `G`, along the quotient
maps. It is an `A`-algebra acting on every smooth representation of `G` over `A`
(`Representation.cosetCompletionHom`).

Its elements are accessed through the components `cosetCompletion.proj A G U` in `A[G ⧸ U]`, which
determine them (`cosetCompletion.ext`), and constructed from compatible families of components by
`cosetCompletion.mk`. -/
def cosetCompletion : Type (max u v) := cosetFamilies A G

end TauCeti

/-! ### The action of compatible families on smooth representations

The product of the completion is defined through its action on the smooth representations
`A[G ⧸ U]`, so the action comes first, for compatible families without a multiplication. -/

namespace Representation

open TauCeti

variable {A : Type u} [CommSemiring A] {G : Type v} [Group G] [TopologicalSpace G]
  {V W : Type*} [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  (ρ : Representation A G V) (σ : Representation A G W) [IsSmooth ρ] [IsSmooth σ]

/-- The action of a compatible family on a vector, through the stabilizer of the vector. -/
private noncomputable def cosetFamilyFun (x : cosetFamilies A G) (v : V) : V :=
  ρ.cosetLift (ρ.stabilizer v) v le_rfl (x.val ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩)

private theorem cosetFamilyFun_eq (x : cosetFamilies A G) {v : V} (U : OpenSubgroup G)
    (hv : (U : Subgroup G) ≤ ρ.stabilizer v) :
    ρ.cosetFamilyFun x v = ρ.cosetLift U v hv (x.val U) := by
  rw [cosetFamilyFun,
    ← x.property (U := U) (V := ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩) hv]
  exact ρ.cosetLift_mapDomain_quotientMapOfLE _ le_rfl _

/-- The action of compatible families on a smooth representation, as a linear map. -/
private noncomputable def cosetFamilyHom : cosetFamilies A G →ₗ[A] Module.End A V where
  toFun x :=
    { toFun := ρ.cosetFamilyFun x
      map_add' v w := by
        let U : OpenSubgroup G := ⟨_, IsSmooth.isOpen_stabilizer (ρ := ρ) v⟩ ⊓
          ⟨_, IsSmooth.isOpen_stabilizer (ρ := ρ) w⟩
        have hv : (U : Subgroup G) ≤ ρ.stabilizer v := inf_le_left
        have hw : (U : Subgroup G) ≤ ρ.stabilizer w := inf_le_right
        have hvw : (U : Subgroup G) ≤ ρ.stabilizer (v + w) :=
          (le_inf hv hw).trans (ρ.le_stabilizer_add v w)
        have h : ρ.cosetLift _ _ hvw = ρ.cosetLift _ _ hv + ρ.cosetLift _ _ hw := by
          ext1; simp
        rw [ρ.cosetFamilyFun_eq x U hv, ρ.cosetFamilyFun_eq x U hw, ρ.cosetFamilyFun_eq x U hvw,
          h, IntertwiningMap.coe_add, Pi.add_apply]
      map_smul' a v := by
        let U : OpenSubgroup G := ⟨_, IsSmooth.isOpen_stabilizer (ρ := ρ) v⟩
        have hav : (U : Subgroup G) ≤ ρ.stabilizer (a • v) := ρ.le_stabilizer_smul a v
        have h : ρ.cosetLift _ _ hav = a • ρ.cosetLift (U : Subgroup G) v le_rfl := by
          ext1; simp
        rw [ρ.cosetFamilyFun_eq x U le_rfl, ρ.cosetFamilyFun_eq x U hav, h,
          IntertwiningMap.smul_apply, RingHom.id_apply] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [cosetFamilyFun]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [cosetFamilyFun]

private theorem cosetFamilyHom_eq (x : cosetFamilies A G) {v : V} (U : OpenSubgroup G)
    (hv : (U : Subgroup G) ≤ ρ.stabilizer v) :
    ρ.cosetFamilyHom x v = ρ.cosetLift U v hv (x.val U) :=
  ρ.cosetFamilyFun_eq x U hv

variable {ρ σ} in
private theorem IntertwiningMap.map_cosetFamilyHom (f : ρ.IntertwiningMap σ)
    (x : cosetFamilies A G) (v : V) :
    f (ρ.cosetFamilyHom x v) = σ.cosetFamilyHom x (f v) := by
  let U : OpenSubgroup G := ⟨_, IsSmooth.isOpen_stabilizer (ρ := ρ) v⟩
  have h : f.comp (ρ.cosetLift (U : Subgroup G) v le_rfl) =
      σ.cosetLift _ _ (f.stabilizer_le v) := by
    ext1; simp
  rw [ρ.cosetFamilyHom_eq x U le_rfl, σ.cosetFamilyHom_eq x U (f.stabilizer_le v), ← h,
    IntertwiningMap.comp_apply]

end Representation

namespace TauCeti

variable {A : Type u} [CommSemiring A] {G : Type v} [Group G] [TopologicalSpace G]

/-! ### The product of compatible families -/

namespace cosetFamilies

/-- The compatible family of the cosets `gU` of a group element `g`. -/
private noncomputable def of (g : G) : cosetFamilies A G :=
  ⟨fun _ ↦ MonoidAlgebra.single (g : G ⧸ _) 1, fun _ _ _ ↦ by
    rw [MonoidAlgebra.mapDomain_single, Subgroup.quotientMapOfLE_apply_mk]⟩

private theorem cosetFamilyHom_of {V : Type*} [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) [IsSmooth ρ] (g : G) (v : V) :
    ρ.cosetFamilyHom (of g) v = ρ g v := by
  rw [ρ.cosetFamilyHom_eq _ ⟨_, IsSmooth.isOpen_stabilizer (ρ := ρ) v⟩ le_rfl, of,
    cosetLift_single, one_smul]

variable [SeparatelyContinuousMul G]

/-- The product of two compatible families: the component of `x * y` at `U` is the action of `x` on
the component of `y` in the smooth representation `A[G ⧸ U]`. -/
private noncomputable def mul (x y : cosetFamilies A G) : cosetFamilies A G :=
  ⟨fun U ↦ (ofMulAction A G (G ⧸ (U : Subgroup G))).cosetFamilyHom x (y.val U), fun U V h ↦ by
    -- The quotient map `A[G ⧸ U] → A[G ⧸ V]` is the coset lift of the coset `V`.
    have hf (z : MonoidAlgebra A (G ⧸ (U : Subgroup G))) :
        MonoidAlgebra.mapDomain (Subgroup.quotientMapOfLE h) z =
          (ofMulAction A G (G ⧸ (V : Subgroup G))).cosetLift U _
            (le_trans h (le_stabilizer_ofMulAction_single_one A _)) z := by
      rw [← cosetLift_mapDomain_quotientMapOfLE h (le_stabilizer_ofMulAction_single_one A _),
        cosetLift_single_one_apply]
    rw [hf, IntertwiningMap.map_cosetFamilyHom, ← hf, y.property h]⟩

private theorem mul_val (x y : cosetFamilies A G) (U : OpenSubgroup G) :
    (mul x y).val U = (ofMulAction A G (G ⧸ (U : Subgroup G))).cosetFamilyHom x (y.val U) :=
  rfl

private theorem cosetFamilyHom_mul {V : Type*} [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) [IsSmooth ρ] (x y : cosetFamilies A G) (v : V) :
    ρ.cosetFamilyHom (mul x y) v = ρ.cosetFamilyHom x (ρ.cosetFamilyHom y v) := by
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, (U : Subgroup G) ≤ ρ.stabilizer v :=
    ⟨⟨_, IsSmooth.isOpen_stabilizer v⟩, le_rfl⟩
  rw [ρ.cosetFamilyHom_eq _ U hU, ρ.cosetFamilyHom_eq y U hU, mul_val,
    IntertwiningMap.map_cosetFamilyHom]

omit [SeparatelyContinuousMul G] in
private theorem ext {x y : cosetFamilies A G} (h : ∀ U, x.val U = y.val U) : x = y :=
  Subtype.ext (funext h)

/-- The semiring of compatible families. -/
@[instance_reducible]
private noncomputable def semiring : Semiring (cosetFamilies A G) where
  __ := (inferInstance : AddCommMonoid (cosetFamilies A G))
  mul := mul
  one := of 1
  mul_assoc x y z := ext fun U ↦ cosetFamilyHom_mul _ x y (z.val U)
  one_mul x := ext fun U ↦ (cosetFamilyHom_of _ 1 (x.val U)).trans (by simp)
  mul_one x := ext fun U ↦
    (cosetFamilyHom_eq _ x U (le_stabilizer_ofMulAction_single_one A _)).trans (by simp)
  left_distrib x y z := ext fun U ↦ map_add (cosetFamilyHom _ x) (y.val U) (z.val U)
  right_distrib x y z := ext fun U ↦ congr($(map_add (cosetFamilyHom _) x y) (z.val U))
  zero_mul x := ext fun U ↦ congr($(map_zero (cosetFamilyHom _)) (x.val U))
  mul_zero x := ext fun U ↦ map_zero (cosetFamilyHom _ x)

/-- The algebra of compatible families, with the scalar action on each component. -/
@[instance_reducible]
private noncomputable def algebra :
    letI := semiring (A := A) (G := G)
    Algebra A (cosetFamilies A G) :=
  letI := semiring (A := A) (G := G)
  Algebra.ofModule
    (fun a x y ↦ ext fun U ↦ congr($(map_smul (cosetFamilyHom _) a x) (y.val U)))
    (fun a x y ↦ ext fun U ↦ map_smul (cosetFamilyHom _ x) a (y.val U))

end cosetFamilies

/-! ### The algebra structure -/

namespace cosetCompletion

variable [SeparatelyContinuousMul G]

@[no_expose] noncomputable instance : Semiring (cosetCompletion A G) :=
  cosetFamilies.semiring

@[no_expose] noncomputable instance : Algebra A (cosetCompletion A G) :=
  cosetFamilies.algebra

/-- Over a commutative ring the completion is a ring, with the negation of the scalar action. -/
noncomputable instance {A : Type u} [CommRing A] : Ring (cosetCompletion A G) :=
  Algebra.semiringToRing A

variable (A G) in
/-- The component of an element of the completion at the open subgroup `U`, in `A[G ⧸ U]`. The
components determine the element (`cosetCompletion.ext`). -/
noncomputable def proj (U : OpenSubgroup G) :
    cosetCompletion A G →ₗ[A] MonoidAlgebra A (G ⧸ (U : Subgroup G)) where
  toFun x := x.val U
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The components at `U ≤ V` are compatible along the quotient map `G ⧸ U → G ⧸ V`. -/
@[simp]
theorem mapDomain_quotientMapOfLE_proj {U V : OpenSubgroup G} (h : U ≤ V)
    (x : cosetCompletion A G) :
    MonoidAlgebra.mapDomain (Subgroup.quotientMapOfLE h) (proj A G U x) = proj A G V x :=
  x.property h

/-- Two elements of the completion with the same components are equal. -/
@[ext]
theorem ext {x y : cosetCompletion A G} (h : ∀ U, proj A G U x = proj A G U y) : x = y :=
  cosetFamilies.ext h

/-- Two elements of the completion are equal when they have the same components at a cofinal
family of open subgroups. -/
theorem ext_of_forall_exists_le {x y : cosetCompletion A G}
    (h : ∀ U : OpenSubgroup G, ∃ V ≤ U, proj A G V x = proj A G V y) : x = y := by
  ext1 U
  obtain ⟨V, hVU, hV⟩ := h U
  rw [← mapDomain_quotientMapOfLE_proj hVU x, hV, mapDomain_quotientMapOfLE_proj]

/-- The element of the completion with a prescribed compatible family of components. -/
noncomputable def mk (x : ∀ U : OpenSubgroup G, MonoidAlgebra A (G ⧸ (U : Subgroup G)))
    (hx : ∀ ⦃U V : OpenSubgroup G⦄ (h : U ≤ V),
      MonoidAlgebra.mapDomain (Subgroup.quotientMapOfLE h) (x U) = x V) :
    cosetCompletion A G :=
  ⟨x, hx⟩

/-- The components of `mk x hx` are the prescribed family `x`. -/
@[simp]
theorem proj_mk (x : ∀ U : OpenSubgroup G, MonoidAlgebra A (G ⧸ (U : Subgroup G)))
    (hx : ∀ ⦃U V : OpenSubgroup G⦄ (h : U ≤ V),
      MonoidAlgebra.mapDomain (Subgroup.quotientMapOfLE h) (x U) = x V) (U : OpenSubgroup G) :
    proj A G U (mk x hx) = x U :=
  (rfl)

variable (A G) in
/-- The canonical map from `G` to the completion: `g` goes to the family of the cosets `gU`. This is
the analogue of `MonoidAlgebra.of`; its values are units, as it is a homomorphism from a group. It
need not be injective, since the open subgroups of `G` need not separate its elements. -/
noncomputable def of : G →* cosetCompletion A G where
  toFun := cosetFamilies.of
  map_one' := rfl
  map_mul' g h := cosetFamilies.ext fun U ↦ by
    refine Eq.trans ?_ (cosetFamilies.cosetFamilyHom_of _ g _).symm
    simp [cosetFamilies.of, ofMulAction_single, MulAction.Quotient.smul_mk]

/-- The component of a group element `g` at `U` is the coset `gU`. -/
@[simp]
theorem proj_of (U : OpenSubgroup G) (g : G) :
    proj A G U (of A G g) = MonoidAlgebra.single (g : G ⧸ (U : Subgroup G)) 1 :=
  (rfl)

/-- The component of the unit at `U` is the coset `U`. -/
@[simp]
theorem proj_one (U : OpenSubgroup G) :
    proj A G U 1 = MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1 :=
  (rfl)

end cosetCompletion

end TauCeti

namespace Representation

open TauCeti cosetCompletion

variable {A : Type u} [CommSemiring A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]
  {V W : Type*} [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  (ρ : Representation A G V) (σ : Representation A G W) [IsSmooth ρ] [IsSmooth σ]

/-! ### The action on smooth representations -/

/-- **The action of the completion on a smooth representation.** An element `x` acts on a vector
`v` fixed by an open subgroup `U` as the image of its component in `A[G ⧸ U]` under the map
`g U ↦ ρ g v` (`Representation.cosetCompletionHom_apply_eq_cosetLift`). -/
noncomputable def cosetCompletionHom : cosetCompletion A G →ₐ[A] Module.End A V :=
  AlgHom.ofLinearMap (A := cosetCompletion A G) ρ.cosetFamilyHom
    (LinearMap.ext fun v ↦ (cosetFamilies.cosetFamilyHom_of ρ 1 v).trans (by simp))
    fun x y ↦ LinearMap.ext fun v ↦ cosetFamilies.cosetFamilyHom_mul ρ x y v

/-- **The defining property of the action**: on a vector `v` fixed by the open subgroup `U`, an
element of the completion acts as the image of its component in `A[G ⧸ U]` under
`g U ↦ ρ g v`. -/
theorem cosetCompletionHom_apply_eq_cosetLift (x : cosetCompletion A G) {v : V}
    (U : OpenSubgroup G) (hv : (U : Subgroup G) ≤ ρ.stabilizer v) :
    ρ.cosetCompletionHom x v = ρ.cosetLift U v hv (proj A G U x) :=
  ρ.cosetFamilyHom_eq x U hv

/-- A group element of the completion acts through `ρ`. -/
@[simp]
theorem cosetCompletionHom_of (g : G) : ρ.cosetCompletionHom (of A G g) = ρ g :=
  LinearMap.ext fun v ↦ cosetFamilies.cosetFamilyHom_of ρ g v

variable {ρ σ} in
/-- **Intertwining maps between smooth representations are linear over the completion.** -/
theorem IntertwiningMap.map_cosetCompletionHom (f : ρ.IntertwiningMap σ)
    (x : cosetCompletion A G) (v : V) :
    f (ρ.cosetCompletionHom x v) = σ.cosetCompletionHom x (f v) :=
  f.map_cosetFamilyHom x v

end Representation

namespace TauCeti.cosetCompletion

variable {A : Type u} [CommSemiring A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- **The multiplication of the completion**: the component of `x * y` at `U` is the action of `x`
on the component of `y` in the smooth representation `A[G ⧸ U]`. -/
theorem proj_mul (x y : cosetCompletion A G) (U : OpenSubgroup G) :
    proj A G U (x * y) =
      (ofMulAction A G (G ⧸ (U : Subgroup G))).cosetCompletionHom x (proj A G U y) :=
  (rfl)

/-- Left multiplication by a group element translates the components. -/
@[simp]
theorem proj_of_mul (g : G) (x : cosetCompletion A G) (U : OpenSubgroup G) :
    proj A G U (of A G g * x) = ofMulAction A G (G ⧸ (U : Subgroup G)) g (proj A G U x) := by
  rw [proj_mul, cosetCompletionHom_of]

/-- The coefficients of the components of a left translate by a group element. -/
theorem coeff_proj_of_mul (s : G) (x : cosetCompletion A G) (U : OpenSubgroup G) (g : G) :
    (proj A G U (of A G s * x)).coeff (g : G ⧸ (U : Subgroup G)) =
      (proj A G U x).coeff ((s⁻¹ * g : G) : G ⧸ (U : Subgroup G)) := by
  rw [proj_of_mul, coeff_ofMulAction, MulAction.Quotient.smul_mk, smul_eq_mul]

end TauCeti.cosetCompletion
