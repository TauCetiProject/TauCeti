/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RepresentationTheory.Induced
public import Mathlib.RepresentationTheory.Stabilizer
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# General facts about induced representations

Mathlib's `Rep.ind φ` induces a representation along an arbitrary homomorphism of groups
`φ : G →* H`, and `Rep.indMap φ` induces an intertwiner along it. This file collects the
general properties of that construction that Mathlib does not record and that the rest of
`TauCeti/RepresentationTheory/Induction/` needs, independently of any finiteness assumption
on the groups or on the representations.

## Main definitions

* `Representation.IndV.liftOfFamily`: the linear map out of an induced representation attached to a
  compatible family of linear maps `F h : A →ₗ[k] B`, sending `⟦h ⊗ a⟧` to `F h a`
  (`Representation.IndV.liftOfFamily_mk`).
* `Representation.IndV.lift`: universe-polymorphic Frobenius reciprocity descent of a
  `G`-equivariant linear map `A →ₗ[k] B` to an `H`-equivariant linear map `IndV φ ρ →ₗ[k] B`.
* `Representation.indLiftEquiv`: Frobenius reciprocity as a linear equivalence between the
  intertwining maps `ind φ ρ → τ` and `ρ → τ.comp φ`, the unbundled form of `Rep.indResHomEquiv`.
* `Representation.IndV.retract`: along an injective homomorphism `φ`, the `k`-linear left inverse
  `⟦φ x ⊗ a⟧ ↦ ρ x⁻¹ a` of the generator map `a ↦ ⟦1 ⊗ a⟧`, vanishing off the range of `φ`.
* `Representation.IntertwiningMap.ind`: induction of an intertwining map along `φ`, the unbundled
  form of `Rep.indMap`.
* `Representation.Equiv.ind`: induction of an equivalence of representations along `φ`.
* `Representation.IndV.ofCosetFinsupp`: the coset model of an induced representation, the linear
  map from the finitely supported functions on the right cosets of the range of `φ` placing a copy
  of the representation at each coset.
* `Representation.indMapOfConj`: the map `⟦h ⊗ a⟧ ↦ ⟦s⁻¹ * β h ⊗ a⟧` of induced representations
  attached to a square of homomorphisms that commutes up to conjugation by `s`.
* `Representation.indProdEquiv`: induction along `φ` commutes with binary products,
  `Ind (ρ × σ) ≅ Ind ρ × Ind σ`.

## Main statements

* `Rep.indMap_hom_mk`: an induced intertwiner acts on the coefficient of each generator, and
  `Rep.indMap_hom`: its underlying intertwining map is `Representation.IntertwiningMap.ind`.
* `Rep.ind_hom_ext`: morphisms out of an induced representation are determined by the generators,
  and `Rep.res_ind_hom_ext`: so are morphisms out of its restriction along a homomorphism.
* `Rep.indMap_add`: inducing an intertwiner along `φ` is additive, and `Rep.indFunctor_additive`:
  the same fact as a `CategoryTheory.Functor.Additive` instance for `Rep.indFunctor`.
* `Rep.indMap_smul` and `Rep.indFunctor_linear`: induction is linear over the coefficient ring.
* `Representation.IndV.induction_on`: a property holding on every generator `⟦h ⊗ a⟧` of an induced
  representation and closed under addition holds everywhere.
* `Representation.IndV.retract_mk`: `Representation.IndV.retract` sends `⟦φ x ⊗ a⟧` to `ρ x⁻¹ a`,
  and `Representation.IndV.retract_mk_of_notMem_range`: it sends `⟦h ⊗ a⟧` to `0` for `h` outside
  the range of `φ`.
* `Representation.IndV.retract_ind_apply`: `Representation.IndV.retract` intertwines the action
  of `φ g` on the induced representation with the action of `g`.
* `Representation.IndV.mk_injective`: the generator maps `a ↦ ⟦h ⊗ a⟧` are injective along an
  injective homomorphism.
* `Representation.ker_ind_le_range`: along an injective homomorphism `φ`, an element acting
  trivially on the representation induced from a nonzero representation lies in the range of `φ`.
* `Representation.ind_apply_map_mk_one`: on `IndV.mk φ ρ 1 a`, the induced action of `φ g`
  coincides with the original action of `g`.
* `Representation.map_ker_le_stabilizer_linHom_indV_mk_one`: the image under `φ` of the kernel of
  `ρ` fixes the generator map `a ↦ ⟦1 ⊗ a⟧`, as a vector of the representation of `H` on linear
  maps into `IndV φ ρ`.
* `Representation.IndV.hom_ext_of_comp_mk_one`: two `H`-equivariant maps out of `IndV φ ρ` that
  agree on the generators `⟦1 ⊗ a⟧` are equal.
* `Representation.IndV.lift_mk` and `Representation.IndV.lift_comp_ind`: evaluation on generators
  and `H`-equivariance of `Representation.IndV.lift`.
* `Representation.ind_asAlgebraHom_single_mk`: the monomial action on a generator of the
  induced representation, through its `asAlgebraHom`.
* `Representation.IndV.mk_one_apply_eq_mk_inv`: forming the generator at `1` after applying the
  original representation agrees with forming it at the inverse index.
* `Representation.IndV.mk_map_mul`: the generator at `φ g * h` is the generator at `h` with the
  coefficient moved by `g⁻¹`.
* `Representation.iSup_range_indV_mk_eq_top`: the images of the generator maps `a ↦ ⟦h ⊗ a⟧`
  span an induced representation, and `Representation.IndV.surjective_of_forall_exists_eq_mk`: a
  linear map whose range contains the generators is surjective.
* `Representation.indV_mk_apply_eq_ind`: the generator map at `h` turns the action of `g` on the
  coefficient into the induced action of `h⁻¹ φ(g) h`, and `Representation.indV_mk_comp_conjNormal`
  is the resulting `N`-equivariance for subgroups `N ≤ H` of `G` with `N` normal, twisted by
  conjugation `n ↦ s n s⁻¹`.
* `Representation.indMapOfConj_mk` and `Representation.indMapOfConj_ind`: evaluation on generators
  and naturality of `Representation.indMapOfConj`, and `Rep.indMap_comp_ofHom_indMapOfConj`: the
  naturality as a commutative square of morphisms of representations.
* `Representation.le_ker_ind`: a normal subgroup `N ≤ H` acting trivially on `ρ` acts trivially on
  `Ind_H^G ρ`.
* `Rep.indMap_injective`: induction along an injective homomorphism is injective on intertwining
  spaces, and `Rep.indFunctor_faithful`: induction from a subgroup is faithful.
* `Representation.IntertwiningMap.ind_id`, `Representation.IntertwiningMap.ind_comp`: induction
  of intertwining maps is functorial.
* `Representation.IntertwiningMap.ind_surjective`: induction preserves surjectivity.
* `Representation.IntertwiningMap.retract_ind`: `Representation.IndV.retract` is natural in the
  representation.
* `Representation.IndV.ofCosetFinsupp_surjective`: the coset model maps onto the induced
  representation, and `Representation.IndV.retract_ind_ofCosetFinsupp`: along an injective
  homomorphism its coordinates are recovered by `Representation.IndV.retract`.
* `Representation.IndV.ofCosetFinsupp_injective`: along an injective homomorphism the coset model
  is injective, so the induced representation is the direct sum of its coset components.
* `Representation.IndV.eq_zero_of_forall_retract_ind_eq_zero`: along an injective homomorphism, an
  element of an induced representation all of whose translates are killed by
  `Representation.IndV.retract` is zero.
* `Representation.IntertwiningMap.ind_injective`, `Representation.IntertwiningMap.ind_exact`:
  induction along an injective homomorphism preserves injectivity and exactness of intertwining
  maps, with no assumption on the index of the range.
* `Rep.mono_indMap`: induction along an injective homomorphism preserves monomorphisms, and
  `Rep.indFunctor_preservesMonomorphisms`, `Rep.indFunctor_preservesFiniteLimits`: induction from
  a subgroup is an exact functor.

## Implementation notes

As in `TauCeti/RepresentationTheory/Induction/Projection.lean`, the generator lemmas
`Representation.ind_apply_map_mk_one`, `Representation.indV_mk_apply_eq_ind`,
`Representation.IndV.retract_mk`, `Representation.IndV.retract_mk_of_notMem_range`,
`Representation.IndV.liftOfFamily_mk`, `Representation.IndV.lift_mk`,
`Representation.IntertwiningMap.ind_mk`, `Representation.indMapOfConj_mk`,
`Representation.Equiv.ind_mk`, `Representation.Equiv.ind_symm_mk`,
`Representation.indProdEquiv_mk`, `Representation.indProdEquiv_symm_mk`,
and
`Representation.IndV.ofCosetFinsupp_single` are stated with the
reducible abbreviation `Representation.IndV.mk`, which `simp` unfolds, so they are not `simp`
lemmas and are applied by `rw`.
-/

public section

open CategoryTheory Representation

universe u v w w' t

namespace Rep

/-- An induced intertwiner applies the original intertwiner to each generator's coefficient. -/
@[simp↓]
theorem indMap_hom_mk {k : Type u} {G : Type v} {H : Type w}
    [CommRing k] [Group G] [Group H] (φ : G →* H)
    {A B : Rep.{w'} k G} (f : A ⟶ B) (h : H) (a : A) :
    (indMap φ f).hom (IndV.mk φ A.ρ h a) = IndV.mk φ B.ρ h (f.hom a) := by
  simp [indMap]

/-- Morphisms out of an induced representation that agree on the generators `⟦h ⊗ a⟧` are equal. -/
@[ext]
theorem ind_hom_ext {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G] [Group H]
    {φ : G →* H} {A : Rep.{w'} k G} {B : Rep.{max u w w'} k H} {f g : ind φ A ⟶ B}
    (h : ∀ x a, f.hom (IndV.mk φ A.ρ x a) = g.hom (IndV.mk φ A.ρ x a)) : f = g :=
  hom_ext (IntertwiningMap.ext (IndV.hom_ext φ A.ρ fun x ↦ LinearMap.ext fun a ↦ h x a))

/-- Morphisms out of the restriction along `β : H' →* H` of an induced representation that agree on
the generators `⟦h ⊗ a⟧` are equal. -/
@[ext]
theorem res_ind_hom_ext {k : Type u} {G : Type v} {H : Type w} {H' : Type t} [CommRing k]
    [Group G] [Group H] [Group H'] {φ : G →* H} {β : H' →* H} {A : Rep.{w'} k G}
    {B : Rep.{max u w w'} k H'} {f g : res β (ind φ A) ⟶ B}
    (h : ∀ x a, f.hom (IndV.mk φ A.ρ x a) = g.hom (IndV.mk φ A.ρ x a)) : f = g :=
  hom_ext (IntertwiningMap.ext (IndV.hom_ext φ A.ρ fun x ↦ LinearMap.ext fun a ↦ h x a))

/-- Induction–restriction reciprocity evaluates a morphism on the tensor generator at `1`. -/
theorem indResHomEquiv_hom_apply {k : Type u} {G : Type v} {H : Type w}
    [CommRing k] [Group G] [Group H] (φ : G →* H)
    (A : Rep.{max t w u} k G) (B : Rep.{max t w u} k H)
    (f : ind φ A ⟶ B) (a : A) :
    (indResHomEquiv.{t, u, v, w} φ A B f).hom a = f.hom (IndV.mk φ A.ρ 1 a) :=
  rfl

/-- **Induction of intertwiners is additive**: for any homomorphism of groups `φ : G →* H`,
`Rep.indMap φ (f + g) = Rep.indMap φ f + Rep.indMap φ g`. -/
theorem indMap_add {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G] [Group H]
    (φ : G →* H) {A B : Rep.{w'} k G} (f g : A ⟶ B) :
    indMap φ (f + g) = indMap φ f + indMap φ g := by
  ext h a
  simp [indMap, add_hom, TensorProduct.tmul_add]

/-- **Induction along a homomorphism of groups is an additive functor**, the functorial form of
`Rep.indMap_add`. -/
instance indFunctor_additive {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G]
    [Group H] (φ : G →* H) :
    ((indFunctor k φ : Rep.{w'} k G ⥤ Rep k H)).Additive where
  map_add {_ _} f g := indMap_add φ f g

/-- Inducing an intertwiner commutes with scalar multiplication. -/
@[simp]
theorem indMap_smul {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G]
    [Group H] (φ : G →* H) {A B : Rep.{w'} k G} (r : k) (f : A ⟶ B) :
    indMap φ (r • f) = r • indMap φ f := by
  ext h a
  simp [indMap, smul_hom]

/-- Induction along a group homomorphism is linear over the coefficient ring. -/
instance indFunctor_linear {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G]
    [Group H] (φ : G →* H) :
    Functor.Linear k (indFunctor k φ : Rep.{w'} k G ⥤ Rep k H) where
  map_smul f r := indMap_smul φ r f

end Rep

namespace TauCeti.Rep

-- Evaluate the unit before `simp` reduces the functor objects in its implicit carrier types.
/-- The unit of Mathlib's induction--restriction adjunction is the generator map
`a ↦ ⟦1 ⊗ₜ a⟧` of the induced representation. -/
@[simp↓]
theorem indResAdjunction_unit_app_hom_apply {k : Type u} {G : Type v} {H : Type w}
    [CommRing k] [Group G] [Group H] (φ : G →* H) (A : Rep.{max u w t} k G)
    (a : A) :
    ((Rep.indResAdjunction.{t} k φ).unit.app A).hom a =
      Representation.IndV.mk φ A.ρ 1 a := by
  simp [Rep.indResAdjunction, Rep.indResHomEquiv]

end TauCeti.Rep

namespace Representation

section Ind

variable {k G H A B : Type*} [CommRing k] [Group G] [Group H] (φ : G →* H)
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  {ρ : Representation k G A} {σ : Representation k G B}

/-- **Induction on the generators of an induced representation.** A property of elements of the
carrier `(k[H] ⊗ A)_G` that holds on every generator `⟦h ⊗ a⟧` and is closed under addition holds
everywhere. -/
@[elab_as_elim]
theorem IndV.induction_on {motive : IndV φ ρ → Prop} (x : IndV φ ρ)
    (mk : ∀ h a, motive (IndV.mk φ ρ h a)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x := by
  induction x using Coinvariants.induction_on with | h t => ?_
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' => simpa using add _ _ ht ht'
  | tmul f a =>
    induction f using MonoidAlgebra.induction_linear with
    | zero => simpa using mk 1 0
    | add f f' hf hf' => simpa [TensorProduct.add_tmul] using add _ _ hf hf'
    | single h c =>
      rw [← mul_one c, ← smul_eq_mul, ← MonoidAlgebra.smul_single, TensorProduct.smul_tmul]
      simpa using mk h (c • a)

/-- **The linear map out of an induced representation given by a compatible family.** A family of
linear maps `F h : A →ₗ[k] B`, indexed by `h : H`, with `F (φ g * h) (ρ g a) = F h a` for all
`g : G` descends to the carrier `(k[H] ⊗ A)_G`, sending `⟦h ⊗ a⟧` to `F h a`. No action of `H` on
`B` is involved; `Representation.IndV.lift` is the equivariant case. -/
noncomputable def IndV.liftOfFamily (F : H → A →ₗ[k] B)
    (hF : ∀ (g : G) (h : H), F (φ g * h) ∘ₗ ρ g = F h) : IndV φ ρ →ₗ[k] B :=
  Coinvariants.lift _
    (TensorProduct.lift <| (Finsupp.lift _ _ _ F) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    fun g ↦ by
      ext h a
      simpa [ofMulAction_single] using LinearMap.congr_fun (hF g h) a

/-- `Representation.IndV.liftOfFamily` sends the generator `⟦h ⊗ a⟧` to `F h a`. -/
theorem IndV.liftOfFamily_mk (F : H → A →ₗ[k] B)
    (hF : ∀ (g : G) (h : H), F (φ g * h) ∘ₗ ρ g = F h) (h : H) (a : A) :
    IndV.liftOfFamily φ F hF (IndV.mk φ ρ h a) = F h a := by
  simp [IndV.liftOfFamily]

/-- The `k`-linear retraction of the carrier `(k[H] ⊗ A)_G` of an induced representation along an
injective homomorphism `φ : G →* H` onto `A`: it sends `⟦φ x ⊗ a⟧` to `ρ x⁻¹ a`, and `⟦h ⊗ a⟧` to
`0` for `h` outside the range of `φ`. It is a left inverse of the generator map `IndV.mk φ ρ 1`. -/
noncomputable def IndV.retract {φ : G →* H} (hφ : Function.Injective φ)
    (ρ : Representation k G A) : IndV φ ρ →ₗ[k] A :=
  IndV.liftOfFamily φ (Function.extend φ (fun g ↦ ρ g⁻¹) 0) fun g h ↦ by
    ext a
    by_cases hh : ∃ x, φ x = h
    · obtain ⟨x, rfl⟩ := hh
      simp [← map_mul, ← mul_apply_eq_comp, hφ.extend_apply]
    · have hh' : ¬∃ x, φ x = φ g * h := fun ⟨x, hx⟩ ↦ hh ⟨g⁻¹ * x, by simp [hx]⟩
      simp [Function.extend_apply' _ _ _ hh, Function.extend_apply' _ _ _ hh']

/-- `Representation.IndV.retract` sends the generator `⟦φ x ⊗ a⟧` to `ρ x⁻¹ a`. -/
theorem IndV.retract_mk {φ : G →* H} (hφ : Function.Injective φ) (ρ : Representation k G A)
    (x : G) (a : A) : IndV.retract hφ ρ (IndV.mk φ ρ (φ x) a) = ρ x⁻¹ a :=
  (IndV.liftOfFamily_mk ..).trans (by rw [hφ.extend_apply])

/-- `Representation.IndV.retract` vanishes on the generator `⟦h ⊗ a⟧` for `h` outside the range
of `φ`. -/
theorem IndV.retract_mk_of_notMem_range {φ : G →* H} (hφ : Function.Injective φ)
    (ρ : Representation k G A) {h : H} (hh : h ∉ φ.range) (a : A) :
    IndV.retract hφ ρ (IndV.mk φ ρ h a) = 0 :=
  (IndV.liftOfFamily_mk ..).trans (by
    rw [Function.extend_apply' _ _ _ (by simpa using hh), Pi.zero_apply, LinearMap.zero_apply])

/-- **`Representation.IndV.retract` is `G`-equivariant**: it intertwines the action of `φ g` on
the induced representation with the action of `g` on `A`. -/
theorem IndV.retract_ind_apply {φ : G →* H} (hφ : Function.Injective φ)
    (ρ : Representation k G A) (g : G) (x : IndV φ ρ) :
    IndV.retract hφ ρ (ind φ ρ (φ g) x) = ρ g (IndV.retract hφ ρ x) := by
  induction x using IndV.induction_on with
  | mk h a =>
    rw [ind_mk]
    by_cases hh : h ∈ φ.range
    · obtain ⟨x, rfl⟩ := hh
      simp only [← map_inv, ← map_mul, IndV.retract_mk]
      simp [mul_apply_eq_comp]
    · have hh' : h * (φ g)⁻¹ ∉ φ.range := fun ⟨x, hx⟩ ↦ hh ⟨x * g, by simp [hx]⟩
      rw [IndV.retract_mk_of_notMem_range hφ ρ hh', IndV.retract_mk_of_notMem_range hφ ρ hh,
        map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For every `h : H`, the generator map `a ↦ ⟦h ⊗ a⟧` from a representation `A` of `G` into the
carrier `(k[H] ⊗ A)_G` of its induced representation along an injective homomorphism `φ : G →* H` is
injective. -/
theorem IndV.mk_injective {φ : G →* H} (hφ : Function.Injective φ)
    (ρ : Representation k G A) (h : H) : Function.Injective (IndV.mk φ ρ h) :=
  Function.LeftInverse.injective (g := IndV.retract hφ ρ ∘ ind φ ρ h) fun a ↦ by
    have h₁ := IndV.retract_mk hφ ρ 1 a
    rw [map_one, inv_one, map_one, one_apply_eq_self] at h₁
    rw [Function.comp_apply, ind_mk, mul_inv_cancel, h₁]

/-- **An element acting trivially on an induced representation lies in the inducing subgroup.**
Along an injective homomorphism `φ : G →* H`, the kernel of the representation induced from a
nonzero representation of `G` is contained in the range of `φ`: an element `h` outside the range
moves the generator `⟦1 ⊗ a⟧` to `⟦h⁻¹ ⊗ a⟧`, on which `Representation.IndV.retract` vanishes. -/
theorem ker_ind_le_range {φ : G →* H} (hφ : Function.Injective φ) (ρ : Representation k G A)
    [Nontrivial A] : (ind φ ρ).ker ≤ φ.range := by
  intro h hh
  by_contra hr
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have h1 : IndV.mk φ ρ h⁻¹ a = IndV.mk φ ρ 1 a := by
    simpa [MonoidHom.mem_ker.mp hh] using (ind_mk φ ρ h 1 a).symm
  have h2 := congrArg (IndV.retract hφ ρ) h1
  rw [IndV.retract_mk_of_notMem_range hφ ρ (fun hr' ↦ hr (by simpa using inv_mem hr'))] at h2
  have h3 : IndV.retract hφ ρ (IndV.mk φ ρ 1 a) = a := by simpa using IndV.retract_mk hφ ρ 1 a
  exact ha (h2.trans h3).symm

/-- On the canonical generator `IndV.mk φ ρ 1 a`, the induced action of `φ g` coincides with the
original action of `g`. -/
theorem ind_apply_map_mk_one (ρ : Representation k G A) (g : G) (a : A) :
    ind φ ρ (φ g) (IndV.mk φ ρ 1 a) = IndV.mk φ ρ 1 (ρ g a) := by
  simp [← Coinvariants.mk_inv_tmul, ofMulAction_single]

/-- The generator map `a ↦ ⟦1 ⊗ a⟧` is fixed by the image under `φ` of the kernel of `ρ`, for the
action of `H` on linear maps from `A` into the induced representation: `φ g` moves `⟦1 ⊗ a⟧` to
`⟦1 ⊗ ρ g a⟧` (`Representation.ind_apply_map_mk_one`). -/
theorem map_ker_le_stabilizer_linHom_indV_mk_one (ρ : Representation k G A) :
    ρ.ker.map φ ≤ (linHom (trivial k H A) (ind φ ρ)).stabilizer (IndV.mk φ ρ 1) := by
  rintro _ ⟨g, hg, rfl⟩
  rw [mem_stabilizer]
  ext a
  simpa [MonoidHom.mem_ker.mp hg] using ind_apply_map_mk_one φ ρ g a

/-- The action of a monomial of the group algebra on a generator of the induced
representation, computed through the `asAlgebraHom` of the induced representation: it is
the scalar action on the generator at the translated index. -/
theorem ind_asAlgebraHom_single_mk (ρ : Representation k G A) (g : H) (c : k) (h : H)
    (a : A) :
    (ind φ ρ).asAlgebraHom (MonoidAlgebra.single g c) (IndV.mk φ ρ h a) =
      c • IndV.mk φ ρ (h * g⁻¹) a := by
  rw [asAlgebraHom_single, LinearMap.smul_apply, ind_mk]

/-- On the canonical generator `IndV.mk φ ρ 1 a`, applying the original representation
first and then forming the generator agrees with forming the generator at the inverse
index `(φ g)⁻¹`. -/
theorem IndV.mk_one_apply_eq_mk_inv (ρ : Representation k G A) (g : G) (a : A) :
    IndV.mk φ ρ 1 (ρ g a) = IndV.mk φ ρ (φ g)⁻¹ a :=
  (ind_apply_map_mk_one φ ρ g a).symm.trans (by rw [ind_mk, one_mul])

/-- In an induced module, `⟦φ g * h ⊗ a⟧ = ⟦h ⊗ ρ g⁻¹ a⟧`. -/
theorem IndV.mk_map_mul (ρ : Representation k G A) (g : G) (h : H) (a : A) :
    IndV.mk φ ρ (φ g * h) a = IndV.mk φ ρ h (ρ g⁻¹ a) := by
  simp

/-- Two `H`-equivariant linear maps from `IndV φ ρ` to a representation `τ` of `H` that agree on
the generators `⟦1 ⊗ a⟧` are equal, since the generators `⟦h ⊗ a⟧ = h⁻¹ • ⟦1 ⊗ a⟧` span
`IndV φ ρ`. This is the uniqueness half of Frobenius reciprocity. -/
theorem IndV.hom_ext_of_comp_mk_one {C : Type*} [AddCommGroup C] [Module k C]
    {τ : Representation k H C} {f g : IndV φ ρ →ₗ[k] C}
    (hf : ∀ h, f ∘ₗ ind φ ρ h = τ h ∘ₗ f) (hg : ∀ h, g ∘ₗ ind φ ρ h = τ h ∘ₗ g)
    (h1 : f ∘ₗ IndV.mk φ ρ 1 = g ∘ₗ IndV.mk φ ρ 1) : f = g :=
  IndV.hom_ext _ _ fun h ↦ LinearMap.ext fun a ↦ by
    have hmk : IndV.mk φ ρ h a = ind φ ρ h⁻¹ (IndV.mk φ ρ 1 a) := by
      rw [ind_mk, one_mul, inv_inv]
    have ha : f (IndV.mk φ ρ 1 a) = g (IndV.mk φ ρ 1 a) := LinearMap.congr_fun h1 a
    rw [LinearMap.comp_apply f, LinearMap.comp_apply g, hmk, ← LinearMap.comp_apply f,
      ← LinearMap.comp_apply g, hf, hg, LinearMap.comp_apply (τ h⁻¹) f,
      LinearMap.comp_apply (τ h⁻¹) g, ha]

/-- **Universal property (Frobenius reciprocity) of `Representation.IndV`.** Any `G`-equivariant
`k`-linear map `f : A →ₗ[k] B` into an `H`-representation `(B, τ)` (restricted along `φ`) descends
to an `H`-equivariant `k`-linear map `IndV φ ρ →ₗ[k] B` sending `IndV.mk φ ρ h a` to `τ h⁻¹ (f a)`.
Unlike `Rep.indResHomEquiv`, the coefficient ring `k`, groups `G`, `H`, and module carriers `A`,
`B` may lie in independent universes. -/
noncomputable def IndV.lift {τ : Representation k H B} (f : A →ₗ[k] B)
    (hf : ∀ g : G, f ∘ₗ ρ g = τ (φ g) ∘ₗ f) : IndV φ ρ →ₗ[k] B :=
  IndV.liftOfFamily φ (fun h ↦ τ h⁻¹ ∘ₗ f) fun g h ↦ LinearMap.ext fun a ↦ by
    have ha : f (ρ g a) = τ (φ g) (f a) := LinearMap.congr_fun (hf g) a
    simp [ha]

/-- Evaluating `Representation.IndV.lift` on a generator `IndV.mk φ ρ h a` yields `τ h⁻¹ (f a)`. -/
theorem IndV.lift_mk {τ : Representation k H B} (f : A →ₗ[k] B)
    (hf : ∀ g : G, f ∘ₗ ρ g = τ (φ g) ∘ₗ f) (h : H) (a : A) :
    IndV.lift φ f hf (IndV.mk φ ρ h a) = τ h⁻¹ (f a) :=
  IndV.liftOfFamily_mk ..

/-- `Representation.IndV.lift` intertwines the induced representation `Representation.ind φ ρ`
with `τ`. -/
theorem IndV.lift_comp_ind {τ : Representation k H B} (f : A →ₗ[k] B)
    (hf : ∀ g : G, f ∘ₗ ρ g = τ (φ g) ∘ₗ f) (h : H) :
    IndV.lift φ f hf ∘ₗ ind φ ρ h = τ h ∘ₗ IndV.lift φ f hf := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  induction x using IndV.induction_on with
  | mk h' a =>
    rw [ind_mk, IndV.lift_mk, IndV.lift_mk]
    simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Frobenius reciprocity for an induced representation**: the `H`-equivariant maps from
`Representation.ind φ ρ` to `τ` correspond to the `G`-equivariant maps from `ρ` to `τ.comp φ`. A map
`F` corresponds to `a ↦ F ⟦1 ⊗ a⟧`, and `f` to `Representation.IndV.lift φ f`. This is the unbundled
form of `Rep.indResHomEquiv`, with no universe constraint. -/
noncomputable def indLiftEquiv (ρ : Representation k G A) (τ : Representation k H B) :
    IntertwiningMap (ind φ ρ) τ ≃ₗ[k] IntertwiningMap ρ (τ.comp φ) where
  toFun F := ⟨F.toLinearMap ∘ₗ IndV.mk φ ρ 1, fun g ↦ LinearMap.ext fun a ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ind_apply_map_mk_one]
    exact F.isIntertwining _ _ (φ g) _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨IndV.lift φ f.toLinearMap f.isIntertwining',
    IndV.lift_comp_ind φ f.toLinearMap f.isIntertwining'⟩
  left_inv F := by
    refine IntertwiningMap.ext <| IndV.hom_ext_of_comp_mk_one φ
      (IndV.lift_comp_ind φ _ (IntertwiningMap.isIntertwining' _)) F.isIntertwining' <|
        LinearMap.ext fun a ↦ ?_
    rw [LinearMap.comp_apply, IndV.lift_mk]
    simp
  right_inv f := by
    refine IntertwiningMap.ext <| LinearMap.ext fun a ↦ ?_
    rw [LinearMap.comp_apply, IndV.lift_mk]
    simp

/-- The map corresponding to `F` takes at `a` the value of `F` at the generator `⟦1 ⊗ a⟧`. -/
@[simp]
theorem indLiftEquiv_apply (ρ : Representation k G A) (τ : Representation k H B)
    (F : IntertwiningMap (ind φ ρ) τ) (a : A) :
    indLiftEquiv φ ρ τ F a = F (IndV.mk φ ρ 1 a) :=
  (rfl)

/-- The map out of the induced representation corresponding to `f` sends the generator `⟦h ⊗ a⟧` to
`τ h⁻¹ (f a)`. -/
theorem indLiftEquiv_symm_apply_mk (ρ : Representation k G A) (τ : Representation k H B)
    (f : IntertwiningMap ρ (τ.comp φ)) (h : H) (a : A) :
    (indLiftEquiv φ ρ τ).symm f (IndV.mk φ ρ h a) = τ h⁻¹ (f a) :=
  IndV.lift_mk φ f.toLinearMap f.isIntertwining' h a

namespace IntertwiningMap

/-- **Induction of an intertwining map** along `φ : G →* H`: the map `⟦h ⊗ₜ a⟧ ↦ ⟦h ⊗ₜ f a⟧`.
This is the unbundled form of `Rep.indMap`. -/
noncomputable def ind (f : IntertwiningMap ρ σ) :
    IntertwiningMap (Representation.ind φ ρ) (Representation.ind φ σ) where
  toLinearMap := Coinvariants.map _ _ ⟨f.toLinearMap.lTensor _, by
    simp [LinearMap.lTensor_comp_map, f.isIntertwining', LinearMap.map_comp_lTensor]⟩
  isIntertwining' _ := by ext; simp

theorem ind_mk (f : IntertwiningMap ρ σ) (h : H) (a : A) :
    f.ind φ (IndV.mk φ ρ h a) = IndV.mk φ σ h (f a) :=
  (rfl)

@[simp]
theorem ind_id : (IntertwiningMap.id ρ).ind φ = IntertwiningMap.id (Representation.ind φ ρ) :=
  IntertwiningMap.ext <| IndV.hom_ext φ _ fun _ => rfl

theorem ind_comp {C : Type*} [AddCommGroup C] [Module k C] {τ : Representation k G C}
    (f : IntertwiningMap σ τ) (g : IntertwiningMap ρ σ) :
    (f.comp g).ind φ = (f.ind φ).comp (g.ind φ) :=
  IntertwiningMap.ext <| IndV.hom_ext φ _ fun _ => rfl

/-- **Induction preserves surjectivity** of intertwining maps, along any group homomorphism `φ`:
tensoring with `k[H]` is right exact and passing to coinvariants is surjective. -/
theorem ind_surjective (f : IntertwiningMap ρ σ) (hf : Function.Surjective f) :
    Function.Surjective (f.ind φ) := fun y ↦ by
  obtain ⟨t, rfl⟩ := Coinvariants.mk_surjective _ y
  obtain ⟨s, rfl⟩ := LinearMap.lTensor_surjective _ hf t
  exact ⟨Coinvariants.mk _ s, rfl⟩

/-- `Representation.IndV.retract` is natural in the representation: it intertwines the induction
of an intertwining map `f` with `f`. -/
theorem retract_ind {φ : G →* H} (hφ : Function.Injective φ) (f : IntertwiningMap ρ σ)
    (x : IndV φ ρ) : IndV.retract hφ σ (f.ind φ x) = f (IndV.retract hφ ρ x) := by
  induction x using IndV.induction_on with
  | mk h a =>
    rw [ind_mk]
    by_cases hh : h ∈ φ.range
    · obtain ⟨g, rfl⟩ := hh
      rw [IndV.retract_mk, IndV.retract_mk]
      exact (f.isIntertwining ρ σ g⁻¹ a).symm
    · rw [IndV.retract_mk_of_notMem_range hφ σ hh, IndV.retract_mk_of_notMem_range hφ ρ hh,
        map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

end IntertwiningMap

namespace Equiv

/-- **Induction of an equivalence of representations** along `φ : G →* H`: the equivalence
`⟦h ⊗ₜ a⟧ ↦ ⟦h ⊗ₜ e a⟧`, with inverse induced by `e.symm`. -/
noncomputable def ind (e : Equiv ρ σ) : Equiv (Representation.ind φ ρ) (Representation.ind φ σ) :=
  .mk (LinearEquiv.ofLinearMap (e.toIntertwiningMap.ind φ).toLinearMap
      (e.symm.toIntertwiningMap.ind φ).toLinearMap
      (by ext; simp [IntertwiningMap.ind])
      (by ext; simp [IntertwiningMap.ind]))
    (e.toIntertwiningMap.ind φ).isIntertwining'

theorem ind_mk (e : Equiv ρ σ) (h : H) (a : A) :
    e.ind φ (IndV.mk φ ρ h a) = IndV.mk φ σ h (e a) :=
  (rfl)

theorem ind_symm_mk (e : Equiv ρ σ) (h : H) (b : B) :
    (e.ind φ).symm (IndV.mk φ σ h b) = IndV.mk φ ρ h (e.symm b) :=
  (rfl)

end Equiv

/-- The underlying intertwining map of Mathlib's `Rep.indMap` is `IntertwiningMap.ind`. -/
theorem _root_.Rep.indMap_hom {A B : Rep k G} (f : A ⟶ B) :
    (Rep.indMap φ f).hom = f.hom.ind φ :=
  (rfl)

/-- **Induction commutes with binary products**: `Ind_φ (ρ × σ) ≅ Ind_φ ρ × Ind_φ σ`, by
`⟦h ⊗ (a, b)⟧ ↦ (⟦h ⊗ a⟧, ⟦h ⊗ b⟧)`, the pair of the inductions of the two projections. -/
noncomputable def indProdEquiv (ρ : Representation k G A) (σ : Representation k G B) :
    Equiv (Representation.ind φ (ρ.prod σ))
      ((Representation.ind φ ρ).prod (Representation.ind φ σ)) :=
  .mk (LinearEquiv.ofLinearMap
      (((IntertwiningMap.fst k ρ σ).ind φ).toLinearMap.prod
        ((IntertwiningMap.snd k ρ σ).ind φ).toLinearMap)
      (((IntertwiningMap.inl k ρ σ).ind φ).toLinearMap.coprod
        ((IntertwiningMap.inr k ρ σ).ind φ).toLinearMap)
      -- `ext` reduces both round trips to generators `⟦h ⊗ a⟧`, `⟦h ⊗ b⟧`, `⟦h ⊗ (a, 0)⟧` and
      -- `⟦h ⊗ (0, b)⟧`, where every induced map acts by its underlying map. Mathlib has no
      -- evaluation lemmas for `IntertwiningMap.inl`, `inr` or `prod`, so these are unfolded.
      (by ext <;> simp [IntertwiningMap.ind, IntertwiningMap.inl, IntertwiningMap.inr,
        IntertwiningMap.prod])
      (by ext <;> simp [IntertwiningMap.ind, IntertwiningMap.inl, IntertwiningMap.inr,
        IntertwiningMap.prod]))
    ((IntertwiningMap.fst k ρ σ).ind φ |>.prod ((IntertwiningMap.snd k ρ σ).ind φ)).isIntertwining'

theorem indProdEquiv_mk (h : H) (a : A) (b : B) :
    indProdEquiv φ ρ σ (IndV.mk φ (ρ.prod σ) h (a, b)) = (IndV.mk φ ρ h a, IndV.mk φ σ h b) :=
  (rfl)

theorem indProdEquiv_symm_mk (h : H) (a : A) (b : B) :
    (indProdEquiv φ ρ σ).symm (IndV.mk φ ρ h a, IndV.mk φ σ h b) =
      IndV.mk φ (ρ.prod σ) h (a, b) := by
  rw [← indProdEquiv_mk, Equiv.symm_apply_apply]

end Ind

section Generators

variable {k G G' U : Type*} [CommRing k] [Group G] [Group G'] [AddCommGroup U] [Module k U]

/-- The images of the generator maps `a ↦ ⟦s ⊗ a⟧`, for `s` ranging over the target group, span an
induced representation. -/
theorem iSup_range_indV_mk_eq_top (φ : G' →* G) (ρ : Representation k G' U) :
    ⨆ s : G, LinearMap.range (IndV.mk φ ρ s) = ⊤ := by
  set P := ⨆ s : G, LinearMap.range (IndV.mk φ ρ s)
  have h : P.mkQ = 0 := IndV.hom_ext _ _ fun s ↦ LinearMap.ext fun a ↦ by
    simpa using (le_iSup (fun s : G ↦ LinearMap.range (IndV.mk φ ρ s)) s)
      (LinearMap.mem_range_self _ a)
  rw [← Submodule.ker_mkQ P, h, LinearMap.ker_zero]

/-- A linear map into an induced representation is surjective if its range contains every generator
`⟦s ⊗ a⟧`. -/
theorem IndV.surjective_of_forall_exists_eq_mk {M : Type*} [AddCommGroup M] [Module k M]
    {φ : G' →* G} {ρ : Representation k G' U} (f : M →ₗ[k] IndV φ ρ)
    (hf : ∀ s a, ∃ x, f x = IndV.mk φ ρ s a) : Function.Surjective f := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← iSup_range_indV_mk_eq_top]
  exact iSup_le fun s ↦ LinearMap.range_le_iff_comap.mpr (eq_top_iff.mpr fun a _ ↦ hf s a)

/-- The generator map at `s` turns the action of `h` on the coefficient into the induced action of
the conjugate `s⁻¹ φ(h) s`: `⟦s ⊗ h a⟧ = (s⁻¹ φ(h) s) ⟦s ⊗ a⟧`. -/
theorem indV_mk_apply_eq_ind (φ : G' →* G) (ρ : Representation k G' U) (h : G') (s : G)
    (a : U) : IndV.mk φ ρ s (ρ h a) = ind φ ρ (s⁻¹ * φ h * s) (IndV.mk φ ρ s a) := by
  rw [ind_mk]
  simpa [ofMulAction_single, mul_assoc] using Coinvariants.mk_tmul_inv
    (ρ := (leftRegular k G).comp φ) (τ := ρ) (MonoidAlgebra.single s (1 : k)) a h⁻¹

variable {H N : Subgroup G} [N.Normal]

/-- For `s ∈ G` and a representation `ρ` of `H ≥ N`, the generator map `a ↦ ⟦s ⊗ a⟧` into
`Ind_H^G ρ` is `N`-equivariant from `ρ` restricted along `n ↦ s n s⁻¹ : N → H`. -/
theorem indV_mk_comp_conjNormal (ρ : Representation k H U) (hNH : N ≤ H) (s : G) (n : N) :
    IndV.mk H.subtype ρ s ∘ₗ
        ρ ((Subgroup.inclusion hNH).comp (MulAut.conjNormal s).toMonoidHom n) =
      ind H.subtype ρ (n : G) ∘ₗ IndV.mk H.subtype ρ s := by
  refine LinearMap.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, indV_mk_apply_eq_ind, LinearMap.comp_apply]
  simp [MulAut.conjNormal_apply, mul_assoc]

/-- **A normal subgroup acting trivially on `ρ` acts trivially on `Ind_H^G ρ`.** If `N ≤ H` is
normal in `G` and every element of `N` acts trivially on `ρ`, then `N` lies in the kernel of the
induced representation: `n ⟦s ⊗ a⟧ = ⟦s ⊗ (s n s⁻¹) a⟧` with `s n s⁻¹ ∈ N`. -/
theorem le_ker_ind {ρ : Representation k H U} (hNH : N ≤ H)
    (hρ : ∀ n (hn : n ∈ N), ρ ⟨n, hNH hn⟩ = 1) : N ≤ (ind H.subtype ρ).ker := by
  intro n hn
  rw [MonoidHom.mem_ker]
  refine IndV.hom_ext _ _ fun s ↦ LinearMap.ext fun a ↦ ?_
  have hconj : s * n * s⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem n hn s
  have h := indV_mk_apply_eq_ind H.subtype ρ ⟨s * n * s⁻¹, hNH hconj⟩ s a
  rw [hρ _ hconj, one_apply_eq_self] at h
  simpa [mul_assoc] using h.symm

end Generators

section Square

variable {k G G' H H' A : Type*} [CommRing k] [Group G] [Group G'] [Group H] [Group H']
  [AddCommGroup A] [Module k A] {φ : G →* H} {ψ : G' →* H'} (α : G' →* G) (β : H' →* H) (s : H)
  (hs : ∀ x, β (ψ x) = s * φ (α x) * s⁻¹) {ρ : Representation k G A} {σ : Representation k G' A}
  (hσ : ∀ x, σ x = ρ (α x))

include hs hσ in
/-- The generator map `a ↦ ⟦s⁻¹ ⊗ a⟧` into `Ind_φ ρ` carries the action of `x` on `a` through
`σ = ρ ∘ α` to the action of `β (ψ x)`. -/
private theorem indV_mk_inv_comp_apply (x : G') :
    IndV.mk φ ρ s⁻¹ ∘ₗ σ x = ((ind φ ρ).comp β) (ψ x) ∘ₗ IndV.mk φ ρ s⁻¹ :=
  LinearMap.ext fun a ↦ by
    have h := indV_mk_apply_eq_ind φ ρ (α x) s⁻¹ a
    rw [inv_inv, ← hs, ← hσ] at h
    exact h

/-- **The map of induced representations attached to a square of homomorphisms** that commutes up to
conjugation. Let `φ : G →* H`, `ψ : G' →* H'`, `α : G' →* G` and `β : H' →* H` satisfy
`β (ψ x) = s * φ (α x) * s⁻¹`, and let `σ = ρ ∘ α`. Then `⟦h ⊗ a⟧ ↦ ⟦s⁻¹ * β h ⊗ a⟧` is an
intertwining map from `Ind_ψ σ` to the restriction of `Ind_φ ρ` along `β`. -/
noncomputable def indMapOfConj : IntertwiningMap (ind ψ σ) ((ind φ ρ).comp β) :=
  ⟨IndV.lift ψ (IndV.mk φ ρ s⁻¹) (indV_mk_inv_comp_apply α β s hs hσ),
    IndV.lift_comp_ind ψ _ (indV_mk_inv_comp_apply α β s hs hσ)⟩

/-- `Representation.indMapOfConj` sends the generator `⟦h ⊗ a⟧` to `⟦s⁻¹ * β h ⊗ a⟧`. -/
theorem indMapOfConj_mk (h : H') (a : A) :
    indMapOfConj α β s hs hσ (IndV.mk ψ σ h a) = IndV.mk φ ρ (s⁻¹ * β h) a :=
  (IndV.lift_mk ψ _ (indV_mk_inv_comp_apply α β s hs hσ) h a).trans
    (by rw [MonoidHom.comp_apply, ind_mk, map_inv, inv_inv])

/-- `Representation.indMapOfConj` is natural in the representation: it commutes with the maps
induced from intertwining maps `f : σ → σ'` and `g : ρ → ρ'` with the same underlying function. -/
theorem indMapOfConj_ind {B : Type*} [AddCommGroup B] [Module k B] {ρ' : Representation k G B}
    {σ' : Representation k G' B} (hσ' : ∀ x, σ' x = ρ' (α x)) (f : IntertwiningMap σ σ')
    (g : IntertwiningMap ρ ρ') (hfg : ∀ a, f a = g a) (x : IndV ψ σ) :
    indMapOfConj α β s hs hσ' (f.ind ψ x) = g.ind φ (indMapOfConj α β s hs hσ x) := by
  induction x using IndV.induction_on with
  | mk h a =>
    rw [IntertwiningMap.ind_mk, indMapOfConj_mk, indMapOfConj_mk, IntertwiningMap.ind_mk, hfg]
  | add x y hx hy => simp only [map_add, hx, hy]

end Square

section Injective

variable {k G H A B : Type*} [CommRing k] [Group G] [Group H] {φ : G →* H}
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  {ρ : Representation k G A} {σ : Representation k G B}

/-- **The coset model of an induced representation.** The `k`-linear map from the finitely
supported functions on the right cosets `φ(G) t` of the range of `φ : G →* H` to the carrier
`(k[H] ⊗ A)_G` of the induced representation, placing the copy `⟦q.out ⊗ A⟧` of `A` at the
coset `q`. It is surjective for every `φ` (`Representation.IndV.ofCosetFinsupp_surjective`), and
along an injective `φ` its coordinates are recovered by `Representation.IndV.retract`
(`Representation.IndV.retract_ind_ofCosetFinsupp`), so it is injective
(`Representation.IndV.ofCosetFinsupp_injective`): the carrier is the direct sum of these copies
of `A`. No assumption is made on the index of the range of `φ`. -/
noncomputable def IndV.ofCosetFinsupp (φ : G →* H) (ρ : Representation k G A) :
    (Quotient (QuotientGroup.rightRel φ.range) →₀ A) →ₗ[k] IndV φ ρ :=
  Finsupp.lsum k fun q : Quotient (QuotientGroup.rightRel φ.range) ↦ IndV.mk φ ρ q.out

/-- `Representation.IndV.ofCosetFinsupp` sends the function `a` supported at the coset `q` to the
generator `⟦q.out ⊗ a⟧`. -/
theorem IndV.ofCosetFinsupp_single (φ : G →* H) (ρ : Representation k G A)
    (q : Quotient (QuotientGroup.rightRel φ.range)) (a : A) :
    IndV.ofCosetFinsupp φ ρ (Finsupp.single q a) = IndV.mk φ ρ q.out a := by
  simp [IndV.ofCosetFinsupp]

/-- Every element of an induced representation comes from the coset model: the generator
`⟦h ⊗ a⟧` is `⟦q.out ⊗ ρ g⁻¹ a⟧` for the coset `q = φ(G) h`, where `h = φ(g) q.out`. -/
theorem IndV.ofCosetFinsupp_surjective (φ : G →* H) (ρ : Representation k G A) :
    Function.Surjective (IndV.ofCosetFinsupp φ ρ) := by
  refine IndV.surjective_of_forall_exists_eq_mk (IndV.ofCosetFinsupp φ ρ) fun h a ↦ ?_
  obtain ⟨g, hg⟩ := QuotientGroup.rightRel_apply.1
    (Quotient.mk_out (s := QuotientGroup.rightRel φ.range) h)
  refine ⟨Finsupp.single (Quotient.mk (QuotientGroup.rightRel φ.range) h) (ρ g⁻¹ a), ?_⟩
  rw [IndV.ofCosetFinsupp_single, ← IndV.mk_map_mul, hg, inv_mul_cancel_right]

/-- Along an injective homomorphism, the coordinate at the coset `q` of an element of the coset
model of an induced representation is recovered by translating by `q.out` and applying
`Representation.IndV.retract`. -/
theorem IndV.retract_ind_ofCosetFinsupp (hφ : Function.Injective φ) (ρ : Representation k G A)
    (v : Quotient (QuotientGroup.rightRel φ.range) →₀ A)
    (q : Quotient (QuotientGroup.rightRel φ.range)) :
    IndV.retract hφ ρ (ind φ ρ q.out (IndV.ofCosetFinsupp φ ρ v)) = v q := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw, add_apply]
  | single q' a =>
    rw [IndV.ofCosetFinsupp_single, ind_mk]
    by_cases hq : q' = q
    · subst hq
      rw [mul_inv_cancel, ← map_one φ, IndV.retract_mk]
      simp
    · rw [IndV.retract_mk_of_notMem_range hφ ρ fun hmem ↦ hq
        (Quotient.out_equiv_out.1 (QuotientGroup.rightRel_apply.2 hmem)).symm,
        Finsupp.single_eq_of_ne' hq]

/-- Along an injective homomorphism, the coset model of an induced representation is injective:
a finitely supported function on the cosets is recovered from its image by the coordinate formula
`Representation.IndV.retract_ind_ofCosetFinsupp`. With
`Representation.IndV.ofCosetFinsupp_surjective`, the carrier of the induced representation is the
direct sum of the copies `⟦q.out ⊗ A⟧` of `A`. -/
theorem IndV.ofCosetFinsupp_injective (hφ : Function.Injective φ) (ρ : Representation k G A) :
    Function.Injective (IndV.ofCosetFinsupp φ ρ) := fun v w hvw ↦
  Finsupp.ext fun q ↦ by
    rw [← IndV.retract_ind_ofCosetFinsupp hφ ρ v q, hvw, IndV.retract_ind_ofCosetFinsupp]

/-- **An element of an induced representation is determined by its coset components.** Along an
injective homomorphism `φ : G →* H`, the carrier `(k[H] ⊗ A)_G` of the induced representation is
the direct sum of the copies `⟦t ⊗ A⟧` of `A`, for `t` running over representatives of the cosets
`φ(G) t` (`Representation.IndV.ofCosetFinsupp`), and `Representation.IndV.retract hφ ρ (t • x)` is
the component of `x` in the copy at such a representative `t`. So an element all of whose
translates are killed by `Representation.IndV.retract` is zero. No assumption is made on the index
of the range of `φ`. -/
theorem IndV.eq_zero_of_forall_retract_ind_eq_zero (hφ : Function.Injective φ)
    (ρ : Representation k G A) {x : IndV φ ρ}
    (hx : ∀ h : H, IndV.retract hφ ρ (ind φ ρ h x) = 0) : x = 0 := by
  obtain ⟨v, rfl⟩ := IndV.ofCosetFinsupp_surjective φ ρ x
  have hv : v = 0 :=
    Finsupp.ext fun q ↦ (IndV.retract_ind_ofCosetFinsupp hφ ρ v q).symm.trans (hx q.out)
  rw [hv, map_zero]

/-- **Induction along an injective homomorphism preserves injectivity** of intertwining maps: the
group algebra `k[H]` is free over `k[G]`, so an induced map is injective on each coset component.
No assumption is made on the index of the range of `φ`. -/
theorem IntertwiningMap.ind_injective (hφ : Function.Injective φ) (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) : Function.Injective (f.ind φ) := by
  refine (injective_iff_map_eq_zero (f.ind φ)).2 fun x hx ↦
    IndV.eq_zero_of_forall_retract_ind_eq_zero hφ ρ fun h ↦ hf ?_
  rw [← retract_ind hφ, (f.ind φ).isIntertwining, hx, map_zero, map_zero, map_zero]

/-- **Induction along an injective homomorphism is exact**: it sends an exact pair of
intertwining maps `ρ → σ → τ` to an exact pair, since an induced map acts on each coset component
separately. No assumption is made on the index of the range of `φ`. -/
theorem IntertwiningMap.ind_exact {C : Type*} [AddCommGroup C] [Module k C]
    {τ : Representation k G C} (hφ : Function.Injective φ) (f : IntertwiningMap ρ σ)
    (g : IntertwiningMap σ τ) (hfg : Function.Exact f g) :
    Function.Exact (f.ind φ) (g.ind φ) := by
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · -- Each coordinate of `y` in the coset model is killed by `g`, so it lifts along `f`.
    obtain ⟨v, rfl⟩ := IndV.ofCosetFinsupp_surjective φ σ y
    have hv (q : Quotient (QuotientGroup.rightRel φ.range)) : g (v q) = 0 := by
      rw [← IndV.retract_ind_ofCosetFinsupp hφ σ v q, ← retract_ind hφ,
        (g.ind φ).isIntertwining, hy, map_zero, map_zero]
    -- The range of the induced map is a submodule, so it suffices to lift each summand.
    suffices h : IndV.ofCosetFinsupp φ σ v ∈ LinearMap.range (f.ind φ).toLinearMap by
      simpa using h
    rw [← Finsupp.sum_single v, map_finsuppSum]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    obtain ⟨a, ha⟩ := (hfg _).1 (hv q)
    refine ⟨IndV.mk φ ρ q.out a, ?_⟩
    rw [toLinearMap_apply, ind_mk, ha]
    exact (IndV.ofCosetFinsupp_single φ σ q (v q)).symm
  · -- Every coset component of `g.ind φ (f.ind φ x)` is `g (f a)` for some `a`.
    rintro ⟨x, rfl⟩
    refine IndV.eq_zero_of_forall_retract_ind_eq_zero hφ τ fun h ↦ ?_
    rw [← (g.ind φ).isIntertwining, ← (f.ind φ).isIntertwining, retract_ind hφ, retract_ind hφ,
      hfg.apply_apply_eq_zero]

end Injective

end Representation

namespace Rep

/-- Induction along an injective homomorphism of groups is injective on intertwining spaces. -/
theorem indMap_injective {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G] [Group H]
    {φ : G →* H} (hφ : Function.Injective φ) {V W : Rep.{w'} k G} :
    Function.Injective (indMap φ : (V ⟶ W) → _) := by
  intro f g h
  apply hom_ext
  ext x
  apply IndV.mk_injective hφ W.ρ 1
  simpa using congrArg (fun m : ind φ V ⟶ ind φ W ↦ m.hom (IndV.mk φ V.ρ 1 x)) h

/-- **Naturality of the map of induced representations attached to a square**, for morphisms of
representations: `Representation.indMapOfConj` commutes with the morphisms induced from `f` and `g`
if `f` and `g` have the same underlying function. This is `Representation.indMapOfConj_ind` in
`Rep`. -/
theorem indMap_comp_ofHom_indMapOfConj {k : Type u} {G : Type v} {G' : Type t} {H H' : Type w}
    [CommRing k] [Group G] [Group G'] [Group H] [Group H'] {φ : G →* H} {ψ : G' →* H'}
    (α : G' →* G) (β : H' →* H) (s : H) (hs : ∀ x, β (ψ x) = s * φ (α x) * s⁻¹)
    {A B : Type w'} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {ρ : Representation k G A} {ρ' : Representation k G B} {σ : Representation k G' A}
    {σ' : Representation k G' B} (hσ : ∀ x, σ x = ρ (α x)) (hσ' : ∀ x, σ' x = ρ' (α x))
    (f : of σ ⟶ of σ') (g : of ρ ⟶ of ρ') (hfg : ∀ a, f.hom a = g.hom a) :
    indMap ψ f ≫ ofHom (indMapOfConj α β s hs hσ') =
      ofHom (indMapOfConj α β s hs hσ) ≫ resMap β (indMap (A := of ρ) (B := of ρ') φ g) := by
  refine hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
  simp only [IntertwiningMap.toLinearMap_apply, hom_comp, IntertwiningMap.comp_apply, indMap_hom,
    hom_ofHom]
  rw [resMap_hom_apply, indMap_hom]
  exact indMapOfConj_ind α β s hs hσ hσ' f.hom g.hom hfg x

/-- Induction from a subgroup is a faithful functor, the functorial form of
`Rep.indMap_injective`. -/
instance indFunctor_faithful {k : Type u} {G : Type v} [CommRing k] [Group G] (S : Subgroup G) :
    (indFunctor k S.subtype : Rep.{w'} k S ⥤ Rep k G).Faithful where
  map_injective h := indMap_injective S.subtype_injective h

/-- Induction along an injective homomorphism of groups preserves monomorphisms of
representations. -/
theorem mono_indMap {k : Type u} {G : Type v} {H : Type w} [CommRing k] [Group G] [Group H]
    {φ : G →* H} (hφ : Function.Injective φ) {A B : Rep.{w'} k G} (f : A ⟶ B) [Mono f] :
    Mono (indMap φ f) :=
  (mono_iff_injective _).2 <| by
    rw [indMap_hom]
    exact f.hom.ind_injective hφ ((mono_iff_injective f).1 ‹_›)

/-- Induction from a subgroup preserves monomorphisms, the functorial form of
`Rep.mono_indMap`. -/
instance indFunctor_preservesMonomorphisms {k : Type u} {G : Type v} [CommRing k] [Group G]
    (S : Subgroup G) :
    (indFunctor k S.subtype : Rep.{w'} k S ⥤ Rep k G).PreservesMonomorphisms where
  preserves f _ := mono_indMap S.subtype_injective f

/-- **Induction from a subgroup is exact**: it preserves finite limits of representations, as
well as all colimits by `Rep.indResAdjunction`. No assumption is made on the index of the
subgroup. -/
instance indFunctor_preservesFiniteLimits {k : Type u} {G : Type v} [CommRing k] [Group G]
    (S : Subgroup G) : Limits.PreservesFiniteLimits (indFunctor.{max w u v} k S.subtype) :=
  have : Limits.PreservesColimits (indFunctor.{max w u v} k S.subtype) :=
    (indResAdjunction.{w} k S.subtype).leftAdjoint_preservesColimits
  have := (indFunctor.{max w u v} k S.subtype).preservesHomology_of_preservesMonos_and_cokernels
  (indFunctor.{max w u v} k S.subtype).preservesFiniteLimits_of_preservesHomology

end Rep
